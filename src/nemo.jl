"""
Algebra with Nemo: RUBI's Factor, a polynomial or a quotient of polynomials factored over the
rationals; and `cancel` by FLINT's GCDs.
"""
module NemoAlgebra

import Nemo
import ..SymbolicUtilsOSR: SUKernel, Expr_
import SymbolicUtils as SU
import ..SymbolicUtilsOSR
import OSRIntegrationBase as OSR
import OSRIntegrationBase: number, add, mul, pow, isnum, issum, isprod, numval, terms, factorpairs, base_exp

OSR.has_factor(::SUKernel) = true

# Factor[u] as Mathematica's: u over a common denominator, numerator and denominator factored
# over Q, with each subexpression other than a sum, a product or a power to a whole number (a
# symbol, a radical, a function call) a variable. u itself when there is nothing to factor, or
# u is too large to be worth it.
function OSR.factor(K::SUKernel, u::Expr_)
    isnum(u) && return u
    v = OSR.cancel(K, u)
    n, d = OSR.numer_denom(K, v)
    atoms = Any[]
    pnum, pden = _poly(K, n, atoms), _poly(K, d, atoms)
    (pnum === nothing || pden === nothing || isempty(atoms)) && return u
    R, xs = Nemo.polynomial_ring(Nemo.QQ, length(atoms); cached = false)
    env = Dict(i => xs[i] for i in eachindex(atoms))
    N, D = _eval(pnum, env, R), _eval(pden, env, R)
    (Nemo.length(N) > MAXTERMS || Nemo.length(D) > MAXTERMS) && return u
    fs = Any[]
    c = Nemo.QQ(1)
    for (P, s) in ((N, 1), (D, -1))
        Nemo.is_constant(P) && (c *= Nemo.constant_coefficient(P)^s; continue)
        F = Nemo.factor(P)
        c *= Nemo.constant_coefficient(Nemo.unit(F))^s
        for (f, e) in F
            push!(fs, (f, s * e))
        end
    end
    # nothing factored: u as it was
    (length(fs) <= 1 && all(((_, e),) -> abs(e) == 1, fs)) && return u
    mul(K, Any[number(K, _rat(c)),
        (pow(K, _expr(K, f, atoms), number(K, e)) for (f, e) in fs)...])
end

const MAXTERMS = 200

# u as a polynomial over Q in atoms (pushed as they are found): a tree of (:+ | :*, args),
# (:^, p, k), a rational or an atom's index; nothing when u has a number that is not exact
function _poly(K, u, atoms)
    if isnum(u)
        v = numval(u)
        return v isa Union{Integer,Rational} ? Rational{BigInt}(v) : nothing
    elseif issum(u)
        ps = [_poly(K, t, atoms) for t in terms(K, u)]
        return any(isnothing, ps) ? nothing : (:+, ps)
    elseif isprod(u)
        c = OSR.coef(u)
        c isa Union{Integer,Rational} || return nothing
        ps = Any[Rational{BigInt}(c)]
        for (b, e) in factorpairs(u)
            p = _power(K, b, e, atoms)
            p === nothing && return nothing
            push!(ps, p)
        end
        return (:*, ps)
    end
    b, e = base_exp(K, u)
    _power(K, b, e, atoms)
end

function _power(K, b, e, atoms)
    if isnum(e) && numval(e) isa Integer && numval(e) > 1
        p = _poly(K, b, atoms)
        return p === nothing ? nothing : (:^, p, Int(numval(e)))
    end
    a = isnum(e) && isone(numval(e)) ? b : pow(K, b, e)
    i = findfirst(x -> isequal(x, a), atoms)
    i === nothing ? (push!(atoms, a); length(atoms)) : i
end

_eval(p::Rational, env, R) = R(Nemo.QQ(numerator(p), denominator(p)))
_eval(p::Int, env, R) = env[p]
function _eval(p::Tuple, env, R)
    p[1] === :^ && return _eval(p[2], env, R)^p[3]
    vs = (_eval(q, env, R) for q in p[2])
    p[1] === :+ ? sum(vs) : prod(vs)
end

_rat(c) = Rational{BigInt}(BigInt(Nemo.numerator(c)), BigInt(Nemo.denominator(c)))

# a polynomial of Nemo's back in the atoms
function _expr(K, P, atoms)
    ts = Any[]
    for (c, ev) in zip(Nemo.coefficients(P), Nemo.exponent_vectors(P))
        push!(ts, mul(K, Any[number(K, _rat(c)), (pow(K, atoms[i], number(K, k)) for (i, k) in enumerate(ev) if k > 0)...]))
    end
    add(K, ts)
end

# ---- cancel: in lowest terms with FLINT's GCDs, and otherwise in the form that SymbolicUtils'
# simplify_fractions gives, which the rules' patterns expect: factors kept as they are ((d +
# e x)^3 over a + b x is not expanded), a sum of fractions over the product of its terms'
# denominators, its numerator expanded, and a common factor of a numerator and a denominator
# divided out. Each subexpression other than a sum, a product or a power to an integer (a
# symbol, a function call, a power to a fraction) is a variable over Q, with its own arguments
# in lowest terms. Nothing when u has a number that is not a rational or a polynomial grows
# past MAXCANCEL terms.
const MAXCANCEL = 5_000
struct TooLarge <: Exception end

# a value: c times the factors (P, k, e): the polynomial P to the integer k, e P's expression
# as u had it (nothing for a new one)
struct Factored
    c::Nemo.QQFieldElem
    fs::Vector{Tuple{Any,Int,Any}}
end

function SymbolicUtilsOSR.fast_cancel(K::SUKernel, u::Expr_)
    isnum(u) && return u
    atoms = Any[]
    t = _ratfn(K, u, atoms)
    t === nothing && return nothing
    isempty(atoms) && return nothing
    # u without a fraction in it (but in its atoms): as it was, its atoms in lowest terms
    _hasfraction(t) || return _tree(K, t, atoms)
    # a sum with one fraction, x + 1/x, each term in lowest terms but not over one denominator,
    # as SymbolicUtils leaves it (all such sums took 1.3.1 #19 past the time limit)
    t[1] === :+ && count(_hasfraction, t[2]) < 2 && return add(K, Any[OSR.cancel(K, w) for w in terms(K, u)])
    R, xs = Nemo.polynomial_ring(Nemo.QQ, length(atoms); cached = false)
    v = try
        _lowest(_fval(K, t, xs, atoms))
    catch err
        err isa InterruptException && rethrow()
        return nothing                                 # too large, or division by zero
    end
    _fexpr(K, v, atoms)
end

_big(P) = Nemo.length(P) > MAXCANCEL && throw(TooLarge())
_fone() = Factored(Nemo.QQ(1), Tuple{Any,Int,Any}[])
function _fmul(a::Factored, b::Factored)
    fs = copy(a.fs)
    for (P, k, e) in b.fs
        i = findfirst(f -> f[1] == P, fs)
        i === nothing ? push!(fs, (P, k, e)) : (fs[i] = (P, fs[i][2] + k, fs[i][3]))
    end
    Factored(a.c * b.c, filter(f -> f[2] != 0, fs))
end
function _fpow(a::Factored, k::Int)
    k < 0 && Nemo.is_zero(a.c) && throw(DivideError())
    Factored(a.c^k, [(P, j * k, e) for (P, j, e) in a.fs])
end
# the polynomial of a value without a denominator
_fpoly(a::Factored, R) = (P = R(a.c); for (Q, k, _) in a.fs; P *= Q^k; _big(P); end; P)
function _fval(K, t, xs, atoms)
    R = parent(xs[1])
    t isa Rational && return Factored(Nemo.QQ(numerator(t), denominator(t)), Tuple{Any,Int,Any}[])
    t isa Int && return Factored(Nemo.QQ(1), [(xs[t], 1, atoms[t])])
    if t[1] === :^
        abs(t[3]) > 64 && throw(TooLarge())
        return _fpow(_fval(K, t[2], xs, atoms), t[3])
    elseif t[1] === :*
        return reduce(_fmul, (_fval(K, q, xs, atoms) for q in t[2]); init = _fone())
    end
    vs = [_fval(K, q, xs, atoms) for q in t[2]]
    if !any(v -> any(f -> f[2] < 0, v.fs), vs)
        # a sum without fractions: one factor, as it was
        P = sum(v -> _fpoly(v, R), vs)
        _big(P)
        Nemo.is_constant(P) && return Factored(Nemo.constant_coefficient(P), Tuple{Any,Int,Any}[])
        return Factored(Nemo.QQ(1), [(P, 1, _tree(K, t, atoms))])
    end
    # over the product of the denominators, each to its highest power
    den = Tuple{Any,Int,Any}[]
    for v in vs, (P, k, e) in v.fs
        k < 0 || continue
        i = findfirst(f -> f[1] == P, den)
        i === nothing ? push!(den, (P, -k, e)) : (den[i] = (P, max(den[i][2], -k), den[i][3]))
    end
    N = zero(R)
    for v in vs
        w = _fmul(v, Factored(Nemo.QQ(1), den))
        N += _fpoly(w, R)
        _big(N)
    end
    # terms with a denominator in common: SymbolicUtils' product of the denominators cancels
    shared = sum(k for (_, k, _) in den) < sum(v -> sum((-k for (_, k, _) in v.fs if k < 0); init = 0), vs)
    Nemo.is_zero(N) && return Factored(Nemo.QQ(0), Tuple{Any,Int,Any}[])
    n = Nemo.is_constant(N) ? Factored(Nemo.constant_coefficient(N), Tuple{Any,Int,Any}[]) :
        ((cN, N1) = _primitive(N); Factored(cN, [(N1, 1, nothing)]))
    v = _lowest(_fmul(n, Factored(Nemo.QQ(1), [(P, -k, e) for (P, k, e) in den])))
    shared ? _collapse(v) : v
end
# a numerator's and a denominator's common factors divided out
function _lowest(a::Factored)
    c, fs = a.c, copy(a.fs)
    any_change = false
    changed = true
    while changed
        changed = false
        for i in eachindex(fs), j in eachindex(fs)
            (A, m, _), (B, k, _) = fs[i], fs[j]
            (m > 0 && k < 0) || continue
            g = gcd(A, B)
            Nemo.is_constant(g) && continue
            A2, B2 = Nemo.divexact(A, g), Nemo.divexact(B, g)
            new = Tuple{Any,Int,Any}[]
            for (P, e) in ((A2, m), (B2, k), (g, m + k))
                e == 0 && continue
                Nemo.is_constant(P) && (c *= Nemo.constant_coefficient(P)^e; continue)
                cP, P1 = _primitive(P)
                c *= cP^e
                push!(new, (P1, e, nothing))
            end
            rest = [fs[l] for l in eachindex(fs) if l != i && l != j]
            fs = _fmul(Factored(Nemo.QQ(1), rest), Factored(Nemo.QQ(1), new)).fs
            changed = any_change = true
            break
        end
    end
    any_change ? _collapse(Factored(c, fs)) : Factored(c, fs)
end
# as SymbolicUtils does once something has cancelled: the numerator and the denominator each
# one polynomial, expanded (1.3.3 #10 factors x + x^2 + x^4 + x^5, not x (1 + x) (1 + x^3):
# 1.3.1 #275)
function _collapse(a::Factored)
    c, out = a.c, Tuple{Any,Int,Any}[]
    for s in (1, -1)
        fs = [(P, k) for (P, k, _) in a.fs if sign(k) == s]
        isempty(fs) && continue
        P = prod(Q^(s * k) for (Q, k) in fs)
        _big(P)
        cP, P1 = _primitive(P)
        c *= cP^s
        push!(out, (P1, s, nothing))
    end
    Factored(c, out)
end
# P as c P', P' with coprime integer coefficients
function _primitive(P)
    cs = collect(Nemo.coefficients(P))
    c = Nemo.QQ(reduce(gcd, (Nemo.numerator(q) for q in cs)), reduce(lcm, (Nemo.denominator(q) for q in cs)))
    c, P * inv(c)
end
# c times the factors, the numbers of c in the numerator and the denominator
function _fexpr(K, a::Factored, atoms)
    Nemo.is_zero(a.c) && return number(K, 0)
    c = _rat(a.c)
    fe(P, e) = e === nothing ? _expr(K, P, atoms) : e
    num = Any[number(K, numerator(c)); [pow(K, fe(P, e), number(K, k)) for (P, k, e) in a.fs if k > 0]]
    den = Any[number(K, denominator(c)); [pow(K, fe(P, e), number(K, -k)) for (P, k, e) in a.fs if k < 0]]
    n, d = mul(K, num), mul(K, den)
    OSR.isonenum(d) ? n : mul(K, Any[n, pow(K, d, number(K, -1))])
end
_hasfraction(t) = t isa Tuple && (t[1] === :^ ? t[3] < 0 || _hasfraction(t[2]) : any(_hasfraction, t[2]))
_tree(K, t::Rational, atoms) = number(K, t)
_tree(K, t::Int, atoms) = atoms[t]
_tree(K, t::Tuple, atoms) = t[1] === :^ ? pow(K, _tree(K, t[2], atoms), number(K, t[3])) :
    (t[1] === :+ ? add : mul)(K, Any[_tree(K, q, atoms) for q in t[2]])
function _cancel_args(K, a)
    (SU.iscall(a) && !OSR.ispow(a)) || return a
    as = SU.arguments(a)
    bs = Any[OSR.cancel(K, x) for x in as]
    all(i -> bs[i] === as[i], eachindex(as)) ? a : SU.maketerm(Expr_, SU.operation(a), bs, SU.metadata(a))
end

# u as a tree over Q(atoms): a rational, an atom's index, (:+ | :*, args) or (:^, t, k) for an
# integer k; nothing for a number that is not exact
function _ratfn(K, u, atoms)
    if isnum(u)
        v = numval(u)
        return v isa Union{Integer,Rational} ? Rational{BigInt}(v) : nothing
    elseif issum(u)
        ts = Any[_ratfn(K, t, atoms) for t in terms(K, u)]
        return any(isnothing, ts) ? nothing : (:+, ts)
    elseif isprod(u)
        c = OSR.coef(u)
        c isa Union{Integer,Rational} || return nothing
        ts = Any[Rational{BigInt}(c)]
        for (b, e) in factorpairs(u)
            t = _ratpow(K, b, e, atoms)
            t === nothing && return nothing
            push!(ts, t)
        end
        return (:*, ts)
    elseif OSR.ispow(u)
        b, e = base_exp(K, u)
        return _ratpow(K, b, e, atoms, u)
    end
    _atom(K, u, atoms)
end
function _ratpow(K, b, e, atoms, u = nothing)
    if isnum(e) && numval(e) isa Integer
        t = _ratfn(K, b, atoms)
        return t === nothing ? nothing : numval(e) == 1 ? t : (:^, t, Int(numval(e)))
    end
    # (u itself, sqrt(b) say, when b is in lowest terms already)
    c = OSR.cancel(K, b)
    _atom(K, u !== nothing && c === b ? u : pow(K, c, e), atoms)
end
function _atom(K, a, atoms)
    a = _cancel_args(K, a)
    i = findfirst(x -> isequal(x, a), atoms)
    i === nothing ? (push!(atoms, a); length(atoms)) : i
end

# the first factor otherwise compiles for seconds
import PrecompileTools
PrecompileTools.@compile_workload begin
    K = SUKernel()
    x, a = OSR.symbol(K, :x), OSR.symbol(K, :a)
    OSR.factor(K, OSR.cancel(K, (x^4 - a^4) / (x^3 + 1)))
    OSR.cancel(K, (x^2 - a^2) / (x - a) + 1 / (x + sqrt(a)))
end

end
