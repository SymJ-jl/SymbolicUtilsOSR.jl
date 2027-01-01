"""
RUBI's Factor with Nemo: a polynomial, or a quotient of polynomials, factored over the
rationals. Loaded with `using Nemo`; without it, the rules that use Factor (1.3.3 #8-#12) do
not load.
"""
module SymbolicUtilsOSRNemoExt

import Nemo
import SymbolicUtilsOSR: SUKernel, Expr_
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

# the first factor otherwise compiles for seconds
import PrecompileTools
PrecompileTools.@compile_workload begin
    K = SUKernel()
    x, a = OSR.symbol(K, :x), OSR.symbol(K, :a)
    OSR.factor(K, OSR.cancel(K, (x^4 - a^4) / (x^3 + 1)))
end

end
