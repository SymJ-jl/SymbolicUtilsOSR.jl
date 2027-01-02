# SymbolicUtils expressions as the kernel's: built exactly, and seen as sums, products and
# powers. SymbolicUtils has a node for a/b, keeps sqrt(x) and exp(x) as calls and x*x^n as
# two factors; here they are a * b^-1, x^(1//2), E^x and x^(n + 1).

_const(v) = SU.Const{SU.SymReal}(v)
_sym(n, T = Real) = SU.Sym{SU.SymReal}(n; type = T)
_term(f, as...; type = Real) = SU.term(f, as...; type, shape = SU.ShapeVecT())

# exact arithmetic is done in BigInt and the result kept as Int when it fits: SymbolicUtils
# would overflow in Int
_big(v::Integer) = Rational{BigInt}(v)
_big(v::Rational) = Rational{BigInt}(v)
_big(v::Complex{<:Union{Integer,Rational}}) = Complex{Rational{BigInt}}(v)
_big(v) = v
_small(v::BigInt) = typemin(Int) <= v <= typemax(Int) ? Int(v) : v
_small(v::Rational) = isinteger(v) ? _small(big(numerator(v))) :
    (a = _small(big(numerator(v))); b = _small(big(denominator(v))); a // b)
_small(v::Integer) = v isa Bool ? Int(v) : v
_small(v::Complex) = iszero(imag(v)) ? _small(real(v)) : complex(_small(real(v)), _small(imag(v)))
_small(v) = v

_exact(v) = v isa Union{Integer,Rational,Complex{<:Integer},Complex{<:Rational}}
number(::SUKernel, v::Number) = _const(_small(v))
number(::SUKernel, v::Expr_) = v
const X = _sym(:𝓍)
const E = _sym(:ℯ)
const PI = _sym(:π)
const I = _const(im)
intvar(::SUKernel) = X
symbol(::SUKernel, n::Symbol) = _sym(n)
constant(::SUKernel, n::Symbol) = n === :Pi ? PI : n === :E ? _term(exp, 1) : I

isnum(u::Expr_) = SU.isconst(u) && (v = SU.unwrap_const(u); v isa Number && !(v isa AbstractIrrational))
numval(u::Expr_) = SU.unwrap_const(u)

# Like terms are collected here, their numbers added in BigInt, and SymbolicUtils only puts
# together terms whose numbers are 1. SymbolicUtils adds the Int numbers of like terms in Int
# and wraps around past typemax(Int) (typemax(Int) x + typemax(Int) x was -2x) or throws
# (1.3.2 #885); and it misses like terms of different forms ((1//32) d^4/e + (1//8) d^4/e
# stayed two terms, and 1.3.2 #621 took a path to a wrong answer).
function add(K::SUKernel, us)
    c = big(0) // 1
    # (a term whose unit is alone is kept as it is: only merged ones are made again)
    units, cs, orig = Expr_[], Any[], Any[]
    at = Dict{Expr_,Int}()
    for u in us, t in (issum(u) ? terms(K, u) : (u,))
        if isnum(t)
            c += _big(numval(t))
            continue
        end
        k, a = _unitcoef(K, t)
        i = get(at, k, 0)
        if i == 0
            push!(units, k); push!(cs, a); push!(orig, t)
            at[k] = length(units)
        else
            cs[i] += a
            orig[i] = nothing
        end
    end
    ts = Expr_[o !== nothing ? o : isone(a) ? k : _small(a) * k
               for (k, a, o) in zip(units, cs, orig) if !iszero(a)]
    isempty(ts) && return number(K, c)
    r = reduce(+, ts)
    iszero(c) ? r : r + _small(c)
end
# (u without its number, the number in BigInt)
_unitcoef(K, u) = (a = coef(u); isone(a) ? (u, big(1) // 1) : (_unit(K, u), _big(a)))
const _UNITS = Dict{Expr_,Expr_}()
const _UNITS_LOCK = ReentrantLock()
function mul(K::SUKernel, us)
    c = prod(u -> _big(numval(u)), Iterators.filter(isnum, us); init = big(1) // 1)
    rest = filter(!isnum, us)
    (iszero(c) || isempty(rest)) && return number(K, c)
    # all the numbers are taken out first (see add; and SymbolicUtils divides complex ones in
    # floating point, (x/5) * 2im is 0.4im x)
    for (i, u) in enumerate(rest)
        k, a = _unitcoef(K, u)
        c *= a
        rest[i] = k
    end
    iszero(c) && return number(K, c)
    rest = _merge_negative_roots(K, rest)
    isempty(rest) && return number(K, c)
    r = reduce(*, rest)
    # factors that cancel, x^(-k) x^k for a symbolic k: SymbolicUtils keeps both, and the
    # accessors see 1 while the expression still has x (1.4.1 #100's Int[x^(-n p q) x^(n p q)]);
    # and a number the factors make (sqrt(2) sqrt(2))
    p = _product(r)
    isempty(p.pairs) && return number(K, c * _big(p.coef))
    isone(p.coef) || ((r, a) = (_unit(K, r), _big(p.coef)); c *= a)
    isone(c) ? r : _small(c) * r
end

# Powers of a negative number, (-1)^(1//3): SymbolicUtils' * puts two of them together as one
# factor to the power 2, and its ^, taking that apart, gives (-1)^(2//3) in floating point, a
# DomainError (_keep_exact_power is only for bases >= 0). Those of each number are combined
# here, with pow, so each stays a factor to the power 1.
_negative_root(b, e) = isnum(b) && (v = numval(b); v isa Real && v < 0) && isnum(e) && !isinteger(numval(e))
_has_negative_root(u) = u isa Expr_ && _productlike(u) && any(((b, e),) -> _negative_root(b, e), _product(u).pairs)
function _merge_negative_roots(K, us)
    any(_has_negative_root, us) || return us
    out, exps = Any[], Dict{Any,Rational{BigInt}}()
    # (the powers of the other numbers too: (3//2)^(1//3) (3//2)^(-1//3) is 1)
    for u in us
        if !(u isa Expr_ && _productlike(u))
            push!(out, u)
            continue
        end
        p = _product(u)
        isone(p.coef) || push!(out, number(K, p.coef))
        for (b, e) in p.pairs
            if isnum(b) && numval(b) isa Real && isnum(e) && !isinteger(numval(e))
                k = numval(b)
                exps[k] = get(exps, k, big(0) // 1) + numval(e)
            else
                push!(out, pow(K, b, e))
            end
        end
    end
    for (k, e) in exps
        v = pow(K, number(K, k), number(K, e))
        isnum(v) ? (isone(numval(v)) || push!(out, v)) : push!(out, v)
    end
    out
end

# u without its number
function _unit(K, u)
    (isprod(u) && !isone(coef(u))) || return u
    k = @lock _UNITS_LOCK get(_UNITS, u, nothing)
    k === nothing || return k
    k = reduce(*, [pow(K, b, e) for (b, e) in factorpairs(u)])
    @lock _UNITS_LOCK begin
        length(_UNITS) > 100_000 && empty!(_UNITS)
        _UNITS[u] = k
    end
end

function pow(K::SUKernel, a::Expr_, b::Expr_)
    isequal(a, E) && return isnum(b) && iszero(numval(b)) ? number(K, 1) : _term(exp, b)
    if isnum(b)
        n = numval(b)
        iszero(n) && return number(K, 1)
        isone(n) && return a
        if isnum(a)
            v = numval(a)
            isone(v) && return a
            _exact(v) && _exact(n) && isreal(n) || return number(K, v^n)
            iszero(v) && n < 0 && throw(DivideError())        # (1//0 is a number in Julia)
            isinteger(n) && return number(K, n < 0 ? inv(_big(v))^Int(-n) : _big(v)^Int(n))
            v isa Real || return _term(^, a, b; type = Number)
            r = _exact_root(_big(v), denominator(n))
            return r === nothing ? _term(^, a, b) : number(K, r^Int(numerator(n)))
        end
        # a power of a power or of a product, to an integer: SymbolicUtils keeps (x^m)^2
        if isinteger(n) && ispow(a)
            p, q = base_exp(K, a)
            return pow(K, p, mul(K, [q, b]))
        end
        # a root of a product or power: SymbolicUtils' ^ (and *, given such a power) makes
        # (c x^2)^(1//2) c^(1//2) x, which is wrong for x < 0. It leaves sqrt(c x^2) alone, and
        # root(c x^2, 3).
        if !isinteger(n) && _productlike(a)
            n isa Rational || return _term(^, a, b)
            q = denominator(n)
            return (q == 2 ? sqrt(a) : _term(root, a, _const(q)))^numerator(n)
        end
        # a product with a power of a negative number: factor by factor (see _merge_negative_roots)
        if isinteger(n) && isprod(a) && _has_negative_root(a)
            return mul(K, vcat([pow(K, number(K, coef(a)), b)], [pow(K, f, mul(K, [e, b])) for (f, e) in factorpairs(a)]))
        end
        # (a product's number raised here, in BigInt: see add)
        if isinteger(n) && isprod(a) && !isone(coef(a))
            k, c = _unitcoef(K, a)
            m = Int(n)
            return mul(K, [number(K, m < 0 ? inv(c)^(-m) : c^m), pow(K, k, b)])
        end
        return a^n
    end
    isnum(a) && isone(numval(a)) && return a
    a^b
end
"""
    root(u, n)

The principal nth root `u^(1/n)`, as a function SymbolicUtils does not take apart.
"""
root(u::Number, n::Integer) = (u isa Real && u < 0 ? complex(u) : u)^(1 // n)
function _exact_root(v::Rational{BigInt}, k)
    v > 0 || return nothing
    r(n) = (s = round(BigInt, big(n)^(big(1.0) / k)); s^k == n ? s : nothing)
    p, q = r(numerator(v)), r(denominator(v))
    p === nothing || q === nothing ? nothing : p // q
end

const FUNCTIONS = Dict{Symbol,Any}(f => getfield(Base, f) for f in keys(OSR.NUMERIC) if isdefined(Base, f))
const FUNCTION_OF = IdDict{Any,Symbol}(v => k for (k, v) in FUNCTIONS)
function fncall(K::SUKernel, n::Symbol, as)
    n === :log && length(as) == 1 && isnum(as[1]) && isone(numval(as[1])) && return number(K, 0)
    f = get(FUNCTIONS, n, nothing)
    f === nothing && (f = _sym(n, SU.FnType{Tuple{Vararg{Number}},Real,Nothing}))
    _term(f, as...)
end

# ---- algebra: SymbolicUtils' own (its GCDs are MultivariatePolynomials')

# simplify_fractions makes floats of exact complex coefficients: its result is not used then,
# nor when its value differs.
# Past MAX_CANCEL nodes (OSR.treesize), u is left as it is: the GCDs cannot be interrupted, and
# on a large expression in several variables they can run for minutes. In 1.3.1 #20 one in six
# parameters of 25,882 nodes (rule 1.2.1.3 #126) ran past 150 s, and on CI, where
# SymbolicUtils retried them in BigInt, ones of 6,148 and 9,707 (rule 1.2.1.3 #124, a second
# here) ran for minutes. The test problems in data/problems.json cancel at most 462.
const MAX_CANCEL = Ref(2_000)
function OSR.cancel(K::SUKernel, u::Expr_)
    OSR.treesize(K, u, MAX_CANCEL[]) > MAX_CANCEL[] && return u
    # FLINT's GCDs (nemo.jl), which take milliseconds where SymbolicUtils'
    # took minutes past any time limit (1.2.1.4 #546, 1.2.2.5 #55)
    v = fast_cancel(K, u)
    v === nothing || return v
    # a denominator that is a sum with one fraction, 1/(y + 1/x), is put over one denominator
    # first: simplify_fractions does that only for a sum with two or more (needs_div_rules). (All
    # such sums, x + 1/x too, took 1.3.1 #19 past the time limit; with 1/(y + 1/x)^2 too, it
    # gave a 43,000-leaf answer that did not verify.)
    _lone_fraction_denominator(u) && (u = try SU.flatten_fractions(u) catch err; err isa InterruptException && rethrow(); u end)
    v = try SU.simplify_fractions(_widen(u)) catch err; err isa InterruptException && rethrow(); return u end
    v = v isa Expr_ ? _narrow(v) : number(K, v)
    (_inexact(v) && !_inexact(u)) && return u
    # a denominator that is zero: SymbolicUtils makes 1/(a - a) the number 1//0 (1.3.1 #227,
    # after 9.3 #10's SimplifyIntegrand, gave an answer with (1//0) x in it)
    (_infinite(v) && !_infinite(u)) && throw(OSR.OSRError("cancel: division by zero"))
    v
end
# u with its numbers in BigInt, for simplify_fractions: its polynomial arithmetic is in the
# numbers' own type, and in Int it wraps around. Multiplying out (1 + k s x + x^2)(1 - k s x +
# x^2) with k = 2^35 gave 1 + 2x^2 + x^4, k^2 = 2^70 being 0 in Int (1.3.1 #227, after
# 1.3.2 #2 and 9.3 #10, got a wrong answer from that). Its result has them back as Int where
# they fit, as the kernel keeps numbers. Only when u has a number past WIDEN: with BigInt,
# simplify_fractions leaves products unexpanded more often and is slower, and 1.3.1 #254
# took another path, past the time limit.
const WIDEN = Ref{Int}(2^20)
"u in lowest terms by another means than SymbolicUtils' (Nemo's, nemo.jl), or nothing"
fast_cancel(K::SUKernel, u) = nothing
_widen(u::Expr_) = _has_large(u) ? _renumber(u, _bigger) : u
_has_large(u::Expr_) = isnum(u) ? _large(numval(u)) : SU.iscall(u) && any(_has_large, SU.arguments(u))
_large(v::Integer) = abs(v) >= WIDEN[]
_large(v::Rational) = _large(numerator(v)) || _large(denominator(v))
_large(v::Complex) = _large(real(v)) || _large(imag(v))
_large(v) = false
_narrow(u::Expr_) = _renumber(u, _small)
function _renumber(u::Expr_, f)
    isnum(u) && return (v = numval(u); w = f(v); w === v ? u : _const(w))
    SU.iscall(u) || return u
    as = SU.arguments(u)
    bs = map(a -> _renumber(a, f), as)
    all(i -> bs[i] === as[i], eachindex(as)) ? u : SU.maketerm(Expr_, SU.operation(u), bs, SU.metadata(u))
end
_bigger(v::Integer) = v isa BigInt ? v : big(v)
_bigger(v::Rational) = v isa Rational{BigInt} ? v : Rational{BigInt}(v)
_bigger(v::Complex{<:Union{Integer,Rational}}) = complex(_bigger(real(v)), _bigger(imag(v)))
_bigger(v) = v
_infinite(u::Expr_) = isnum(u) ? !isfinite(numval(u)) : SU.iscall(u) && any(_infinite, SU.arguments(u))
_lone_fraction_sum(u) = SU.iscall(u) && SU.operation(u) === (+) && count(SU.has_div, SU.arguments(u)) == 1
function _lone_fraction_denominator(u)
    SU.iscall(u) || return false
    f, as = SU.operation(u), SU.arguments(u)
    (f === (/) && _lone_fraction_sum(as[2])) && return true
    (f === (^) && _lone_fraction_sum(as[1]) && isnum(as[2]) && isreal(numval(as[2])) && numval(as[2]) < 0) && return true
    any(_lone_fraction_denominator, as)
end
_inexact(u::Expr_) = isnum(u) ? !_exact(numval(u)) : SU.iscall(u) && any(_inexact, SU.arguments(u))
# u/v in lowest terms is (u/g)/(v/g)
function OSR.gcd(K::SUKernel, u::Expr_, v::Expr_)
    w = OSR.cancel(K, mul(K, [u, pow(K, v, number(K, -1))]))
    d = mul(K, [pow(K, b, OSR.neg(K, e)) for (b, e) in _product(w).pairs if isnum(e) && isreal(numval(e)) && numval(e) < 0])
    OSR.cancel(K, mul(K, [v, pow(K, d, number(K, -1))]))
end

# ---- looking

_op(u) = SU.iscall(u) ? SU.operation(u) : nothing

# u as a product: its number, and its other factors as base => exponent, each base once
struct Product
    coef::Any
    pairs::Vector{Tuple{Expr_,Expr_}}
end
const K0 = SUKernel()
# (remembered: every accessor asks for it, and SymbolicUtils' expressions are unique)
const _PRODUCTS = Dict{Expr_,Product}()
const _PRODUCTS_LOCK = ReentrantLock()
function _product(u::Expr_)
    p = @lock _PRODUCTS_LOCK get(_PRODUCTS, u, nothing)
    p === nothing || return p
    p = _product1(u)
    @lock _PRODUCTS_LOCK begin
        length(_PRODUCTS) > 100_000 && empty!(_PRODUCTS)
        _PRODUCTS[u] = p
    end
end
function _product1(u::Expr_)
    c = Ref{Any}(big(1) // 1)
    ps = Tuple{Expr_,Expr_}[]
    _collect!(c, ps, u, _const(1))
    Product(_small(c[]), filter!(p -> !OSR.iszeronum(p[2]), ps))
end
function _collect!(c, ps, u, e)                # times u^e
    if isnum(u) && isnum(e) && isinteger(numval(e))
        c[] *= _big(numval(u))^Int(numval(e))
        return
    end
    op, int = _op(u), isnum(e) && isinteger(numval(e))
    if op === (*) && int
        foreach(a -> _collect!(c, ps, a, e), SU.arguments(u))
    elseif op === (/) && int
        a, b = SU.arguments(u)
        _collect!(c, ps, a, e)
        _collect!(c, ps, b, mul(K0, [_const(-1), e]))
    elseif op === (^) && int
        a, b = SU.arguments(u)
        _collect!(c, ps, a, mul(K0, [b, e]))
    elseif op === sqrt && int
        _collect!(c, ps, SU.arguments(u)[1], mul(K0, [_const(1 // 2), e]))
    elseif op === root && int
        a, n = SU.arguments(u)
        _collect!(c, ps, a, mul(K0, [_const(1 // numval(n)), e]))
    elseif op === exp && int
        _push!(ps, E, mul(K0, [SU.arguments(u)[1], e]))
    else
        _push!(ps, u, e)
    end
end
function _push!(ps, b, e)
    i = findfirst(p -> isequal(p[1], b), ps)
    i === nothing ? push!(ps, (b, e)) : (ps[i] = (b, add(K0, [ps[i][2], e])))
end

issum(u::Expr_) = _op(u) === (+)
_productlike(u) = _op(u) in (*, /, ^, sqrt, root, exp)
isprod(u::Expr_) = _productlike(u) && (p = _product(u); length(p.pairs) > 1 || (length(p.pairs) == 1 && !isone(p.coef)))
ispow(u::Expr_) = _productlike(u) && (p = _product(u); length(p.pairs) == 1 && isone(p.coef))
isfn(u::Expr_) = SU.iscall(u) && !issum(u) && !_productlike(u)
issym(u::Expr_) = SU.issym(u)
terms(::SUKernel, u::Expr_) = issum(u) ? collect(Expr_, SU.arguments(u)) : Expr_[u]
coef(u::Expr_) = _product(u).coef
factorpairs(u::Expr_) = _product(u).pairs
base_exp(::SUKernel, u::Expr_) = ispow(u) ? only(_product(u).pairs) : (u, _const(1))
fnname(u::Expr_) = (f = SU.operation(u); get(() -> f isa Expr_ ? nameof(f) : Symbol(f), FUNCTION_OF, f))
fnargs(u::Expr_) = collect(Expr_, SU.arguments(u))
symname(u::Expr_) = SU.issym(u) ? nameof(u) : Symbol(string(SU.unwrap_const(u)))
has(u::Expr_, x::Expr_) = isequal(u, x) || (SU.iscall(u) && any(a -> has(a, x), SU.arguments(u)))
