# The patterns as MatchMaker's.
#
# In a sum or product RUBI's a_ takes one or more terms (factors) and a. none or more:
# MatchMaker's segments, with a minimum of 1 or 0. Elsewhere a slot takes one expression.
# An optional exponent, (a + b x)^m., which MatchMaker does not have, is two patterns, with
# the power and without it (m = 1).
#
# The integrand is matched in a plain form, only + * ^ and calls, made once (`prepare`).
#
# With `pushfree`, the slots that a FreeQ guard keeps free of x are tested as they are
# bound, which prunes the search. MatchMaker 1.3.3 can then miss matches or write out of
# bounds (a segment with a predicate; see matchmaker-segment-fix.patch), so it is off by
# default, and the guards do the test.

const N = Number
_raw(f, as) = SU.term(f, as...; type = N)
_slotsym(n) = SU.Sym{SU.SymReal}(n; type = N)
_fnsym(n) = SU.Sym{SU.SymReal}(n; type = SU.FnType{Tuple{Vararg{Number}},Number,Nothing})
# functions are symbols in the plain form, so that a head slot F_[u] can bind them
const _FN = Dict{Symbol,Expr_}()
const _FN_LOCK = ReentrantLock()
_fnhead(n) = @lock _FN_LOCK get!(() -> _fnsym(Symbol(n, :!)), _FN, n)

# Each distinct subexpression is made plain once: an integrand's parts can be shared many
# times over. (In 1.3.1 #20, rule 1.2.1.3 #96 made one of 2,440 distinct parts, 1,861,714
# nodes written out, and making each node plain took 35 to 60 s, with no deadline check.)
plain(u::Expr_) = plain(u, IdDict{Expr_,Any}())
function plain(u::Expr_, memo)
    v = get(memo, u, nothing)
    v === nothing || return v
    memo[u] = _plain(u, memo)
end
function _plain(u::Expr_, memo)
    pl(w) = plain(w, memo)
    issum(u) && return _raw(+, map(pl, SU.arguments(u)))
    if _productlike(u)
        p = _product(u)
        fs = Any[OSR.isonenum(e) ? pl(b) : _raw(^, (pl(b), pl(e))) for (b, e) in p.pairs]
        isone(p.coef) || pushfirst!(fs, _const(p.coef))
        return isempty(fs) ? _const(1) : length(fs) == 1 ? fs[1] : _raw(*, fs)
    end
    isfn(u) ? _raw(_fnhead(fnname(u)), map(pl, fnargs(u))) : u
end

# a plain expression as an ordinary one; with a cache, of the subexpressions already made
unplain(u::Expr_) = unplain(u, nothing)
function unplain(u::Expr_, cache)
    SU.iscall(u) || return u
    cache === nothing && return _unplain(u, cache)
    get!(() -> _unplain(u, cache), cache, u)
end
function _unplain(u, cache)
    f, as = SU.operation(u), map(a -> unplain(a, cache), SU.arguments(u))
    f === (+) ? add(K0, as) : f === (*) ? mul(K0, as) : f === (^) ? pow(K0, as[1], as[2]) :
    f === (/) ? mul(K0, [as[1], pow(K0, as[2], _const(-1))]) :
    f isa Expr_ ? fncall(K0, Symbol(chop(string(nameof(f)))), as) : _term(f, as...)
end

# ---- compiling

struct Variant
    matcher::MM.Matcher
    constraints::Vector{MM.Constraint}
    vars::Vector{Pair{Symbol,Expr_}}           # slot => MatchMaker's variable
    ones::Vector{Symbol}                       # exponents left out
    pool::Vector{MM.MatchEngine}               # engines not in use: rules recurse
    lock::ReentrantLock
end
struct Pattern
    variants::Vector{Variant}
end

mutable struct Translation
    free::Set{Symbol}
    specs::Dict{Expr_,Any}                     # variable => (predicate, minimum or nothing)
    kind::Dict{Symbol,Symbol}                  # slot => :terms, :factors or :slot
    equal::Vector{Tuple{Expr_,Expr_}}
    leave_out::Vector{Bool}                    # which optional exponents to leave out
    seen::Int
    ones::Vector{Symbol}
end

_typetest(t) = t == "integer" ? (u -> OSR.isintnum(u)) : t == "rational" ? (u -> OSR.isexactnum(u)) :
    t == "symbol" ? (u -> SU.issym(u)) : throw(OSR.OSRError("pattern: type $t"))
_both(f, g) = f === nothing ? g : g === nothing ? f : (u -> f(u) && g(u))

function _var!(t::Translation, w, parent)
    n, how, typ = w
    # (a segment of a sum's terms and one of a product's factors are two kinds: d_ + e. x + d. x^2,
    # 1.3.2 #18, has d as the term a d and as the factors a, d; and d = 1 as the term 1 and
    # no factor)
    kind = parent == "Add" ? :terms : parent == "Multiply" ? :factors : :slot
    how === :optional && kind === :slot && throw(OSR.OSRError("pattern: optional in $parent"))
    v = _slotsym(n)
    if get!(t.kind, n, kind) !== kind          # in two kinds of place: two variables, equal
        v2 = _slotsym(Symbol(n, "#", length(t.equal) + 1))
        push!(t.equal, (v, v2))
        v = v2
    end
    test = _both(n in t.free ? (u -> !has(u, X)) : nothing, typ === nothing ? nothing : _typetest(typ))
    if kind === :slot
        t.specs[v] = (test, nothing)
        return MM.slot(v)
    end
    m = max(how === :optional ? 0 : 1, get(t.specs, v, (nothing, 0))[2])
    t.specs[v] = (test, m)
    MM.segment(v)
end

_translate(t, n::Number, parent) = _const(_small(n))
_translate(t, n::Expr_, parent) = plain(n)         # a value put in the pattern (MatchQ)
function _translate(t, n::AbstractString, parent)
    w = OSR.wildcard(n)
    (n == "x" || (w !== nothing && w[1] === :x)) && return X
    w === nothing || return _var!(t, w, parent)
    haskey(OSR.CONSTANTS, n) || throw(OSR.OSRError("pattern: name $n"))
    n == "E" ? E : constant(K0, OSR.CONSTANTS[n])
end
function _translate(t, n::AbstractVector, parent)
    h, as = OSR.head(n), OSR.args(n)
    all_(p) = Any[_translate(t, a, p) for a in as]
    h == "Add" && return _raw(+, all_(h))
    if h == "Multiply"
        return _raw(*, all_(h))
    elseif h == "Power"
        w = as[2] isa AbstractString ? OSR.wildcard(as[2]) : nothing
        if w !== nothing && w[2] === :optional
            t.seen += 1
            t.seen > length(t.leave_out) && push!(t.leave_out, false)
            if t.leave_out[t.seen]
                push!(t.ones, w[1])
                return _translate(t, as[1], as[1] isa AbstractString ? h : parent)
            end
            return _raw(^, (_translate(t, as[1], h), _var!(t, (w[1], :blank, w[3]), h)))
        end
        return _raw(^, all_(h))
    end
    h == "Exp" && return _raw(^, (E, _translate(t, as[1], h)))
    w = OSR.wildcard(h)
    w === nothing || return _raw(MM.slot(_fnsym(w[1])), all_("a function"))
    f = get(OSR.FUNCTION_NAMES, h, nothing)
    f === nothing && throw(OSR.OSRError("pattern: head $h"))
    _raw(_fnhead(f), all_("a function"))
end

function compile_pattern(K::SUKernel, p, free::Set{Symbol})
    new(leave_out) = Translation(K.pushfree ? free : Set{Symbol}(), Dict(), Dict(), [], leave_out, 0, [])
    t = new(Bool[])
    _translate(t, p, "Int")
    k = t.seen
    Pattern([_variant(new([isodd(b >> (i - 1)) for i in 1:k]), p) for b in 0:2^k-1])
end
# two bindings of one name equal: a segment's value is built in a plain form of its own (a
# product a d from its factors is not isequal to the term a d), so they are compared part by
# part, and in their ordinary form only when an operation and its arity agree
function _same_value(u, v)
    isequal(u, v) && return true
    (SU.iscall(u) && SU.iscall(v)) || return false
    f, g = SU.operation(u), SU.operation(v)
    (isequal(f, g) && length(SU.arguments(u)) == length(SU.arguments(v))) || return false
    all(((a, b),) -> _same_value(a, b), zip(SU.arguments(u), SU.arguments(v))) && return true
    f in (+, *) && isequal(unplain(u, nothing), unplain(v, nothing))   # (the arguments in another order)
end
function _variant(t::Translation, p)
    e = _translate(t, p, "Int")
    vars = Dict{Expr_,MM.VarSpec.Type}(v => m === nothing ? MM.slotspec(f) : MM.segmentspec(f; min = m) for (v, (f, m)) in t.specs)
    cons = MM.Constraint[MM.Constraint(vs -> _same_value(vs[1], vs[2]), [a, b]) for (a, b) in t.equal]
    # an exponent left out here and bound elsewhere has to be 1 there
    for n in unique(t.ones)
        haskey(t.kind, n) && push!(cons, MM.Constraint(vs -> OSR.isonenum(vs[1]), [_slotsym(n)]))
    end
    Variant(MM.compile_pattern(e; vars), cons, [n => _slotsym(n) for n in keys(t.kind)],
        [n for n in unique(t.ones) if !haskey(t.kind, n)], MM.MatchEngine[], ReentrantLock())
end

# ---- matching

# (the bindings of one integrand's matches are its subexpressions, made again for each match
# without the cache: 1.1.1.3 #1065's terms c x^k, c a sum of a hundred products, spent 90%
# of their time there)
struct Subject
    ir::SU.IRStructure{SU.SymReal}
    root::Int32
    unplained::Dict{Expr_,Expr_}
end
function prepare(::SUKernel, u::Expr_)
    ir = SU.IRStructure{SU.SymReal}()
    root = SU.populate_ir!(ir, plain(u))
    Subject(ir, root, Dict{Expr_,Expr_}())
end

function foreachmatch(f, K::SUKernel, P::Pattern, s::Subject)
    for v in P.variants
        eng = @lock v.lock isempty(v.pool) ? nothing : pop!(v.pool)
        if eng === nothing
            eng = MM.MatchEngine(v.matcher, s.ir, s.root, v.constraints)
        else
            MM.reset!(eng, s.ir, s.root)
        end
        while MM.next_match!(eng)
            view = MM.SubstitutionView(eng, eng.steps)
            env = Dict{Symbol,Any}(n => unplain(view[w], s.unplained) for (n, w) in v.vars)
            foreach(n -> env[n] = number(K, 1), v.ones)
            r = f(env)
            r === nothing || (@lock(v.lock, push!(v.pool, eng)); return r)
        end
        @lock v.lock push!(v.pool, eng)
    end
    nothing
end
