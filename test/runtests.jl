using Test, SymbolicUtils, SymbolicUtilsOSR
import OSRIntegrationBase as OSR
const O = SymbolicUtilsOSR
const DATA = joinpath(@__DIR__, "..", "data")
const FILES = O.rule_files()
@test basename.(FILES) == O.RULE_FILES
@syms x::Real a::Real b::Real c::Real d::Real m::Real
t(f, as...) = SymbolicUtils.term(f, as...; type = Real)
# "pushfree" as an argument: needs MatchMaker with matchmaker-segment-fix.patch
const R = O.load_rules(FILES[1:1]; pushfree = "pushfree" in ARGS)

@testset "1.1.1.1" begin
    @test length(R.rules) == 5 && isempty(R.skipped)
    for (u, ids) in (1 / x => [1], x => [2], x^3 => [2], sqrt(x) => [2], 1 / sqrt(x) => [2], x^m => [2],
                     x * sqrt(x) => [2], x * x^m => [2], 1 / (a + b * x) => [3], 1 / (2x + 3) => [3],
                     (a + b * x)^5 => [4], sqrt(a + b * x) => [4], 1 / (a + b * x)^2 => [4], (a + b * x)^m => [4],
                     5 / (a + b * x) => [3], a * sqrt(2x + 1) / b => [4], (a + x)^(1 // 3) => [4],
                     (a + b * (c + d * x))^m => [5, 4], sqrt(2 * (a + b * x) + 1) => [5, 4], sqrt(c * x) => [4], a^2 => Int[])
        r = O.integrate(u, x, R; trace = true)
        @test r.result !== nothing && OSR.verify(R.K, r.result, OSR.expr(R.K, u), x)
        @test [s.id for s in r.steps] == ids
    end
    @test O.integrate(exp(x), x, R) === nothing
    @test O.integrate(x^2 + x, x, R) === nothing            # sums are for another rule file
end
@testset "exact" begin
    K = R.K
    n(v) = OSR.number(K, v)
    @test isequal(OSR.pow(K, n(2), n(-1)), n(1 // 2)) && isequal(OSR.pow(K, n(4), n(1 // 2)), n(2))
    @test OSR.numval(OSR.mul(K, [n(typemax(Int)), n(2)])) == 2 * big(typemax(Int))
    F = O.integrate(t(^, 2, 1 // 2) / (x + t(sqrt, 3)), x, R)
    @test !occursin(".", string(F)) && OSR.verify(K, F, t(^, 2, 1 // 2) / (x + t(sqrt, 3)), x)
    # sqrt(c x^2) is not sqrt(c) x, and the check knows it
    @test O.integrate(sqrt(c * x^2) / x, x, R) === nothing
    @test !OSR.verify(K, t(sqrt, c) * x, sqrt(c * x^2) / x, x)
    @test !OSR.isazero(K, sqrt(x^2) - x)
end

@testset "algebra" begin
    K = R.K
    n(v) = OSR.number(K, v)
    i = OSR.constant(K, :I)
    @test isequal(OSR.mul(K, [i, i]), n(-1)) && isequal(OSR.pow(K, i, n(-1)), OSR.neg(K, i))
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    for u in ((a + b * x)^2 / (c + d * x), 1 / ((a + b * x)^2 * (c + d * x)^3), (a + b * x)^3 * (c + d * x)^5,
              x^4 / ((x - 1) * (x + 2)^2), (a + b * x)^2 * (c + d * x)^m, x^3 * sqrt(a + b * x))
        v = OSR.expand_integrand(K, u, x)
        @test OSR.issum(v) && same(u, v)
    end
    @test length(OSR.terms(K, OSR.expand_integrand(K, (a + b * x)^3 * (c + d * x)^9, x))) == 4
    @test same(OSR.pow(K, OSR.rt(K, (b * c - a * d) / b, 3), n(3)), (b * c - a * d) / b)
    @test isequal(OSR.simplify(K, 1 - 2 * (1 + m) + 2m), n(-1))
    # a constant in disguise: rules 31 and 32 of 1.1.1.2
    e = b * c - a * d
    @test OSR.realvalue(K, b / (b * (b * c / e) - a * (b * d / e))) == 1
    @test OSR.realvalue(K, a + 1) === nothing
end

@testset "cancel, gcd, divrem" begin
    K = R.K
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    e = a * d - b * c
    @test isequal(OSR.cancel(K, (a^2 - b^2) / (a - b)), a + b)
    @test same(OSR.gcd(K, a^2 - b^2, a^2 - 2a * b + b^2)^2, (a - b)^2) || same(OSR.gcd(K, a^2 - b^2, a^2 - 2a * b + b^2), b - a)
    # exact complex coefficients stay exact
    @test !occursin(".", string(OSR.mul(K, [x / 5, OSR.number(K, 2im)]))) && !occursin(".", string(OSR.cancel(K, OSR.number(K, 2im) * (a^2 - b^2) / (5 * (a - b)))))
    q, r = OSR.divrem(K, a * x^3 + b, c * x + d, x)
    @test same(q * (c * x + d) + r, a * x^3 + b) && !OSR.has(r, x)
    @test_throws DivideError OSR.pow(K, OSR.number(K, 0), OSR.number(K, -1))
end

@testset "roots, and constant multiples" begin
    K = R.K
    f(name, as...) = OSR.FUNCS[name](K, as...)
    # the same root of the same quantity in two forms
    @test isequal(OSR.rt(K, (c - a) * (a / (2c - 2a) - c / (2c - 2a)) * 2, 2), OSR.rt(K, a - c, 2))
    @test f("SimplerSqrtQ", OSR.number(K, 2), OSR.number(K, 9)) == false && f("SimplerSqrtQ", OSR.number(K, 4), a)
    # x (a + b x) (c + d x)^16 in powers of c + d x
    @test length(OSR.terms(K, OSR.expand_integrand(K, x * (a + b * x) * (c + d * x)^16, x))) == 3
    p = OSR.fingerprint(K, (a + b * x) * (c + d * x), x)
    @test OSR._alike(OSR.fingerprint(K, (2a * c + 2b * c * x) * (c + d * x), x), p) && !OSR._alike(OSR.fingerprint(K, (a + b * x) * (c + 2d * x), x), p)
end

# RUBI's test problems, a sample of each file's, each answer checked
const R2 = O.load_rules(FILES; pushfree = "pushfree" in ARGS)
@testset "$file" for (file, us) in OSR.JSON.parsefile(joinpath(DATA, "problems.json"))
    K = R2.K
    for e in us
        u = OSR.subst(K, OSR.read_osr(K, e), OSR.intvar(K), x)
        F = O.integrate(u, x, R2; timeout = 120)
        @test F !== nothing && OSR.verify(K, F, u, x)
    end
end
@testset "exponents and proportional factors" begin
    K = R2.K
    # the exponent is -1, though SymbolicUtils does not say so
    u = (c + d * x)^(1 - 2 * (1 + m) + 2m) / (a + b * x)^2
    @test OSR.verify(K, O.integrate(u, x, R2), u, x)
    # sqrt(a + b x)/sqrt(-a - b x) is constant
    u = sqrt(a + b * x) / (sqrt(-a - b * x) * x)
    r = O.integrate(u, x, R2; trace = true)
    @test OSR.verify(K, r.result, u, x) && length(r.steps) == 1
end
@testset "1.1.3.2 #87: x^m (a + b x^n)^p with GCD[m + 1, n] > 1" begin
    # without GCD, #87 did not load, and #115 (meant for other m) gave a wrong answer
    K = R2.K
    # (with Factor, 1.4.1 #81 cancels the second's 9 - 6x + 4x^2 first, and #87 is not needed)
    for (u, by87) in ((x / (729 - 64x^6), true), ((9 - 6x + 4x^2) / (729 - 64x^6), !OSR.has_factor(K)))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test OSR.verify(K, r.result, u, x)
        @test any(s -> occursin("1.1.3.2-", s.file) && s.id == 87, r.steps) == by87
    end
end
@testset "1.1.3.1 #53 and 1.1.3.2 #89: 1/(a + b x^4), x^2/(a + b x^4) with a/b > 0, in elementary functions" begin
    # without SplitProduct and SumBaseQ they did not load, and #42 and #90 gave ₂F₁
    K = R2.K
    for (u, f, id) in ((1 / (2 + 3x^4), "1.1.3.1-", 53), (x^2 / (2 + 3x^4), "1.1.3.2-", 89),
                       (1 / (a + b * x^4), "1.1.3.1-", 53), (x^2 / (a + b * x^4), "1.1.3.2-", 89))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test OSR.verify(K, r.result, u, x)
        @test occursin(f, r.steps[1].file) && r.steps[1].id == id
        @test !occursin("₂F₁", string(r.result))
    end
end
@testset "verify: a factor whose value is 0 at the points, EllipticE - EllipticF" begin
    # both evaluate to the same arbitrary number, and the product rule divided by their difference
    u = x^6 / sqrt(1 - x^4)
    r = O.integrate(u, x, R2; timeout = 120)
    @test occursin("EllipticE", string(r)) && OSR.verify(R2.K, r, u, x)
end
@testset "IntBinomialQ with 8 and 10 arguments: 1.1.2.3 #52, 1.1.2.4 #56 and #58" begin
    # the base took only 7 arguments, and these rules (54 in all) threw; the answers were in ₂F₁
    K = R2.K
    for (u, f, id) in ((1 / ((a + b * x^2) * (c + d * x^2)^2), "1.1.2.3-", 52),
                       (1 / ((a + b * x^2) * (c + d * x^2)^2 * x^2), "1.1.2.4-", 58),
                       (x^4 / ((a + b * x^2) * (c + d * x^2)^2), "1.1.2.4-", 56))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test OSR.verify(K, r.result, u, x)
        @test occursin(f, r.steps[1].file) && r.steps[1].id == id
        @test !occursin("₂F₁", string(r.result))
    end
end
@testset "Rt keeps a root of a product whole: x^(k/2)/(a + c x^4), 1/(a + c x^8)" begin
    # Rt[-a/c, 2] was I Sqrt[a]/Sqrt[c], and the I kept 1.1.2.1 #14 from the pieces of #56
    K = R2.K
    for u in (1 / ((a + c * x^4) * sqrt(x)), x^(3 // 2) / (a + c * x^4), 1 / (a + c * x^8))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test OSR.verify(K, r.result, u, x)
        @test any(s -> occursin("1.1.2.1-", s.file) && s.id == 14, r.steps)
        @test !occursin("₂F₁", string(r.result))
    end
end
@testset "LinearPairQ: 1.1.3.2 #86, u^m (a + b v^n)^p for u and v linear and proportional" begin
    # without it 1.1.3.2 #86 and 4 rules like it did not load, and these were not integrated
    K = R2.K
    for u in ((c + d * x)^5 * (a + b * (c + d * x)^2)^m, (2c + 2d * x)^3 * (a + b * (c + d * x)^2)^m)
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test occursin("1.1.3.2-", r.steps[1].file) && r.steps[1].id == 86
    end
end
@testset "1.4.2 #11: u^p for u a generalized binomial not written as one" begin
    # (a + b x^3)/x^2 is a x^-2 + b x: ExpandToSum writes it so, and 1.1.4.1 takes it from there
    K = R2.K
    for u in (sqrt((a + b * x^3) / x^2), sqrt((a + b * x) / x^2))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test occursin("1.4.2-", r.steps[1].file) && r.steps[1].id == 11
    end
end
@testset "x^(-k) x^k for a symbolic k is 1: 1.4.1 #100" begin
    # SymbolicUtils keeps both factors; the accessors saw 1 while the expression had x
    K = R2.K
    @syms n::Real p::Real q::Real
    X = OSR.expr(K, x)
    k = OSR.mul(K, [OSR.expr(K, n), OSR.expr(K, p), OSR.expr(K, q)])
    @test OSR.isonenum(OSR.mul(K, [OSR.pow(K, X, OSR.neg(K, k)), OSR.pow(K, X, k)]))
    u = x^(-n * p * q) * (a * (b * x^n)^p)^q
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
end
@testset "PolyQ in a power of x: 1.1.3.8 #14" begin
    # PolyQ[Pq, x^n] threw, and the rule never applied
    K = R2.K
    @syms n::Real e::Real f::Real g::Real
    u = (c * x)^m * (d + e * x^n + f * x^(2n) + g * x^(3n)) / (a + b * x^n)
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test occursin("1.1.3.8-", r.steps[1].file) && r.steps[1].id == 14
end
@testset "Coeff in a power of x: 1.1.3.7 #47" begin
    # Coeff[P3, x^(n/2), k] gave all of P3 for k = 0 and 0 for the rest: a wrong answer
    K = R2.K
    @syms n::Real e::Real f::Real
    u = (c + d * x^(n / 2) + e * x^n + f * x^(3n / 2)) / (a + b * x^n)^2
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test occursin("1.1.3.7-", r.steps[1].file) && r.steps[1].id == 47
end
@testset "9.3 #37: (a v^m w^n)^p as a v^(m p) w^(n p) times a constant" begin
    K = R2.K
    for u in (sqrt((a + b * x^2) / x^2), x * sqrt((a + b * x^2) / x^2))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        # (x sqrt(...) is x times a function of x^2: 9.3 #33, which loads first, takes x^2 for
        # x, and #37 comes next)
        @test any(s -> occursin("9.3-", s.file) && s.id == 37, r.steps)
    end
end
@testset "9.3 #67: NormalizeIntegrand collects like powers of x" begin
    # 1.1.4.2 #325 to #327: 1/(a x^n + b x^n)^k is x^(-k n)/(a + b)^k
    K = R2.K
    @syms n::Real
    for k in 1:3
        u = 1 / (a * x^n + b * x^n)^k
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test occursin("9.3-", r.steps[1].file) && r.steps[1].id == 67
    end
end
@testset "SimplifyIntegrand: 1.1.3.2 #111" begin
    # x/sqrt(a + b (c + d x)^4) (1.1.3.2 #2911): x - c for x, then (x - c)/sqrt(a + b x^4)
    K = R2.K
    u = x / sqrt(a + b * (c + d * x)^4)
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test occursin("1.1.3.2-", r.steps[1].file) && r.steps[1].id == 111
end
@testset "1.1.1.3 #1065: a polynomial of degree 22 in time" begin
    # (A + B x)(a + b x)^10 (d + e x)^k: ExpandIntegrand's coefficients were nested, and each
    # match of its 22 terms made its bindings again; it took minutes
    K = R2.K
    @syms A::Real B::Real e::Real
    u = (A + B * x) * (a + b * x)^10 * (d + e * x)^11
    t = @elapsed r = O.integrate(u, x, R2; timeout = 120)
    @test r !== nothing && OSR.verify(K, r, u, x)
    @test t < 20
end
@testset "Rt of a negative number: 1.1.3.1 #12" begin
    # Rt[-1, 3] was (-1)^(1/3), and 1/(1 - x^3)'s integral by #12 failed; the answer was in ₂F₁
    K = R2.K
    for u in (1 / (1 - x^3), x / (1 - x^6))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test !occursin("₂F₁", string(r.result))
        @test any(s -> occursin("1.1.3.1-", s.file) && s.id == 12, r.steps)
    end
end
@testset "1.4.3: x/((1 - x^3)^(1/3) (1 + x^3)), 1.1.3.4 #582" begin
    # 1.1.3.4 #83 hands its integrals to 1.4.3 (#50); without the file the answer was in ₂F₁
    K = R2.K
    u = x / ((1 - x^3)^(1 // 3) * (1 + x^3))
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test !occursin("₂F₁", string(r.result))
    @test any(s -> occursin("1.4.3-", s.file), r.steps)
end
@testset "ReplaceAll: 1.1.3.8 #22" begin
    # (c + d x^3 + e x^6 + f x^9)/(x (a + b x^3)), 1.1.3.8 #227: Subst[..., x, x^3] /. x -> ...
    # (without the file's rules with SubstFor, #3, #5, #12 and #15: #5, which loads first, takes
    # this integrand as a function of x^3)
    K = R2.K
    Rs = O.load_rules(FILES; keep = (f, id) -> !(startswith(basename(f), "1.1.3.8-") && id in (3, 5, 12, 15)))
    @syms e::Real f::Real
    u = (c + d * x^3 + e * x^6 + f * x^9) / ((a + b * x^3) * x)
    r = O.integrate(u, x, Rs; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test occursin("1.1.3.8-", r.steps[1].file) && r.steps[1].id == 22
end
@testset "Numbers past typemax(Int): exact, not wrapped around" begin
    # SymbolicUtils combines the Int numbers of like terms and factors in Int: it wrapped
    # around (typemax(Int) x + typemax(Int) x was -2x) or threw (1.3.2 #885)
    K = R2.K
    X = OSR.intvar(K)
    t = OSR.mul(K, [OSR.number(K, typemax(Int)), X])
    @test isequal(OSR.add(K, [t, t]), OSR.mul(K, [OSR.number(K, 2 * big(typemax(Int))), X]))
    p = OSR.mul(K, [OSR.number(K, 3037000500), OSR.symbol(K, :c)])
    @test OSR.coef(OSR.mul(K, [p, OSR.number(K, 3037000500)])) == big(3037000500)^2
    @test OSR.coef(OSR.pow(K, p, OSR.number(K, 3))) == big(3037000500)^3
    @syms e::Real
    u = x / sqrt(-44375b^4 + 576000b^3 * c * x + 576000b^2 * c^2 * x^2 + 5308416c^4 * x^4)
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
end
@testset "PolyQ of a product in a power of x: 1.4.3 #62" begin
    # PolyQ[(a e + c d x^2)(d + e x^2), x^2, 2] was false: the terms were read as they stand
    K = R2.K
    @syms e::Real
    u = (a - c * x^4) / (sqrt(a + b * x^2 + c * x^4) * (a * e + c * d * x^2) * (d + e * x^2))
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test occursin("1.4.3-", r.steps[1].file) && r.steps[1].id == 62
end
@testset "A sum with a square root in a denominator: 9.3 #59 and after the rules" begin
    K = R2.K
    X = OSR.intvar(K)
    # RUBI's 1/(a x^n + β sqrt(c + d x^(2n))), rationalized and expanded (1.3.2 #721)
    # (v and u differ by a constant: their derivatives agree)
    u = 1 / (x - sqrt(1 - x^2))
    v = OSR.subst(K, OSR.expand_integrand(K, OSR.subst(K, u, x, X), X), X, x)
    @test OSR.issum(v) && OSR.verify(K, v - u, OSR.number(K, 0), x)
    # 1.3.2 #649, #724, #796, #722
    for (u, id) in (((-1 + x + x^2) / (1 + sqrt(1 + x^2)), 59), (1 / (x - sqrt(1 + 2x^2)), 59),
                    ((-1 + x) / (1 + sqrt(1 + x^2)), 59), (x * sqrt(2 - x^2) / (x - sqrt(2 - x^2)), 59))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test occursin("9.3-", r.steps[1].file) && r.steps[1].id == id
    end
    # 1/(1 + sqrt(1 + x^2)): (1/β) ∫ dx/sqrt(Q) - (x - x0)/b, no rule; no log(x) in it
    u = 1 / (1 + sqrt(1 + x^2))
    r = O.integrate(u, x, R2; timeout = 120)
    @test r !== nothing && OSR.verify(K, r, u, x) && !occursin("log", string(r))
    # f/b with f not free of x is not this step's: it gives up rather than throws
    u = log(x) / (1 + sqrt(1 + x^2))
    r = O.integrate(u, x, R2; timeout = 60)
    @test r === nothing || OSR.verify(K, r, u, x)
end
@testset "the time limit: 1.3.1 #20, 1/(a c e + ... + b d f x^3)^3" begin
    # the cube roots of 1.3.1 #4 make integrands of millions of nodes in a few thousand
    # distinct parts, and GCDs that ran for minutes: a limit of 30 s was 37 s to minutes.
    # A step between deadline checks still takes up to a few seconds (a GCD in six
    # parameters), and its first run compiles, so the first run is not timed and the
    # bound is generous: it is for runs of minutes.
    # (with Factor, 1.3.3 #10 splits s into its three linear factors, and the integral takes
    # seconds: the rules without Factor's)
    K = R2.K
    Rn = O.load_rules(FILES; keep = (f, id) -> !(startswith(basename(f), "1.3.3-") && 8 <= id <= 12))
    @syms e::Real f::Real
    s = a * c * e + (a * c * f + a * d * e + b * c * e) * x + (a * d * f + b * c * f + b * d * e) * x^2 + b * d * f * x^3
    O.integrate(1 / s^3, x, Rn; timeout = 5)
    t = @elapsed r = O.integrate(1 / s^3, x, Rn; timeout = 5, trace = true)
    @test r.status === :timeout
    @test t < 20
    # a shared part is counted each time it occurs
    w = (a + b * x)^2 + c
    @test OSR.treesize(K, w * (w + d)) == OSR.leafcount(K, w * (w + d))
end
@testset "Rational in x and sqrt(Q), after the rules: conjugate or Euler substitution" begin
    K = R2.K
    # the conjugate gives 1/(1 + x + sqrt(1 + x^2)) a pole at 0: the Euler substitution
    # t = x + sqrt(1 + x^2) instead (1.3.2 #650); and #858, #671
    for u in ((-1 + x + x^2) / (1 + x + sqrt(1 + x^2)),
              (-x - 2sqrt(1 + x^2)) / (x + sqrt(1 + x^2) + x^3),
              (-1 + sqrt(1 - x^2)) / (sqrt(1 - x^2) * (2 + x - 2sqrt(1 - x^2))^2))
        r = O.integrate(u, x, R2; timeout = 120)
        @test r !== nothing && OSR.verify(K, r, u, x)
    end
    X = OSR.intvar(K)
    # (A, B, C, D, N, Q) for u = (A + B sqrt(Q))/(C + D sqrt(Q)), and whether N's real zeros
    # are C + D sqrt(Q)'s
    u = OSR.subst(K, x / (1 + x + sqrt(1 + x^2)), x, X)
    A, B, C, D, N, Q = OSR._mixed_root_parts(K, u, X)
    @test isequal(N, OSR.subst(K, 2x, x, X)) && !OSR._conjugate_is_regular(K, C, D, N, Q, X)
    u = OSR.subst(K, 1 / (x - sqrt(1 + x^2) + 2), x, X)              # N = 4x + 3, C + D sqrt(Q) = 0 at -3/4
    p = OSR._mixed_root_parts(K, u, X)
    @test p !== nothing && OSR._conjugate_is_regular(K, p[3], p[4], p[5], p[6], X)
end
@testset "FunctionOfLinear, FalseQ and Part: 9.3 #48" begin
    K = R2.K
    X = OSR.intvar(K)
    F = OSR.FUNCS["FunctionOfLinear"]
    # {f(x), a, b} for u = f(a + b x)
    u = OSR.subst(K, 1 / (sqrt(-1 + x) + sqrt((-1 + x)^3)), x, X)
    f, a, b = F(K, u, X)
    @test isequal(a, OSR.number(K, -1)) && isequal(b, OSR.number(K, 1))
    @test isequal(OSR.subst(K, f, X, OSR.subst(K, x - 1, x, X)), u)
    @test isequal(F(K, OSR.subst(K, exp(2 + 3x) / (2 + 3x), x, X), X)[2:3], [OSR.number(K, 2), OSR.number(K, 3)])
    # not a function of one linear form; x itself (a = 0, b = 1) gives False
    @test F(K, OSR.subst(K, sqrt(x - 1) / (x + 2), x, X), X) === false
    @test F(K, OSR.subst(K, sin(x) / x, x, X), X) === false
    @test OSR.FUNCS["FalseQ"](K, false) && !OSR.FUNCS["FalseQ"](K, Any[1])
    @test OSR.FUNCS["Part"](K, Any[:p, :q, :r], OSR.number(K, -1)) === :r
    # 1.3.2 #666: x - 1 as x, then 9.3 #47 rationalizes the denominator
    u = 1 / (sqrt(-1 + x) + sqrt((-1 + x)^3))
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test occursin("9.3-", r.steps[1].file) && r.steps[1].id == 48
end
@testset "D beyond polynomials; DerivativeDivides, Divides and EasyDQ: 9.3 #6" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    # derivatives by the rules of differentiation, checked numerically against d/dx
    for u in (sin(x)^2 * log(1 + x), exp(a * x) / sqrt(1 + x^2), atan(x^2) + x^x, asinh(b * x) * acosh(x))
        @test OSR.verify(K, u, OSR.subst(K, OSR.derivative(K, s(u), X), X, x), x)
    end
    DD, DV = OSR.FUNCS["DerivativeDivides"], OSR.FUNCS["Divides"]
    @test isequal(DD(K, s(1 + x^2), s(6x), X), OSR.number(K, 3))
    @test DD(K, s(1 + x^2), s(x^2), X) === false              # a polynomial: degree one less
    @test DD(K, s(a * x), s(a), X) === false                  # a multiple of x
    @test isequal(DD(K, s(log(x)), s(c / x), X), s(c))
    @test isequal(DV(K, s(a + b * x), s(2a + 2b * x), X), OSR.number(K, 2))
    @test DV(K, s(1 + x), s(x), X) === false
    @test OSR.easydq(K, s((a + b * x)^3 * (c + d * x)), X) && !OSR.easydq(K, s(sin(x) * cos(x)), X)
    # 1.3.2 #876: u/y' is 2, which simplify can't show; its value, exact, is
    u = (-((-4 + x)^(1 // 2)) - 4((-1 + x)^(1 // 2)) + ((-1 + x)^(1 // 2)) * x + ((-4 + x)^(1 // 2)) * x) /
        ((1 + (-1 + x)^(1 // 2) + (-4 + x)^(1 // 2)) * (4 - 5x + x^2))
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test occursin("9.3-", r.steps[1].file) && r.steps[1].id == 6
end
@testset "SubstForFractionalPowerOfLinear and SubstForFractionalPowerQ: 9.3 #34" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    F, Q = OSR.FUNCS["SubstForFractionalPowerOfLinear"], OSR.FUNCS["SubstForFractionalPowerQ"]
    # u = sqrt(1 + 2x)/x: t = sqrt(1 + 2x), x = (t^2 - 1)/2, dx = t dt, so ∫ u dx =
    # ∫ 2t^2/(t^2 - 1) dt; n = 2, and n c v is 2t^2/(t^2 - 1)
    v, n, l, c = F(K, s(sqrt(1 + 2x) / x), X)
    @test isequal(n, OSR.number(K, 2)) && isequal(l, s(1 + 2x))
    @test OSR.isazero(K, OSR.cancel(K, OSR.sub(K, OSR.mul(K, [n, c, v]), s(2x^2 / (x^2 - 1)))))
    # the least common denominator of the exponents: (1 + x)^(1/2) and (1 + x)^(1/3) give 6
    @test isequal(F(K, s((1 + x)^(1 // 2) / (1 + (1 + x)^(1 // 3))), X)[2], OSR.number(K, 6))
    # no fractional power of a linear function: False. With powers of two (as RUBI's) the
    # first is substituted for, and SubstForFractionalPowerQ, 9.3 #34's other guard, refuses
    @test F(K, s(x^2 + 1), X) === false && F(K, s(sqrt(x^2 + 1)), X) === false
    @test !Q(K, s(sqrt(1 + x) * sqrt(2 + x)), F(K, s(sqrt(1 + x) * sqrt(2 + x)), X)[3], X)
    @test Q(K, s(sqrt(1 + 2x) / x), s(1 + 2x), X) && !Q(K, s(sqrt(1 + 2x) * sqrt(x^2 + 1)), s(1 + 2x), X)
    # 1.3.2 #538; and #560, where 9.3 #34 applies three times, for the nested roots
    for u in (1 / (4 + (4 - x)^(1 // 2) - x), (1 + (1 + (1 + x^(1 // 2))^(1 // 2))^(1 // 2))^(1 // 2))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test occursin("9.3-", r.steps[1].file) && r.steps[1].id == 34
    end
end
@testset "RationalFunctionExpand and RationalFunctionQ: 9.3 #43, #46" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    RFE, RFQ = OSR.FUNCS["RationalFunctionExpand"], OSR.FUNCS["RationalFunctionQ"]
    @syms e::Real f::Real n::Real
    @test RFQ(K, s((1 + x^2) / (x * (a + b * x)^3)), X) && !RFQ(K, s(sqrt(x) / (1 + x)), X) &&
          !RFQ(K, s((1 + x)^n), X)
    # partial fractions over the denominator's own factors, the same function as u
    same(u, v) = OSR.issum(v) && OSR._same_values(K, u, v, X)
    u = s(1 / ((a + b * (c + d * x)^3) * x))                  # over x and a + b (c + d x)^3
    v = RFE(K, u, X)
    @test same(u, v) && length(OSR.terms(K, v)) == 2
    u = s((1 + x^2 + x^3) / (x * (-1 + x) * (1 + x + x^2) * (1 + x^2)^3))   # (x^2 + 1)^3: three terms
    v = RFE(K, u, X)
    @test same(u, v) && length(OSR.terms(K, v)) == 6
    # a power of a linear function with a symbolic exponent: over the cubic's three roots
    u = s((e + f * x)^n * x^2 / (a + b * x^3))
    v = RFE(K, u, X)
    @test same(u, v) && length(OSR.terms(K, v)) == 3
    # nothing to expand: u itself
    @test isequal(RFE(K, s(1 / (a + b * x)), X), s(1 / (a + b * x)))
    # 1.3.1 #107, #308 and 1.3.2 #166
    for u in (1 / ((a + b * (c + d * x)^3) * x), (1 + x^2 + x^3) / (x * (-1 + x) * (1 + x + x^2) * (1 + x^2)^3),
              (e + f * x)^n * x^2 / (a + b * x^3))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test any(t -> occursin("9.3-", t.file) && t.id in (43, 46), r.steps)
    end
end
@testset "Powers of negative numbers: (-1)^(1//3) times itself, exact" begin
    K = R2.K
    N(v) = OSR.number(K, v)
    w, h = OSR.pow(K, N(-1), N(1 // 3)), OSR.pow(K, N(3 // 2), N(1 // 3))
    w2 = OSR.pow(K, N(-1), N(2 // 3))
    # SymbolicUtils' * and ^ made (-1)^(2//3) in floating point, a DomainError
    @test isequal(OSR.mul(K, [w, w]), w2)
    @test isequal(OSR.pow(K, OSR.mul(K, [h, w]), N(2)), OSR.mul(K, [OSR.pow(K, h, N(2)), w2]))
    @test isequal(OSR.mul(K, [OSR.mul(K, [h, w]), OSR.mul(K, [h, w])]), OSR.mul(K, [OSR.pow(K, h, N(2)), w2]))
    @test isequal(OSR.pow(K, OSR.mul(K, [w, x]), N(2)), OSR.mul(K, [w2, x^2]))
    @test isequal(OSR.mul(K, [w, w, w]), N(-1))
    @test isequal(OSR.cancel(K, OSR.mul(K, [h, w, x, OSR.inv_(K, OSR.mul(K, [h, w]))])), x)
    # 1/(1 + r x + x^2/6) with r a product of such roots, in the discriminant of 1.2.1.1 #9
    u = OSR.inv_(K, OSR.add(K, [N(1), OSR.mul(K, [h, w, x]), OSR.mul(K, [N(1 // 6), x^2])]))
    r = O.integrate(u, x, R2; timeout = 60, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
end
@testset "Host rules; ExpandOverCubes: 1.3.3 #1000" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    # in the rules of its file, first, once
    @test count(r -> startswith(r.file, "1.3.3-") && r.id == 1000, R2.rules) == 1
    rs = OSR.with_host_rules("1.3.3-P(x)^p.json", Any[])
    @test length(rs) == 1 && rs[1]["id"] == 1000
    @test length(OSR.with_host_rules("1.3.3-P(x)^p.json", Any[Dict("result" => Any["ExpandOverCubes"])])) == 1
    # u/Q over the three quadratics: Q = 216 + 108 x^2 + 324 x^3 + 18 x^4 + x^6 is
    # 216 ((1 + x^2/6)^3 + (s x)^3), s^3 = 3/2
    Q = x^6 + 18x^4 + 324x^3 + 108x^2 + 216
    for u in (x, OSR.number(K, 1), x^4 + 2, 1 / x^2)
        v = OSR.FUNCS["ExpandOverCubes"](K, s(u), s(Q), X)
        @test OSR.issum(v) && OSR._same_values(K, v, s(u / Q), X)
    end
    # 1.3.1 #140 and #147
    for u in (1 / (b^3 * x^6 + 9a * b^2 * x^4 + 27a^2 * c * x^3 + 27a^2 * b * x^2 + 27a^3), x / Q)
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test startswith(r.steps[1].file, "1.3.3-") && r.steps[1].id == 1000
    end
end
@testset "PolynomialInQ, PolynomialInSubst and ExpandOverRoots: 9.3 #58" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    Q, S = OSR.FUNCS["PolynomialInQ"], OSR.FUNCS["PolynomialInSubst"]
    # x^2 and 1 - x^2 are polynomials in 1 + x^2 (in x^2, its part with x); x^3 is not
    @test Q(K, s(x^2), s(1 + x^2), X) && Q(K, s(1 - x^2), s(1 + x^2), X) && Q(K, s(x^4 + 3), s(2x^2), X)
    @test !Q(K, s(x^3), s(1 + x^2), X) && !Q(K, s(x), s(1 + x^2), X)
    # the polynomial in x: with 1 + x^2 = y, x^2 = y - 1; with 1 - x^2 = y, x^2 = 1 - y
    @test OSR.isazero(K, OSR.sub(K, S(K, s(x^2), s(1 + x^2), X), s(x - 1)))
    @test OSR.isazero(K, OSR.sub(K, S(K, s(x^2), s(1 - x^2), X), s(1 - x)))
    @test OSR.isazero(K, OSR.sub(K, S(K, s(x^4), s(2x^2), X), s(x^2 / 4)))
    # over the roots of 2 + x^4: four terms, each over a linear
    v = OSR.FUNCS["ExpandOverRoots"](K, s((x - 1) / (2 + x^4)), X)
    @test length(OSR.terms(K, v)) == 4 && OSR._same_values(K, v, s((x - 1) / (2 + x^4)), X)
    # 9.3 #58 renamed ExpandIntegrand to ExpandOverRoots (OSRIntegrationBase's HOST_EDITS)
    r58 = R2.rules[findfirst(r -> startswith(r.file, "9.3-") && r.id == 58, R2.rules)]
    @test occursin("ExpandOverRoots", string(r58.result)) && !occursin("ExpandIntegrand", string(r58.result))
    # 1.3.1 #389 and #392
    for u in (x^2 / ((x^2 + 1)^4 + 2), (1 - x^2) / (a + b * (x^2 - 1)^4))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test startswith(r.steps[1].file, "9.3-") && r.steps[1].id == 58
    end
end
@testset "A name in a sum and a product; a sum with one fraction cancelled; Apart in ExpandIntegrand" begin
    K = R2.K
    @syms e::Real f::Real
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    # d_ + e. x + d. x^2: d as a term and as factors (1.3.2 #18's pattern), here a d and 1
    J(t) = OSR.JSON.parse(t)
    rule(p) = OSR.load_rule(K, "test.json", Dict{String,Any}("id" => 1, "pattern" => J(p), "constraints" => Any[], "result" => 0))
    r = rule("""["Int", ["Power", ["Add", "d_", ["Multiply", "e.", "x_"], ["Multiply", "d.", ["Power", "x_", 2]]], -1], "x_symbol"]""")
    function binding(u)
        out = Ref{Any}(nothing)
        OSR.foreachmatch(K, r.pattern, OSR.prepare(K, s(u))) do b
            out[] = b; true
        end
        out[]
    end
    @test isequal(binding(1 / (a * d + b * d * x + a * d * x^2))[:d], a * d)
    @test OSR.isonenum(binding(1 / (1 + 3x + x^2))[:d]) && isequal(binding(1 / (1 + 3x + x^2))[:e], OSR.number(K, 3))
    @test binding(1 / (a + b * x + c * x^2)) === nothing
    # 1/(y + 1/x) is x/(1 + x y): SymbolicUtils' simplify_fractions does only sums of two
    # fractions. A sum not in a denominator is left (all of them took 1.3.1 #19 past its time)
    @test isequal(OSR.cancel(K, 1 / (c + 1 / x)), x / (1 + c * x))
    @test isequal(OSR.cancel(K, x + 1 / x), x + 1 / x)
    # ExpandIntegrand of a rational function: partial fractions over its factors (9.3 #59)
    v = OSR.expand_integrand(K, s(1 / ((a + c * x^4)^2 * (d + e * x))), X)
    @test OSR.issum(v) && OSR._same_values(K, v, s(1 / ((a + c * x^4)^2 * (d + e * x))), X)
    # 1.3.1 #405, 1.3.2 #870 and #882
    for (u, first) in ((1 / ((a + c * x^4)^2 * (d + e * x)), ("9.3-", 59)),
                       ((e * f - e * f * x^2) / ((a * d * x^2 + b * d * x + a * d) * sqrt(a * x^4 + b * x^3 + c * x^2 + b * x + a)), ("1.3.2-", 17)),
                       (1 / (sqrt(1 - x^2) + 1 / x), ("1.2.2.2-", 1)))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test startswith(r.steps[1].file, first[1]) && r.steps[1].id == first[2]
    end
end
@testset "NonsumQ, PowerVariableExpn and AlgebraicFunctionQ: 9.3 #49, #50" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    N(v) = OSR.number(K, v)
    F(n, as...) = OSR.FUNCS[n](K, as...)
    @test F("NonsumQ", s(a * x^2)) && !F("NonsumQ", s(a + x))
    # sqrt(a + b x^4) with m = 0: a function of x^4, so {x^0 sqrt(a + b x), 4, 1}
    lst = F("PowerVariableExpn", s(sqrt(a + b * x^4)), N(0), X)
    @test lst isa Vector && isequal(lst[2], N(4)) && OSR.isonenum(lst[3])
    @test OSR.isazero(K, OSR.sub(K, lst[1], s(sqrt(a + b * x))))
    # with m = 6 and x^4: the GCD 2, x^3 sqrt(a + b x^2)
    lst = F("PowerVariableExpn", s(sqrt(a + b * x^4)), N(6), X)
    @test isequal(lst[2], N(2)) && OSR.isazero(K, OSR.sub(K, lst[1], s(x^3 * sqrt(a + b * x^2))))
    # (d x)^m: n = m and c = d (SymbolicUtils writes (2 x)^3 as 8 x^3); x^2 and x^3 together have
    # no common degree
    lst = F("PowerVariableExpn", s(sqrt(a + (d * x)^m)), N(0), X)
    @test isequal(lst[2], m) && isequal(lst[3], d) && OSR.isazero(K, OSR.sub(K, lst[1], s(sqrt(a + x))))
    @test F("PowerVariableExpn", s(sqrt(a + x^2 + x^3)), N(0), X) === false
    @test F("AlgebraicFunctionQ", s(sqrt(a + x^2) / x), X) && !F("AlgebraicFunctionQ", s(exp(x) + x), X)
    @test !F("AlgebraicFunctionQ", s(x^c), X) && F("AlgebraicFunctionQ", s(x^c), X, true)
    # 1.3.2 #510 and #655
    @syms n::Real
    for u in (1 / (sqrt(b * (c * (d * x)^m)^n + a) * x), (x^2 - 1) / (sqrt(a + (1 / x^2 - 1) * b) * x^3))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test any(t -> startswith(t.file, "9.3-") && t.id == 49, r.steps)
    end
end
struct NoFactor <: OSR.Kernel end
@testset "Factor with Nemo: 1.3.3 #8-#12" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    fac(u) = OSR.factor(K, s(u))
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    # the head is defined only for a kernel that factors
    @test OSR.has_factor(K) && OSR.head_function(NoFactor(), "Factor") === nothing
    @test all(i -> any(r -> startswith(r.file, "1.3.3-") && r.id == i, R2.rules), 8:12)
    # over Q, in several variables, a quotient as its numerator's and denominator's factors
    q = fac(x^4 - 1)
    @test OSR.isprod(q) && length(OSR.factorpairs(q)) == 3 && same(q, s(x^4 - 1))
    q = fac(x^3 - a^3)
    @test OSR.isprod(q) && same(q, s(x^3 - a^3))
    q = fac(a * x^2 + 2a * x + a)
    @test same(q, s(a * (x + 1)^2)) && OSR.isprod(q)
    @test same(fac((x^2 - 1) / (x^3 + 1)), s((x - 1) / (x^2 - x + 1)))
    # nothing to factor, or a float: u as it was
    @test isequal(fac(x^2 + 1), s(x^2 + 1)) && isequal(fac(x^2 - 2.0), s(x^2 - 2.0))
    # 1.3.1 #69 (1.3.3 #10) and #76 (1.3.3 #8, a partial fraction of degree 18)
    @syms e::Real f::Real
    s3 = a * c * e + (a * c * f + a * d * e + b * c * e) * x + (a * d * f + b * c * f + b * d * e) * x^2 + b * d * f * x^3
    for (u, id) in ((1 / (1 + x^2 + x^3 + x^5), 10), (1 / (3 - 19x^2 + 32x^4 - 16x^6)^3, 8), (1 / s3^3, 10))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test any(t -> startswith(t.file, "1.3.3-") && t.id == id, r.steps)
    end
end
@testset "partial fractions over roots of numbers: 1.3.3 #14" begin
    K = R2.K
    X = OSR.intvar(K)
    N(v) = OSR.number(K, v)
    P(b, e) = OSR.pow(K, N(b), N(e))
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    # the field of 12^(1/3) and (-1)^(1/3): a number in one form, inverses exact
    F = OSR.RadField(K, [(big(-1) // 1, 3), (big(12) // 1, 3)])
    @test F.degs == [2, 3]
    w, g = OSR._to_rad(F, P(-1, 1 // 3)), OSR._to_rad(F, P(12, 1 // 3))
    @test OSR._to_rad(F, P(-1, 2 // 3)).v == OSR.add(F, [w, OSR.number(F, -1)]).v       # ω^2 = ω - 1
    @test OSR.pow(F, w, OSR.number(F, 3)).v == OSR.number(F, -1).v
    @test OSR.pow(F, g, OSR.number(F, 3)).v == OSR.number(F, 12).v
    z = OSR.add(F, [OSR.number(F, 2), OSR.mul(F, [w, g])])
    @test OSR._rmul(F, z, OSR._rinv(F, z)).v == OSR.number(F, 1).v
    @test same(OSR._from_rad(F, z), OSR.add(K, [N(2), OSR.mul(K, [P(-1, 1 // 3), P(12, 1 // 3)])]))
    # a root of a negative number is (-1)^(1/q) |b|^(1/q); a root of a q-th power has no generator
    @test OSR._to_rad(F, P(-12, 1 // 3)).v == OSR._rmul(F, w, g).v
    @test OSR.RadField(K, [(big(8) // 1, 3)]) === nothing
    # 1.3.3 #14's product for 1.3.1 #155: 6 terms over the three quadratics
    k = OSR.mul(K, [N(108), P(12, 1 // 3)])
    q(c) = OSR.add(K, [N(648), OSR.mul(K, [N(3), c, k, X]), OSR.mul(K, [N(108), OSR.pow(K, X, N(2))])])
    u = OSR.mul(K, [OSR.pow(K, X, N(4)), (OSR.pow(K, q(c), N(-2)) for c in (N(1), OSR.neg(K, P(-1, 1 // 3)), P(-1, 2 // 3)))...])
    v = OSR.expand_integrand(K, u, X)
    @test OSR.issum(v) && length(OSR.terms(K, v)) == 6 && OSR._same_values(K, u, v, X)
    # with a symbol in a coefficient: not this
    @test OSR.apart_radical(K, OSR.subst(K, a * x / (x^2 + 2) / (x + 1), x, X), X) === nothing
    # 1.3.1 #157 and #151
    for u in (x^2 / (x^6 + 18x^4 + 324x^3 + 108x^2 + 216)^2, x^8 / (x^6 + 18x^4 + 324x^3 + 108x^2 + 216)^2)
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test any(t -> startswith(t.file, "1.3.3-") && t.id == 14, r.steps)
    end
end
@testset "SimplerIntegrandQ: 9.3 #10; cancel and isazero on large numbers" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    N(v) = OSR.number(K, v)
    F(n, as...) = OSR.FUNCS[n](K, as...)
    @test any(r -> startswith(r.file, "9.3-") && r.id == 10, R2.rules)
    # smaller by leaf count; rational and not; lower degrees; common factors cancelled first
    @test F("SimplerIntegrandQ", s(1 / (x + 1)), s((a * x + a) / ((x + 1)^2 * a)), X)
    @test F("SimplerIntegrandQ", s(x^2 / (x^4 + 2)), s(sqrt(x)), X)
    @test !F("SimplerIntegrandQ", s(sqrt(x)), s(1 / (x + 1)), X)
    @test F("SimplerIntegrandQ", s(x / (x^2 + 1)), s(x^3 / (x^4 + x^2)), X)
    # 1.3.1 #377, by 9.3 #10
    u = 1 / ((10x / (x^2 + 1) + 3) * (x^2 + 1))
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x) && r.steps[1].id == 10
    # cancel: SymbolicUtils' simplify_fractions in Int wrapped 2^70 around to 0 (1.3.1 #227)
    # (k an integer, a rational, a complex number; and with a float beside it)
    for k in (2^35, 2^35 // 3, 2^35 * im), f in (1, 0.5)
        u = s((f + k * sqrt(a) / a * x + x^2) * (1 - k * sqrt(a) / a * x + x^2))
        @test OSR._same_values(K, u, OSR.cancel(K, u), X)
    end
    # and a denominator that is zero is an error, not the number 1//0
    @test_throws OSR.OSRError OSR.cancel(K, 1 / ((a + 1)^2 - a^2 - 2a - 1) + 1 / b)
    # isazero is relative to the size of u's parts: a^2/10^700 is not zero, and the quartic
    # with such coefficients keeps its degree
    tiny = N(1 // big(10)^700)
    @test !OSR.isazero(K, OSR.mul(K, [tiny, a^2]))
    @test OSR.isazero(K, OSR.sub(K, OSR.mul(K, [sqrt(N(2)), sqrt(N(3))]), sqrt(N(6))))
    q = OSR.mul(K, [tiny, s(a^2 + a * b * x + c * x^2 + a * b * x^3 + a^2 * x^4)])
    @test length(OSR.polycoeffs(K, OSR.expand(K, q), X)) == 5
end
@testset "1.2.2.5 and 1.2.2.8: P(x) (d + e x)^q (a + b x^2 + c x^4)^p" begin
    K = R2.K
    @test count(r -> startswith(r.file, "1.2.2.5-"), R2.rules) == 10
    @test count(r -> startswith(r.file, "1.2.2.8-"), R2.rules) == 21
    # 1.3.2 #193 (1.2.2.8 #2) and #863 (1.2.2.5 #9)
    @syms e::Real
    u193 = 1 / ((d + e * x) * sqrt(a + c * x^4))
    u863 = x / sqrt(a + b * c^4 + 4b * c^3 * d * x + 6b * c^2 * d^2 * x^2 + 4b * c * d^3 * x^3 + b * d^4 * x^4)
    for (u, f, id) in ((u193, "1.2.2.8-", 2), (u863, "1.2.2.5-", 9))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test startswith(r.steps[1].file, f) && r.steps[1].id == id
    end
end
@testset "FunctionOfQ and SubstFor: 9.3 #33, 1.1.3.7 #13" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    N(v) = OSR.number(K, v)
    F(n, as...) = OSR.FUNCS[n](K, as...)
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    @test any(r -> startswith(r.file, "9.3-") && r.id == 33, R2.rules)
    @test any(r -> startswith(r.file, "1.1.3.7-") && r.id == 13, R2.rules)
    # a function of x^2: its powers of x even, a root of x^2 too; not of x^3, nor x itself
    X2 = s(x^2)
    @test F("FunctionOfQ", X2, s(1 / (x^4 + a * x^2 + b)), X)
    cr(w) = OSR.pow(K, w, N(1 // 3))                   # (the kernel's root(w, 3))
    @test F("FunctionOfQ", X2, s(1 / (x^2 - cr(x^2))), X)
    @test !F("FunctionOfQ", X2, s(1 / (x^3 + 1)), X) && !F("FunctionOfQ", X2, s(x / (x^2 + 1)), X)
    @test OSR.isonenum(F("FunctionOfExpnQ", s(x^4 + x^2), X2, X)) && F("FunctionOfExpnQ", s(x^3), X2, X) === false
    # SubstFor: x for x^2 in it; for a linear v, x for v (x = (v - a)/b)
    @test same(F("SubstFor", X2, s(1 / (x^4 + a * x^2 + b)), X), s(1 / (x^2 + a * x + b)))
    @test same(F("SubstFor", s(a + b * x), s(x^2), X), s(((x - a) / b)^2))
    # (x^3 as a function of x^2 is x^(3/2), as RUBI's SubstForAux has it: FunctionOfQ is false)
    @test same(F("SubstFor", X2, s(x^3), X), s(x^(3 // 2))) && !F("FunctionOfQ", X2, s(x^3), X)
    # a trig or hyperbolic v is not done
    @test !F("FunctionOfQ", s(sin(x)), s(sin(x)^2 + 1), X)
    # 1.3.2 #522
    u = x / (x^2 - cr(x^2))
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test startswith(r.steps[1].file, "9.3-") && r.steps[1].id == 33
end
@testset "PseudoBinomialPairQ and NormalizePseudoBinomial: 1.1.3.3 #54, #55" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    F(n, as...) = OSR.FUNCS[n](K, as...)
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    @test count(r -> startswith(r.file, "1.1.3.3-") && r.id in (54, 55), R2.rules) == 2
    # a + (c + d x)^n, n > 2: x^3 + 3x^2 + 3x = (1 + x)^3 - 1, and (1 + 2x)^3 + 4
    u, v, w = s(x^3 + 3x^2 + 3x), s(x^3 + 3x^2 + 3x + 3), s(8x^3 + 12x^2 + 6x + 5)
    @test F("PseudoBinomialPairQ", u, v, X)
    @test !F("PseudoBinomialPairQ", u, w, X)                      # c + d x differs
    @test !F("PseudoBinomialPairQ", u, s(x^3 + 1), X)             # x^3 + 1: c = 0
    @test !F("PseudoBinomialPairQ", s(x^2 + 2x + 3), s(x^2 + 2x), X)   # degree 2
    @test !F("PseudoBinomialPairQ", u, s(x^4 + 1), X)             # other degrees
    @test same(F("NormalizePseudoBinomial", w, X), s(4 + (1 + 2x)^3))
    @test any(OSR.ispow, OSR.terms(K, F("NormalizePseudoBinomial", u, X)))   # (1 + x)^3 - 1
    @test_throws OSR.OSRError F("NormalizePseudoBinomial", s((1 + x)^3 |> SymbolicUtils.expand), X)  # a = 0
    # 1.3.2 #877
    u = 1 / (x * (3 + 3x + x^2) * OSR.pow(K, 3 + 3x + 3x^2 + x^3, OSR.number(K, 1 // 3)))
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test startswith(r.steps[1].file, "1.1.3.3-") && r.steps[1].id == 55
end
@testset "Partial fractions first, radicals of symbols as symbols: 1.3.1 #227" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    @syms A::Real B::Real C::Real D::Real
    r = sqrt(8a^2 - 4a * c + b^2)
    q1, q2 = 1 + (b + r) / (2a) * x + x^2, 1 + (b - r) / (2a) * x + x^2
    u = s((A + B * x + C * x^2 + D * x^3) / (q1 * q2))
    # two terms, over q1 and over q2 (not P's four terms over q1 q2)
    v = OSR.apart_symbolic_radicals(K, u, X)
    @test v !== nothing && length(OSR.terms(K, v)) == 2 && same(u, v)
    w = OSR.expand_integrand(K, u, X)
    @test length(OSR.terms(K, w)) == 2 && same(u, w)
    # a radical with x in it is not a coefficient
    @test OSR.apart_symbolic_radicals(K, s(1 / ((x + sqrt(x)) * (x + 1))), X) === nothing
    # 1.3.1 #227: through 1.3.2 #2's factors
    u = (A + B * x + C * x^2 + D * x^3) / (a + b * x + c * x^2 + b * x^3 + a * x^4)
    r = O.integrate(u, x, R2; timeout = 120, trace = true)
    @test r.result !== nothing && OSR.verify(K, r.result, u, x)
    @test startswith(r.steps[1].file, "1.3.2-") && r.steps[1].id == 2
end
@testset "The P(x) files of 1.2; FreeQ of a name not bound; Floor; division by a symbolic leading coefficient" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    F(n, as...) = OSR.FUNCS[n](K, as...)
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    @test length(FILES) == 67
    for f in ("1.2.1.6-P", "1.2.1.7-P", "1.2.1.8-P", "1.2.1.9-P", "1.2.2.6-", "1.2.2.7-", "1.2.3.5-", "1.2.3.6-")
        @test any(r -> startswith(basename(r.file), f), R2.rules)
    end
    # 1.2.1.9 #22 and #25 list C, which their patterns do not bind, in FreeQ: dropped, they load
    @test count(r -> startswith(basename(r.file), "1.2.1.9-P(x)-(a") && r.id in (22, 25), R2.rules) == 2
    @test OSR._freeq_bound([Any["FreeQ", Any["List", "a", "C"], "x"]], Set(["a"])) == [Any["FreeQ", Any["List", "a"], "x"]]
    # Floor[u] and Floor[u, n]
    @test OSR.numval(F("Floor", OSR.number(K, 7 // 2))) == 3 && OSR.numval(F("Floor", OSR.number(K, -1 // 2))) == -1
    @test OSR.numval(F("Floor", OSR.number(K, 7), OSR.number(K, 2))) == 6
    @test_throws OSR.OSRError F("Floor", s(a))
    # u = q v + r, for v with leading coefficients a sum and a symbol
    @syms e::Real f::Real g::Real h::Real
    for (u, v) in ((4 - 5x^2 + x^4, 125d - 2500f - 4000h - 2000d * x + (-625d - 1000f - 2500h) * x^2),
                   (d + e * x + f * x^2 + g * x^3 + h * x^4, a + b * x^2 + c * x^4), (x^3 + d, (a + b) * x + 1))
        q, r = OSR.divrem(K, s(u), s(v), X)
        @test same(s(u), OSR.add(K, [OSR.mul(K, [q, s(v)]), r]))
        @test OSR.polycoeffs(K, r, X) === nothing || length(OSR.polycoeffs(K, r, X)) < length(OSR.polycoeffs(K, s(v), X))
    end
    q, r = OSR.divrem(K, s(((a + b) * x^2 + x + 1) * (x^2 + d)), s((a + b) * x^2 + x + 1), X)
    @test OSR.isazero(K, r) && same(q, s(x^2 + d))
    # 1.2.2.7 #21, 1.2.1.9 #390 and 1.2.2.5 #56, by the rules of the new files
    @syms A::Real B::Real i::Real
    for (u, f, id) in (((A + B * x^2) / (sqrt(a + b * x^2 + c * x^4) * (d + e * x^2)), "1.2.2.7-", 33),
                       ((2 + 5x + x^2) / (sqrt(3 + 2x + 5x^2) * (1 + 4x - 7x^2)^2), "1.2.1.9-", 10),
                       ((d + e * x + f * x^2 + g * x^3 + h * x^4 + i * x^5) / (a + b * x^2 + c * x^4)^3, "1.2.3.5-", 24))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test startswith(basename(r.steps[1].file), f) && r.steps[1].id == id
    end
end
@testset "ExpandIntegrand: the rational part in partial fractions; in x^n for a symbol n" begin
    K = R2.K
    X = OSR.intvar(K)
    s(e) = OSR.subst(K, e, x, X)
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    @syms e::Real f::Real g::Real n::Real
    # sqrt(q) times a rational function over two factors: two terms, each times sqrt(q)
    u = s(sqrt(a + b * x + c * x^2) / ((d + e * x) * (f + g * x)))
    w = OSR.expand_integrand(K, u, X)
    @test length(OSR.terms(K, w)) == 2 && same(u, w)
    @test OSR._expand_rational_part(K, s(sqrt(a + b * x + c * x^2) / (d + e * x)), X) === nothing
    # a rational function of x^n: partial fractions in x^n
    u = s(1 / ((a + b * x^n + c * x^(2n)) * (d + e * x^n)))
    w = OSR.expand_integrand(K, u, X)
    @test length(OSR.terms(K, w)) >= 2 && same(u, w)
    @test OSR._expand_in_power(K, s(x^n + sin(x)), X) === nothing
    # 1.2.1.4 #859 (1.2.1.3 #174) and 1.2.3.3 #72 (#22)
    for (u, f, id) in ((sqrt(a + b * x + c * x^2) / ((d + e * x) * (f + g * x)^2), "1.2.1.3-", 174),
                       (1 / ((a + b * x^n + c * x^(2n)) * (d + e * x^n)), "1.2.3.3-", 22))
        r = O.integrate(u, x, R2; timeout = 120, trace = true)
        @test r.result !== nothing && OSR.verify(K, r.result, u, x)
        @test startswith(basename(r.steps[1].file), f) && r.steps[1].id == id
    end
end
@testset "Constants that expand to 0: 1.2.2.2 #994-#1035" begin
    # RUBI's tests write 0 as 2 + 2a - 2(1 + a), which SymbolicUtils keeps: a rule took it for
    # a nonzero a or b and divided by it (12 wrong answers)
    K = R2.K
    z = 2 + 2a - 2(1 + a)
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    # (the zero gone from the expression itself, not only in value)
    w = OSR.collapse_constants(K, x^3 / sqrt(c + z * x^4), x)
    @test same(w, x^3 / sqrt(c)) && !occursin("1 + a", string(w))
    w = OSR.collapse_constants(K, x^4 / sqrt(z + b * x^2 + c * x^4), x)
    @test same(w, x^4 / sqrt(b * x^2 + c * x^4)) && !occursin("1 + a", string(w))
    # (what expands to something no smaller stays as it is)
    @test isequal(OSR.collapse_constants(K, (a + b)^2 * x, x), (a + b)^2 * x)
    for u in (x^3 / sqrt(c + z * x^4), x^4 / sqrt(z + b * x^2 + c * x^4), 1 / (x * sqrt(a + z * x^4)))
        r = O.integrate(u, x, R2; timeout = 120)
        @test r !== nothing && OSR.verify(K, r, u, x)
    end
end
@testset "cancel with Nemo: lowest terms in SymbolicUtils' form" begin
    K = R2.K
    same(u, v) = OSR.isazero(K, OSR.sub(K, u, v))
    @syms e::Real f::Real
    # factors kept, when nothing cancels
    for u in ((a + b)^2 / c, (d + e * x)^3 / (a + b * x), (a + b * x^2)^2 / (d + e * x^2),
              x^2 / ((1 + x^2) * (1 + x^2 + x^4)))
        @test isequal(OSR.cancel(K, u), SymbolicUtils.simplify_fractions(u))
    end
    @test isequal(OSR.cancel(K, (a + b)^2), (a + b)^2)             # no fraction: as it is
    # a sum of fractions over the product of the denominators
    @test isequal(OSR.cancel(K, 1 / (1 - x^2) + 1 / (1 + x^2)), 2 / ((1 + x^2) * (1 - x^2)))
    # once something cancels, numerator and denominator expanded (1.3.3 #10 factors that: 1.3.1 #275)
    D = (1 + x) * (1 + x^3)
    u = -x / D + 8x^2 / D + x^3 / D + 2 / D + 1 / ((1 + x) * x * (1 + x^3))
    @test isequal(OSR.cancel(K, u), SymbolicUtils.simplify_fractions(u))
    @test isequal(OSR.cancel(K, x / ((x + x^2) * (1 + x^3))), 1 / (1 + x + x^3 + x^4))
    @test isequal(OSR.cancel(K, (x^2 - a^2) / (x - a)), a + x)
    # in a function's arguments too
    @test same(OSR.cancel(K, sin((x^2 - 1) / (x - 1))), sin(1 + x))
    # fast where SymbolicUtils' gcds took seconds: (6 b c)/a - 3 c (3 c e - b f)/(a c f) and a
    # rational function in six symbols (1.2.2.5 #55's)
    u = (-6b * c) / a - ((-9c^2) / (a * f)) * (((1 // 3) * (-b * f + 3c * e)) / c)
    @test same(OSR.cancel(K, u), (9c^2 * e - 9b * c * f) / (a * f))
    u = (d + e * x + f * x^2)^3 / (a + b * x^2 + c * x^4)^2 - (d + e * x)^2 / (a + b * x^2 + c * x^4)
    t = @elapsed v = OSR.cancel(K, u)
    @test same(u, v) && t < 5
    # inexact numbers: SymbolicUtils' own
    @test SymbolicUtilsOSR.fast_cancel(K, 2.5x / (x + x^2)) === nothing
end
