"""
    SymbolicUtilsOSR

The OpenSymbolicRules (RUBI) integration rules on SymbolicUtils expressions, natively:
OSRIntegrationBase with a kernel for SymbolicUtils and MatchMaker.jl as its matcher.
"""
module SymbolicUtilsOSR

import SymbolicUtils as SU
import MatchMaker as MM
import OSRIntegrationBase as OSR
import OSRIntegrationBase: number, intvar, symbol, constant, add, mul, pow, fncall,
    isnum, issym, issum, isprod, ispow, isfn, numval, terms, coef, factorpairs, base_exp,
    fnname, fnargs, symname, has, compile_pattern, prepare, foreachmatch

const Expr_ = SU.BasicSymbolic{SU.SymReal}

"The kernel. `pushfree`: test FreeQ inside the matcher (see `matcher.jl`)."
struct SUKernel <: OSR.Kernel
    pushfree::Bool
end
SUKernel(; pushfree::Bool = false) = SUKernel(pushfree)

include("expressions.jl")
include("matcher.jl")
# Factor and cancel with Nemo (FLINT)
include("nemo.jl")

# when no rule integrates u: the base's step for N/(A + β sqrt(Q)) whose rationalized form
# has a pole the integrand does not (∫ dx/(1 + sqrt(1 + x^2)), 1.3.2 #649)
# and its step for u rational in x and sqrt(Q) with C + D sqrt(Q) in its denominator: the
# conjugate, or an Euler substitution (1.3.2 #650, #858)
function OSR.after_rules(K::SUKernel, st, u, depth)
    w = OSR.root_denominator_int(K, st, u, depth)
    w === nothing ? OSR.mixed_root_int(K, st, u, depth) : w
end

# The rule files this package loads, in RUBI's load order (with three 1.2.1 files RUBI does
# not load)
# (a dependency, so that a change to the list recompiles the package)
include_dependency(joinpath(@__DIR__, "rule_files.txt"))
const RULE_FILES = [l for l in eachline(joinpath(@__DIR__, "rule_files.txt")) if !isempty(l)]

"""
    rule_files()

The paths of the rule files `load_rules()` loads, in the OSR rules in use: by default,
OSRIntegrationBase's osr-rules-condensed artifact (see `OSRIntegrationBase.rules_dir`).
"""
rule_files() = OSR.rule_files(OSR.rules_dir(); files = RULE_FILES)

"""
    load_rules([files]; pushfree = false, keep)

The rules of OSR rule files, for SymbolicUtils expressions (`keep(file, id)`: which ones).
Without `files`, those of [`rule_files`](@ref).
"""
load_rules(; kw...) = load_rules(rule_files(); kw...)
load_rules(files; pushfree::Bool = false, kw...) = OSR.load_rules(SUKernel(pushfree), files; kw...)

"""
    integrate(f, x, rules; timeout = Inf, trace = false)
"""
integrate(f, x::Expr_, rules::OSR.RuleSet; kw...) = OSR.integrate(f, x, rules; kw...)

# SymbolicUtils' and MultivariatePolynomials' first simplify_fractions takes 25 s to compile
import PrecompileTools
PrecompileTools.@setup_workload begin
    rule = Dict("id" => 1, "constraints" => Any[Any["FreeQ", Any["List", "a", "b", "m"], "x"], Any["NeQ", "m", -1]],
        "pattern" => Any["Int", Any["Power", Any["Add", "a.", Any["Multiply", "b.", "x_"]], "m_"], "x_symbol"],
        "result" => Any["Multiply", Any["Power", Any["Add", "a", Any["Multiply", "b", "x"]], Any["Add", "m", 1]],
            Any["Power", Any["Multiply", "b", Any["Add", "m", 1]], -1]])
    PrecompileTools.@compile_workload begin
        K = SUKernel()
        x, a, b, c, d = map(n -> symbol(K, n), (:x, :a, :b, :c, :d))
        R = mktempdir() do dir
            f = joinpath(dir, "1.json")
            open(io -> OSR.JSON.print(io, Dict("rules" => [rule])), f, "w")
            load_rules([f])
        end
        for u in (sqrt(a + b * x), pow(K, 2x + 3, number(K, -2)))
            OSR.verify(K, integrate(u, x, R), u, x)
        end
        OSR.cancel(K, (a * d - b * c) / (b * (c * b - a * d)) + c / d)
        OSR.expand_integrand(K, (a + b * x)^2 / ((c + d * x) * (x + 1)), x)
    end
end

end
