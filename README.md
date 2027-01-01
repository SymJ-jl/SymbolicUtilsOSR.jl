# SymbolicUtilsOSR

RUBI's integration rules, from [OpenSymbolicRules](https://github.com/OpenSymbolicRules/Integration),
on SymbolicUtils expressions. The driver is OSRIntegrationBase's, shared with SymJOSR; this package is
its kernel for SymbolicUtils, with MatchMaker.jl as matcher.

```julia
using SymbolicUtils, SymbolicUtilsOSR
R = SymbolicUtilsOSR.load_rules()
@syms x::Real a::Real b::Real m::Real
SymbolicUtilsOSR.integrate((a + b*x)^m, x, R)                 # (a + b*x)^(1 + m) / (b*(1 + m))
SymbolicUtilsOSR.integrate(1/((a + b*x)^2*(x + 1)), x, R; trace = true)   # and the rules applied
```

## What it covers

It has RUBI's section 1.1, binomial products (the files 1.1.1.1 to 1.1.4.4 that RUBI loads), and
the 1.2.1, 1.2.2.1 to 1.2.2.5, 1.2.2.8, 1.2.3.1 to 1.2.3.4, 1.3.1 to 1.3.4, 1.4.1 to 1.4.3 and 9.3
files those hand integrals to: 59 files, of whose 2,764 rules 2,724 load (2,729 with Nemo). `src/rule_files.txt`
has them in RUBI's load order. The rules come from OpenSymbolicRules/Integration (MIT License, copyright (c) 2026
Sébastien Celles) through OSRIntegrationBase: by default its `osr-rules-condensed` artifact, the rule files of one
Integration commit without their provenance, which Pkg downloads when the package is installed; or a checkout of
Integration, with `ENV["OSR_RULES_DIR"]` or `OSRIntegrationBase.use_rules_dir!(dir)`; or a download of a branch,
tag or commit, with `OSRIntegrationBase.update_rules!(; ref = "main")`. On all 13,987 of
RUBI's test problems for section 1.1, 30 s each, 13,980 are verified and none is wrong (SymJOSR:
13,979); the table below is section 1.1.1.

RUBI's test problems, each answer checked numerically (its derivative, to 1e-30 at two complex
points), 60 s allowed:

| File | Problems | SymbolicUtils | SymJ |
|---|---|---|---|
| 1.1.1.2 | 1917 | 1917 (median 11 ms) | 1917 (4 ms) |
| 1.1.1.3 | 3189 | 3188 (median 14 ms) | 3188 (6 ms) |
| 1.1.1.4 | 159 | 157 (median 99 ms) | 157 (33 ms) |
| 1.1.1.5 | 34 | 34 (median 229 ms) | 34 (82 ms) |
| 1.1.1.6 | 78 | 78 (median 331 ms) | 78 (53 ms) |
| 1.1.1.7 | 35 | 35 (median 1068 ms) | 35 (129 ms) |
| all | 5412 | 5409 | 5409 |

(The SymJ column was measured with the earlier prototype kernel, on the base's utilities.)

No answer was wrong. The three not integrated are the same for both kernels: 1.1.1.3 id 901,
which needed a file that was not loaded then (with the rest of 1.1 it is integrated); and of
1.1.1.4 ids 111 and 143, RUBI has no steps for one and calls the other unintegrable. 1.1.1.3 ids
1065 and 1066, (A + B x) (a + b x)^10 (d + e x)^11 and ^10, are near the limit: on a Mac, alone,
#1066 took 94 s and #1065 over 120 s, nearly all of it expanding the product.

## Who does the algebra

| Operation | Where |
|---|---|
| `cancel`, `gcd` | each kernel, with its package's own: `simplify_fractions` in SymbolicUtils (its gcd of polynomials is behind that), `cancel` and `gcd` in SymJ |
| `factor` | SymJ's own; for SymbolicUtils, Nemo's over the rationals, with `using Nemo` (a package extension). Without Nemo there is no factoring, and the rules that use `Factor` (1.3.3 #8 to #12) do not load |
| `expand`, `derivative` | a default in the base; SymJ uses its own |
| `divrem`, partial fractions, expansion in powers of one linear function, RUBI's `Simp` and `Rt` | the base, on the kernel's accessors |

The SymbolicUtils kernel does not take a result of `simplify_fractions` in which an exact number
became a float, as complex ones do.

## Things to know

- **Roots.** SymbolicUtils' `^` makes `(c*x^2)^(1//2)` into `c^(1//2)*x`, wrong for `x < 0`. The
  kernel builds roots of products as `sqrt(c*x^2)` and `SymbolicUtilsOSR.root(c*x^2, 3)`, which it
  leaves alone. Input written `(c*x^2)^(1//2)` is changed before the kernel sees it: write
  `sqrt(c*x^2)`. `root` has no derivative rule yet.
- **Elliptic and Appell functions** are in the answers as `EllipticE`, `EllipticF`, `EllipticPi` and
  `appellf1`, names without a definition here. The check differentiates them by formula.
- **Cycles.** 1.4.1 #2 undoes 1.1.1.7 #11 up to a constant that grows each round. The driver compares
  integrands up to a constant, by their values (`fingerprint`), and stops at the fourth alike.
- **Proportional factors**, `sqrt(a + b*x)/sqrt(-a - b*x)`, are taken out before any rule, as in SymJOSR:
  RUBI's rules for them load after the ones that assume there are none.
- **First calls are slow** on SymbolicUtils: several seconds of compilation for each new kind of
  integrand, then milliseconds.
- **`pushfree = true`** tests FreeQ inside the matcher. It needs `matchmaker-segment-fix.patch`
  (MatchMaker 1.3.3 can miss matches or write out of bounds without it), so it is off by default.
- **Tests for zero and for constants** are numeric (256 bits at two generic points), as
  Mathematica's `PossibleZeroQ`.
- **Not used on SymbolicUtils yet:** the errata, integrals that cancel (`keeps_partial`,
  `partial.jl`), and SymJOSR's steps that are not rules (`_frac_power_int`, ...), which a kernel
  adds with `before_rules` and `after_rules`.
