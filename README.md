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

It covers RUBI's section 1.1.1, products of powers of linear functions (files 1.1.1.1 to 1.1.1.7),
and the 21 other files those hand integrals to: 1,589 of 1,616 rules load. They are in `data/rules`
(only the pattern, conditions and result of each rule), from OpenSymbolicRules/Integration (MIT
License, copyright (c) 2026 Sébastien Celles). `order.txt` has them in RUBI's load order.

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
which probably needs a file that is not loaded; and of 1.1.1.4 ids 111 and 143, RUBI has no steps for one and calls the other
unintegrable.

## Who does the algebra

| Operation | Where |
|---|---|
| `cancel`, `gcd` | each kernel, with its package's own: `simplify_fractions` in SymbolicUtils (its gcd of polynomials is behind that), `cancel` and `gcd` in SymJ |
| `factor` | SymJ's own; SymbolicUtils has none without Nemo (an extension of Symbolics.jl), so the default, no factoring |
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
