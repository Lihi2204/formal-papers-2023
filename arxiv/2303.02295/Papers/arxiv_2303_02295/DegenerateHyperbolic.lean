module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Some identities on degenerate hyperbolic functions arising from $p$-adic integrals on
   $\mathbb{Z}_p$", arXiv:2303.02295, https://arxiv.org/abs/2303.02295v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.DegenerateHyperbolic

/-!
# Degenerate Hyperbolic Functions on $p$-adic Fields

Recalls the degenerate hyperbolic functions $\cosh_\lambda(x : a)$, $\sinh_\lambda(x : a)$,
$\tanh_\lambda(x : a)$, and $\coth_\lambda(x : a)$ from
`PaperLib.NumberTheory.Padics.DegenerateHyperbolic` over a $p$-adic field extension
$K / \mathbb{Q}_p$, together with the scaling factorization of $e_\lambda^x(t)$, double-argument
and addition formulas, Taylor expansions, strict $C^1$ regularity on $\mathbb{Z}_p$, and
classical $\lambda \to 0$ limits under standard Lean axioms.

## Source correspondence
Formalizes Section 1 (`\eqref{eq07}`) and Section 2 (`main.tex`,
`arXiv:2303.02295v1`, lines 148–368):
- Equation `\eqref{eq07}` (`main.tex`, lines 148–150): `degenerateExp_eq_exp_div_mul_degLog_one`.
- Equation `\eqref{eq12}` and $\lambda \to 0$ limits (`main.tex`, lines 195–204): `degCosh`,
  `degSinh`, `degTanh`, `degCoth`, `tendsto_deg{Cosh,Sinh,Tanh,Coth}_zero`, and
  `tendsto_deg{Cosh,Sinh,Tanh,Coth}_nhdsWithin_zero`.
- Equations `\eqref{eq13}`, `\eqref{eq14}`, and Proposition 1 (`main.tex`, lines 223–230):
  `degCosh_two_mul`, `degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one`,
  `degCosh_two_mul_eq_one_add_two_mul_degSinh_sq` (and sharp `*_of_max_lt` forms).
- Equation `\eqref{eq15}` and Proposition 2 (`main.tex`, lines 247–253): `degSinh_two_mul`.
- Equations `\eqref{eq16}`, `\eqref{eq17}`, and Proposition 3 (`main.tex`, lines 278–285):
  `degCosh_add`, `degSinh_add`.
- Pointwise $p$-adic derivatives on $\mathbb{Z}_p$ (`main.tex`, lines 289 and 299):
  `contDiffOne_degCosh`, `contDiffOne_degSinh`, `padicDeriv_degCosh`, `padicDeriv_degSinh`,
  `padicDeriv_degCosh_zero`, `padicDeriv_degSinh_zero`.
- Equations `\eqref{eq24}` and `\eqref{eq27}` (`main.tex`, lines 346–368): `degCosh_eq_tsum`,
  `degSinh_eq_tsum`.

## Formalization notes
None.
-/

public section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2303_02295

/-! ### 1. Definitions and basic algebraic properties -/

section Defs

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- Degenerate hyperbolic cosine
$\cosh_\lambda(x : a) = \frac{1}{2}\big(e_\lambda^x(a) + e_\lambda^{-x}(a)\big)$. -/
noncomputable abbrev degCosh (lam x a : K) : K := Padic.degCosh lam x a

/-- Degenerate hyperbolic sine
$\sinh_\lambda(x : a) = \frac{1}{2}\big(e_\lambda^x(a) - e_\lambda^{-x}(a)\big)$. -/
noncomputable abbrev degSinh (lam x a : K) : K := Padic.degSinh lam x a

/-- Degenerate hyperbolic tangent $\tanh_\lambda(x : a) = \sinh_\lambda / \cosh_\lambda$. -/
noncomputable abbrev degTanh (lam x a : K) : K := Padic.degTanh lam x a

/-- Degenerate hyperbolic cotangent $\coth_\lambda(x : a) = \cosh_\lambda / \sinh_\lambda$. -/
noncomputable abbrev degCoth (lam x a : K) : K := Padic.degCoth lam x a

theorem degCosh_def (lam x a : K) :
    degCosh lam x a = (Padic.degenerateExp lam x a + Padic.degenerateExp lam (-x) a) / 2 :=
  Padic.degCosh_def lam x a

theorem degSinh_def (lam x a : K) :
    degSinh lam x a = (Padic.degenerateExp lam x a - Padic.degenerateExp lam (-x) a) / 2 :=
  Padic.degSinh_def lam x a

theorem degTanh_def (lam x a : K) : degTanh lam x a = degSinh lam x a / degCosh lam x a :=
  Padic.degTanh_def lam x a

theorem degCoth_def (lam x a : K) : degCoth lam x a = degCosh lam x a / degSinh lam x a :=
  Padic.degCoth_def lam x a

theorem degCosh_zero_arg [CharZero K] (lam a : K) : degCosh lam (0 : K) a = 1 :=
  Padic.degCosh_zero_arg lam a
theorem degSinh_zero_arg (lam a : K) : degSinh lam (0 : K) a = 0 :=
  Padic.degSinh_zero_arg lam a
theorem degTanh_zero_arg (lam a : K) : degTanh lam (0 : K) a = 0 :=
  Padic.degTanh_zero_arg lam a
theorem degCosh_zero_right [CharZero K] (lam x : K) : degCosh lam x (0 : K) = 1 :=
  Padic.degCosh_zero_right lam x
theorem degSinh_zero_right (lam x : K) : degSinh lam x (0 : K) = 0 :=
  Padic.degSinh_zero_right lam x
theorem degTanh_zero_right (lam x : K) : degTanh lam x (0 : K) = 0 :=
  Padic.degTanh_zero_right lam x
theorem degCosh_neg (lam x a : K) : degCosh lam (-x) a = degCosh lam x a :=
  Padic.degCosh_neg lam x a
theorem degSinh_neg (lam x a : K) : degSinh lam (-x) a = -degSinh lam x a :=
  Padic.degSinh_neg lam x a
theorem degTanh_neg (lam x a : K) : degTanh lam (-x) a = -degTanh lam x a :=
  Padic.degTanh_neg lam x a
theorem degCoth_neg (lam x a : K) : degCoth lam (-x) a = -degCoth lam x a :=
  Padic.degCoth_neg lam x a

theorem degCosh_zero_left (x a : K) :
    degCosh (0 : K) x a = (Padic.exp (x * a) + Padic.exp (-x * a)) / 2 :=
  Padic.degCosh_zero_left x a

theorem degSinh_zero_left (x a : K) :
    degSinh (0 : K) x a = (Padic.exp (x * a) - Padic.exp (-x * a)) / 2 :=
  Padic.degSinh_zero_left x a

theorem degCosh_add_degSinh [CharZero K] (lam x a : K) :
    degCosh lam x a + degSinh lam x a = Padic.degenerateExp lam x a :=
  Padic.degCosh_add_degSinh lam x a

theorem degCosh_sub_degSinh [CharZero K] (lam x a : K) :
    degCosh lam x a - degSinh lam x a = Padic.degenerateExp lam (-x) a :=
  Padic.degCosh_sub_degSinh lam x a

/-- Reflection identity $e_\lambda^{-x}(a) = e_{-\lambda}^x(-a)$. -/
theorem degenerateExp_neg_arg_eq_neg_param (lam x a : K) :
    Padic.degenerateExp lam (-x) a = Padic.degenerateExp (-lam) x (-a) :=
  Padic.degenerateExp_neg_arg_eq_neg_param lam x a

end Defs

/-! ### 2. Sign-reflection identities for generalized falling factorials -/

section Reflection

variable {K : Type*} [CommRing K]

/-- Sign-reflection identity $(-x)_{m, \lambda} = (-1)^m (x)_{m, -\lambda}$. -/
theorem degenerateDescFactorial_neg_arg (lam x : K) (m : ℕ) :
    degenerateDescFactorial lam (-x) m = (-1 : K) ^ m * degenerateDescFactorial (-lam) x m := by
  simpa only [neg_one_mul, neg_neg] using
    (pow_mul_degenerateDescFactorial (-1 : K) (-lam) x m).symm

end Reflection

/-! ### 3. Ultrametric identities, Taylor series, $C^1$ regularity, and limits -/

section Identities

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Factorization $e_\lambda^x(t) = \exp\big(\frac{x}{\lambda} L_1(\lambda t)\big)$ for
$\lambda \neq 0$ under the sharp condition `max ‖x‖ ‖lam‖ * ‖t‖ < Padic.expRadius p`. -/
theorem degenerateExp_eq_exp_div_mul_degLog_one {lam x t : K} (hlam : lam ≠ 0)
    (h : max ‖x‖ ‖lam‖ * ‖t‖ < Padic.expRadius p) :
    Padic.degenerateExp lam x t = Padic.exp ((x / lam) * Padic.degLog 1 (lam * t)) :=
  Padic.degenerateExp_eq_exp_div_mul_degLog_one hlam h

/-- Fundamental identity $\cosh_\lambda^2(x : a) - \sinh_\lambda^2(x : a) = 1$ (sharp bound). -/
theorem degCosh_sq_sub_degSinh_sq_of_max_lt {lam x a : K}
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degCosh lam x a ^ 2 - degSinh lam x a ^ 2 = 1 :=
  Padic.degCosh_sq_sub_degSinh_sq h

theorem degCosh_sq_sub_degSinh_sq {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degCosh lam x a ^ 2 - degSinh lam x a ^ 2 = 1 :=
  Padic.degCosh_sq_sub_degSinh_sq (Padic.max_norm_mul_lt_of_norm_le hx ha)

theorem degCosh_ne_zero_of_max_lt (hp2 : p ≠ 2) {lam x a : K}
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) : degCosh lam x a ≠ 0 :=
  Padic.degCosh_ne_zero hp2 h

theorem degCosh_ne_zero (hp2 : p ≠ 2) {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) : degCosh lam x a ≠ 0 :=
  Padic.degCosh_ne_zero hp2 (Padic.max_norm_mul_lt_of_norm_le hx ha)

theorem degSinh_ne_zero_of_max_lt {lam x a : K} (hx0 : x ≠ 0) (ha0 : a ≠ 0)
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) : degSinh lam x a ≠ 0 :=
  Padic.degSinh_ne_zero hx0 ha0 h

theorem degSinh_ne_zero {lam x a : K} (hx0 : x ≠ 0) (ha0 : a ≠ 0) (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) : degSinh lam x a ≠ 0 :=
  Padic.degSinh_ne_zero hx0 ha0 (Padic.max_norm_mul_lt_of_norm_le hx ha)

theorem degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one_of_max_lt {lam x a : K}
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degCosh lam (2 * x) a = 2 * degCosh lam x a ^ 2 - 1 :=
  Padic.degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one h

theorem degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degCosh lam (2 * x) a = 2 * degCosh lam x a ^ 2 - 1 :=
  Padic.degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one (Padic.max_norm_mul_lt_of_norm_le hx ha)

theorem degCosh_two_mul_eq_one_add_two_mul_degSinh_sq_of_max_lt {lam x a : K}
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degCosh lam (2 * x) a = 1 + 2 * degSinh lam x a ^ 2 :=
  Padic.degCosh_two_mul_eq_one_add_two_mul_degSinh_sq h

theorem degCosh_two_mul_eq_one_add_two_mul_degSinh_sq {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degCosh lam (2 * x) a = 1 + 2 * degSinh lam x a ^ 2 :=
  Padic.degCosh_two_mul_eq_one_add_two_mul_degSinh_sq (Padic.max_norm_mul_lt_of_norm_le hx ha)

/-- Combined double-argument formula for $\cosh_\lambda(2x : a)$ (sharp norm bound). -/
theorem degCosh_two_mul_of_max_lt {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degCosh lam (2 * x) a = 2 * degCosh lam x a ^ 2 - 1 ∧
      2 * degCosh lam x a ^ 2 - 1 = 1 + 2 * degSinh lam x a ^ 2 :=
  Padic.degCosh_two_mul h

theorem degCosh_two_mul {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degCosh lam (2 * x) a = 2 * degCosh lam x a ^ 2 - 1 ∧
      2 * degCosh lam x a ^ 2 - 1 = 1 + 2 * degSinh lam x a ^ 2 :=
  Padic.degCosh_two_mul (Padic.max_norm_mul_lt_of_norm_le hx ha)

/-- Double-argument formula $\sinh_\lambda(2x : a) = 2\sinh_\lambda(x : a)\cosh_\lambda(x : a)$
(sharp norm bound). -/
theorem degSinh_two_mul_of_max_lt {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degSinh lam (2 * x) a = 2 * degSinh lam x a * degCosh lam x a :=
  Padic.degSinh_two_mul h

theorem degSinh_two_mul {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degSinh lam (2 * x) a = 2 * degSinh lam x a * degCosh lam x a :=
  Padic.degSinh_two_mul (Padic.max_norm_mul_lt_of_norm_le hx ha)

/-- Addition formula for $\cosh_\lambda(x + y : a)$ (sharp norm bound). -/
theorem degCosh_add_of_max_lt {lam x y a : K} (hx : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p)
    (hy : max ‖y‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degCosh lam (x + y) a =
      degCosh lam x a * degCosh lam y a + degSinh lam x a * degSinh lam y a :=
  Padic.degCosh_add hx hy

theorem degCosh_add {lam x y a : K} (hx : ‖x‖ ≤ ‖lam‖) (hy : ‖y‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degCosh lam (x + y) a =
      degCosh lam x a * degCosh lam y a + degSinh lam x a * degSinh lam y a :=
  Padic.degCosh_add (Padic.max_norm_mul_lt_of_norm_le hx ha)
    (Padic.max_norm_mul_lt_of_norm_le hy ha)

/-- Addition formula for $\sinh_\lambda(x + y : a)$ (sharp norm bound). -/
theorem degSinh_add_of_max_lt {lam x y a : K} (hx : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p)
    (hy : max ‖y‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degSinh lam (x + y) a =
      degSinh lam x a * degCosh lam y a + degCosh lam x a * degSinh lam y a :=
  Padic.degSinh_add hx hy

theorem degSinh_add {lam x y a : K} (hx : ‖x‖ ≤ ‖lam‖) (hy : ‖y‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degSinh lam (x + y) a =
      degSinh lam x a * degCosh lam y a + degCosh lam x a * degSinh lam y a :=
  Padic.degSinh_add (Padic.max_norm_mul_lt_of_norm_le hx ha)
    (Padic.max_norm_mul_lt_of_norm_le hy ha)

/-- Taylor series expansion of $\cosh_\lambda(x : a)$ (sharp norm bound). -/
theorem degCosh_eq_tsum_of_max_lt {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degCosh lam x a = ∑' m : ℕ,
      ((degenerateDescFactorial lam x m + (-1 : K) ^ m * degenerateDescFactorial (-lam) x m) / 2) *
        (a ^ m / (m.factorial : K)) :=
  Padic.degCosh_eq_tsum h

theorem degCosh_eq_tsum {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degCosh lam x a = ∑' m : ℕ,
      ((degenerateDescFactorial lam x m + (-1 : K) ^ m * degenerateDescFactorial (-lam) x m) / 2) *
        (a ^ m / (m.factorial : K)) :=
  Padic.degCosh_eq_tsum (Padic.max_norm_mul_lt_of_norm_le hx ha)

/-- Taylor series expansion of $\sinh_\lambda(x : a)$ (sharp norm bound). -/
theorem degSinh_eq_tsum_of_max_lt {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    degSinh lam x a = ∑' m : ℕ,
      ((degenerateDescFactorial lam x m - (-1 : K) ^ m * degenerateDescFactorial (-lam) x m) / 2) *
        (a ^ m / (m.factorial : K)) :=
  Padic.degSinh_eq_tsum h

theorem degSinh_eq_tsum {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degSinh lam x a = ∑' m : ℕ,
      ((degenerateDescFactorial lam x m - (-1 : K) ^ m * degenerateDescFactorial (-lam) x m) / 2) *
        (a ^ m / (m.factorial : K)) :=
  Padic.degSinh_eq_tsum (Padic.max_norm_mul_lt_of_norm_le hx ha)

/-- Strict $C^1$ regularity of $x \mapsto \cosh_\lambda(x : a)$ on $\mathbb{Z}_p$ (sharp bound). -/
theorem contDiffOne_degCosh_of_max_lt {lam a : K}
    (h : max 1 ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) :=
  Padic.contDiffOne_degCosh h

theorem contDiffOne_degCosh {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) :=
  Padic.contDiffOne_degCosh (Padic.max_one_norm_mul_lt_of_one_le hlam ha)

/-- Strict $C^1$ regularity of $x \mapsto \sinh_\lambda(x : a)$ on $\mathbb{Z}_p$ (sharp bound). -/
theorem contDiffOne_degSinh_of_max_lt {lam a : K}
    (h : max 1 ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) :=
  Padic.contDiffOne_degSinh h

theorem contDiffOne_degSinh {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) :=
  Padic.contDiffOne_degSinh (Padic.max_one_norm_mul_lt_of_one_le hlam ha)

/-- Pointwise $p$-adic derivative of $\cosh_\lambda(\cdot : a)$ on $\mathbb{Z}_p$ (sharp bound). -/
theorem padicDeriv_degCosh_of_max_lt {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < Padic.expRadius p)
    (x : ℤ_[p]) :
    PadicInt.padicDeriv
      (fun y : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) x =
      Padic.degLog lam a * degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a :=
  Padic.padicDeriv_degCosh h x

theorem padicDeriv_degCosh {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) (x : ℤ_[p]) :
    PadicInt.padicDeriv
      (fun y : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) x =
      Padic.degLog lam a * degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a :=
  Padic.padicDeriv_degCosh (Padic.max_one_norm_mul_lt_of_one_le hlam ha) x

/-- Pointwise $p$-adic derivative of $\sinh_\lambda(\cdot : a)$ on $\mathbb{Z}_p$ (sharp bound). -/
theorem padicDeriv_degSinh_of_max_lt {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < Padic.expRadius p)
    (x : ℤ_[p]) :
    PadicInt.padicDeriv
      (fun y : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) x =
      Padic.degLog lam a * degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a :=
  Padic.padicDeriv_degSinh h x

theorem padicDeriv_degSinh {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) (x : ℤ_[p]) :
    PadicInt.padicDeriv
      (fun y : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) x =
      Padic.degLog lam a * degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a :=
  Padic.padicDeriv_degSinh (Padic.max_one_norm_mul_lt_of_one_le hlam ha) x

theorem padicDeriv_degCosh_zero_of_max_lt {lam a : K}
    (h : max 1 ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    PadicInt.padicDeriv
      (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) 0 = 0 :=
  Padic.padicDeriv_degCosh_zero h

theorem padicDeriv_degCosh_zero {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.padicDeriv
      (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) 0 = 0 :=
  Padic.padicDeriv_degCosh_zero (Padic.max_one_norm_mul_lt_of_one_le hlam ha)

theorem padicDeriv_degSinh_zero_of_max_lt {lam a : K}
    (h : max 1 ‖lam‖ * ‖a‖ < Padic.expRadius p) :
    PadicInt.padicDeriv
      (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) 0 =
      Padic.degLog lam a :=
  Padic.padicDeriv_degSinh_zero h

theorem padicDeriv_degSinh_zero {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.padicDeriv
      (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) 0 =
      Padic.degLog lam a :=
  Padic.padicDeriv_degSinh_zero (Padic.max_one_norm_mul_lt_of_one_le hlam ha)

/-! ### 4. Classical limits as $\lambda \to 0$ -/

theorem tendsto_degCosh_zero {x a : K} (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degCosh lam x a) (𝓝 0)
      (𝓝 ((Padic.exp (x * a) + Padic.exp (-x * a)) / 2)) :=
  Padic.tendsto_degCosh_zero hxa

theorem tendsto_degSinh_zero {x a : K} (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degSinh lam x a) (𝓝 0)
      (𝓝 ((Padic.exp (x * a) - Padic.exp (-x * a)) / 2)) :=
  Padic.tendsto_degSinh_zero hxa

theorem tendsto_degTanh_zero (hp2 : p ≠ 2) {x a : K} (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degTanh lam x a) (𝓝 0)
      (𝓝 (((Padic.exp (x * a) - Padic.exp (-x * a)) / 2) /
        ((Padic.exp (x * a) + Padic.exp (-x * a)) / 2))) :=
  Padic.tendsto_degTanh_zero hp2 hxa

theorem tendsto_degCoth_zero {x a : K} (hx0 : x ≠ 0) (ha0 : a ≠ 0)
    (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degCoth lam x a) (𝓝 0)
      (𝓝 (((Padic.exp (x * a) + Padic.exp (-x * a)) / 2) /
        ((Padic.exp (x * a) - Padic.exp (-x * a)) / 2))) :=
  Padic.tendsto_degCoth_zero hx0 ha0 hxa

theorem tendsto_degCosh_nhdsWithin_zero {x a : K} (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degCosh lam x a) (𝓝[≠] 0)
      (𝓝 ((Padic.exp (x * a) + Padic.exp (-x * a)) / 2)) :=
  Padic.tendsto_degCosh_nhdsWithin_zero hxa

theorem tendsto_degSinh_nhdsWithin_zero {x a : K} (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degSinh lam x a) (𝓝[≠] 0)
      (𝓝 ((Padic.exp (x * a) - Padic.exp (-x * a)) / 2)) :=
  Padic.tendsto_degSinh_nhdsWithin_zero hxa

theorem tendsto_degTanh_nhdsWithin_zero (hp2 : p ≠ 2) {x a : K}
    (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degTanh lam x a) (𝓝[≠] 0)
      (𝓝 (((Padic.exp (x * a) - Padic.exp (-x * a)) / 2) /
        ((Padic.exp (x * a) + Padic.exp (-x * a)) / 2))) :=
  Padic.tendsto_degTanh_nhdsWithin_zero hp2 hxa

theorem tendsto_degCoth_nhdsWithin_zero {x a : K} (hx0 : x ≠ 0) (ha0 : a ≠ 0)
    (hxa : ‖x * a‖ < Padic.expRadius p) :
    Tendsto (fun lam : K ↦ degCoth lam x a) (𝓝[≠] 0)
      (𝓝 (((Padic.exp (x * a) + Padic.exp (-x * a)) / 2) /
        ((Padic.exp (x * a) - Padic.exp (-x * a)) / 2))) :=
  Padic.tendsto_degCoth_nhdsWithin_zero hx0 ha0 hxa

end Identities

end Papers.arxiv_2303_02295
