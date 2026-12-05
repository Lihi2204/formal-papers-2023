module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi B. Boppana, "A Useful Inequality for
   the Binary Entropy Function", arXiv:2301.09664, https://arxiv.org/abs/2301.09664v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# A Useful Inequality for the Binary Entropy Function

This module formalizes Ravi B. Boppana's differential-calculus proof (`arXiv:2301.09664v1`) of the
sharp one-variable binary entropy inequality

$$h(x^2) \ge \phi x h(x) \qquad (0 \le x \le 1),$$

where $h : \mathbb{R} \to \mathbb{R}$ is the natural-logarithm binary Shannon entropy
`Real.binEntropy` and $\phi = \frac{\sqrt{5} + 1}{2}$ is the golden ratio `Real.goldenRatio`. All
definitions and theorems are proved unconditionally under standard Lean axioms.

The proof analyzes the auxiliary gap function $f(x) = h(x^2) - \phi x h(x)$ extended to all of
$\mathbb{R}$ via $|x|$ and $|1 - x|$ inside the logarithms, computes its exact domains of
differentiability and its first three derivatives, expresses $f'''(x)$ as $p(x) / (x (1 - x^2)^2)$
for an explicit cubic polynomial $p$, bounds the nonnegative roots of $p$ via the intermediate
value theorem, applies Rolle's theorem three times to determine all roots of $f$ in $[0, 1]$ with
their multiplicities, establishes uniform sign on $[0, 1]$ from the double root at $\phi^{-1}$,
and determines the positive sign near $0^+$.

## Main declarations

* `Papers.arxiv_2301_09664.binEntropy_eq_ite_Icc`: correspondence between `Real.binEntropy` on
  $[0, 1]$ and the piecewise definition of $h$ on $[0, 1]$.
* `Papers.arxiv_2301_09664.binEntropy_eq_ite_abs`: correspondence between `Real.binEntropy` on
  $\mathbb{R}$ and the global absolute-value extension of $h$.
* `Papers.arxiv_2301_09664.entropyGap`: the gap function
  $f(x) = h(x^2) - \phi x h(x)$ on $\mathbb{R}$, together with `entropyGap_def`,
  `entropyGap_zero`, `entropyGap_one`, `entropyGap_inv_goldenRatio`, and `continuous_entropyGap`.
* `Papers.arxiv_2301_09664.hasDerivAt_entropyGap_zero`,
  `Papers.arxiv_2301_09664.deriv_entropyGap_zero`,
  `Papers.arxiv_2301_09664.differentiableAt_entropyGap`,
  `Papers.arxiv_2301_09664.differentiableAt_entropyGap_iff`,
  `Papers.arxiv_2301_09664.deriv_entropyGap`,
  `Papers.arxiv_2301_09664.deriv_entropyGap_inv_goldenRatio`, and
  `Papers.arxiv_2301_09664.continuousOn_deriv_entropyGap`: first-derivative theory of $f$ on
  $\mathbb{R} \smallsetminus \{-1, 1\}$.
* `Papers.arxiv_2301_09664.differentiableAt_deriv_entropyGap`,
  `Papers.arxiv_2301_09664.not_differentiableAt_deriv_entropyGap_zero`,
  `Papers.arxiv_2301_09664.differentiableAt_deriv_entropyGap_iff`,
  `Papers.arxiv_2301_09664.iteratedDeriv_two_entropyGap`, and
  `Papers.arxiv_2301_09664.deriv_two_entropyGap`: second-derivative theory of $f$ on
  $\mathbb{R} \smallsetminus \{-1, 0, 1\}$.
* `Papers.arxiv_2301_09664.cubicPoly`: the numerator cubic polynomial
  $p(x) = -\phi x^3 - 4 x^2 + 3 \phi x + 2 \phi - 4$, together with `cubicPoly_def`,
  `eval_cubicPoly`, `differentiableAt_iteratedDeriv_two_entropyGap`,
  `differentiableAt_iteratedDeriv_two_entropyGap_iff`,
  `iteratedDeriv_three_entropyGap`, `deriv_three_entropyGap`, `natDegree_cubicPoly`,
  `leadingCoeff_cubicPoly_neg`, `eval_cubicPoly_zero_neg`, `exists_neg_root_cubicPoly`,
  `card_nonneg_roots_cubicPoly_le_two`, `not_exists_three_nonneg_roots_cubicPoly`, and
  `not_exists_three_roots_iteratedDeriv_three_Ioo`.
* `Papers.arxiv_2301_09664.entropyGap_eq_zero_iff_of_mem_Icc`,
  `Papers.arxiv_2301_09664.iteratedDeriv_two_entropyGap_inv_goldenRatio_ne_zero`,
  `Papers.arxiv_2301_09664.entropyGap_nonneg_or_nonpos_on_Icc`,
  `Papers.arxiv_2301_09664.exists_pos_entropyGap_pos`,
  `Papers.arxiv_2301_09664.entropyGap_nonneg`, and
  `Papers.arxiv_2301_09664.entropyGap_pos_of_mem_Ioo_ne`: root classification via three-fold
  Rolle's theorem, exact multiplicity two at $\phi^{-1}$, positivity near $0^+$, and nonnegativity
  of $f$ on $[0, 1]$.
* `Papers.arxiv_2301_09664.goldenRatio_mul_mul_binEntropy_le_binEntropy_sq`: the main inequality
  $\phi x h(x) \le h(x^2)$ for $0 \le x \le 1$, accompanied by the strict form
  `goldenRatio_mul_mul_binEntropy_lt_binEntropy_sq`, equality characterization
  `binEntropy_sq_eq_goldenRatio_mul_mul_binEntropy_iff`, constant-optimality characterization
  `forall_Icc_mul_mul_binEntropy_le_binEntropy_sq_iff`, and explicit interior witness
  `goldenRatio_mul_half_mul_log_two_lt_binEntropy_quarter`.

## Source correspondence

All source line numbers refer to `main.tex` (`arXiv:2301.09664v1`):

* Section 1, piecewise definition of $h$ on $[0, 1]$ (`main.tex:46–55`): `binEntropy_eq_ite_Icc`.
* Section 1 & Section 2, unnumbered Lemma (`main.tex:59–66`, restated at `main.tex:104–111`):
  `goldenRatio_mul_mul_binEntropy_le_binEntropy_sq`.
* Section 2, global extension of $h$ to $\mathbb{R}$ (`main.tex:115–122`): `binEntropy_eq_ite_abs`.
* Section 2, definition of $f(x) = h(x^2) - \phi x h(x)$ (`main.tex:124–129`): `entropyGap`,
  `entropyGap_def`, and `continuous_entropyGap`.
* Section 2, domain of $f'$ on $\mathbb{R} \smallsetminus \{-1, 1\}$ (`main.tex:131`):
  `hasDerivAt_entropyGap_zero`, `deriv_entropyGap_zero`, `differentiableAt_entropyGap`,
  `differentiableAt_entropyGap_iff`, `deriv_entropyGap`, and `continuousOn_deriv_entropyGap`.
* Section 2, domain of $f''$ on $\mathbb{R} \smallsetminus \{-1, 0, 1\}$ (`main.tex:132`):
  `differentiableAt_deriv_entropyGap`, `not_differentiableAt_deriv_entropyGap_zero`,
  `differentiableAt_deriv_entropyGap_iff`, `iteratedDeriv_two_entropyGap`, and
  `deriv_two_entropyGap`.
* Section 2, domain and rational formula for $f'''$ via cubic $p$ (`main.tex:133–143`):
  `cubicPoly`, `cubicPoly_def`, `eval_cubicPoly`, `differentiableAt_iteratedDeriv_two_entropyGap`,
  `differentiableAt_iteratedDeriv_two_entropyGap_iff`, `iteratedDeriv_three_entropyGap`, and
  `deriv_three_entropyGap`.
* Section 2, negative root of $p$ and bound of at most two roots of $f'''$ in $(0, 1)$
  (`main.tex:145–148`): `natDegree_cubicPoly`, `leadingCoeff_cubicPoly_neg`,
  `eval_cubicPoly_zero_neg`, `exists_neg_root_cubicPoly`, `card_nonneg_roots_cubicPoly_le_two`,
  `not_exists_three_nonneg_roots_cubicPoly`, and `not_exists_three_roots_iteratedDeriv_three_Ioo`.
* Section 2, three-fold Rolle's theorem and the five roots of $f$ in $[0, 1]$ (`main.tex:150–157`):
  `entropyGap_zero`, `deriv_entropyGap_zero`, `entropyGap_inv_goldenRatio`,
  `deriv_entropyGap_inv_goldenRatio`, `entropyGap_one`, and `entropyGap_eq_zero_iff_of_mem_Icc`.
* Section 2, double root at $\phi^{-1}$ and uniform sign on $[0, 1]$ (`main.tex:159–160`):
  `iteratedDeriv_two_entropyGap_inv_goldenRatio_ne_zero` and `entropyGap_nonneg_or_nonpos_on_Icc`.
* Section 2, positivity for tiny positive $x$ and conclusion $f \ge 0$ on $[0, 1]$
  (`main.tex:161–163`): `exists_pos_entropyGap_pos`, `entropyGap_nonneg`,
  `entropyGap_pos_of_mem_Ioo_ne`, `goldenRatio_mul_mul_binEntropy_lt_binEntropy_sq`,
  `binEntropy_sq_eq_goldenRatio_mul_mul_binEntropy_iff`,
  `forall_Icc_mul_mul_binEntropy_le_binEntropy_sq_iff`, and
  `goldenRatio_mul_half_mul_log_two_lt_binEntropy_quarter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_09664

/-! ### Golden-ratio and binary-entropy algebraic preliminaries -/

private lemma inv_goldenRatio_pos : 0 < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma inv_goldenRatio_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma inv_goldenRatio_mem_Ioo : Real.goldenRatio⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨inv_goldenRatio_pos, inv_goldenRatio_lt_one⟩

private lemma one_sub_inv_eq_sq_inv {a : ℝ} (ha : a ≠ 0) (hsq : a ^ 2 = a + 1) :
    1 - a⁻¹ = (a⁻¹) ^ 2 := by
  field_simp [ha]
  linarith

private lemma one_sub_inv_goldenRatio : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio⁻¹) ^ 2 :=
  one_sub_inv_eq_sq_inv Real.goldenRatio_ne_zero Real.goldenRatio_sq

private lemma one_sub_sq_inv_goldenRatio : 1 - (Real.goldenRatio⁻¹) ^ 2 = Real.goldenRatio⁻¹ := by
  linarith [one_sub_inv_goldenRatio]

private lemma three_div_two_lt_goldenRatio : (3 : ℝ) / 2 < Real.goldenRatio := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

private lemma binEntropy_eq_formula (x : ℝ) :
    Real.binEntropy x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    congr_fun Real.negMulLog_def x, congr_fun Real.negMulLog_def (1 - x)]
  ring

/-- On the closed unit interval $[0, 1]$, `Real.binEntropy` agrees with the piecewise formula
$-x \log x - (1 - x) \log (1 - x)$ on $(0, 1)$ and $0$ at the endpoints $0$ and $1$. -/
theorem binEntropy_eq_ite_Icc {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.binEntropy x =
      if 0 < x ∧ x < 1 then -x * Real.log x - (1 - x) * Real.log (1 - x) else 0 := by
  split_ifs with h
  · exact binEntropy_eq_formula x
  · obtain rfl | hx₀' := hx₀.eq_or_lt
    · exact Real.binEntropy_zero
    · obtain rfl | hx₁' := hx₁.eq_or_lt
      · exact Real.binEntropy_one
      · exact False.elim (h ⟨hx₀', hx₁'⟩)

/-- Over all real numbers, `Real.binEntropy` agrees with the global extension
$-x \log |x| - (1 - x) \log |1 - x|$ away from $\{0, 1\}$ and $0$ at $0$ and $1$. -/
theorem binEntropy_eq_ite_abs (x : ℝ) :
    Real.binEntropy x =
      if x ≠ 0 ∧ x ≠ 1 then -x * Real.log |x| - (1 - x) * Real.log |1 - x| else 0 := by
  split_ifs with h
  · rw [Real.log_abs, Real.log_abs]
    exact binEntropy_eq_formula x
  · push Not at h
    by_cases hx0 : x = 0
    · rw [hx0, Real.binEntropy_zero]
    · rw [h hx0, Real.binEntropy_one]

/-! ### The entropy gap function -/

/-- The binary-entropy gap function $f(x) = h(x^2) - \phi x h(x)$ defined for all
$x \in \mathbb{R}$, where $h$ is `Real.binEntropy` and $\phi$ is `Real.goldenRatio`. -/
noncomputable def entropyGap (x : ℝ) : ℝ :=
  Real.binEntropy (x ^ 2) - Real.goldenRatio * x * Real.binEntropy x

/-- Unfolding identity for `entropyGap`. -/
theorem entropyGap_def (x : ℝ) :
    entropyGap x = Real.binEntropy (x ^ 2) - Real.goldenRatio * x * Real.binEntropy x := by
  rfl

/-- The gap function vanishes at $0$. -/
@[simp]
theorem entropyGap_zero : entropyGap 0 = 0 := by
  simp [entropyGap_def]

/-- The gap function vanishes at $1$. -/
@[simp]
theorem entropyGap_one : entropyGap 1 = 0 := by
  simp [entropyGap_def]

-- Kept untagged because `Real.goldenRatio` is an `abbrev` for `(1 + √5) / 2`, so `inv_div`
-- simplifies `Real.goldenRatio⁻¹` under `simpNF`.
/-- The gap function vanishes at the reciprocal golden ratio $\phi^{-1}$. -/
theorem entropyGap_inv_goldenRatio : entropyGap Real.goldenRatio⁻¹ = 0 := by
  rw [entropyGap_def, ← one_sub_inv_goldenRatio, Real.binEntropy_one_sub,
    mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_mul, sub_self]

/-- The gap function `entropyGap` is continuous on all of $\mathbb{R}$. -/
theorem continuous_entropyGap : Continuous entropyGap := by
  rw [funext entropyGap_def]
  fun_prop

private lemma entropyGap_eq_negMulLog_decomp (x : ℝ) :
    entropyGap x =
      (Real.goldenRatio - 2) * (x ^ 2 * Real.log x) +
        Real.negMulLog (1 - x ^ 2) -
        Real.goldenRatio * x * Real.negMulLog (1 - x) := by
  rw [entropyGap_def, binEntropy_eq_formula (x ^ 2), binEntropy_eq_formula x,
    congr_fun Real.negMulLog_def (1 - x ^ 2), congr_fun Real.negMulLog_def (1 - x),
    Real.log_pow x 2]
  ring

private lemma entropyGap_eq_factored_negMulLog (x : ℝ) :
    entropyGap x =
      Real.negMulLog (x ^ 2) + (1 + x) * Real.negMulLog (1 - x) +
        (1 - x) * Real.negMulLog (1 + x) -
        Real.goldenRatio * x * (Real.negMulLog x + Real.negMulLog (1 - x)) := by
  have h1x2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [entropyGap_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (x ^ 2),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub x, h1x2, Real.negMulLog_mul]
  ring

/-! ### First derivative and exact differentiability domain -/

private lemma hasDerivAt_sq_mul_log_zero : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.log x) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Filter.Tendsto (fun t : ℝ ↦ t * Real.log t) (nhds 0) (nhds (0 * Real.log 0)) :=
    Real.continuous_mul_log.continuousAt
  rw [zero_mul] at hcont
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [zero_add, zero_pow (by positivity : 2 ≠ 0), zero_mul, sub_zero, smul_eq_mul]
  field_simp [ht]

/-- The gap function `entropyGap` has derivative $0$ at $x = 0$. -/
theorem hasDerivAt_entropyGap_zero : HasDerivAt entropyGap 0 0 := by
  rw [funext entropyGap_eq_negMulLog_decomp]
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.goldenRatio - 2) * (x ^ 2 * Real.log x))
      ((Real.goldenRatio - 2) * 0) 0 :=
    hasDerivAt_sq_mul_log_zero.const_mul (Real.goldenRatio - 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.negMulLog (1 - x ^ 2))
      ((-Real.log (1 - (0 : ℝ) ^ 2) - 1) * (-(2 * (0 : ℝ)))) 0 := by
    have h_inner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * (0 : ℝ))) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
    exact HasDerivAt.comp (h₂ := Real.negMulLog) (h := fun x : ℝ ↦ 1 - x ^ 2) 0
      (Real.hasDerivAt_negMulLog (by norm_num : (1 : ℝ) - 0 ^ 2 ≠ 0)) h_inner
  have h_lin : HasDerivAt (fun x : ℝ ↦ Real.goldenRatio * x) Real.goldenRatio 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.goldenRatio
  have h_nml : HasDerivAt (fun x : ℝ ↦ Real.negMulLog (1 - x))
      ((-Real.log (1 - 0) - 1) * (-1)) 0 := by
    have h_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    exact HasDerivAt.comp (h₂ := Real.negMulLog) (h := fun x : ℝ ↦ 1 - x) 0
      (Real.hasDerivAt_negMulLog (by norm_num : (1 : ℝ) - 0 ≠ 0)) h_sub
  have h3 := h_lin.mul h_nml
  convert (h1.add h2).sub h3 using 1
  simp

/-- The derivative of `entropyGap` at $0$ vanishes. -/
@[simp]
theorem deriv_entropyGap_zero : deriv entropyGap 0 = 0 :=
  hasDerivAt_entropyGap_zero.deriv

private lemma one_sub_sq_ne_zero {x : ℝ} (hx_neg1 : x ≠ -1) (hx1 : x ≠ 1) : 1 - x ^ 2 ≠ 0 := by
  intro h
  have hsq : x ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact hx1 rfl
  · exact hx_neg1 rfl

private lemma hasDerivAt_entropyGap_of_ne {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt entropyGap
      (2 * x * Real.log (1 - x ^ 2) + (2 * Real.goldenRatio - 4) * x * Real.log x +
        Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x)) x := by
  have h1x2 : 1 - x ^ 2 ≠ 0 := one_sub_sq_ne_zero hx_neg1 hx1
  have hsq_ne0 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hsq_ne1 : x ^ 2 ≠ 1 := fun h ↦ h1x2 (by linarith)
  have h_pow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have h_bin_sq : HasDerivAt (fun y : ℝ ↦ Real.binEntropy (y ^ 2))
      ((Real.log (1 - x ^ 2) - Real.log (x ^ 2)) * (2 * x)) x :=
    HasDerivAt.comp (h₂ := Real.binEntropy) (h := fun y : ℝ ↦ y ^ 2) x
      (Real.hasDerivAt_binEntropy hsq_ne0 hsq_ne1) h_pow
  have h_lin : HasDerivAt (fun y : ℝ ↦ Real.goldenRatio * y) Real.goldenRatio x := by
    simpa using (hasDerivAt_id x).const_mul Real.goldenRatio
  have h_prod := h_lin.mul (Real.hasDerivAt_binEntropy hx0 hx1)
  rw [funext entropyGap_def]
  convert h_bin_sq.sub h_prod using 1
  rw [binEntropy_eq_formula x, Real.log_pow x 2]
  ring

/-- The gap function `entropyGap` is differentiable at every real number $x \notin \{-1, 1\}$. -/
theorem differentiableAt_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx1 : x ≠ 1) :
    DifferentiableAt ℝ entropyGap x := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact hasDerivAt_entropyGap_zero.differentiableAt
  · exact (hasDerivAt_entropyGap_of_ne hx_neg1 hx0 hx1).differentiableAt

private lemma not_differentiableAt_entropyGap_neg_one : ¬ DifferentiableAt ℝ entropyGap (-1) := by
  intro h
  have h_smooth : DifferentiableAt ℝ
      (fun x : ℝ ↦ Real.negMulLog (x ^ 2) + (1 + x) * Real.negMulLog (1 - x) -
        Real.goldenRatio * x * (Real.negMulLog x + Real.negMulLog (1 - x))) (-1) := by
    fun_prop (disch := norm_num)
  have h_rem : DifferentiableAt ℝ (fun x : ℝ ↦ (1 - x) * Real.negMulLog (1 + x)) (-1) := by
    have h_sub := h.sub h_smooth
    refine h_sub.congr_of_eventuallyEq ?_
    filter_upwards with x
    simp only [Pi.sub_apply, entropyGap_eq_factored_negMulLog x]
    ring
  have h_div : DifferentiableAt ℝ (fun x : ℝ ↦ Real.negMulLog (1 + x)) (-1) := by
    have h_q := h_rem.div (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ 1 - x) (-1))
      (by norm_num : (1 : ℝ) - (-1) ≠ 0)
    refine h_q.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℝ) ≠ 1)] with x hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    exact (mul_div_cancel_left₀ (Real.negMulLog (1 + x)) h1x).symm
  have h_zero : DifferentiableAt ℝ Real.negMulLog 0 := by
    have h_comp : DifferentiableAt ℝ (fun y : ℝ ↦ Real.negMulLog (1 + (y - 1))) 0 :=
      DifferentiableAt.comp (x := 0) (g := fun x : ℝ ↦ Real.negMulLog (1 + x))
        (f := fun y : ℝ ↦ y - 1) (by simpa using h_div) (by fun_prop)
    simpa using h_comp
  exact (Real.differentiableAt_negMulLog_iff.mp h_zero) rfl

private lemma not_differentiableAt_entropyGap_one : ¬ DifferentiableAt ℝ entropyGap 1 := by
  intro h
  have h_smooth : DifferentiableAt ℝ
      (fun x : ℝ ↦ Real.negMulLog (x ^ 2) + (1 - x) * Real.negMulLog (1 + x) -
        Real.goldenRatio * x * Real.negMulLog x) 1 := by
    fun_prop (disch := norm_num)
  have h_rem : DifferentiableAt ℝ
      (fun x : ℝ ↦ (1 + x - Real.goldenRatio * x) * Real.negMulLog (1 - x)) 1 := by
    have h_sub := h.sub h_smooth
    refine h_sub.congr_of_eventuallyEq ?_
    filter_upwards with x
    simp only [Pi.sub_apply, entropyGap_eq_factored_negMulLog x]
    ring
  have h_coeff : (1 : ℝ) + 1 - Real.goldenRatio * 1 ≠ 0 := by
    linarith [Real.goldenRatio_lt_two]
  have h_div : DifferentiableAt ℝ (fun x : ℝ ↦ Real.negMulLog (1 - x)) 1 := by
    have h_q := h_rem.div
      (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ 1 + x - Real.goldenRatio * x) 1) h_coeff
    refine h_q.congr_of_eventuallyEq ?_
    have h_cont : ContinuousAt (fun x : ℝ ↦ 1 + x - Real.goldenRatio * x) 1 := by fun_prop
    filter_upwards [h_cont.eventually_ne h_coeff] with x hx
    exact (mul_div_cancel_left₀ (Real.negMulLog (1 - x)) hx).symm
  have h_zero : DifferentiableAt ℝ Real.negMulLog 0 := by
    have h_comp : DifferentiableAt ℝ (fun y : ℝ ↦ Real.negMulLog (1 - (1 - y))) 0 :=
      DifferentiableAt.comp (x := 0) (g := fun x : ℝ ↦ Real.negMulLog (1 - x))
        (f := fun y : ℝ ↦ 1 - y) (by simpa using h_div) (by fun_prop)
    simpa using h_comp
  exact (Real.differentiableAt_negMulLog_iff.mp h_zero) rfl

/-- Exact domain of differentiability of `entropyGap`: it is differentiable at $x \in \mathbb{R}$
if and only if $x \ne -1$ and $x \ne 1$. -/
theorem differentiableAt_entropyGap_iff {x : ℝ} :
    DifferentiableAt ℝ entropyGap x ↔ x ≠ -1 ∧ x ≠ 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx_neg1, hx1⟩ ↦ differentiableAt_entropyGap hx_neg1 hx1⟩
  · rintro rfl
    exact not_differentiableAt_entropyGap_neg_one h
  · rintro rfl
    exact not_differentiableAt_entropyGap_one h

/-- Explicit formula for the first derivative of `entropyGap` at any $x \notin \{-1, 0, 1\}$. -/
theorem deriv_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    deriv entropyGap x =
      2 * x * Real.log (1 - x ^ 2) + (2 * Real.goldenRatio - 4) * x * Real.log x +
        Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x) :=
  (hasDerivAt_entropyGap_of_ne hx_neg1 hx0 hx1).deriv

private lemma deriv_entropyGap_of_ne_pm_one {x : ℝ} (hx_neg1 : x ≠ -1) (hx1 : x ≠ 1) :
    deriv entropyGap x =
      2 * x * Real.log (1 - x ^ 2) + (2 * Real.goldenRatio - 4) * x * Real.log x +
        Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · exact deriv_entropyGap hx_neg1 hx0 hx1

private lemma coeff_inv_goldenRatio_eq_zero {a : ℝ} (ha : a ≠ 0) (hsq : a ^ 2 = a + 1) :
    2 * a⁻¹ + (2 * a - 4) * a⁻¹ + a * (1 - 2 * a⁻¹) * 2 = 0 := by
  field_simp [ha]
  linarith

/-- The first derivative of `entropyGap` vanishes at $\phi^{-1}$, so $\phi^{-1}$ is at least a
double root of `entropyGap`. -/
theorem deriv_entropyGap_inv_goldenRatio : deriv entropyGap Real.goldenRatio⁻¹ = 0 := by
  have hpos : 0 < Real.goldenRatio⁻¹ := inv_goldenRatio_pos
  have hlt1 : Real.goldenRatio⁻¹ < 1 := inv_goldenRatio_lt_one
  rw [deriv_entropyGap (by linarith) hpos.ne' hlt1.ne,
    one_sub_sq_inv_goldenRatio, one_sub_inv_goldenRatio, Real.log_pow _ 2]
  push_cast
  have hcoeff := coeff_inv_goldenRatio_eq_zero Real.goldenRatio_ne_zero Real.goldenRatio_sq
  linear_combination Real.log Real.goldenRatio⁻¹ * hcoeff

/-- The first derivative `deriv entropyGap` is continuous on the open interval $(-1, 1)$. -/
theorem continuousOn_deriv_entropyGap : ContinuousOn (deriv entropyGap) (Set.Ioo (-1) 1) := by
  have h_cont : ContinuousOn
      (fun x : ℝ ↦ 2 * x * Real.log (1 - x ^ 2) +
        (2 * Real.goldenRatio - 4) * (x * Real.log x) +
        Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x))
      (Set.Ioo (-1) 1) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · refine (continuousOn_const.mul continuousOn_id).mul ?_
      exact ContinuousOn.log (continuousOn_const.sub (continuousOn_id.pow 2))
        fun x hx ↦ one_sub_sq_ne_zero hx.1.ne' hx.2.ne
    · exact continuousOn_const.mul Real.continuous_mul_log.continuousOn
    · refine (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.mul continuousOn_id))).mul ?_
      exact ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ sub_ne_zero.mpr hx.2.ne'
  refine h_cont.congr fun x hx ↦ ?_
  rw [deriv_entropyGap_of_ne_pm_one hx.1.ne' hx.2.ne]
  ring

/-! ### Second derivative of the gap function -/

private lemma hasDerivAt_deriv_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (deriv entropyGap)
      (2 * Real.log (1 - x ^ 2) - 4 * x ^ 2 / (1 - x ^ 2) +
        (2 * Real.goldenRatio - 4) * Real.log x + (2 * Real.goldenRatio - 4) -
        2 * Real.goldenRatio * Real.log (1 - x) -
        Real.goldenRatio * (1 - 2 * x) / (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1x2 : 1 - x ^ 2 ≠ 0 := one_sub_sq_ne_zero hx_neg1 hx1
  have h_term1 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.log (1 - y ^ 2))
      (2 * Real.log (1 - x ^ 2) + 2 * x * (-(2 * x) / (1 - x ^ 2))) x := by
    have h_lin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y ^ 2)) (-(2 * x) / (1 - x ^ 2)) x := by
      have h_sub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub 1
      exact h_sub.log h1x2
    exact h_lin.mul h_log
  have h_term2 : HasDerivAt (fun y : ℝ ↦ (2 * Real.goldenRatio - 4) * (y * Real.log y))
      ((2 * Real.goldenRatio - 4) * (Real.log x + 1)) x :=
    (Real.hasDerivAt_mul_log hx0).const_mul (2 * Real.goldenRatio - 4)
  have h_term3 : HasDerivAt (fun y : ℝ ↦ Real.goldenRatio * (1 - 2 * y) * Real.log (1 - y))
      ((-2 * Real.goldenRatio) * Real.log (1 - x) +
        Real.goldenRatio * (1 - 2 * x) * ((-1) / (1 - x))) x := by
    have h_lin : HasDerivAt (fun y : ℝ ↦ Real.goldenRatio * (1 - 2 * y))
        (-2 * Real.goldenRatio) x := by
      have h_u : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
      convert h_u.const_mul Real.goldenRatio using 1
      ring
    have h_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1) / (1 - x)) x := by
      have h_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      exact h_sub.log h1x
    exact h_lin.mul h_log
  have h_sum := (h_term1.add h_term2).add h_term3
  have h_eq : deriv entropyGap =ᶠ[nhds x]
      (fun y : ℝ ↦ 2 * y * Real.log (1 - y ^ 2) +
        (2 * Real.goldenRatio - 4) * (y * Real.log y) +
        Real.goldenRatio * (1 - 2 * y) * Real.log (1 - y)) := by
    filter_upwards [eventually_ne_nhds hx_neg1, eventually_ne_nhds hx0, eventually_ne_nhds hx1]
      with y hy_neg1 hy0 hy1
    rw [deriv_entropyGap hy_neg1 hy0 hy1]
    ring
  refine (h_sum.congr_of_eventuallyEq h_eq).congr_deriv ?_
  ring

/-- The first derivative `deriv entropyGap` is differentiable at every $x \notin \{-1, 0, 1\}$. -/
theorem differentiableAt_deriv_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    DifferentiableAt ℝ (deriv entropyGap) x :=
  (hasDerivAt_deriv_entropyGap hx_neg1 hx0 hx1).differentiableAt

/-- The first derivative `deriv entropyGap` is not differentiable at $x = 0$ due to the
logarithmic term $(2 \phi - 4) x \log x$, so the second derivative is undefined at $0$. -/
theorem not_differentiableAt_deriv_entropyGap_zero :
    ¬ DifferentiableAt ℝ (deriv entropyGap) 0 := by
  intro h
  have h_smooth : DifferentiableAt ℝ
      (fun x : ℝ ↦ 2 * x * Real.log (1 - x ^ 2) +
        Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x)) 0 := by
    fun_prop (disch := norm_num)
  have h_rem : DifferentiableAt ℝ
      (fun x : ℝ ↦ -(2 * Real.goldenRatio - 4) * Real.negMulLog x) 0 := by
    refine (h.sub h_smooth).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with x hx
    simp only [Pi.sub_apply, deriv_entropyGap_of_ne_pm_one hx.1.ne' hx.2.ne,
      congr_fun Real.negMulLog_def x]
    ring
  have h_coeff : -(2 * Real.goldenRatio - 4) ≠ 0 := by
    linarith [Real.goldenRatio_lt_two]
  have h_nml : DifferentiableAt ℝ Real.negMulLog 0 := by
    have h_mul := h_rem.const_mul (-(2 * Real.goldenRatio - 4))⁻¹
    refine h_mul.congr_of_eventuallyEq ?_
    filter_upwards with x
    exact (inv_mul_cancel_left₀ h_coeff (Real.negMulLog x)).symm
  exact (Real.differentiableAt_negMulLog_iff.mp h_nml) rfl

private lemma not_differentiableAt_deriv_entropyGap_neg_one :
    ¬ DifferentiableAt ℝ (deriv entropyGap) (-1) := by
  intro h
  have h_lim : Filter.Tendsto (deriv entropyGap) (nhdsWithin (-1) {-1}ᶜ)
      (nhds (deriv entropyGap (-1))) := h.continuousAt.continuousWithinAt (s := {-1}ᶜ)
  have h_aux_lim : Filter.Tendsto
      (fun x : ℝ ↦ (2 * Real.goldenRatio - 4) * x * Real.log x +
        Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x))
      (nhdsWithin (-1) {-1}ᶜ)
      (nhds ((2 * Real.goldenRatio - 4) * (-1) * Real.log (-1) +
        Real.goldenRatio * (1 - 2 * (-1)) * Real.log (1 - (-1)))) := by
    have h_c : ContinuousAt
        (fun x : ℝ ↦ (2 * Real.goldenRatio - 4) * x * Real.log x +
          Real.goldenRatio * (1 - 2 * x) * Real.log (1 - x)) (-1) := by
      fun_prop (disch := norm_num)
    exact h_c.continuousWithinAt (s := {-1}ᶜ)
  have h_term1_lim : Filter.Tendsto (fun x : ℝ ↦ 2 * x * Real.log (1 - x ^ 2))
      (nhdsWithin (-1) {-1}ᶜ)
      (nhds (deriv entropyGap (-1) -
        ((2 * Real.goldenRatio - 4) * (-1) * Real.log (-1) +
          Real.goldenRatio * (1 - 2 * (-1)) * Real.log (1 - (-1))))) := by
    refine (h_lim.sub h_aux_lim).congr' ?_
    filter_upwards [inter_mem_nhdsWithin {-1}ᶜ
      (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 1))] with x hx
    simp only [deriv_entropyGap_of_ne_pm_one hx.1 hx.2.2.ne]
    ring
  have h_sq_tendsto : Filter.Tendsto (fun x : ℝ ↦ 1 - x ^ 2)
      (nhdsWithin (-1) {-1}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x ^ 2) (-1) := by fun_prop
      exact (hc.continuousWithinAt (s := {-1}ᶜ)).trans_eq (by norm_num)
    · filter_upwards [inter_mem_nhdsWithin {-1}ᶜ
        (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 1))] with x hx
      exact one_sub_sq_ne_zero hx.1 hx.2.2.ne
  have h_log_bot : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - x ^ 2))
      (nhdsWithin (-1) {-1}ᶜ) Filter.atBot :=
    Real.tendsto_log_nhdsNE_zero.comp h_sq_tendsto
  have h_2x_lim : Filter.Tendsto (fun x : ℝ ↦ 2 * x)
      (nhdsWithin (-1) {-1}ᶜ) (nhds (-2)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 2 * x) (-1) := by fun_prop
    exact (hc.continuousWithinAt (s := {-1}ᶜ)).trans_eq (by norm_num)
  have h_top : Filter.Tendsto (fun x : ℝ ↦ 2 * x * Real.log (1 - x ^ 2))
      (nhdsWithin (-1) {-1}ᶜ) Filter.atTop :=
    Filter.Tendsto.neg_mul_atBot (by norm_num : (-2 : ℝ) < 0) h_2x_lim h_log_bot
  exact not_tendsto_nhds_of_tendsto_atTop h_top _ h_term1_lim

private lemma not_differentiableAt_deriv_entropyGap_one :
    ¬ DifferentiableAt ℝ (deriv entropyGap) 1 := by
  intro h
  have h_lim : Filter.Tendsto (deriv entropyGap) (nhdsWithin 1 {1}ᶜ)
      (nhds (deriv entropyGap 1)) := h.continuousAt.continuousWithinAt (s := {1}ᶜ)
  have h_aux_lim : Filter.Tendsto
      (fun x : ℝ ↦ 2 * x * Real.log (1 + x) + (2 * Real.goldenRatio - 4) * x * Real.log x)
      (nhdsWithin 1 {1}ᶜ)
      (nhds (2 * 1 * Real.log (1 + 1) + (2 * Real.goldenRatio - 4) * 1 * Real.log 1)) := by
    have h_c : ContinuousAt
        (fun x : ℝ ↦ 2 * x * Real.log (1 + x) + (2 * Real.goldenRatio - 4) * x * Real.log x) 1 := by
      fun_prop (disch := norm_num)
    exact h_c.continuousWithinAt (s := {1}ᶜ)
  have h_sing_lim : Filter.Tendsto
      (fun x : ℝ ↦ (2 * x + Real.goldenRatio * (1 - 2 * x)) * Real.log (1 - x))
      (nhdsWithin 1 {1}ᶜ)
      (nhds (deriv entropyGap 1 -
        (2 * 1 * Real.log (1 + 1) + (2 * Real.goldenRatio - 4) * 1 * Real.log 1))) := by
    refine (h_lim.sub h_aux_lim).congr' ?_
    filter_upwards [inter_mem_nhdsWithin {1}ᶜ
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with x hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx.1)
    have h1px : 1 + x ≠ 0 := by linarith [hx.2.1]
    have h_fac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    simp only [deriv_entropyGap_of_ne_pm_one (by linarith [hx.2.1]) hx.1,
      h_fac, Real.log_mul h1x h1px]
    ring
  have h_1x_tendsto : Filter.Tendsto (fun x : ℝ ↦ 1 - x)
      (nhdsWithin 1 {1}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := by fun_prop
      exact (hc.continuousWithinAt (s := {1}ᶜ)).trans_eq (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 1)
      exact sub_ne_zero.mpr hx.symm
  have h_log_bot : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - x))
      (nhdsWithin 1 {1}ᶜ) Filter.atBot :=
    Real.tendsto_log_nhdsNE_zero.comp h_1x_tendsto
  have h_coeff_lim : Filter.Tendsto
      (fun x : ℝ ↦ 2 * x + Real.goldenRatio * (1 - 2 * x))
      (nhdsWithin 1 {1}ᶜ) (nhds (2 - Real.goldenRatio)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 2 * x + Real.goldenRatio * (1 - 2 * x)) 1 := by fun_prop
    exact (hc.continuousWithinAt (s := {1}ᶜ)).trans_eq (by congr 1; ring)
  have h_bot : Filter.Tendsto
      (fun x : ℝ ↦ (2 * x + Real.goldenRatio * (1 - 2 * x)) * Real.log (1 - x))
      (nhdsWithin 1 {1}ᶜ) Filter.atBot :=
    Filter.Tendsto.pos_mul_atBot (sub_pos.mpr Real.goldenRatio_lt_two) h_coeff_lim h_log_bot
  exact not_tendsto_nhds_of_tendsto_atBot h_bot _ h_sing_lim

/-- Exact domain of differentiability of `deriv entropyGap`: the second derivative is defined at
$x \in \mathbb{R}$ if and only if $x \notin \{-1, 0, 1\}$. -/
theorem differentiableAt_deriv_entropyGap_iff {x : ℝ} :
    DifferentiableAt ℝ (deriv entropyGap) x ↔ x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩,
    fun ⟨hx_neg1, hx0, hx1⟩ ↦ differentiableAt_deriv_entropyGap hx_neg1 hx0 hx1⟩
  · rintro rfl
    exact not_differentiableAt_deriv_entropyGap_neg_one h
  · rintro rfl
    exact not_differentiableAt_deriv_entropyGap_zero h
  · rintro rfl
    exact not_differentiableAt_deriv_entropyGap_one h

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Explicit formula for `iteratedDeriv 2 entropyGap` at any $x \notin \{-1, 0, 1\}$. -/
theorem iteratedDeriv_two_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    iteratedDeriv 2 entropyGap x =
      2 * Real.log (1 - x ^ 2) - 4 * x ^ 2 / (1 - x ^ 2) +
        (2 * Real.goldenRatio - 4) * Real.log x + (2 * Real.goldenRatio - 4) -
        2 * Real.goldenRatio * Real.log (1 - x) -
        Real.goldenRatio * (1 - 2 * x) / (1 - x) := by
  rw [iteratedDeriv_two_eq_deriv_deriv]
  exact (hasDerivAt_deriv_entropyGap hx_neg1 hx0 hx1).deriv

/-- Explicit formula for `deriv^[2] entropyGap` at any $x \notin \{-1, 0, 1\}$. -/
theorem deriv_two_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    deriv^[2] entropyGap x =
      2 * Real.log (1 - x ^ 2) - 4 * x ^ 2 / (1 - x ^ 2) +
        (2 * Real.goldenRatio - 4) * Real.log x + (2 * Real.goldenRatio - 4) -
        2 * Real.goldenRatio * Real.log (1 - x) -
        Real.goldenRatio * (1 - 2 * x) / (1 - x) := by
  rw [← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_two_entropyGap hx_neg1 hx0 hx1

/-! ### The numerator cubic polynomial and third derivative -/

/-- The cubic polynomial $p(x) = -\phi x^3 - 4 x^2 + 3 \phi x + 2 \phi - 4$ appearing in the
numerator of the third derivative of `entropyGap`. -/
noncomputable def cubicPoly : Polynomial ℝ :=
  Polynomial.C (-Real.goldenRatio) * Polynomial.X ^ 3 +
    Polynomial.C (-4) * Polynomial.X ^ 2 +
    Polynomial.C (3 * Real.goldenRatio) * Polynomial.X +
    Polynomial.C (2 * Real.goldenRatio - 4)

/-- Unfolding identity for `cubicPoly`. -/
theorem cubicPoly_def :
    cubicPoly =
      Polynomial.C (-Real.goldenRatio) * Polynomial.X ^ 3 +
        Polynomial.C (-4) * Polynomial.X ^ 2 +
        Polynomial.C (3 * Real.goldenRatio) * Polynomial.X +
        Polynomial.C (2 * Real.goldenRatio - 4) := by
  rfl

/-- Evaluation formula for `cubicPoly` at any $x \in \mathbb{R}$. -/
@[simp]
theorem eval_cubicPoly (x : ℝ) :
    cubicPoly.eval x =
      -Real.goldenRatio * x ^ 3 - 4 * x ^ 2 + 3 * Real.goldenRatio * x +
        2 * Real.goldenRatio - 4 := by
  simp [cubicPoly_def]
  ring

private lemma hasDerivAt_iteratedDeriv_two_entropyGap {x : ℝ}
    (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (iteratedDeriv 2 entropyGap) (cubicPoly.eval x / (x * (1 - x ^ 2) ^ 2)) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1x2 : 1 - x ^ 2 ≠ 0 := one_sub_sq_ne_zero hx_neg1 hx1
  have h_sub_sq : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have h_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log (1 - y ^ 2)) (2 * (-(2 * x) / (1 - x ^ 2))) x :=
    (h_sub_sq.log h1x2).const_mul 2
  have h2 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2 / (1 - y ^ 2))
      ((8 * x * (1 - x ^ 2) - 4 * x ^ 2 * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
    have h_num : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (8 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul 4 using 1
      ring
    exact h_num.div h_sub_sq h1x2
  have h3 : HasDerivAt
      (fun y : ℝ ↦ (2 * Real.goldenRatio - 4) * Real.log y + (2 * Real.goldenRatio - 4))
      ((2 * Real.goldenRatio - 4) * x⁻¹) x := by
    simpa using ((Real.hasDerivAt_log hx0).const_mul (2 * Real.goldenRatio - 4)).add_const
      (2 * Real.goldenRatio - 4)
  have h4 : HasDerivAt (fun y : ℝ ↦ 2 * Real.goldenRatio * Real.log (1 - y))
      (2 * Real.goldenRatio * ((-1) / (1 - x))) x :=
    (h_sub.log h1x).const_mul (2 * Real.goldenRatio)
  have h5 : HasDerivAt (fun y : ℝ ↦ Real.goldenRatio * (1 - 2 * y) / (1 - y))
      ((-2 * Real.goldenRatio * (1 - x) - Real.goldenRatio * (1 - 2 * x) * (-1)) /
        (1 - x) ^ 2) x := by
    have h_num : HasDerivAt (fun y : ℝ ↦ Real.goldenRatio * (1 - 2 * y))
        (-2 * Real.goldenRatio) x := by
      have h_u : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
      convert h_u.const_mul Real.goldenRatio using 1
      ring
    exact h_num.div h_sub h1x
  have h_comb := (((h1.sub h2).add h3).sub h4).sub h5
  have h_eq : iteratedDeriv 2 entropyGap =ᶠ[nhds x]
      (fun y : ℝ ↦ 2 * Real.log (1 - y ^ 2) - 4 * y ^ 2 / (1 - y ^ 2) +
        ((2 * Real.goldenRatio - 4) * Real.log y + (2 * Real.goldenRatio - 4)) -
        2 * Real.goldenRatio * Real.log (1 - y) -
        Real.goldenRatio * (1 - 2 * y) / (1 - y)) := by
    filter_upwards [eventually_ne_nhds hx_neg1, eventually_ne_nhds hx0, eventually_ne_nhds hx1]
      with y hy_neg1 hy0 hy1
    rw [iteratedDeriv_two_entropyGap hy_neg1 hy0 hy1]
    ring
  refine (h_comb.congr_of_eventuallyEq h_eq).congr_deriv ?_
  have h1px : 1 + x ≠ 0 := by intro h; exact hx_neg1 (by linarith)
  have h_fac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [eval_cubicPoly, h_fac]
  field_simp [hx0, h1x, h1px]
  ring

/-- The second derivative `iteratedDeriv 2 entropyGap` is differentiable at every
$x \notin \{-1, 0, 1\}$. -/
theorem differentiableAt_iteratedDeriv_two_entropyGap {x : ℝ}
    (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    DifferentiableAt ℝ (iteratedDeriv 2 entropyGap) x :=
  (hasDerivAt_iteratedDeriv_two_entropyGap hx_neg1 hx0 hx1).differentiableAt

private lemma not_differentiableAt_iteratedDeriv_two_entropyGap_neg_one :
    ¬ DifferentiableAt ℝ (iteratedDeriv 2 entropyGap) (-1) := by
  intro h
  have h_zero : Filter.Tendsto (fun x : ℝ ↦ (1 - x ^ 2) * iteratedDeriv 2 entropyGap x)
      (nhdsWithin (-1) {-1}ᶜ) (nhds 0) := by
    have h_mul : ContinuousAt (fun x : ℝ ↦ (1 - x ^ 2) * iteratedDeriv 2 entropyGap x) (-1) :=
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 - x ^ 2) (-1)).mul h.continuousAt
    exact (h_mul.continuousWithinAt (s := {-1}ᶜ)).trans_eq (by norm_num)
  have h_nonzero : Filter.Tendsto (fun x : ℝ ↦ (1 - x ^ 2) * iteratedDeriv 2 entropyGap x)
      (nhdsWithin (-1) {-1}ᶜ) (nhds (-4)) := by
    have h_expr : ContinuousAt
        (fun x : ℝ ↦ -2 * Real.negMulLog (1 - x ^ 2) - 4 * x ^ 2 +
          (1 - x ^ 2) *
            ((2 * Real.goldenRatio - 4) * Real.log x + (2 * Real.goldenRatio - 4) -
              2 * Real.goldenRatio * Real.log (1 - x) -
              Real.goldenRatio * (1 - 2 * x) / (1 - x))) (-1) := by
      fun_prop (disch := norm_num)
    have hcw : Filter.Tendsto
        (fun x : ℝ ↦ -2 * Real.negMulLog (1 - x ^ 2) - 4 * x ^ 2 +
          (1 - x ^ 2) *
            ((2 * Real.goldenRatio - 4) * Real.log x + (2 * Real.goldenRatio - 4) -
              2 * Real.goldenRatio * Real.log (1 - x) -
              Real.goldenRatio * (1 - 2 * x) / (1 - x)))
        (nhdsWithin (-1) {-1}ᶜ) (nhds (-4)) :=
      (h_expr.continuousWithinAt (s := {-1}ᶜ)).trans_eq (by simp)
    refine hcw.congr' ?_
    filter_upwards [inter_mem_nhdsWithin {-1}ᶜ
      (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0))] with x hx
    have h1x2 : 1 - x ^ 2 ≠ 0 := one_sub_sq_ne_zero hx.1 (by linarith [hx.2.2])
    rw [iteratedDeriv_two_entropyGap hx.1 hx.2.2.ne (by linarith [hx.2.2]),
      congr_fun Real.negMulLog_def (1 - x ^ 2)]
    field_simp [h1x2]
    ring
  exact absurd (tendsto_nhds_unique h_zero h_nonzero) (by norm_num)

private lemma not_differentiableAt_iteratedDeriv_two_entropyGap_zero :
    ¬ DifferentiableAt ℝ (iteratedDeriv 2 entropyGap) 0 := by
  intro h
  have h_lim : Filter.Tendsto (iteratedDeriv 2 entropyGap) (nhdsWithin 0 {0}ᶜ)
      (nhds (iteratedDeriv 2 entropyGap 0)) := h.continuousAt.continuousWithinAt (s := {0}ᶜ)
  have h_aux_lim : Filter.Tendsto
      (fun x : ℝ ↦ 2 * Real.log (1 - x ^ 2) - 4 * x ^ 2 / (1 - x ^ 2) +
        (2 * Real.goldenRatio - 4) - 2 * Real.goldenRatio * Real.log (1 - x) -
        Real.goldenRatio * (1 - 2 * x) / (1 - x))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (2 * Real.log (1 - 0 ^ 2) - 4 * 0 ^ 2 / (1 - 0 ^ 2) +
        (2 * Real.goldenRatio - 4) - 2 * Real.goldenRatio * Real.log (1 - 0) -
        Real.goldenRatio * (1 - 2 * 0) / (1 - 0))) := by
    have hc : ContinuousAt
        (fun x : ℝ ↦ 2 * Real.log (1 - x ^ 2) - 4 * x ^ 2 / (1 - x ^ 2) +
          (2 * Real.goldenRatio - 4) - 2 * Real.goldenRatio * Real.log (1 - x) -
          Real.goldenRatio * (1 - 2 * x) / (1 - x)) 0 := by
      fun_prop (disch := norm_num)
    exact hc.continuousWithinAt (s := {0}ᶜ)
  have h_sing_lim : Filter.Tendsto (fun x : ℝ ↦ (2 * Real.goldenRatio - 4) * Real.log x)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (iteratedDeriv 2 entropyGap 0 -
        (2 * Real.log (1 - 0 ^ 2) - 4 * 0 ^ 2 / (1 - 0 ^ 2) +
          (2 * Real.goldenRatio - 4) - 2 * Real.goldenRatio * Real.log (1 - 0) -
          Real.goldenRatio * (1 - 2 * 0) / (1 - 0)))) := by
    refine (h_lim.sub h_aux_lim).congr' ?_
    filter_upwards [inter_mem_nhdsWithin {0}ᶜ
      (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with x hx
    simp only [iteratedDeriv_two_entropyGap hx.2.1.ne' hx.1 hx.2.2.ne]
    ring
  have h_top : Filter.Tendsto (fun x : ℝ ↦ (2 * Real.goldenRatio - 4) * Real.log x)
      (nhdsWithin 0 {0}ᶜ) Filter.atTop :=
    Filter.Tendsto.neg_mul_atBot (by linarith [Real.goldenRatio_lt_two])
      tendsto_const_nhds Real.tendsto_log_nhdsNE_zero
  exact not_tendsto_nhds_of_tendsto_atTop h_top _ h_sing_lim

private lemma not_differentiableAt_iteratedDeriv_two_entropyGap_one :
    ¬ DifferentiableAt ℝ (iteratedDeriv 2 entropyGap) 1 := by
  intro h
  have h_zero : Filter.Tendsto (fun x : ℝ ↦ (1 - x) * iteratedDeriv 2 entropyGap x)
      (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    have h_mul : ContinuousAt (fun x : ℝ ↦ (1 - x) * iteratedDeriv 2 entropyGap x) 1 :=
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 - x) 1).mul h.continuousAt
    exact (h_mul.continuousWithinAt (s := {1}ᶜ)).trans_eq (by norm_num)
  have h_nonzero : Filter.Tendsto (fun x : ℝ ↦ (1 - x) * iteratedDeriv 2 entropyGap x)
      (nhdsWithin 1 {1}ᶜ) (nhds (-2 + Real.goldenRatio)) := by
    have h_expr : ContinuousAt
        (fun x : ℝ ↦ -2 * Real.negMulLog (1 - x) + 2 * (1 - x) * Real.log (1 + x) -
          4 * x ^ 2 / (1 + x) +
          (1 - x) * ((2 * Real.goldenRatio - 4) * Real.log x + (2 * Real.goldenRatio - 4)) +
          2 * Real.goldenRatio * Real.negMulLog (1 - x) -
          Real.goldenRatio * (1 - 2 * x)) 1 := by
      fun_prop (disch := norm_num)
    have hcw : Filter.Tendsto
        (fun x : ℝ ↦ -2 * Real.negMulLog (1 - x) + 2 * (1 - x) * Real.log (1 + x) -
          4 * x ^ 2 / (1 + x) +
          (1 - x) * ((2 * Real.goldenRatio - 4) * Real.log x + (2 * Real.goldenRatio - 4)) +
          2 * Real.goldenRatio * Real.negMulLog (1 - x) -
          Real.goldenRatio * (1 - 2 * x))
        (nhdsWithin 1 {1}ᶜ) (nhds (-2 + Real.goldenRatio)) :=
      (h_expr.continuousWithinAt (s := {1}ᶜ)).trans_eq (by simp; ring)
    refine hcw.congr' ?_
    filter_upwards [inter_mem_nhdsWithin {1}ᶜ
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))] with x hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx.1)
    have h1px : 1 + x ≠ 0 := by linarith [hx.2.1]
    have h_fac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [iteratedDeriv_two_entropyGap (by linarith [hx.2.1]) hx.2.1.ne' hx.1,
      h_fac, Real.log_mul h1x h1px, congr_fun Real.negMulLog_def (1 - x)]
    field_simp [h1x, h1px]
    ring
  have h_ne : (0 : ℝ) ≠ -2 + Real.goldenRatio := by linarith [Real.goldenRatio_lt_two]
  exact h_ne (tendsto_nhds_unique h_zero h_nonzero)

/-- Exact domain of differentiability of `iteratedDeriv 2 entropyGap`: the third derivative is
defined at $x \in \mathbb{R}$ if and only if $x \notin \{-1, 0, 1\}$. -/
theorem differentiableAt_iteratedDeriv_two_entropyGap_iff {x : ℝ} :
    DifferentiableAt ℝ (iteratedDeriv 2 entropyGap) x ↔ x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩,
    fun ⟨hx_neg1, hx0, hx1⟩ ↦ differentiableAt_iteratedDeriv_two_entropyGap hx_neg1 hx0 hx1⟩
  · rintro rfl
    exact not_differentiableAt_iteratedDeriv_two_entropyGap_neg_one h
  · rintro rfl
    exact not_differentiableAt_iteratedDeriv_two_entropyGap_zero h
  · rintro rfl
    exact not_differentiableAt_iteratedDeriv_two_entropyGap_one h

/-- Rational formula for the third derivative `iteratedDeriv 3 entropyGap` at any
$x \notin \{-1, 0, 1\}$: $f'''(x) = p(x) / (x (1 - x^2)^2)$. -/
theorem iteratedDeriv_three_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    iteratedDeriv 3 entropyGap x = cubicPoly.eval x / (x * (1 - x ^ 2) ^ 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_entropyGap hx_neg1 hx0 hx1).deriv

/-- Rational formula for `deriv^[3] entropyGap` at any $x \notin \{-1, 0, 1\}$. -/
theorem deriv_three_entropyGap {x : ℝ} (hx_neg1 : x ≠ -1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    deriv^[3] entropyGap x = cubicPoly.eval x / (x * (1 - x ^ 2) ^ 2) := by
  rw [← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_three_entropyGap hx_neg1 hx0 hx1

/-! ### Root analysis of `cubicPoly` and the third derivative -/

private lemma coeff_cubicPoly_three : cubicPoly.coeff 3 = -Real.goldenRatio := by
  simp [cubicPoly_def]

/-- The polynomial `cubicPoly` has degree $3$. -/
theorem natDegree_cubicPoly : cubicPoly.natDegree = 3 := by
  apply le_antisymm
  · rw [cubicPoly_def]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ ((Polynomial.natDegree_C _).le.trans (by lia)))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_C_mul_X_pow_le (-Real.goldenRatio) 3
      · exact (Polynomial.natDegree_C_mul_X_pow_le (-4 : ℝ) 2).trans (by lia)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X]; lia)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_cubicPoly_three]
    exact neg_ne_zero.mpr Real.goldenRatio_ne_zero

private lemma cubicPoly_ne_zero : cubicPoly ≠ 0 := by
  intro h
  have hdeg := natDegree_cubicPoly
  rw [h, Polynomial.natDegree_zero] at hdeg
  omega

/-- The leading coefficient of `cubicPoly` is negative (namely $-\phi < 0$). -/
theorem leadingCoeff_cubicPoly_neg : cubicPoly.leadingCoeff < 0 := by
  rw [Polynomial.leadingCoeff, natDegree_cubicPoly, coeff_cubicPoly_three]
  linarith [Real.goldenRatio_pos]

/-- At $x = 0$, the polynomial `cubicPoly` evaluates to $2 \phi - 4 < 0$. -/
theorem eval_cubicPoly_zero_neg : cubicPoly.eval 0 < 0 := by
  rw [eval_cubicPoly]
  linarith [Real.goldenRatio_lt_two]

/-- Because `cubicPoly` has negative leading coefficient and $p(0) < 0$, it has at least one
strictly negative real root. -/
theorem exists_neg_root_cubicPoly : ∃ r < 0, cubicPoly.eval r = 0 := by
  have h_neg4 : 0 < cubicPoly.eval (-4) := by
    rw [eval_cubicPoly]
    linarith [three_div_two_lt_goldenRatio]
  have h_zero : cubicPoly.eval 0 < 0 := eval_cubicPoly_zero_neg
  have h_mem : (0 : ℝ) ∈ Set.Icc (cubicPoly.eval 0) (cubicPoly.eval (-4)) :=
    ⟨h_zero.le, h_neg4.le⟩
  have h_cont : Continuous (fun x : ℝ ↦ cubicPoly.eval x) := by
    simp only [eval_cubicPoly]
    fun_prop
  obtain ⟨r, hr_Icc, hr_eval⟩ :=
    intermediate_value_Icc' (by norm_num : (-4 : ℝ) ≤ 0) h_cont.continuousOn h_mem
  refine ⟨r, ?_, hr_eval⟩
  rcases hr_Icc.2.eq_or_lt with rfl | hr_lt
  · linarith
  · exact hr_lt

/-- Counting multiplicity, `cubicPoly` has at most two nonnegative real roots. -/
theorem card_nonneg_roots_cubicPoly_le_two :
    (cubicPoly.roots.filter (0 ≤ ·)).card ≤ 2 := by
  obtain ⟨r, hr_neg, hr_eval⟩ := exists_neg_root_cubicPoly
  have hr_mem : r ∈ cubicPoly.roots.filter (fun x : ℝ ↦ ¬ 0 ≤ x) := by
    rw [Multiset.mem_filter, Polynomial.mem_roots cubicPoly_ne_zero]
    exact ⟨hr_eval, not_le.mpr hr_neg⟩
  have h_pos : 0 < (cubicPoly.roots.filter (fun x : ℝ ↦ ¬ 0 ≤ x)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨r, hr_mem⟩
  have h_sum :
      (cubicPoly.roots.filter (0 ≤ ·)).card +
        (cubicPoly.roots.filter (fun x : ℝ ↦ ¬ 0 ≤ x)).card = cubicPoly.roots.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have h_le : cubicPoly.roots.card ≤ 3 :=
    (Polynomial.card_roots' cubicPoly).trans_eq natDegree_cubicPoly
  omega

/-- There do not exist three strictly ordered nonnegative roots of `cubicPoly`. -/
theorem not_exists_three_nonneg_roots_cubicPoly :
    ¬ ∃ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      cubicPoly.eval x₁ = 0 ∧ cubicPoly.eval x₂ = 0 ∧ cubicPoly.eval x₃ = 0 := by
  rintro ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, he₁, he₂, he₃⟩
  let t := cubicPoly.roots.filter (0 ≤ ·)
  have hx₁_mem : x₁ ∈ t := by
    rw [Multiset.mem_filter, Polynomial.mem_roots cubicPoly_ne_zero]
    exact ⟨he₁, hx₁⟩
  have hx₂_mem : x₂ ∈ t := by
    rw [Multiset.mem_filter, Polynomial.mem_roots cubicPoly_ne_zero]
    exact ⟨he₂, by linarith⟩
  have hx₃_mem : x₃ ∈ t := by
    rw [Multiset.mem_filter, Polynomial.mem_roots cubicPoly_ne_zero]
    exact ⟨he₃, by linarith⟩
  obtain ⟨t₁, ht₁⟩ := Multiset.exists_cons_of_mem hx₁_mem
  have hx₂_t₁ : x₂ ∈ t₁ := by
    rw [ht₁, Multiset.mem_cons] at hx₂_mem
    exact hx₂_mem.resolve_left hx₁₂.ne'
  obtain ⟨t₂, ht₂⟩ := Multiset.exists_cons_of_mem hx₂_t₁
  have hx₃_t₂ : x₃ ∈ t₂ := by
    rw [ht₁, ht₂, Multiset.mem_cons, Multiset.mem_cons] at hx₃_mem
    exact (hx₃_mem.resolve_left (by linarith)).resolve_left hx₂₃.ne'
  obtain ⟨t₃, ht₃⟩ := Multiset.exists_cons_of_mem hx₃_t₂
  have h_le : t.card ≤ 2 := card_nonneg_roots_cubicPoly_le_two
  rw [ht₁, ht₂, ht₃, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons] at h_le
  omega

/-- The third derivative `iteratedDeriv 3 entropyGap` has at most two distinct roots in $(0, 1)$. -/
theorem not_exists_three_roots_iteratedDeriv_three_Ioo :
    ¬ ∃ c₁ c₂ c₃ : ℝ, c₁ ∈ Set.Ioo 0 1 ∧ c₂ ∈ Set.Ioo 0 1 ∧ c₃ ∈ Set.Ioo 0 1 ∧
      c₁ < c₂ ∧ c₂ < c₃ ∧
      iteratedDeriv 3 entropyGap c₁ = 0 ∧
      iteratedDeriv 3 entropyGap c₂ = 0 ∧
      iteratedDeriv 3 entropyGap c₃ = 0 := by
  rintro ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hc₁₂, hc₂₃, hd₁, hd₂, hd₃⟩
  have root_of_mem : ∀ c : ℝ, c ∈ Set.Ioo 0 1 → iteratedDeriv 3 entropyGap c = 0 →
      cubicPoly.eval c = 0 := by
    intro c hc hd
    rw [iteratedDeriv_three_entropyGap (by linarith [hc.1]) hc.1.ne' hc.2.ne] at hd
    have hden : c * (1 - c ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero hc.1.ne' (pow_ne_zero 2 (one_sub_sq_ne_zero (by linarith [hc.1]) hc.2.ne))
    exact (div_eq_zero_iff.mp hd).resolve_right hden
  exact not_exists_three_nonneg_roots_cubicPoly
    ⟨c₁, c₂, c₃, hc₁.1.le, hc₁₂, hc₂₃,
      root_of_mem c₁ hc₁ hd₁, root_of_mem c₂ hc₂ hd₂, root_of_mem c₃ hc₃ hd₃⟩

/-! ### Three-fold Rolle's theorem, exact roots in $[0, 1]$, and double root at $\phi^{-1}$ -/

private lemma exists_root_deriv_entropyGap_Ioo {u v : ℝ}
    (huv : u < v) (hf : entropyGap u = entropyGap v) :
    ∃ a ∈ Set.Ioo u v, deriv entropyGap a = 0 :=
  exists_deriv_eq_zero huv continuous_entropyGap.continuousOn hf

private lemma exists_root_iteratedDeriv_two_Ioo {u v : ℝ}
    (hu : -1 < u) (hv : v < 1) (huv : u < v) (hf : deriv entropyGap u = deriv entropyGap v) :
    ∃ b ∈ Set.Ioo u v, iteratedDeriv 2 entropyGap b = 0 := by
  have hcont : ContinuousOn (deriv entropyGap) (Set.Icc u v) :=
    continuousOn_deriv_entropyGap.mono fun x hx ↦ ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩
  obtain ⟨b, hb, hdb⟩ := exists_deriv_eq_zero huv hcont hf
  rw [iteratedDeriv_two_eq_deriv_deriv]
  exact ⟨b, hb, hdb⟩

private lemma exists_root_iteratedDeriv_three_Ioo {u v : ℝ}
    (hu : 0 < u) (hv : v < 1) (huv : u < v)
    (hf : iteratedDeriv 2 entropyGap u = iteratedDeriv 2 entropyGap v) :
    ∃ c ∈ Set.Ioo u v, iteratedDeriv 3 entropyGap c = 0 := by
  have hcont : ContinuousOn (iteratedDeriv 2 entropyGap) (Set.Icc u v) := fun x hx ↦ by
    have hdiff := differentiableAt_iteratedDeriv_two_entropyGap (x := x)
      (by linarith [hx.1]) (by linarith [hx.1]) (by linarith [hx.2])
    exact hdiff.continuousAt.continuousWithinAt
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero huv hcont hf
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact ⟨c, hc, hdc⟩

private lemma not_exists_four_roots_iteratedDeriv_two_Ioo :
    ¬ ∃ b₁ b₂ b₃ b₄ : ℝ, 0 < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < b₄ ∧ b₄ < 1 ∧
      iteratedDeriv 2 entropyGap b₁ = 0 ∧
      iteratedDeriv 2 entropyGap b₂ = 0 ∧
      iteratedDeriv 2 entropyGap b₃ = 0 ∧
      iteratedDeriv 2 entropyGap b₄ = 0 := by
  rintro ⟨b₁, b₂, b₃, b₄, hb₀, hb₁₂, hb₂₃, hb₃₄, hb₄₁, hd₁, hd₂, hd₃, hd₄⟩
  obtain ⟨c₁, hc₁, hdc₁⟩ :=
    exists_root_iteratedDeriv_three_Ioo hb₀ (by linarith) hb₁₂ (hd₁.trans hd₂.symm)
  obtain ⟨c₂, hc₂, hdc₂⟩ :=
    exists_root_iteratedDeriv_three_Ioo (by linarith) (by linarith) hb₂₃ (hd₂.trans hd₃.symm)
  obtain ⟨c₃, hc₃, hdc₃⟩ :=
    exists_root_iteratedDeriv_three_Ioo (by linarith) hb₄₁ hb₃₄ (hd₃.trans hd₄.symm)
  exact not_exists_three_roots_iteratedDeriv_three_Ioo
    ⟨c₁, c₂, c₃, ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩,
      ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩,
      ⟨by linarith [hc₃.1], by linarith [hc₃.2]⟩,
      by linarith [hc₁.2, hc₂.1], by linarith [hc₂.2, hc₃.1], hdc₁, hdc₂, hdc₃⟩

private lemma not_exists_four_pos_roots_deriv_entropyGap :
    ¬ ∃ z₁ z₂ z₃ z₄ : ℝ, 0 < z₁ ∧ z₁ < z₂ ∧ z₂ < z₃ ∧ z₃ < z₄ ∧ z₄ < 1 ∧
      deriv entropyGap z₁ = 0 ∧ deriv entropyGap z₂ = 0 ∧
      deriv entropyGap z₃ = 0 ∧ deriv entropyGap z₄ = 0 := by
  rintro ⟨z₁, z₂, z₃, z₄, hz₁, hz₁₂, hz₂₃, hz₃₄, hz₄₁, hd₁, hd₂, hd₃, hd₄⟩
  obtain ⟨b₁, hb₁, hdb₁⟩ := exists_root_iteratedDeriv_two_Ioo (by norm_num) (by linarith) hz₁
    (deriv_entropyGap_zero.trans hd₁.symm)
  obtain ⟨b₂, hb₂, hdb₂⟩ := exists_root_iteratedDeriv_two_Ioo (by linarith) (by linarith) hz₁₂
    (hd₁.trans hd₂.symm)
  obtain ⟨b₃, hb₃, hdb₃⟩ := exists_root_iteratedDeriv_two_Ioo (by linarith) (by linarith) hz₂₃
    (hd₂.trans hd₃.symm)
  obtain ⟨b₄, hb₄, hdb₄⟩ := exists_root_iteratedDeriv_two_Ioo (by linarith) hz₄₁ hz₃₄
    (hd₃.trans hd₄.symm)
  exact not_exists_four_roots_iteratedDeriv_two_Ioo
    ⟨b₁, b₂, b₃, b₄, hb₁.1, by linarith [hb₁.2, hb₂.1], by linarith [hb₂.2, hb₃.1],
      by linarith [hb₃.2, hb₄.1], by linarith [hb₄.2], hdb₁, hdb₂, hdb₃, hdb₄⟩

/-- On $[0, 1]$, the zeroes of `entropyGap` are precisely $0$, $\phi^{-1}$, and $1$. -/
theorem entropyGap_eq_zero_iff_of_mem_Icc {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    entropyGap x = 0 ↔ x = 0 ∨ x = Real.goldenRatio⁻¹ ∨ x = 1 := by
  refine ⟨fun hx_root ↦ ?_, ?_⟩
  · by_contra! hne
    obtain ⟨hx0, hxφ, hx1⟩ := hne
    have hx_pos : 0 < x := hx₀.lt_of_ne' hx0
    have hx_lt1 : x < 1 := hx₁.lt_of_ne hx1
    have hφ_pos : 0 < Real.goldenRatio⁻¹ := inv_goldenRatio_pos
    have hφ_lt1 : Real.goldenRatio⁻¹ < 1 := inv_goldenRatio_lt_one
    rcases lt_or_gt_of_ne hxφ with hx_lt_φ | hφ_lt_x
    · obtain ⟨a₁, ha₁, hda₁⟩ := exists_root_deriv_entropyGap_Ioo hx_pos
        (entropyGap_zero.trans hx_root.symm)
      obtain ⟨a₂, ha₂, hda₂⟩ := exists_root_deriv_entropyGap_Ioo hx_lt_φ
        (hx_root.trans entropyGap_inv_goldenRatio.symm)
      obtain ⟨a₃, ha₃, hda₃⟩ := exists_root_deriv_entropyGap_Ioo hφ_lt1
        (entropyGap_inv_goldenRatio.trans entropyGap_one.symm)
      exact not_exists_four_pos_roots_deriv_entropyGap
        ⟨a₁, a₂, Real.goldenRatio⁻¹, a₃, ha₁.1, by linarith [ha₁.2, ha₂.1], ha₂.2, ha₃.1, ha₃.2,
          hda₁, hda₂, deriv_entropyGap_inv_goldenRatio, hda₃⟩
    · obtain ⟨a₁, ha₁, hda₁⟩ := exists_root_deriv_entropyGap_Ioo hφ_pos
        (entropyGap_zero.trans entropyGap_inv_goldenRatio.symm)
      obtain ⟨a₂, ha₂, hda₂⟩ := exists_root_deriv_entropyGap_Ioo hφ_lt_x
        (entropyGap_inv_goldenRatio.trans hx_root.symm)
      obtain ⟨a₃, ha₃, hda₃⟩ := exists_root_deriv_entropyGap_Ioo hx_lt1
        (hx_root.trans entropyGap_one.symm)
      exact not_exists_four_pos_roots_deriv_entropyGap
        ⟨a₁, Real.goldenRatio⁻¹, a₂, a₃, ha₁.1, ha₁.2, ha₂.1, by linarith [ha₂.2, ha₃.1], ha₃.2,
          hda₁, deriv_entropyGap_inv_goldenRatio, hda₂, hda₃⟩
  · rintro (rfl | rfl | rfl)
    · exact entropyGap_zero
    · exact entropyGap_inv_goldenRatio
    · exact entropyGap_one

/-- The second derivative of `entropyGap` at $\phi^{-1}$ is nonzero, confirming that $\phi^{-1}$
is a root of `entropyGap` of exact multiplicity two. -/
theorem iteratedDeriv_two_entropyGap_inv_goldenRatio_ne_zero :
    iteratedDeriv 2 entropyGap Real.goldenRatio⁻¹ ≠ 0 := by
  intro h2
  obtain ⟨a₁, ha₁, hda₁⟩ := exists_root_deriv_entropyGap_Ioo inv_goldenRatio_pos
    (entropyGap_zero.trans entropyGap_inv_goldenRatio.symm)
  obtain ⟨a₂, ha₂, hda₂⟩ := exists_root_deriv_entropyGap_Ioo inv_goldenRatio_lt_one
    (entropyGap_inv_goldenRatio.trans entropyGap_one.symm)
  obtain ⟨b₁, hb₁, hdb₁⟩ := exists_root_iteratedDeriv_two_Ioo (by norm_num)
    (by linarith [ha₁.2, inv_goldenRatio_lt_one]) ha₁.1 (deriv_entropyGap_zero.trans hda₁.symm)
  obtain ⟨b₂, hb₂, hdb₂⟩ := exists_root_iteratedDeriv_two_Ioo (by linarith [ha₁.1])
    inv_goldenRatio_lt_one ha₁.2 (hda₁.trans deriv_entropyGap_inv_goldenRatio.symm)
  obtain ⟨b₃, hb₃, hdb₃⟩ := exists_root_iteratedDeriv_two_Ioo (by linarith [inv_goldenRatio_pos])
    ha₂.2 ha₂.1 (deriv_entropyGap_inv_goldenRatio.trans hda₂.symm)
  exact not_exists_four_roots_iteratedDeriv_two_Ioo
    ⟨b₁, b₂, Real.goldenRatio⁻¹, b₃, hb₁.1, by linarith [hb₁.2, hb₂.1], hb₂.2, hb₃.1,
      by linarith [hb₃.2, ha₂.2], hdb₁, hdb₂, h2, hdb₃⟩

private lemma same_sign_on_no_zero_Ioo {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (h_nz : ∀ y ∈ Set.Ioo a b, entropyGap y ≠ 0) :
    (0 < entropyGap x₀ → ∀ y ∈ Set.Ioo a b, 0 < entropyGap y) ∧
      (entropyGap x₀ < 0 → ∀ y ∈ Set.Ioo a b, entropyGap y < 0) := by
  have no_sign_change : ∀ u v : ℝ, u ∈ Set.Ioo a b → v ∈ Set.Ioo a b →
      entropyGap u < 0 → 0 < entropyGap v → False := by
    intro u v hu hv hfu hfv
    rcases le_total u v with huv | hvu
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc huv continuous_entropyGap.continuousOn
        ⟨hfu.le, hfv.le⟩
      exact h_nz z ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩ hfz
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hvu continuous_entropyGap.continuousOn
        ⟨hfu.le, hfv.le⟩
      exact h_nz z ⟨lt_of_lt_of_le hv.1 hz.1, lt_of_le_of_lt hz.2 hu.2⟩ hfz
  refine ⟨fun hx₀_pos y hy ↦ ?_, fun hx₀_neg y hy ↦ ?_⟩
  · rcases lt_trichotomy (entropyGap y) 0 with hy_neg | hy_zero | hy_pos
    · exact False.elim (no_sign_change y x₀ hy hx₀ hy_neg hx₀_pos)
    · exact False.elim (h_nz y hy hy_zero)
    · exact hy_pos
  · rcases lt_trichotomy (entropyGap y) 0 with hy_neg | hy_zero | hy_pos
    · exact hy_neg
    · exact False.elim (h_nz y hy hy_zero)
    · exact False.elim (no_sign_change x₀ y hx₀ hy hx₀_neg hy_pos)

private lemma exists_pos_left_right_of_hasDerivAt_deriv_pos {g : ℝ → ℝ} {L : ℝ}
    (hg : Continuous g) (hg0 : g Real.goldenRatio⁻¹ = 0)
    (hdg0 : deriv g Real.goldenRatio⁻¹ = 0)
    (hL : HasDerivAt (deriv g) L Real.goldenRatio⁻¹) (hL_pos : 0 < L) :
    (∃ x₁ ∈ Set.Ioo 0 Real.goldenRatio⁻¹, 0 < g x₁) ∧
      (∃ x₂ ∈ Set.Ioo Real.goldenRatio⁻¹ 1, 0 < g x₂) := by
  let φ_inv := Real.goldenRatio⁻¹
  have hφ_pos : 0 < φ_inv := inv_goldenRatio_pos
  have hφ_lt1 : φ_inv < 1 := inv_goldenRatio_lt_one
  have h_ev : ∀ᶠ y in nhdsWithin φ_inv {φ_inv}ᶜ, 0 < slope (deriv g) φ_inv y :=
    hL.tendsto_slope.eventually (Ioi_mem_nhds hL_pos)
  obtain ⟨u, v, huv_mem, huv_sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp h_ev)
  let x₁ := max ((u + φ_inv) / 2) (φ_inv / 2)
  let x₂ := min ((φ_inv + v) / 2) ((φ_inv + 1) / 2)
  have hx₁_Ioo : x₁ ∈ Set.Ioo 0 φ_inv :=
    ⟨by positivity, max_lt (by linarith [huv_mem.1]) (by linarith)⟩
  have hx₂_Ioo : x₂ ∈ Set.Ioo φ_inv 1 :=
    ⟨lt_min (by linarith [huv_mem.2]) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  refine ⟨⟨x₁, hx₁_Ioo, ?_⟩, ⟨x₂, hx₂_Ioo, ?_⟩⟩
  · have hanti : StrictAntiOn g (Set.Icc x₁ φ_inv) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc x₁ φ_inv) hg.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      have hy_u : u < y := by
        have h_le : (u + φ_inv) / 2 ≤ x₁ := le_max_left _ _
        linarith [huv_mem.1, hy.1]
      have hslope := huv_sub ⟨hy_u, hy.2.trans huv_mem.2⟩ hy.2.ne
      rw [slope_def_field, show φ_inv = Real.goldenRatio⁻¹ from rfl, hdg0, sub_zero,
        div_pos_iff] at hslope
      rcases hslope with ⟨_, hbad⟩ | ⟨hy_neg, _⟩
      · linarith [hy.2]
      · exact hy_neg
    have hlt := hanti ⟨le_rfl, hx₁_Ioo.2.le⟩ ⟨hx₁_Ioo.2.le, le_rfl⟩ hx₁_Ioo.2
    rwa [show φ_inv = Real.goldenRatio⁻¹ from rfl, hg0] at hlt
  · have hmono : StrictMonoOn g (Set.Icc φ_inv x₂) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc φ_inv x₂) hg.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      have hy_v : y < v := by
        have h_le : x₂ ≤ (φ_inv + v) / 2 := min_le_left _ _
        linarith [huv_mem.2, hy.2]
      have hslope := huv_sub ⟨huv_mem.1.trans hy.1, hy_v⟩ hy.1.ne'
      rw [slope_def_field, show φ_inv = Real.goldenRatio⁻¹ from rfl, hdg0, sub_zero,
        div_pos_iff] at hslope
      rcases hslope with ⟨hy_pos, _⟩ | ⟨_, hbad⟩
      · exact hy_pos
      · linarith [hy.1]
    have hlt := hmono ⟨le_rfl, hx₂_Ioo.1.le⟩ ⟨hx₂_Ioo.1.le, le_rfl⟩ hx₂_Ioo.1
    rwa [show φ_inv = Real.goldenRatio⁻¹ from rfl, hg0] at hlt

/-- Because $\phi^{-1}$ is a root of `entropyGap` of multiplicity two and the only interior root
in $(0, 1)$, `entropyGap` is either nonnegative on all of $[0, 1]$ or nonpositive on all of
$[0, 1]$. -/
theorem entropyGap_nonneg_or_nonpos_on_Icc :
    (∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ entropyGap x) ∨
      (∀ x, 0 ≤ x → x ≤ 1 → entropyGap x ≤ 0) := by
  let φ_inv := Real.goldenRatio⁻¹
  have hφ_pos : 0 < φ_inv := inv_goldenRatio_pos
  have hφ_lt1 : φ_inv < 1 := inv_goldenRatio_lt_one
  let L := iteratedDeriv 2 entropyGap φ_inv
  have hL_deriv : HasDerivAt (deriv entropyGap) L φ_inv := by
    have hdiff := differentiableAt_deriv_entropyGap (by linarith) hφ_pos.ne' hφ_lt1.ne
    have hEq : deriv (deriv entropyGap) φ_inv = L := by
      rw [← iteratedDeriv_two_eq_deriv_deriv]
    exact hEq ▸ hdiff.hasDerivAt
  have h_nz_left : ∀ y ∈ Set.Ioo 0 φ_inv, entropyGap y ≠ 0 := fun y hy h0 ↦ by
    rcases (entropyGap_eq_zero_iff_of_mem_Icc hy.1.le (hy.2.trans hφ_lt1).le).mp h0 with
      rfl | h | rfl
    · exact hy.1.ne rfl
    · exact hy.2.ne h
    · linarith [hy.2]
  have h_nz_right : ∀ y ∈ Set.Ioo φ_inv 1, entropyGap y ≠ 0 := fun y hy h0 ↦ by
    rcases (entropyGap_eq_zero_iff_of_mem_Icc (hφ_pos.trans hy.1).le hy.2.le).mp h0 with
      rfl | h | rfl
    · linarith [hy.1]
    · exact hy.1.ne' h
    · exact hy.2.ne rfl
  rcases lt_or_gt_of_ne iteratedDeriv_two_entropyGap_inv_goldenRatio_ne_zero with hL_neg | hL_pos
  · right
    have h_neg_deriv : HasDerivAt (deriv (-entropyGap)) (-L) φ_inv := by
      rw [deriv.neg']
      exact hL_deriv.neg
    obtain ⟨⟨x₁, hx₁_Ioo, hx₁_neg⟩, ⟨x₂, hx₂_Ioo, hx₂_neg⟩⟩ :=
      exists_pos_left_right_of_hasDerivAt_deriv_pos continuous_entropyGap.neg
        (by rw [Pi.neg_apply, entropyGap_inv_goldenRatio, neg_zero])
        (by rw [deriv.neg, deriv_entropyGap_inv_goldenRatio, neg_zero])
        h_neg_deriv (neg_pos.mpr hL_neg)
    intro x hx₀ hx₁
    rcases hx₀.eq_or_lt with rfl | hx₀'
    · simp
    rcases hx₁.eq_or_lt with rfl | hx₁'
    · simp
    rcases lt_trichotomy x φ_inv with hlt | rfl | hgt
    · exact ((same_sign_on_no_zero_Ioo hx₁_Ioo h_nz_left).2
        (neg_pos.mp hx₁_neg) x ⟨hx₀', hlt⟩).le
    · rw [show φ_inv = Real.goldenRatio⁻¹ from rfl, entropyGap_inv_goldenRatio]
    · exact ((same_sign_on_no_zero_Ioo hx₂_Ioo h_nz_right).2
        (neg_pos.mp hx₂_neg) x ⟨hgt, hx₁'⟩).le
  · left
    obtain ⟨⟨x₁, hx₁_Ioo, hx₁_pos⟩, ⟨x₂, hx₂_Ioo, hx₂_pos⟩⟩ :=
      exists_pos_left_right_of_hasDerivAt_deriv_pos continuous_entropyGap
        entropyGap_inv_goldenRatio deriv_entropyGap_inv_goldenRatio hL_deriv hL_pos
    intro x hx₀ hx₁
    rcases hx₀.eq_or_lt with rfl | hx₀'
    · simp
    rcases hx₁.eq_or_lt with rfl | hx₁'
    · simp
    rcases lt_trichotomy x φ_inv with hlt | rfl | hgt
    · exact ((same_sign_on_no_zero_Ioo hx₁_Ioo h_nz_left).1 hx₁_pos x ⟨hx₀', hlt⟩).le
    · rw [show φ_inv = Real.goldenRatio⁻¹ from rfl, entropyGap_inv_goldenRatio]
    · exact ((same_sign_on_no_zero_Ioo hx₂_Ioo h_nz_right).1 hx₂_pos x ⟨hgt, hx₁'⟩).le

/-! ### Positivity near $0^+$ and the main inequality -/

/-- For all sufficiently small positive $x$, the gap function `entropyGap x` is strictly
positive. -/
theorem exists_pos_entropyGap_pos : ∃ δ > 0, ∀ x, 0 < x → x < δ → 0 < entropyGap x := by
  have h2φ : 0 < 2 - Real.goldenRatio := sub_pos.mpr Real.goldenRatio_lt_two
  refine ⟨min 1 (Real.exp (-Real.goldenRatio / (2 - Real.goldenRatio))),
    lt_min zero_lt_one (Real.exp_pos _), ?_⟩
  intro x hx0 hxδ
  have hx1 : x < 1 := lt_of_lt_of_le hxδ (min_le_left _ _)
  have hx_exp : x < Real.exp (-Real.goldenRatio / (2 - Real.goldenRatio)) :=
    lt_of_lt_of_le hxδ (min_le_right _ _)
  have h_nml_le : Real.negMulLog (1 - x) ≤ x := by
    simpa using Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hx1.le)
  have h_bin_le : Real.binEntropy x ≤ -x * Real.log x + x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, congr_fun Real.negMulLog_def x]
    linarith
  have h_nml_sq_pos : 0 < Real.negMulLog (1 - x ^ 2) := by
    rw [congr_fun Real.negMulLog_def (1 - x ^ 2)]
    have hx2_lt1 : x ^ 2 < 1 := by nlinarith
    have hmul_neg := Real.mul_log_neg (by linarith : 0 < 1 - x ^ 2) (by nlinarith : 1 - x ^ 2 < 1)
    linarith
  have h_bin_sq_gt : -2 * x ^ 2 * Real.log x < Real.binEntropy (x ^ 2) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      congr_fun Real.negMulLog_def (x ^ 2), Real.log_pow x 2]
    push_cast
    linarith
  have hφx_pos : 0 < Real.goldenRatio * x := mul_pos Real.goldenRatio_pos hx0
  have h_gap_gt :
      x ^ 2 * ((2 - Real.goldenRatio) * (-Real.log x) - Real.goldenRatio) < entropyGap x := by
    have h_mul := mul_le_mul_of_nonneg_left h_bin_le hφx_pos.le
    rw [entropyGap_def]
    nlinarith
  have h_log_lt : Real.log x < -Real.goldenRatio / (2 - Real.goldenRatio) :=
    (Real.log_lt_iff_lt_exp hx0).mpr hx_exp
  have h_factor_pos : 0 < (2 - Real.goldenRatio) * (-Real.log x) - Real.goldenRatio := by
    have h_mul := mul_lt_mul_of_pos_left h_log_lt h2φ
    rw [mul_div_cancel₀ _ h2φ.ne'] at h_mul
    linarith
  exact (mul_pos (sq_pos_of_pos hx0) h_factor_pos).trans h_gap_gt

/-- The gap function `entropyGap` is nonnegative on $[0, 1]$. -/
theorem entropyGap_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : 0 ≤ entropyGap x := by
  rcases entropyGap_nonneg_or_nonpos_on_Icc with h_nonneg | h_nonpos
  · exact h_nonneg x hx₀ hx₁
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_entropyGap_pos
    let x₀ := min (δ / 2) (1 / 2)
    have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (by norm_num)
    have hx₀_lt_δ : x₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hx₀_le1 : x₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    linarith [hδ x₀ hx₀_pos hx₀_lt_δ, h_nonpos x₀ hx₀_pos.le hx₀_le1]

/-- Away from $\phi^{-1}$, the gap function `entropyGap` is strictly positive on $(0, 1)$. -/
theorem entropyGap_pos_of_mem_Ioo_ne {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (hxφ : x ≠ Real.goldenRatio⁻¹) :
    0 < entropyGap x := by
  refine (entropyGap_nonneg hx₀.le hx₁.le).lt_of_ne' ?_
  intro h0
  rcases (entropyGap_eq_zero_iff_of_mem_Icc hx₀.le hx₁.le).mp h0 with rfl | h | rfl
  · exact hx₀.ne rfl
  · exact hxφ h
  · exact hx₁.ne rfl

/-- **Boppana's binary entropy inequality**: for every $x \in [0, 1]$,
$\phi x h(x) \le h(x^2)$, where $h$ is the binary entropy function `Real.binEntropy` and
$\phi = \frac{\sqrt{5} + 1}{2}$ is the golden ratio `Real.goldenRatio`. -/
theorem goldenRatio_mul_mul_binEntropy_le_binEntropy_sq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.goldenRatio * x * Real.binEntropy x ≤ Real.binEntropy (x ^ 2) :=
  sub_nonneg.mp (entropyGap_nonneg hx₀ hx₁)

/-- Strict form of Boppana's binary entropy inequality: for $x \in (0, 1)$ with $x \ne \phi^{-1}$,
$\phi x h(x) < h(x^2)$. -/
theorem goldenRatio_mul_mul_binEntropy_lt_binEntropy_sq {x : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (hxφ : x ≠ Real.goldenRatio⁻¹) :
    Real.goldenRatio * x * Real.binEntropy x < Real.binEntropy (x ^ 2) :=
  sub_pos.mp (entropyGap_pos_of_mem_Ioo_ne hx₀ hx₁ hxφ)

/-- Equality holds in $\phi x h(x) \le h(x^2)$ on $[0, 1]$ if and only if
$x \in \{0, \phi^{-1}, 1\}$. -/
theorem binEntropy_sq_eq_goldenRatio_mul_mul_binEntropy_iff {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.binEntropy (x ^ 2) = Real.goldenRatio * x * Real.binEntropy x ↔
      x = 0 ∨ x = Real.goldenRatio⁻¹ ∨ x = 1 := by
  rw [← sub_eq_zero, ← entropyGap_def]
  exact entropyGap_eq_zero_iff_of_mem_Icc hx₀ hx₁

/-- Optimality of the golden-ratio constant $\phi$: a real constant $c$ satisfies
$c x h(x) \le h(x^2)$ for all $x \in [0, 1]$ if and only if $c \le \phi$. -/
theorem forall_Icc_mul_mul_binEntropy_le_binEntropy_sq_iff {c : ℝ} :
    (∀ x, 0 ≤ x → x ≤ 1 → c * x * Real.binEntropy x ≤ Real.binEntropy (x ^ 2)) ↔
      c ≤ Real.goldenRatio := by
  refine ⟨fun hc ↦ ?_, fun hc x hx₀ hx₁ ↦ ?_⟩
  · have hφ_pos : 0 < Real.goldenRatio⁻¹ := inv_goldenRatio_pos
    have hφ_lt1 : Real.goldenRatio⁻¹ < 1 := inv_goldenRatio_lt_one
    have h_ent_pos : 0 < Real.binEntropy Real.goldenRatio⁻¹ :=
      Real.binEntropy_pos hφ_pos hφ_lt1
    have h_prod_pos : 0 < Real.goldenRatio⁻¹ * Real.binEntropy Real.goldenRatio⁻¹ :=
      mul_pos hφ_pos h_ent_pos
    have h_at_φ := hc Real.goldenRatio⁻¹ hφ_pos.le hφ_lt1.le
    have h_eq : Real.binEntropy ((Real.goldenRatio⁻¹) ^ 2) =
        Real.goldenRatio * Real.goldenRatio⁻¹ * Real.binEntropy Real.goldenRatio⁻¹ :=
      sub_eq_zero.mp entropyGap_inv_goldenRatio
    rw [h_eq, mul_assoc, mul_assoc] at h_at_φ
    exact le_of_mul_le_mul_right h_at_φ h_prod_pos
  · have hx_ent : 0 ≤ x * Real.binEntropy x :=
      mul_nonneg hx₀ (Real.binEntropy_nonneg hx₀ hx₁)
    calc
      c * x * Real.binEntropy x = c * (x * Real.binEntropy x) := by ring
      _ ≤ Real.goldenRatio * (x * Real.binEntropy x) :=
        mul_le_mul_of_nonneg_right hc hx_ent
      _ = Real.goldenRatio * x * Real.binEntropy x := by ring
      _ ≤ Real.binEntropy (x ^ 2) := goldenRatio_mul_mul_binEntropy_le_binEntropy_sq hx₀ hx₁

/-- Concrete interior instance of the strict binary entropy inequality at $x = 1/2$:
$\frac{\phi}{2} \log 2 < h(1/4)$. -/
theorem goldenRatio_mul_half_mul_log_two_lt_binEntropy_quarter :
    Real.goldenRatio * (1 / 2) * Real.log 2 < Real.binEntropy (1 / 4) := by
  have hne : (1 / 2 : ℝ) ≠ Real.goldenRatio⁻¹ := by
    have hlt_inv : (2 : ℝ)⁻¹ < Real.goldenRatio⁻¹ :=
      inv_strictAnti₀ Real.goldenRatio_pos Real.goldenRatio_lt_two
    rw [one_div]
    exact hlt_inv.ne
  have hlt := goldenRatio_mul_mul_binEntropy_lt_binEntropy_sq
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hne
  have h_half : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.binEntropy_two_inv]
  have h_sq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rwa [h_half, h_sq] at hlt

end Papers.arxiv_2301_09664
