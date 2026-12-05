module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle
public import Papers.arxiv_2302_03515.WkbRecursion
public import Papers.arxiv_2302_03515.WkbRational

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Winding

/-!
# Low-Order WKB Terms and Order-1 Quantization Integral

This module formalizes the explicit low-order WKB terms and order-`1` quantization integral from
Section 1 (lines 48--52, 59--63) of C. V. Sukumar, *Comment on WKB series of all orders*,
including formulas for `S_1'`, `S_2'`, and `S_3'` (`eq:I6`, L50, L51), together with the
source discrepancy counterexample and argument-principle repair for `main.tex:61`.

## Main declarations

- `wkbT_one_eq_neg_deriv_div`, `hasDerivAt_wkbT_one_log_complex`, `hasDerivAt_wkbT_one_log_real`:
  explicit logarithmic-derivative formulas for `S_1' = -Q' / (4 Q)` (`eq:I6`, L49).
- `wkbT_two_eq`, `wkbT_two_cpow_eq`: explicit formula for `S_2'` in terms of `Q` and `√Q` (L50).
- `wkbRatG_one_half_eq`, `hasDerivAt_wkbThreePotential`, `wkbT_three_eq`: explicit formula and
  exact-derivative identities for `S_3'` (L51).
- `factor_analytic_two_zeros`: exact `(z - x₁) * (z - x₂) * R z` factorization via `dslope`.
- `argument_principle_two_simple_zeros`: argument principle `∮_C (Q' / Q) = 4πi` around two
  simple zeros (`main.tex:61, 63`).
- `quantization_n1_of_two_simple_zeros`, `quantization_n1_wkbT_of_two_simple_zeros`: repaired
  order-`1` contour integral `(1 / (2i)) ∮ (-Q' / (4 Q)) = -π / 2` around two simple zeros.
- `n1_unscaled_integral_counterexample`, `n1_scaled_integral_repaired`: disproof of the unscaled
  L61 integrand `-Q'/Q` on `Q(z) = z^2 - 1` around `circleCycle 0 2`, alongside its repaired value.

All declarations are proved under standard Lean axioms.

Source correspondence: `arXiv:2302.03515v1`, Section 1, `(eq:I6)` and lines 48--52, 59--63.
Formalization notes: In `main.tex:61`, the LHS integrand omits the factor `1/4` from `(eq:I6)`
(`L49`), writing `-Q'(z)/Q(z)` instead of `-Q'(z)/(4 Q(z))`. Disproved in
`n1_unscaled_integral_counterexample` and repaired in `n1_scaled_integral_repaired` and
`quantization_n1_of_two_simple_zeros`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

open Complex Filter Metric Set Topology TauCeti.Contour

section LowOrderTerms

section GeneralField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private lemma deriv_sq_eq_on_open {f Q : 𝕜 → 𝕜} {U : Set 𝕜}
    (hU : IsOpen U) (hf : ∀ y ∈ U, (f y) ^ 2 = Q y) (hf_diff : DifferentiableOn 𝕜 f U)
    {x : 𝕜} (hx : x ∈ U) :
    deriv Q x = 2 * f x * deriv f x := by
  have heq : Q =ᶠ[𝓝 x] fun y ↦ (f y) ^ 2 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf y hy).symm
  rw [heq.deriv_eq]
  have hdx := (hf_diff x hx).differentiableAt (hU.mem_nhds hx)
  exact (hdx.hasDerivAt.pow 2).deriv.trans (by ring)

omit [CharZero 𝕜] in
private lemma Q_ne_zero_of_sq_eq {f Q : 𝕜 → 𝕜} {y : 𝕜}
    (hsq : (f y) ^ 2 = Q y) (hne : f y ≠ 0) : Q y ≠ 0 := by
  intro hq
  rw [← hsq] at hq
  exact hne (sq_eq_zero_iff.mp hq)

/-- Explicit formula for `S_1' = -Q' / (4 Q)` (`eq:I6`, L49). -/
theorem wkbT_one_eq_neg_deriv_div (T₀ Q : 𝕜 → 𝕜) (U : Set 𝕜)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn 𝕜 T₀ U) {x : 𝕜} (hx : x ∈ U) :
    wkbT T₀ 1 x = -deriv Q x / (4 * Q x) := by
  have hsq : (T₀ x) ^ 2 = Q x := (hT₀ x hx).1
  have hne : T₀ x ≠ 0 := (hT₀ x hx).2
  have hdQ : deriv Q x = 2 * T₀ x * deriv T₀ x :=
    deriv_sq_eq_on_open hU (fun y hy ↦ (hT₀ y hy).1) hT₀_diff hx
  rw [wkbT_one, hdQ, ← hsq]
  field_simp
  norm_num

/-- Explicit formula for `S_2' = 5 (Q')^2 / (32 Q^2 S) - Q'' / (8 Q S)` where `T₀ = -S` and
`S^2 = Q` (L50). -/
theorem wkbT_two_eq (T₀ S Q : 𝕜 → 𝕜) (U : Set 𝕜)
    (hU : IsOpen U) (hS : ∀ y ∈ U, (S y) ^ 2 = Q y ∧ S y ≠ 0)
    (hT₀ : ∀ y ∈ U, T₀ y = -S y)
    (hS_diff : DifferentiableOn 𝕜 S U) {x : 𝕜} (hdQ_diff : DifferentiableAt 𝕜 (deriv Q) x)
    (hx : x ∈ U) :
    wkbT T₀ 2 x =
      5 * (deriv Q x) ^ 2 / (32 * (Q x) ^ 2 * S x) -
        deriv (deriv Q) x / (8 * Q x * S x) := by
  have hT₀_ne : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0 := fun y hy ↦ by
    rw [hT₀ y hy, neg_sq, neg_ne_zero]
    exact hS y hy
  have hT₀_diff : DifferentiableOn 𝕜 T₀ U :=
    hS_diff.neg.congr fun y hy ↦ hT₀ y hy
  have hT1_eq : ∀ y ∈ U, wkbT T₀ 1 y = -deriv Q y / (4 * Q y) :=
    fun y hy ↦ wkbT_one_eq_neg_deriv_div T₀ Q U hU hT₀_ne hT₀_diff hy
  have hQ_diff_U : DifferentiableOn 𝕜 Q U :=
    (hS_diff.pow 2).congr fun y hy ↦ (hS y hy).1.symm
  have hQ_at : DifferentiableAt 𝕜 Q x :=
    (hQ_diff_U x hx).differentiableAt (hU.mem_nhds hx)
  have hQ_ne : Q x ≠ 0 := Q_ne_zero_of_sq_eq (hS x hx).1 (hS x hx).2
  have h4Q_ne : 4 * Q x ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
  have hderiv_neg_Q :
      HasDerivAt (fun y ↦ -deriv Q y / (4 * Q y))
        ((-deriv (deriv Q) x * (4 * Q x) - (-deriv Q x) * (4 * deriv Q x)) /
          (4 * Q x) ^ 2) x :=
    (hdQ_diff.hasDerivAt.neg).div (hQ_at.hasDerivAt.const_mul 4) h4Q_ne
  have hderiv_T1 :
      deriv (wkbT T₀ 1) x =
        (-deriv (deriv Q) x * (4 * Q x) - (-deriv Q x) * (4 * deriv Q x)) /
          (4 * Q x) ^ 2 := by
    have hev : wkbT T₀ 1 =ᶠ[𝓝 x] fun y ↦ -deriv Q y / (4 * Q y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hT1_eq y hy
    rw [hev.deriv_eq, hderiv_neg_Q.deriv]
  have hsq : (S x) ^ 2 = Q x := (hS x hx).1
  have hSne : S x ≠ 0 := (hS x hx).2
  rw [wkbT_two, hderiv_T1, hT1_eq x hx, hT₀ x hx]
  field_simp
  rw [← hsq]
  ring

/-- Closed-form expression for `wkbRatG Q 1 x / 2` appearing inside the total derivative for `S_3'`
(L51). -/
theorem wkbRatG_one_half_eq (Q : 𝕜 → 𝕜) {x : 𝕜}
    (hQ_at : DifferentiableAt 𝕜 Q x) (hdQ_at : DifferentiableAt 𝕜 (deriv Q) x)
    (hQ_ne : Q x ≠ 0) :
    wkbRatG Q 1 x / 2 =
      5 * (deriv Q x) ^ 2 / (64 * (Q x) ^ 3) - deriv (deriv Q) x / (16 * (Q x) ^ 2) := by
  have h4Q_ne : 4 * Q x ≠ 0 := mul_ne_zero (by norm_num) hQ_ne
  have hderiv_aux :
      deriv (fun y ↦ -deriv Q y / (4 * Q y)) x =
        (-deriv (deriv Q) x * (4 * Q x) - (-deriv Q x) * (4 * deriv Q x)) /
          (4 * Q x) ^ 2 :=
    ((hdQ_at.hasDerivAt.neg).div (hQ_at.hasDerivAt.const_mul 4) h4Q_ne).deriv
  rw [wkbRatG_one, hderiv_aux]
  field_simp
  ring

/-- Derivative of the `S_3'` potential `5 (Q')^2 / (64 Q^3) - Q'' / (16 Q^2)` (L51). -/
theorem hasDerivAt_wkbThreePotential (Q : 𝕜 → 𝕜) {x : 𝕜}
    (hQ_at : DifferentiableAt 𝕜 Q x)
    (hdQ_at : DifferentiableAt 𝕜 (deriv Q) x)
    (hddQ_at : DifferentiableAt 𝕜 (deriv (deriv Q)) x)
    (hQ_ne : Q x ≠ 0) :
    HasDerivAt
      (fun y ↦ 5 * (deriv Q y) ^ 2 / (64 * (Q y) ^ 3) -
        deriv (deriv Q) y / (16 * (Q y) ^ 2))
      (-15 * (deriv Q x) ^ 3 / (64 * (Q x) ^ 4) +
        9 * deriv Q x * deriv (deriv Q) x / (32 * (Q x) ^ 3) -
        deriv (deriv (deriv Q)) x / (16 * (Q x) ^ 2))
      x := by
  have h1 : HasDerivAt (fun y ↦ 5 * (deriv Q y) ^ 2)
      (5 * (2 * (deriv Q x) ^ 1 * deriv (deriv Q) x)) x :=
    ((hdQ_at.hasDerivAt.pow 2).const_mul 5)
  have h2 : HasDerivAt (fun y ↦ 64 * (Q y) ^ 3)
      (64 * (3 * (Q x) ^ 2 * deriv Q x)) x :=
    ((hQ_at.hasDerivAt.pow 3).const_mul 64)
  have h3 : HasDerivAt (fun y ↦ 16 * (Q y) ^ 2)
      (16 * (2 * (Q x) ^ 1 * deriv Q x)) x :=
    ((hQ_at.hasDerivAt.pow 2).const_mul 16)
  have hd1 := h1.div h2 (mul_ne_zero (by norm_num) (pow_ne_zero 3 hQ_ne))
  have hd2 := hddQ_at.hasDerivAt.div h3 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hQ_ne))
  convert hd1.sub hd2 using 1
  field_simp
  ring

/-- `S_3'` expressed via `-(1 / 2) * deriv (S_2' / S_0')`, exact potential derivative, and
explicit polynomial in `Q, Q', Q'', Q'''` (L51). -/
theorem wkbT_three_eq (T₀ Q : 𝕜 → 𝕜) (U : Set 𝕜)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn 𝕜 T₀ U)
    (hdQ_diff : DifferentiableOn 𝕜 (deriv Q) U)
    {x : 𝕜} (hddQ_at : DifferentiableAt 𝕜 (deriv (deriv Q)) x)
    (hx : x ∈ U) :
    wkbT T₀ 3 x = -(1 / 2 : 𝕜) * deriv (fun y ↦ wkbT T₀ 2 y / T₀ y) x ∧
      wkbT T₀ 3 x =
        deriv (fun y ↦ 5 * (deriv Q y) ^ 2 / (64 * (Q y) ^ 3) -
          deriv (deriv Q) y / (16 * (Q y) ^ 2)) x ∧
      wkbT T₀ 3 x =
        -15 * (deriv Q x) ^ 3 / (64 * (Q x) ^ 4) +
          9 * deriv Q x * deriv (deriv Q) x / (32 * (Q x) ^ 3) -
          deriv (deriv (deriv Q)) x / (16 * (Q x) ^ 2) := by
  have hQ_diff : DifferentiableOn 𝕜 Q U :=
    (hT₀_diff.pow 2).congr fun y hy ↦ (hT₀ y hy).1.symm
  have hQ_ne : ∀ y ∈ U, Q y ≠ 0 :=
    fun y hy ↦ Q_ne_zero_of_sq_eq (hT₀ y hy).1 (hT₀ y hy).2
  have hT1_diff : DifferentiableOn 𝕜 (wkbT T₀ 1) U := by
    refine ((hdQ_diff.neg).div (hQ_diff.const_mul 4)
      (fun y hy ↦ mul_ne_zero (by norm_num) (hQ_ne y hy))).congr fun y hy ↦ ?_
    exact wkbT_one_eq_neg_deriv_div T₀ Q U hU hT₀ hT₀_diff hy
  have hG1 : ∀ y ∈ U, wkbG (wkbT T₀) 1 y = wkbRatG Q 1 y :=
    wkbG_eq_wkbRatG T₀ Q U 1 hU hT₀ hT₀_diff (fun k hk ↦ by
      interval_cases k
      · exact hT₀_diff.congr fun y _ ↦ wkbT_zero T₀ y
      · exact hT1_diff) 1 le_rfl
  have hS : ∀ y ∈ U, (-T₀ y) ^ 2 = Q y ∧ -T₀ y ≠ 0 := fun y hy ↦ by
    rw [neg_sq, neg_ne_zero]
    exact hT₀ y hy
  have hT2_ev :
      wkbT T₀ 2 =ᶠ[𝓝 x]
        fun y ↦ 5 * (deriv Q y) ^ 2 / (32 * (Q y) ^ 2 * (-T₀ y)) -
          deriv (deriv Q) y / (8 * Q y * (-T₀ y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact wkbT_two_eq T₀ (fun z ↦ -T₀ z) Q U hU hS (fun _ _ ↦ by ring) hT₀_diff.neg
      ((hdQ_diff y hy).differentiableAt (hU.mem_nhds hy)) hy
  have hQ_at : DifferentiableAt 𝕜 Q x := (hQ_diff x hx).differentiableAt (hU.mem_nhds hx)
  have hdQ_at : DifferentiableAt 𝕜 (deriv Q) x :=
    (hdQ_diff x hx).differentiableAt (hU.mem_nhds hx)
  have hT₀_at : DifferentiableAt 𝕜 T₀ x := (hT₀_diff x hx).differentiableAt (hU.mem_nhds hx)
  have hT2_at : DifferentiableAt 𝕜 (wkbT T₀ 2) x := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hT2_ev
    refine ((hdQ_at.pow 2 |>.const_mul 5).div
      (((hQ_at.pow 2).const_mul 32).mul hT₀_at.neg)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hQ_ne x hx)))
        (neg_ne_zero.mpr (hT₀ x hx).2))).sub ?_
    exact hddQ_at.div ((hQ_at.const_mul 8).mul hT₀_at.neg)
      (mul_ne_zero (mul_ne_zero (by norm_num) (hQ_ne x hx)) (neg_ne_zero.mpr (hT₀ x hx).2))
  have hF1_rec := wkbF_rec T₀ le_rfl x (hT₀ x hx).2 hT₀_at hT2_at
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
    add_zero] at hF1_rec
  have hT3_eq : wkbT T₀ 3 x = deriv (wkbG (wkbT T₀) 1) x / 2 := by
    have hf : wkbF (wkbT T₀) 1 x = 2 * wkbT T₀ 3 x := by rw [wkbF_apply]
    linear_combination -(1 / 2 : 𝕜) * hf + (1 / 2 : 𝕜) * hF1_rec
  have hG1_ev :
      (fun y ↦ -(1 / 2 : 𝕜) * (wkbT T₀ 2 y / T₀ y)) =
        fun y ↦ (1 / 2 : 𝕜) * wkbG (wkbT T₀) 1 y := by
    ext y
    rw [wkbG_apply, wkbT_zero]
    ring
  have hG1_rat_ev : wkbG (wkbT T₀) 1 =ᶠ[𝓝 x] wkbRatG Q 1 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hG1 y hy
  have hpot_ev :
      (fun y ↦ wkbRatG Q 1 y / 2) =ᶠ[𝓝 x]
        fun y ↦ 5 * (deriv Q y) ^ 2 / (64 * (Q y) ^ 3) -
          deriv (deriv Q) y / (16 * (Q y) ^ 2) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact wkbRatG_one_half_eq Q
      ((hQ_diff y hy).differentiableAt (hU.mem_nhds hy))
      ((hdQ_diff y hy).differentiableAt (hU.mem_nhds hy))
      (hQ_ne y hy)
  have hderiv_G1_eq : deriv (wkbG (wkbT T₀) 1) x = deriv (wkbRatG Q 1) x :=
    hG1_rat_ev.deriv_eq
  have hderiv_pot :=
    (hasDerivAt_wkbThreePotential Q hQ_at hdQ_at hddQ_at (hQ_ne x hx)).deriv
  have h1 :
      wkbT T₀ 3 x = -(1 / 2 : 𝕜) * deriv (fun y ↦ wkbT T₀ 2 y / T₀ y) x := by
    have hfun : (fun y ↦ -(1 / 2 : 𝕜) * (wkbT T₀ 2 y / T₀ y)) =
        fun y ↦ (1 / 2 : 𝕜) * wkbG (wkbT T₀) 1 y := hG1_ev
    have hd1 : deriv (fun y ↦ -(1 / 2 : 𝕜) * (wkbT T₀ 2 y / T₀ y)) x =
        -(1 / 2 : 𝕜) * deriv (fun y ↦ wkbT T₀ 2 y / T₀ y) x := by
      rw [deriv_const_mul_field']
    have hd2 : deriv (fun y ↦ (1 / 2 : 𝕜) * wkbG (wkbT T₀) 1 y) x =
        (1 / 2 : 𝕜) * deriv (wkbG (wkbT T₀) 1) x := by
      rw [deriv_const_mul_field']
    have heq : -(1 / 2 : 𝕜) * deriv (fun y ↦ wkbT T₀ 2 y / T₀ y) x =
        (1 / 2 : 𝕜) * deriv (wkbG (wkbT T₀) 1) x := by
      rw [← hd1, hfun, hd2]
    rw [hT3_eq, heq]
    ring
  have h2 :
      wkbT T₀ 3 x =
        deriv (fun y ↦ 5 * (deriv Q y) ^ 2 / (64 * (Q y) ^ 3) -
          deriv (deriv Q) y / (16 * (Q y) ^ 2)) x := by
    have hev : (fun y ↦ (1 / 2 : 𝕜) * wkbRatG Q 1 y) = fun y ↦ wkbRatG Q 1 y / 2 := by
      ext y; ring
    have hd : deriv (fun y ↦ (1 / 2 : 𝕜) * wkbRatG Q 1 y) x =
        (1 / 2 : 𝕜) * deriv (wkbRatG Q 1) x := by
      rw [deriv_const_mul_field']
    rw [hev] at hd
    rw [hT3_eq, hderiv_G1_eq, ← hpot_ev.deriv_eq, hd]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h2, hderiv_pot]

end GeneralField

/-- Complex logarithmic-derivative antiderivative for `S_1'` (`eq:I6`, L49). -/
theorem hasDerivAt_wkbT_one_log_complex (T₀ Q : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ U) {x : ℂ} (hx : x ∈ U) (hQ_slit : Q x ∈ slitPlane) :
    HasDerivAt (fun y ↦ -(1 / 4 : ℂ) * Complex.log (Q y)) (wkbT T₀ 1 x) x := by
  have hQ_diff : DifferentiableOn ℂ Q U :=
    (hT₀_diff.pow 2).congr fun y hy ↦ (hT₀ y hy).1.symm
  have hQ_at : DifferentiableAt ℂ Q x := (hQ_diff x hx).differentiableAt (hU.mem_nhds hx)
  have hd := (hQ_at.hasDerivAt.clog hQ_slit).const_mul (-(1 / 4 : ℂ))
  rw [wkbT_one_eq_neg_deriv_div T₀ Q U hU hT₀ hT₀_diff hx]
  convert hd using 1
  ring

/-- Real logarithmic-derivative antiderivative for `S_1'` when `Q x > 0` (`eq:I6`, L49). -/
theorem hasDerivAt_wkbT_one_log_real (T₀ Q : ℝ → ℝ) (U : Set ℝ)
    (hU : IsOpen U) (hT₀ : ∀ y ∈ U, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℝ T₀ U) {x : ℝ} (hx : x ∈ U) (hQ_pos : 0 < Q x) :
    HasDerivAt (fun y ↦ -(1 / 4 : ℝ) * Real.log (Q y)) (wkbT T₀ 1 x) x := by
  have hQ_diff : DifferentiableOn ℝ Q U :=
    (hT₀_diff.pow 2).congr fun y hy ↦ (hT₀ y hy).1.symm
  have hQ_at : DifferentiableAt ℝ Q x := (hQ_diff x hx).differentiableAt (hU.mem_nhds hx)
  have hd := (hQ_at.hasDerivAt.log hQ_pos.ne').const_mul (-(1 / 4 : ℝ))
  rw [wkbT_one_eq_neg_deriv_div T₀ Q U hU hT₀ hT₀_diff hx]
  convert hd using 1
  ring

/-- Complex fractional-power form of `S_2'` (`L50`) on `slitPlane` for `S_0' = -Q^(1/2)`. -/
theorem wkbT_two_cpow_eq (Q : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hQ_diff : DifferentiableOn ℂ Q U) (hQ_slit : ∀ y ∈ U, Q y ∈ slitPlane)
    {x : ℂ} (hx : x ∈ U) :
    wkbT (fun y ↦ -(Q y) ^ (1 / 2 : ℂ)) 2 x =
      5 * (deriv Q x) ^ 2 / (32 * (Q x) ^ (5 / 2 : ℂ)) -
        deriv (deriv Q) x / (8 * (Q x) ^ (3 / 2 : ℂ)) := by
  let S : ℂ → ℂ := fun y ↦ (Q y) ^ (1 / 2 : ℂ)
  have hS : ∀ y ∈ U, (S y) ^ 2 = Q y ∧ S y ≠ 0 := fun y hy ↦ by
    have hsq : (S y) ^ 2 = Q y := by
      simp [S, one_div]
    have hne : S y ≠ 0 := by
      rw [cpow_ne_zero_iff]
      exact Or.inl (slitPlane_ne_zero (hQ_slit y hy))
    exact ⟨hsq, hne⟩
  have hS_diff : DifferentiableOn ℂ S U := hQ_diff.cpow_const hQ_slit
  have hdQ_at : DifferentiableAt ℂ (deriv Q) x :=
    ((hQ_diff.deriv hU) x hx).differentiableAt (hU.mem_nhds hx)
  have h2 := wkbT_two_eq (fun y ↦ -(Q y) ^ (1 / 2 : ℂ)) S Q U hU hS (fun _ _ ↦ rfl)
    hS_diff hdQ_at hx
  have hQne : Q x ≠ 0 := slitPlane_ne_zero (hQ_slit x hx)
  have h52 : (Q x) ^ (5 / 2 : ℂ) = (Q x) ^ 2 * S x := by
    have hsplit : (5 / 2 : ℂ) = 2 + (1 / 2 : ℂ) := by norm_num
    rw [hsplit, cpow_add _ _ hQne, cpow_ofNat]
  have h32 : (Q x) ^ (3 / 2 : ℂ) = Q x * S x := by
    have hsplit : (3 / 2 : ℂ) = 1 + (1 / 2 : ℂ) := by norm_num
    rw [hsplit, cpow_add _ _ hQne, cpow_one]
  rw [h2, h52, h32]
  ring

end LowOrderTerms

section OrderOneQuantization

/-- Factoring an analytic function `Q` on an open set `U` at two distinct simple zeros `x₁ ≠ x₂`
via `dslope`: `Q z = (z - x₁) * (z - x₂) * R z` globally, with `R` analytic and nonvanishing
on `U`. -/
theorem factor_analytic_two_zeros (Q : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℂ)
    (hx_ne : x₁ ≠ x₂) (hU : IsOpen U) (hx₁U : x₁ ∈ U) (hx₂U : x₂ ∈ U)
    (hQ : AnalyticOnNhd ℂ Q U)
    (hzeros : ∀ z ∈ U, Q z = 0 → z = x₁ ∨ z = x₂)
    (hx₁ : Q x₁ = 0) (hx₂ : Q x₂ = 0)
    (hd₁ : deriv Q x₁ ≠ 0) (hd₂ : deriv Q x₂ ≠ 0) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧
      (∀ z : ℂ, Q z = (z - x₁) * (z - x₂) * R z) ∧
      (∀ z ∈ U, R z ≠ 0) := by
  let R : ℂ → ℂ := dslope (dslope Q x₁) x₂
  have hR_an : AnalyticOnNhd ℂ R U := (hQ.dslope x₁).dslope x₂
  have hslope_zero : dslope Q x₁ x₂ = 0 := by
    have hsmul : (x₂ - x₁) • dslope Q x₁ x₂ = 0 := by
      rw [sub_smul_dslope, hx₁, hx₂, sub_zero]
    exact (smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr hx_ne.symm)
  have hfac : ∀ z : ℂ, Q z = (z - x₁) * (z - x₂) * R z := fun z ↦ by
    have h1 : (z - x₁) * dslope Q x₁ z = Q z := by
      simpa [smul_eq_mul, hx₁] using sub_smul_dslope Q x₁ z
    have h2 : (z - x₂) * R z = dslope Q x₁ z := by
      simpa [smul_eq_mul, hslope_zero, R] using sub_smul_dslope (dslope Q x₁) x₂ z
    calc
      Q z = (z - x₁) * dslope Q x₁ z := h1.symm
      _ = (z - x₁) * ((z - x₂) * R z) := by rw [h2]
      _ = (z - x₁) * (z - x₂) * R z := by ring
  have hR_ne : ∀ z ∈ U, R z ≠ 0 := by
    have hRx₁ : R x₁ ≠ 0 := by
      intro hz0
      have hR_at := (hR_an.differentiableOn x₁ hx₁U).differentiableAt (hU.mem_nhds hx₁U)
      have hprod : HasDerivAt (fun w ↦ (w - x₁) * (w - x₂) * R w) ((x₁ - x₂) * R x₁) x₁ := by
        have hd := (((hasDerivAt_id x₁).sub_const x₁).fun_mul
          ((hasDerivAt_id x₁).sub_const x₂)).fun_mul hR_at.hasDerivAt
        simpa using hd
      have hQ_deriv : deriv Q x₁ = (x₁ - x₂) * R x₁ := by
        have hfun : Q = fun w ↦ (w - x₁) * (w - x₂) * R w := funext hfac
        rw [hfun, hprod.deriv]
      exact hd₁ (by simp [hQ_deriv, hz0])
    have hRx₂ : R x₂ ≠ 0 := by
      intro hz0
      have hR_at := (hR_an.differentiableOn x₂ hx₂U).differentiableAt (hU.mem_nhds hx₂U)
      have hprod : HasDerivAt (fun w ↦ (w - x₁) * (w - x₂) * R w) ((x₂ - x₁) * R x₂) x₂ := by
        have hd := (((hasDerivAt_id x₂).sub_const x₁).fun_mul
          ((hasDerivAt_id x₂).sub_const x₂)).fun_mul hR_at.hasDerivAt
        simpa using hd
      have hQ_deriv : deriv Q x₂ = (x₂ - x₁) * R x₂ := by
        have hfun : Q = fun w ↦ (w - x₁) * (w - x₂) * R w := funext hfac
        rw [hfun, hprod.deriv]
      exact hd₂ (by simp [hQ_deriv, hz0])
    intro z hzU hz0
    by_cases hz1 : z = x₁
    · exact hRx₁ (hz1 ▸ hz0)
    · by_cases hz2 : z = x₂
      · exact hRx₂ (hz2 ▸ hz0)
      · have hqz : Q z = 0 := by rw [hfac z, hz0, mul_zero]
        rcases hzeros z hzU hqz with rfl | rfl <;> contradiction
  exact ⟨R, hR_an, hfac, hR_ne⟩

/-- Argument principle for two simple zeros (`main.tex:61, 63`): if `Q` is analytic on an open
set `U` with exactly two simple zeros `x₁ ≠ x₂` in `U`, and a contour cycle `C` null-homologous
in `U` avoids `Q = 0` with winding number `1` about each zero, then `∮_C (Q' / Q) = 4πi`. -/
theorem argument_principle_two_simple_zeros (Q : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℂ)
    (hx_ne : x₁ ≠ x₂) (hU : IsOpen U) (hx₁U : x₁ ∈ U) (hx₂U : x₂ ∈ U)
    (hQ : AnalyticOnNhd ℂ Q U)
    (hzeros : ∀ z ∈ U, Q z = 0 → z = x₁ ∨ z = x₂)
    (hx₁ : Q x₁ = 0) (hx₂ : Q x₂ = 0)
    (hd₁ : deriv Q x₁ ≠ 0) (hd₂ : deriv Q x₂ ≠ 0)
    (C : Cycle) (hCU : C.IsIn U)
    (hC_ne : ∀ z ∈ C.trace, Q z ≠ 0)
    (hnull : C.IsNullHomologous U)
    (hw₁ : C.windingNumber x₁ = 1)
    (hw₂ : C.windingNumber x₂ = 1) :
    Cycle.integral (fun z ↦ deriv Q z / Q z) C = 4 * (Real.pi : ℂ) * Complex.I := by
  obtain ⟨R, hR_an, hQ_fac, hR_ne⟩ := factor_analytic_two_zeros Q U x₁ x₂ hx_ne hU hx₁U hx₂U
    hQ hzeros hx₁ hx₂ hd₁ hd₂
  have hR_diff : DifferentiableOn ℂ R U := hR_an.differentiableOn
  have hx₁_not_mem : x₁ ∉ C.trace := fun hmem ↦ hC_ne x₁ hmem hx₁
  have hx₂_not_mem : x₂ ∉ C.trace := fun hmem ↦ hC_ne x₂ hmem hx₂
  have htrace_sub : C.trace ⊆ U := Cycle.isIn_iff.mp hCU
  have hcont₁ : ContinuousOn (fun z : ℂ ↦ (z - x₁)⁻¹) C.trace :=
    (continuousOn_id.fun_sub continuousOn_const).inv₀ fun z hz hsub ↦
      hx₁_not_mem (by rw [← sub_eq_zero.mp hsub]; exact hz)
  have hcont₂ : ContinuousOn (fun z : ℂ ↦ (z - x₂)⁻¹) C.trace :=
    (continuousOn_id.fun_sub continuousOn_const).inv₀ fun z hz hsub ↦
      hx₂_not_mem (by rw [← sub_eq_zero.mp hsub]; exact hz)
  have hR_log_diff : DifferentiableOn ℂ (fun z ↦ deriv R z / R z) U :=
    (hR_diff.deriv hU).div hR_diff hR_ne
  have hcontR : ContinuousOn (fun z ↦ deriv R z / R z) C.trace :=
    hR_log_diff.continuousOn.mono htrace_sub
  have hsplit_eq :
      EqOn (fun z ↦ deriv Q z / Q z)
        (fun z ↦ ((z - x₁)⁻¹ + (z - x₂)⁻¹) + deriv R z / R z) C.trace := by
    intro z hz
    have hzU : z ∈ U := htrace_sub hz
    have hqz : Q z ≠ 0 := hC_ne z hz
    have hzx₁ : z - x₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx₁_not_mem (h ▸ hz))
    have hzx₂ : z - x₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx₂_not_mem (h ▸ hz))
    have hRz : R z ≠ 0 := hR_ne z hzU
    have hR_at := (hR_diff z hzU).differentiableAt (hU.mem_nhds hzU)
    have hprod :
        HasDerivAt (fun w ↦ (w - x₁) * (w - x₂) * R w)
          (((1 * (z - x₂) + (z - x₁) * 1) * R z) +
            (z - x₁) * (z - x₂) * deriv R z) z :=
      (((hasDerivAt_id z).sub_const x₁).fun_mul ((hasDerivAt_id z).sub_const x₂)).fun_mul
        hR_at.hasDerivAt
    have hdQ :
        deriv Q z = ((z - x₂) + (z - x₁)) * R z + (z - x₁) * (z - x₂) * deriv R z := by
      have hfun : Q = fun w ↦ (w - x₁) * (w - x₂) * R w := funext hQ_fac
      simpa [hfun] using hprod.deriv
    have hfacz : Q z = (z - x₁) * (z - x₂) * R z := hQ_fac z
    dsimp only
    rw [hdQ, hfacz]
    field_simp
  have hC1 :
      Cycle.integral (fun z ↦ (z - x₁)⁻¹) C = 2 * (Real.pi : ℂ) * Complex.I := by
    have hw := Cycle.windingNumber_eq_integral_of_not_mem_trace C hx₁_not_mem
    rw [hw₁] at hw
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact (inv_mul_eq_iff_eq_mul₀ h2piI).mp hw.symm |>.trans (mul_one _)
  have hC2 :
      Cycle.integral (fun z ↦ (z - x₂)⁻¹) C = 2 * (Real.pi : ℂ) * Complex.I := by
    have hw := Cycle.windingNumber_eq_integral_of_not_mem_trace C hx₂_not_mem
    rw [hw₂] at hw
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact (inv_mul_eq_iff_eq_mul₀ h2piI).mp hw.symm |>.trans (mul_one _)
  have hCR : Cycle.integral (fun z ↦ deriv R z / R z) C = 0 :=
    Cycle.homologyCauchyTheorem hU hCU hR_log_diff hnull
  have hsum12 :
      Cycle.integral (fun z ↦ (z - x₁)⁻¹ + (z - x₂)⁻¹) C =
        Cycle.integral (fun z ↦ (z - x₁)⁻¹) C + Cycle.integral (fun z ↦ (z - x₂)⁻¹) C :=
    Cycle.integral_add hcont₁ hcont₂
  have hsum123 :
      Cycle.integral (fun z ↦ ((z - x₁)⁻¹ + (z - x₂)⁻¹) + deriv R z / R z) C =
        Cycle.integral (fun z ↦ (z - x₁)⁻¹ + (z - x₂)⁻¹) C +
          Cycle.integral (fun z ↦ deriv R z / R z) C :=
    Cycle.integral_add (hcont₁.add hcont₂) hcontR
  rw [Cycle.integral_congr hsplit_eq, hsum123, hsum12, hC1, hC2, hCR]
  ring

/-- Repaired order-`1` WKB contour integral (`main.tex:61`): for `Q` analytic on an open set `U`
with exactly two simple zeros `x₁ ≠ x₂` in `U`, and a contour cycle `C` null-homologous in `U`
avoiding `Q = 0` with winding number `1` about each zero,
`(1 / (2i)) ∮ (-Q'(z) / (4 Q(z))) dz = -π / 2`. -/
theorem quantization_n1_of_two_simple_zeros (Q : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℂ)
    (hx_ne : x₁ ≠ x₂) (hU : IsOpen U) (hx₁U : x₁ ∈ U) (hx₂U : x₂ ∈ U)
    (hQ : AnalyticOnNhd ℂ Q U)
    (hzeros : ∀ z ∈ U, Q z = 0 → z = x₁ ∨ z = x₂)
    (hx₁ : Q x₁ = 0) (hx₂ : Q x₂ = 0)
    (hd₁ : deriv Q x₁ ≠ 0) (hd₂ : deriv Q x₂ ≠ 0)
    (C : Cycle) (hCU : C.IsIn U)
    (hC_ne : ∀ z ∈ C.trace, Q z ≠ 0)
    (hnull : C.IsNullHomologous U)
    (hw₁ : C.windingNumber x₁ = 1)
    (hw₂ : C.windingNumber x₂ = 1) :
    (1 / (2 * Complex.I)) * Cycle.integral (fun z ↦ -deriv Q z / (4 * Q z)) C =
      -((Real.pi : ℂ) / 2) := by
  have harg := argument_principle_two_simple_zeros Q U x₁ x₂ hx_ne hU hx₁U hx₂U hQ hzeros
    hx₁ hx₂ hd₁ hd₂ C hCU hC_ne hnull hw₁ hw₂
  have hcongr :
      Cycle.integral (fun z ↦ -deriv Q z / (4 * Q z)) C =
        Cycle.integral (fun z ↦ (-(1 / 4 : ℂ)) • (deriv Q z / Q z)) C := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    have hqz : Q z ≠ 0 := hC_ne z hz
    simp only [smul_eq_mul]
    field_simp
  rw [hcongr, Cycle.integral_smul, harg, smul_eq_mul]
  field_simp [Complex.I_ne_zero]

/-- Repaired order-`1` WKB contour integral for `wkbT T₀ 1` (`main.tex:61`, `eq:I6`). -/
theorem quantization_n1_wkbT_of_two_simple_zeros (Q T₀ : ℂ → ℂ) (U V : Set ℂ) (x₁ x₂ : ℂ)
    (hx_ne : x₁ ≠ x₂) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hx₁U : x₁ ∈ U) (hx₂U : x₂ ∈ U)
    (hQ : AnalyticOnNhd ℂ Q U)
    (hzeros : ∀ z ∈ U, Q z = 0 → z = x₁ ∨ z = x₂)
    (hx₁ : Q x₁ = 0) (hx₂ : Q x₂ = 0)
    (hd₁ : deriv Q x₁ ≠ 0) (hd₂ : deriv Q x₂ ≠ 0)
    (hT₀ : ∀ y ∈ V, (T₀ y) ^ 2 = Q y ∧ T₀ y ≠ 0)
    (hT₀_diff : DifferentiableOn ℂ T₀ V)
    (C : Cycle) (hCV : C.IsIn V)
    (hnull : C.IsNullHomologous U)
    (hw₁ : C.windingNumber x₁ = 1)
    (hw₂ : C.windingNumber x₂ = 1) :
    (1 / (2 * Complex.I)) * Cycle.integral (wkbT T₀ 1) C =
      -((Real.pi : ℂ) / 2) := by
  have htraceV : C.trace ⊆ V := Cycle.isIn_iff.mp hCV
  have hCU : C.IsIn U := Cycle.isIn_iff.mpr (htraceV.trans hVU)
  have hC_ne : ∀ z ∈ C.trace, Q z ≠ 0 := fun z hz ↦
    Q_ne_zero_of_sq_eq (hT₀ z (htraceV hz)).1 (hT₀ z (htraceV hz)).2
  have hcongr :
      Cycle.integral (wkbT T₀ 1) C =
        Cycle.integral (fun z ↦ -deriv Q z / (4 * Q z)) C := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    exact wkbT_one_eq_neg_deriv_div T₀ Q V hV hT₀ hT₀_diff (htraceV hz)
  rw [hcongr]
  exact quantization_n1_of_two_simple_zeros Q U x₁ x₂ hx_ne hU hx₁U hx₂U hQ hzeros
    hx₁ hx₂ hd₁ hd₂ C hCU hC_ne hnull hw₁ hw₂

/-- Counterexample for the printed LHS integrand at `main.tex:61`: for `Q(z) = z^2 - 1` (two
simple zeros `±1`) and the enclosing circle `circleCycle 0 2`, the unscaled LHS integrand
`-Q'(z) / Q(z)` printed in `main.tex:61` integrates to `-2π ≠ -π / 2`. -/
theorem n1_unscaled_integral_counterexample :
    let Q : ℂ → ℂ := fun z ↦ z ^ 2 - 1
    let C : Cycle := circleCycle 0 2
    AnalyticOnNhd ℂ Q univ ∧
      Q (-1) = 0 ∧ Q 1 = 0 ∧
      deriv Q (-1) ≠ 0 ∧ deriv Q 1 ≠ 0 ∧
      (∀ z ∈ C.trace, Q z ≠ 0) ∧
      C.IsNullHomologous univ ∧
      C.windingNumber (-1) = 1 ∧ C.windingNumber 1 = 1 ∧
      (1 / (2 * Complex.I)) * Cycle.integral (fun z ↦ -deriv Q z / Q z) C =
        -(2 * (Real.pi : ℂ)) ∧
      (1 / (2 * Complex.I)) * Cycle.integral (fun z ↦ -deriv Q z / Q z) C ≠
        -((Real.pi : ℂ) / 2) := by
  intro Q C
  have hQ_diff : Differentiable ℂ Q := differentiable_id.pow 2 |>.sub_const 1
  have hQ_an : AnalyticOnNhd ℂ Q univ := hQ_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hx1 : Q (-1) = 0 := by norm_num [Q]
  have hx2 : Q 1 = 0 := by norm_num [Q]
  have hderiv_eq : ∀ z : ℂ, deriv Q z = 2 * z := fun z ↦ by
    have hd := (((hasDerivAt_id z).pow 2).sub_const 1).deriv
    change deriv Q z = 2 * z ^ (2 - 1) * 1 at hd
    rw [hd]
    ring
  have hd1 : deriv Q (-1) ≠ 0 := by rw [hderiv_eq]; norm_num
  have hd2 : deriv Q 1 ≠ 0 := by rw [hderiv_eq]; norm_num
  have htrace_ne : ∀ z ∈ C.trace, Q z ≠ 0 := by
    intro z hz hqz
    rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm, show |(2 : ℝ)| = 2 by norm_num] at hz
    have hz_sq : z ^ 2 = 1 := sub_eq_zero.mp hqz
    have hnorm : ‖z‖ ^ 2 = 1 := by
      simpa [norm_pow] using congrArg norm hz_sq
    nlinarith
  have hnull : C.IsNullHomologous univ := Cycle.isNullHomologous_univ C
  have hw1 : C.windingNumber (-1) = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num)
  have hw2 : C.windingNumber 1 = 1 :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by norm_num)
  have hzeros : ∀ z ∈ (univ : Set ℂ), Q z = 0 → z = -1 ∨ z = 1 := fun z _ hz ↦ by
    exact (sq_eq_one_iff.mp (sub_eq_zero.mp hz)).symm
  have hrep := quantization_n1_of_two_simple_zeros Q univ (-1) 1 (by norm_num) isOpen_univ
    trivial trivial hQ_an hzeros hx1 hx2 hd1 hd2 C (Cycle.isIn_iff.mpr (subset_univ _))
    htrace_ne hnull hw1 hw2
  have hscale :
      Cycle.integral (fun z ↦ -deriv Q z / Q z) C =
        4 * Cycle.integral (fun z ↦ -deriv Q z / (4 * Q z)) C := by
    have hc :
        Cycle.integral (fun z ↦ -deriv Q z / Q z) C =
          Cycle.integral (fun z ↦ (4 : ℂ) • (-deriv Q z / (4 * Q z))) C := by
      refine Cycle.integral_congr fun z hz ↦ ?_
      have hqz := htrace_ne z hz
      simp only [smul_eq_mul]
      field_simp
    rw [hc, Cycle.integral_smul, smul_eq_mul]
  have hval :
      (1 / (2 * Complex.I)) * Cycle.integral (fun z ↦ -deriv Q z / Q z) C =
        -(2 * (Real.pi : ℂ)) := by
    rw [hscale]
    linear_combination 4 * hrep
  have hne : -(2 * (Real.pi : ℂ)) ≠ -((Real.pi : ℂ) / 2) := by
    intro heq
    have hpi : (Real.pi : ℂ) = 0 := by linear_combination -(2 / 3 : ℂ) * heq
    exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  refine ⟨hQ_an, hx1, hx2, hd1, hd2, htrace_ne, hnull, hw1, hw2, hval, ?_⟩
  rw [hval]
  exact hne

/-- Repaired value on the same counterexample potential `Q(z) = z^2 - 1` and `circleCycle 0 2`
using `S_1'(z) = -Q'(z) / (4 Q(z))` (`main.tex:49`, `main.tex:61`). -/
theorem n1_scaled_integral_repaired :
    let Q : ℂ → ℂ := fun z ↦ z ^ 2 - 1
    let C : Cycle := circleCycle 0 2
    (1 / (2 * Complex.I)) * Cycle.integral (fun z ↦ -deriv Q z / (4 * Q z)) C =
      -((Real.pi : ℂ) / 2) := by
  intro Q C
  have hfalse := n1_unscaled_integral_counterexample
  rcases hfalse with ⟨hQ_an, hx1, hx2, hd1, hd2, htrace_ne, hnull, hw1, hw2, _, _⟩
  have hzeros : ∀ z ∈ (univ : Set ℂ), Q z = 0 → z = -1 ∨ z = 1 := fun z _ hz ↦
    (sq_eq_one_iff.mp (sub_eq_zero.mp hz)).symm
  exact quantization_n1_of_two_simple_zeros Q univ (-1) 1 (by norm_num) isOpen_univ
    trivial trivial hQ_an hzeros hx1 hx2 hd1 hd2 C (Cycle.isIn_iff.mpr (subset_univ _))
    htrace_ne hnull hw1 hw2

end OrderOneQuantization

end Papers.arxiv_2302_03515

end
end
