module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashlyn Maria Mathai, Mahesh Kumar, "Optimal
   variable acceptance sampling plan for exponential distribution using Bayesian estimate under
   Type I hybrid censoring", arXiv:2311.16693, https://arxiv.org/abs/2311.16693v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gamma.CharFun

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Exact Conditional MLE Density and Moments (Childs et al. 2003)

Formalization of the Childs et al. (2003) exact PDF, moments, support vanishing, left-continuity,
signed-measure decomposition, and shifted-Gamma characteristic function representation for the
conditional exponential MLE under Type-I hybrid censoring, from Section 3.1 (Eqs. (16)--(18)) of
`main.tex` (`arXiv:2311.16693v1`).

## Main declarations

* `Papers.arxiv_2311_16693.childsGammaKernel`, `Papers.arxiv_2311_16693.childsShift`,
  `Papers.arxiv_2311_16693.childsCoeff`, `Papers.arxiv_2311_16693.childsTerm3Coeff` — Gamma
  kernel
  `q(x; p, t)`, shift `T_{k, D}`, weight `A_{k, D}` (with `v = exp (-T / θ)`), and boundary
  coefficient.
* `Papers.arxiv_2311_16693.childsMleUnnormPDF`, `Papers.arxiv_2311_16693.childsMlePDF`,
  `Papers.arxiv_2311_16693.childsMleMean`, `Papers.arxiv_2311_16693.childsMleSecondMoment`,
  `Papers.arxiv_2311_16693.childsMleVar` — Eq. (16) PDF, Eq. (17) mean, Eq. (18) second moment,
  and
  variance, with measurability.
* `Papers.arxiv_2311_16693.childsMleUnnormPosPDF`,
  `Papers.arxiv_2311_16693.childsMleUnnormNegPDF`,
  `Papers.arxiv_2311_16693.childsPosMeasure`, `Papers.arxiv_2311_16693.childsNegMeasure` —
  nonnegative
  splitting, finite shifted-Gamma Borel measures, `withDensity` representations, and
  `Papers.arxiv_2311_16693.charFun_childsPosMeasure_sub_charFun_childsNegMeasure`.
* `Papers.arxiv_2311_16693.gamma_choose_sum_neg_one_pow_div_eq_one`,
  `Papers.arxiv_2311_16693.sum_neg_one_pow_choose_mul_pow_eq_zero`,
  `Papers.arxiv_2311_16693.childsMlePDF_eq_zero_of_nonpos`,
  `Papers.arxiv_2311_16693.childsMlePDF_eq_zero_of_gt_mul`,
  `Papers.arxiv_2311_16693.continuousWithinAt_Iic_childsMlePDF` — combinatorial identities,
  support
  vanishing off `(0, n * T]`, and global left-continuity.
* `Papers.arxiv_2311_16693.integrable_childsMlePDF`,
  `Papers.arxiv_2311_16693.integrable_mul_childsMlePDF`,
  `Papers.arxiv_2311_16693.integrable_sq_mul_childsMlePDF`,
  `Papers.arxiv_2311_16693.integral_childsMlePDF_eq_one`,
  `Papers.arxiv_2311_16693.integral_mul_childsMlePDF_eq_childsMleMean`,
  `Papers.arxiv_2311_16693.integral_sq_mul_childsMlePDF_eq_childsMleSecondMoment` — integrability,
  unit normalization, and exact raw moments.

## Source correspondence

From `main.tex` (Section 3.1, Eqs. (16)--(18), lines 196--241):
* `\label{eq16}` (lines 199--215): `Papers.arxiv_2311_16693.childsGammaKernel`,
  `Papers.arxiv_2311_16693.childsShift`, `Papers.arxiv_2311_16693.childsCoeff`,
  `Papers.arxiv_2311_16693.childsTerm3Coeff`, `Papers.arxiv_2311_16693.childsMleUnnormPDF`,
  `Papers.arxiv_2311_16693.childsMlePDF`,
  `Papers.arxiv_2311_16693.childsMlePDF_eq_zero_of_nonpos`,
  `Papers.arxiv_2311_16693.childsMlePDF_eq_zero_of_gt_mul`,
  `Papers.arxiv_2311_16693.continuousWithinAt_Iic_childsMlePDF`,
  `Papers.arxiv_2311_16693.integral_childsMlePDF_eq_one`,
  `Papers.arxiv_2311_16693.charFun_childsPosMeasure_sub_charFun_childsNegMeasure`.
* `\label{eq17}` (lines 217--227): `Papers.arxiv_2311_16693.childsMleMean`,
  `Papers.arxiv_2311_16693.integral_mul_childsMlePDF_eq_childsMleMean`.
* `\label{eq18}` (lines 229--239): `Papers.arxiv_2311_16693.childsMleSecondMoment`,
  `Papers.arxiv_2311_16693.integral_sq_mul_childsMlePDF_eq_childsMleSecondMoment`,
  `Papers.arxiv_2311_16693.childsMleVar`.

## Formalization Notes

Two typographical discrepancies in Section 3.1 (lines 200 and 212) of
`main.tex`:
1. Line 212 writes `u^{n-\mathcal{D}+k}` in `A_{k,\mathcal{D}}`, where `u` is undefined and
   should be `v = \exp(-\mathcal{T}/\vartheta)` from line 211
   (`Papers.arxiv_2311_16693.childsCoeff`).
2. Line 200 writes `\mathcal{T}_{k,\mathcal{D}}` instead of `T_{k,\mathcal{D}}` from line 211
   (`Papers.arxiv_2311_16693.childsMleUnnormPDF`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_16693

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal Topology

/-! ### Gamma Kernel, Shifts, Coefficients, PDF, and Moments -/

section Definitions

/-- Gamma density kernel `q(x; p, t)` vanishing on `(-∞, 0]`. -/
def childsGammaKernel (x p t : ℝ) : ℝ :=
  if 0 < x then p ^ t / Real.Gamma t * x ^ (t - 1) * Real.exp (-p * x) else 0

/-- Definitional expansion of `childsGammaKernel`. -/
theorem childsGammaKernel_def (x p t : ℝ) : childsGammaKernel x p t =
    if 0 < x then p ^ t / Real.Gamma t * x ^ (t - 1) * Real.exp (-p * x) else 0 := by rfl

/-- Evaluation of `childsGammaKernel` at a strictly positive point `0 < x`. -/
@[simp, grind =]
theorem childsGammaKernel_of_pos {x : ℝ} (p t : ℝ) (hx : 0 < x) :
    childsGammaKernel x p t = p ^ t / Real.Gamma t * x ^ (t - 1) * Real.exp (-p * x) := by
  rw [childsGammaKernel_def, ite_eq_left hx]

/-- `childsGammaKernel` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem childsGammaKernel_of_nonpos {x : ℝ} (p t : ℝ) (hx : x ≤ 0) :
    childsGammaKernel x p t = 0 := by rw [childsGammaKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- `childsGammaKernel` is nonnegative whenever `0 ≤ p` and `0 ≤ t`. -/
theorem childsGammaKernel_nonneg {x p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    0 ≤ childsGammaKernel x p t := by
  rw [childsGammaKernel_def]; split_ifs with hx
  · have hG : 0 ≤ Real.Gamma t := by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp
      · exact (Real.Gamma_pos_of_pos hpos).le
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hp t) hG)
      (Real.rpow_nonneg hx.le (t - 1))) (Real.exp_nonneg _)
  · exact le_rfl

/-- `childsGammaKernel` is measurable in `x`. -/
@[fun_prop]
theorem measurable_childsGammaKernel (p t : ℝ) : Measurable (fun x ↦ childsGammaKernel x p t) := by
  rw [show (fun x ↦ childsGammaKernel x p t) =
      fun x ↦ if 0 < x then p ^ t / Real.Gamma t * x ^ (t - 1) * Real.exp (-p * x) else 0 by rfl]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- For `0 < x`, `childsGammaKernel x p t` coincides with Mathlib's `gammaPDFReal t p x`. -/
theorem childsGammaKernel_eq_gammaPDFReal_of_pos {x : ℝ} (p t : ℝ) (hx : 0 < x) :
    childsGammaKernel x p t = gammaPDFReal t p x := by
  rw [childsGammaKernel_of_pos p t hx, gammaPDFReal, ite_eq_left hx.le]; congr 2; ring

/-- `childsGammaKernel · p t` agrees Lebesgue-almost everywhere with `gammaPDFReal t p`. -/
theorem childsGammaKernel_ae_eq_gammaPDFReal (p t : ℝ) :
    (fun x ↦ childsGammaKernel x p t) =ᵐ[volume] gammaPDFReal t p := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [childsGammaKernel_of_nonpos p t hneg.le, gammaPDFReal, ite_eq_right (not_le.mpr hneg)]
  · exact childsGammaKernel_eq_gammaPDFReal_of_pos p t hpos

/-- `childsGammaKernel` is left-continuous at every point `x : ℝ`. -/
theorem continuousWithinAt_Iic_childsGammaKernel (x p t : ℝ) :
    ContinuousWithinAt (fun y ↦ childsGammaKernel y p t) (Set.Iic x) x := by
  rcases le_or_gt x 0 with hx | hx
  · exact ContinuousWithinAt.congr continuousWithinAt_const
      (fun y hy ↦ childsGammaKernel_of_nonpos p t (le_trans hy hx))
      (childsGammaKernel_of_nonpos p t hx)
  · have hev : (fun y ↦ childsGammaKernel y p t) =ᶠ[𝓝[Set.Iic x] x]
        fun y ↦ p ^ t / Real.Gamma t * y ^ (t - 1) * Real.exp (-p * y) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx)] with y hy
      exact childsGammaKernel_of_pos p t hy
    exact ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx.ne'))).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        continuousAt_id))).continuousWithinAt.congr_of_eventuallyEq hev
      (childsGammaKernel_of_pos p t hx)

/-- Shift `T_{k, D} = ((n - D + k) * T) / D` appearing in Childs et al. (2003). -/
def childsShift (n D k : ℕ) (T : ℝ) : ℝ := (((n : ℝ) - (D : ℝ) + (k : ℝ)) * T) / (D : ℝ)

/-- Definitional expansion of `childsShift`. -/
theorem childsShift_def (n D k : ℕ) (T : ℝ) :
    childsShift n D k T = (((n : ℝ) - (D : ℝ) + (k : ℝ)) * T) / (D : ℝ) := by rfl

/-- `childsShift n D k T` is nonnegative whenever `D ≤ n` and `0 ≤ T`. -/
theorem childsShift_nonneg {n D k : ℕ} {T : ℝ} (hDn : D ≤ n) (hT : 0 ≤ T) :
    0 ≤ childsShift n D k T := by
  have : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDn
  rw [childsShift_def]
  exact div_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) hT) (Nat.cast_nonneg D)

/-- `childsShift n D k T` never exceeds `n * T` whenever `1 ≤ D`, `k ≤ D`, and `0 ≤ T`. -/
theorem childsShift_le_mul {n D k : ℕ} {T : ℝ} (hD : 1 ≤ D) (hkD : k ≤ D) (hT : 0 ≤ T) :
    childsShift n D k T ≤ (n : ℝ) * T := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hkDr : (k : ℝ) ≤ D := by exact_mod_cast hkD
  rw [childsShift_def]
  exact (div_le_div_of_nonneg_right (by nlinarith : (((n : ℝ) - D + k) * T) ≤ n * T)
    (by linarith)).trans (div_le_self (mul_nonneg (Nat.cast_nonneg n) hT) hD1)

/-- Binomial coefficient `A_{k, D}` with `v = exp (-T / θ)`. -/
def childsCoeff (n D : ℕ) (T θ : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (n.choose D : ℝ) * (D.choose k : ℝ) * Real.exp (-T / θ) ^ (n - D + k)

/-- Definitional expansion of `childsCoeff`. -/
theorem childsCoeff_def (n D : ℕ) (T θ : ℝ) (k : ℕ) : childsCoeff n D T θ k =
    (-1 : ℝ) ^ k * (n.choose D : ℝ) * (D.choose k : ℝ) * Real.exp (-T / θ) ^ (n - D + k) := by rfl

/-- Boundary-sum coefficient for `D = γ` in the Childs et al. (2003) density formula. -/
def childsTerm3Coeff (n γ : ℕ) (T θ : ℝ) (k : ℕ) : ℝ :=
  (γ : ℝ) * (n.choose γ : ℝ) * (((-1 : ℝ) ^ k * Real.exp (-T / θ) ^ (n - γ + k) /
    ((n - γ + k : ℕ) : ℝ)) * ((γ - 1).choose (k - 1) : ℝ))

/-- Definitional expansion of `childsTerm3Coeff`. -/
theorem childsTerm3Coeff_def (n γ : ℕ) (T θ : ℝ) (k : ℕ) : childsTerm3Coeff n γ T θ k =
    (γ : ℝ) * (n.choose γ : ℝ) * (((-1 : ℝ) ^ k * Real.exp (-T / θ) ^ (n - γ + k) /
      ((n - γ + k : ℕ) : ℝ)) * ((γ - 1).choose (k - 1) : ℝ)) := by rfl

private def childsKernelSum (n γ : ℕ) (T θ : ℝ)
    (w1 : ℕ → ℕ → ℝ) (w2 : ℝ) (w3 : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
    w1 D k * childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
  w2 * childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ) +
  ∑ k ∈ Finset.Icc 1 γ, w3 k * childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ)

private lemma measurable_childsKernelSum (n γ : ℕ) (T θ : ℝ)
    (w1 : ℕ → ℕ → ℝ) (w2 : ℝ) (w3 : ℕ → ℝ) : Measurable (childsKernelSum n γ T θ w1 w2 w3) :=
  ((Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
    ((measurable_childsGammaKernel _ _).comp (measurable_id.sub_const _))).add
    (measurable_const.mul (measurable_childsGammaKernel _ _))).add
    (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
      ((measurable_childsGammaKernel _ _).comp (measurable_id.sub_const _)))

/-- Unnormalized conditional MLE density in Equation (16) (with `T_{k, D}` and `v = exp (-T / θ)`).
-/
def childsMleUnnormPDF (n γ : ℕ) (T θ x : ℝ) : ℝ :=
  (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), childsCoeff n D T θ k *
    childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
  childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ) +
  ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k *
    childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ)

/-- Definitional expansion of `childsMleUnnormPDF`. -/
theorem childsMleUnnormPDF_def (n γ : ℕ) (T θ x : ℝ) : childsMleUnnormPDF n γ T θ x =
    (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), childsCoeff n D T θ k *
      childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
    childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ) + ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k *
      childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ) := by rfl

/-- `childsMleUnnormPDF` is measurable in `x`. -/
@[fun_prop]
theorem measurable_childsMleUnnormPDF (n γ : ℕ) (T θ : ℝ) :
    Measurable (childsMleUnnormPDF n γ T θ) := by
  rw [show childsMleUnnormPDF n γ T θ =
      childsKernelSum n γ T θ (childsCoeff n · T θ) 1 (childsTerm3Coeff n γ T θ) from
    funext fun _ ↦ by simp [childsMleUnnormPDF_def, childsKernelSum]]
  exact measurable_childsKernelSum _ _ _ _ _ _ _

/-- Normalized exact conditional MLE PDF `(1 - v^n)⁻¹ * childsMleUnnormPDF` (Equation (16)). -/
def childsMlePDF (n γ : ℕ) (T θ x : ℝ) : ℝ :=
  (1 - Real.exp (-T / θ) ^ n)⁻¹ * childsMleUnnormPDF n γ T θ x

/-- Definitional expansion of `childsMlePDF`. -/
theorem childsMlePDF_def (n γ : ℕ) (T θ x : ℝ) :
    childsMlePDF n γ T θ x = (1 - Real.exp (-T / θ) ^ n)⁻¹ * childsMleUnnormPDF n γ T θ x := by rfl

/-- `childsMlePDF` is measurable in `x`. -/
@[fun_prop]
theorem measurable_childsMlePDF (n γ : ℕ) (T θ : ℝ) : Measurable (childsMlePDF n γ T θ) := by
  rw [show childsMlePDF n γ T θ = fun x ↦ (1 - Real.exp (-T / θ) ^ n)⁻¹ *
      childsMleUnnormPDF n γ T θ x from rfl]
  exact measurable_const.mul (measurable_childsMleUnnormPDF n γ T θ)

/-- Exact conditional MLE expectation `E(ϑ̂_MLE)` from Equation (17). -/
def childsMleMean (n γ : ℕ) (T θ : ℝ) : ℝ :=
  (1 - Real.exp (-T / θ) ^ n)⁻¹ * ((∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
    childsCoeff n D T θ k * (θ + childsShift n D k T)) + θ +
    ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k * (θ + childsShift n γ k T))

/-- Definitional expansion of `childsMleMean`. -/
theorem childsMleMean_def (n γ : ℕ) (T θ : ℝ) : childsMleMean n γ T θ =
    (1 - Real.exp (-T / θ) ^ n)⁻¹ * ((∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
      childsCoeff n D T θ k * (θ + childsShift n D k T)) + θ +
      ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k * (θ + childsShift n γ k T)) := by rfl

/-- Exact conditional MLE second raw moment `E(ϑ̂_MLE^2)` from Equation (18). -/
def childsMleSecondMoment (n γ : ℕ) (T θ : ℝ) : ℝ :=
  (1 - Real.exp (-T / θ) ^ n)⁻¹ * ((∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
    childsCoeff n D T θ k * (θ ^ 2 / (D : ℝ) * (1 + (D : ℝ)) + 2 * childsShift n D k T * θ +
      childsShift n D k T ^ 2)) + θ ^ 2 / (γ : ℝ) * (1 + (γ : ℝ)) + ∑ k ∈ Finset.Icc 1 γ,
    childsTerm3Coeff n γ T θ k * (θ ^ 2 / (γ : ℝ) * (1 + (γ : ℝ)) +
      2 * childsShift n γ k T * θ + childsShift n γ k T ^ 2))

/-- Definitional expansion of `childsMleSecondMoment`. -/
theorem childsMleSecondMoment_def (n γ : ℕ) (T θ : ℝ) : childsMleSecondMoment n γ T θ =
    (1 - Real.exp (-T / θ) ^ n)⁻¹ * ((∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
      childsCoeff n D T θ k * (θ ^ 2 / (D : ℝ) * (1 + (D : ℝ)) + 2 * childsShift n D k T * θ +
        childsShift n D k T ^ 2)) + θ ^ 2 / (γ : ℝ) * (1 + (γ : ℝ)) + ∑ k ∈ Finset.Icc 1 γ,
      childsTerm3Coeff n γ T θ k * (θ ^ 2 / (γ : ℝ) * (1 + (γ : ℝ)) +
        2 * childsShift n γ k T * θ + childsShift n γ k T ^ 2)) := by rfl

/-- Variance `E(ϑ̂_MLE^2) - E(ϑ̂_MLE)^2` computed from Equations (17)--(18). -/
def childsMleVar (n γ : ℕ) (T θ : ℝ) : ℝ :=
  childsMleSecondMoment n γ T θ - (childsMleMean n γ T θ) ^ 2

/-- Definitional expansion of `childsMleVar`. -/
theorem childsMleVar_def (n γ : ℕ) (T θ : ℝ) :
    childsMleVar n γ T θ = childsMleSecondMoment n γ T θ - (childsMleMean n γ T θ) ^ 2 := by rfl

end Definitions

/-! ### Positive/Negative Decomposition and Shifted-Gamma Measure Representations -/

section SignedDecomposition

/-- Positive part of `childsMleUnnormPDF`, collecting nonnegative coefficient parts `max c 0`. -/
def childsMleUnnormPosPDF (n γ : ℕ) (T θ x : ℝ) : ℝ :=
  (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), max (childsCoeff n D T θ k) 0 *
    childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
  childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ) + ∑ k ∈ Finset.Icc 1 γ,
    max (childsTerm3Coeff n γ T θ k) 0 *
      childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ)

/-- Definitional expansion of `childsMleUnnormPosPDF`. -/
theorem childsMleUnnormPosPDF_def (n γ : ℕ) (T θ x : ℝ) : childsMleUnnormPosPDF n γ T θ x =
    (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), max (childsCoeff n D T θ k) 0 *
      childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
    childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ) + ∑ k ∈ Finset.Icc 1 γ,
      max (childsTerm3Coeff n γ T θ k) 0 *
        childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ) := by rfl

/-- Negative part of `childsMleUnnormPDF`, collecting `max (-c) 0`. -/
def childsMleUnnormNegPDF (n γ : ℕ) (T θ x : ℝ) : ℝ :=
  (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), max (-childsCoeff n D T θ k) 0 *
    childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
  ∑ k ∈ Finset.Icc 1 γ, max (-childsTerm3Coeff n γ T θ k) 0 *
    childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ)

/-- Definitional expansion of `childsMleUnnormNegPDF`. -/
theorem childsMleUnnormNegPDF_def (n γ : ℕ) (T θ x : ℝ) : childsMleUnnormNegPDF n γ T θ x =
    (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), max (-childsCoeff n D T θ k) 0 *
      childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) +
    ∑ k ∈ Finset.Icc 1 γ, max (-childsTerm3Coeff n γ T θ k) 0 *
      childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ) := by rfl

private lemma childsKernelSum_nonneg (n γ : ℕ) (T : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {w1 : ℕ → ℕ → ℝ} (hw1 : ∀ D k, 0 ≤ w1 D k) {w2 : ℝ} (hw2 : 0 ≤ w2)
    {w3 : ℕ → ℝ} (hw3 : ∀ k, 0 ≤ w3 k) (x : ℝ) : 0 ≤ childsKernelSum n γ T θ w1 w2 w3 x :=
  add_nonneg (add_nonneg
    (Finset.sum_nonneg fun D _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw1 D k)
      (childsGammaKernel_nonneg (div_nonneg (Nat.cast_nonneg _) hθ) (Nat.cast_nonneg _)))
    (mul_nonneg hw2 (childsGammaKernel_nonneg (div_nonneg (Nat.cast_nonneg _) hθ)
      (Nat.cast_nonneg _))))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw3 k)
      (childsGammaKernel_nonneg (div_nonneg (Nat.cast_nonneg _) hθ) (Nat.cast_nonneg _)))

/-- `childsMleUnnormPosPDF` is nonnegative whenever `0 ≤ θ`. -/
theorem childsMleUnnormPosPDF_nonneg (n γ : ℕ) (T : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    0 ≤ childsMleUnnormPosPDF n γ T θ x := by
  rw [show childsMleUnnormPosPDF n γ T θ x = childsKernelSum n γ T θ
    (fun D k ↦ max (childsCoeff n D T θ k) 0) 1 (fun k ↦ max (childsTerm3Coeff n γ T θ k) 0) x
    by simp [childsMleUnnormPosPDF_def, childsKernelSum]]
  exact childsKernelSum_nonneg n γ T hθ (fun _ _ ↦ le_max_right _ _) zero_le_one
    (fun _ ↦ le_max_right _ _) x

/-- `childsMleUnnormNegPDF` is nonnegative whenever `0 ≤ θ`. -/
theorem childsMleUnnormNegPDF_nonneg (n γ : ℕ) (T : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    0 ≤ childsMleUnnormNegPDF n γ T θ x := by
  rw [show childsMleUnnormNegPDF n γ T θ x = childsKernelSum n γ T θ
    (fun D k ↦ max (-childsCoeff n D T θ k) 0) 0 (fun k ↦ max (-childsTerm3Coeff n γ T θ k) 0) x
    by simp [childsMleUnnormNegPDF_def, childsKernelSum]]
  exact childsKernelSum_nonneg n γ T hθ (fun _ _ ↦ le_max_right _ _) le_rfl
    (fun _ ↦ le_max_right _ _) x

/-- `childsMleUnnormPDF` decomposes as `childsMleUnnormPosPDF - childsMleUnnormNegPDF`. -/
theorem childsMleUnnormPDF_eq_pos_sub_neg (n γ : ℕ) (T θ x : ℝ) :
    childsMleUnnormPDF n γ T θ x =
      childsMleUnnormPosPDF n γ T θ x - childsMleUnnormNegPDF n γ T θ x := by
  have hsub : ∀ (s : Finset ℕ) (a b : ℕ → ℝ),
      (∑ i ∈ s, max (a i) 0 * b i) - (∑ i ∈ s, max (-a i) 0 * b i) = ∑ i ∈ s, a i * b i :=
    fun s a b ↦ by simp [← Finset.sum_sub_distrib, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [childsMleUnnormPDF_def, childsMleUnnormPosPDF_def, childsMleUnnormNegPDF_def,
    show ∀ a1 m b1 a2 b2 : ℝ, (a1 + m + b1) - (a2 + b2) = (a1 - a2) + m + (b1 - b2) from
      fun _ _ _ _ _ ↦ by ring]
  congr 1
  · congr 1; rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun _ _ ↦ hsub _ _ _).symm
  · exact (hsub _ _ _).symm

/-- `childsMleUnnormPosPDF` is measurable in `x`. -/
@[fun_prop]
theorem measurable_childsMleUnnormPosPDF (n γ : ℕ) (T θ : ℝ) :
    Measurable (childsMleUnnormPosPDF n γ T θ) := by
  rw [show childsMleUnnormPosPDF n γ T θ = childsKernelSum n γ T θ
    (fun D k ↦ max (childsCoeff n D T θ k) 0) 1 (fun k ↦ max (childsTerm3Coeff n γ T θ k) 0)
    from funext fun _ ↦ by simp [childsMleUnnormPosPDF_def, childsKernelSum]]
  exact measurable_childsKernelSum _ _ _ _ _ _ _

/-- `childsMleUnnormNegPDF` is measurable in `x`. -/
@[fun_prop]
theorem measurable_childsMleUnnormNegPDF (n γ : ℕ) (T θ : ℝ) :
    Measurable (childsMleUnnormNegPDF n γ T θ) := by
  rw [show childsMleUnnormNegPDF n γ T θ = childsKernelSum n γ T θ
    (fun D k ↦ max (-childsCoeff n D T θ k) 0) 0 (fun k ↦ max (-childsTerm3Coeff n γ T θ k) 0)
    from funext fun _ ↦ by simp [childsMleUnnormNegPDF_def, childsKernelSum]]
  exact measurable_childsKernelSum _ _ _ _ _ _ _

/-- Positive shifted-Gamma mixture measure corresponding to `childsMleUnnormPosPDF`. -/
def childsPosMeasure (n γ : ℕ) (T θ : ℝ) : Measure ℝ :=
  (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
    ENNReal.ofReal (max (childsCoeff n D T θ k) 0) •
      (gammaMeasure (D : ℝ) ((D : ℝ) / θ)).map (· + childsShift n D k T)) +
  gammaMeasure (γ : ℝ) ((γ : ℝ) / θ) + ∑ k ∈ Finset.Icc 1 γ,
    ENNReal.ofReal (max (childsTerm3Coeff n γ T θ k) 0) •
      (gammaMeasure (γ : ℝ) ((γ : ℝ) / θ)).map (· + childsShift n γ k T)

/-- Definitional expansion of `childsPosMeasure`. -/
theorem childsPosMeasure_def (n γ : ℕ) (T θ : ℝ) : childsPosMeasure n γ T θ =
    (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
      ENNReal.ofReal (max (childsCoeff n D T θ k) 0) •
        (gammaMeasure (D : ℝ) ((D : ℝ) / θ)).map (· + childsShift n D k T)) +
    gammaMeasure (γ : ℝ) ((γ : ℝ) / θ) + ∑ k ∈ Finset.Icc 1 γ,
      ENNReal.ofReal (max (childsTerm3Coeff n γ T θ k) 0) •
        (gammaMeasure (γ : ℝ) ((γ : ℝ) / θ)).map (· + childsShift n γ k T) := by rfl

/-- Negative shifted-Gamma mixture measure corresponding to `childsMleUnnormNegPDF`. -/
def childsNegMeasure (n γ : ℕ) (T θ : ℝ) : Measure ℝ :=
  (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
    ENNReal.ofReal (max (-childsCoeff n D T θ k) 0) •
      (gammaMeasure (D : ℝ) ((D : ℝ) / θ)).map (· + childsShift n D k T)) +
  ∑ k ∈ Finset.Icc 1 γ, ENNReal.ofReal (max (-childsTerm3Coeff n γ T θ k) 0) •
    (gammaMeasure (γ : ℝ) ((γ : ℝ) / θ)).map (· + childsShift n γ k T)

/-- Definitional expansion of `childsNegMeasure`. -/
theorem childsNegMeasure_def (n γ : ℕ) (T θ : ℝ) : childsNegMeasure n γ T θ =
    (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
      ENNReal.ofReal (max (-childsCoeff n D T θ k) 0) •
        (gammaMeasure (D : ℝ) ((D : ℝ) / θ)).map (· + childsShift n D k T)) +
    ∑ k ∈ Finset.Icc 1 γ, ENNReal.ofReal (max (-childsTerm3Coeff n γ T θ k) 0) •
      (gammaMeasure (γ : ℝ) ((γ : ℝ) / θ)).map (· + childsShift n γ k T) := by rfl

private def childsMeasureSum (n γ : ℕ) (T θ : ℝ)
    (w1 : ℕ → ℕ → ℝ) (w2 : ℝ) (w3 : ℕ → ℝ) : Measure ℝ :=
  (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), ENNReal.ofReal (w1 D k) •
    (gammaMeasure (D : ℝ) ((D : ℝ) / θ)).map (· + childsShift n D k T)) +
  ENNReal.ofReal w2 • gammaMeasure (γ : ℝ) ((γ : ℝ) / θ) +
  ∑ k ∈ Finset.Icc 1 γ, ENNReal.ofReal (w3 k) •
    (gammaMeasure (γ : ℝ) ((γ : ℝ) / θ)).map (· + childsShift n γ k T)

private lemma isFiniteMeasure_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) : IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; have _ := hμ a (Finset.mem_insert_self a s)
    have _ := ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi); infer_instance

private lemma isFiniteMeasure_smul_gammaMap {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (c s : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • ((gammaMeasure (d : ℝ) ((d : ℝ) / θ)).map (· + s))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have _ := isProbabilityMeasure_gammaMeasure hd_pos (div_pos hd_pos hθ)
  have _ := Measure.isFiniteMeasure_map (gammaMeasure (d : ℝ) ((d : ℝ) / θ)) (· + s)
  exact ⟨by simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)⟩

private lemma isFiniteMeasure_childsMeasureSum (n : ℕ) {γ : ℕ} (hγ : 1 ≤ γ) (T : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (w1 : ℕ → ℕ → ℝ) (w2 : ℝ) (w3 : ℕ → ℝ) :
    IsFiniteMeasure (childsMeasureSum n γ T θ w1 w2 w3) := by
  rw [childsMeasureSum]; have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ
  have _ := isFiniteMeasure_finset_sum (Finset.Ico 1 γ) _ fun D hD ↦
    isFiniteMeasure_finset_sum (Finset.range (D + 1)) _ fun k _ ↦
      isFiniteMeasure_smul_gammaMap (Finset.mem_Ico.mp hD).1 hθ (w1 D k) (childsShift n D k T)
  have _ := isProbabilityMeasure_gammaMeasure hγ_pos (div_pos hγ_pos hθ)
  have _ : IsFiniteMeasure (ENNReal.ofReal w2 • gammaMeasure (γ : ℝ) ((γ : ℝ) / θ)) :=
    ⟨by simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)⟩
  have _ := isFiniteMeasure_finset_sum (Finset.Icc 1 γ) _ fun k _ ↦
    isFiniteMeasure_smul_gammaMap hγ hθ (w3 k) (childsShift n γ k T)
  infer_instance

/-- `childsPosMeasure` is a finite measure whenever `1 ≤ γ` and `0 < θ`. -/
theorem isFiniteMeasure_childsPosMeasure (n : ℕ) {γ : ℕ} (hγ : 1 ≤ γ) (T : ℝ) {θ : ℝ}
    (hθ : 0 < θ) : IsFiniteMeasure (childsPosMeasure n γ T θ) := by
  rw [show childsPosMeasure n γ T θ = childsMeasureSum n γ T θ
      (fun D k ↦ max (childsCoeff n D T θ k) 0) 1 (fun k ↦ max (childsTerm3Coeff n γ T θ k) 0)
    by simp [childsPosMeasure_def, childsMeasureSum]]
  exact isFiniteMeasure_childsMeasureSum n hγ T hθ _ _ _

/-- `childsNegMeasure` is a finite measure whenever `1 ≤ γ` and `0 < θ`. -/
theorem isFiniteMeasure_childsNegMeasure (n : ℕ) {γ : ℕ} (hγ : 1 ≤ γ) (T : ℝ) {θ : ℝ}
    (hθ : 0 < θ) : IsFiniteMeasure (childsNegMeasure n γ T θ) := by
  rw [show childsNegMeasure n γ T θ = childsMeasureSum n γ T θ
      (fun D k ↦ max (-childsCoeff n D T θ k) 0) 0 (fun k ↦ max (-childsTerm3Coeff n γ T θ k) 0)
    by simp [childsNegMeasure_def, childsMeasureSum]]
  exact isFiniteMeasure_childsMeasureSum n hγ T hθ _ _ _

private lemma withDensity_ofReal_add {f g : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) +
        volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x + g x)) := by
  rw [← withDensity_add_left hf.ennreal_ofReal]
  congr 1; ext x; simp [ENNReal.ofReal_add (hf0 x) (hg0 x)]

private lemma withDensity_finset_sum_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Measurable (f i)) (hf0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    (∑ i ∈ s, volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)),
      withDensity_ofReal_add (hf a (Finset.mem_insert_self a s))
        (hf0 a (Finset.mem_insert_self a s))
        (fun x ↦ Finset.sum_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi) x)]
    congr 1; ext x; rw [Finset.sum_insert ha]

private lemma gammaMeasure_eq_withDensity_kernel (a r : ℝ) :
    gammaMeasure a r = volume.withDensity fun x ↦ ENNReal.ofReal (childsGammaKernel x r a) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  exact withDensity_congr_ae
    (by filter_upwards [childsGammaKernel_ae_eq_gammaPDFReal r a] with x hx; rw [hx])

private lemma sum_smul_gammaMap_eq_withDensity {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (d : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (shift : ι → ℝ) :
    (∑ i ∈ s, ENNReal.ofReal (c i) • ((gammaMeasure (d : ℝ) ((d : ℝ) / θ)).map (· + shift i))) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∑ i ∈ s, c i * childsGammaKernel (x - shift i) ((d : ℝ) / θ) (d : ℝ)) := by
  have hterm : ∀ i ∈ s, ENNReal.ofReal (c i) •
      ((gammaMeasure (d : ℝ) ((d : ℝ) / θ)).map (· + shift i)) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (c i * childsGammaKernel (x - shift i) ((d : ℝ) / θ) (d : ℝ)) := fun i hi ↦ by
    rw [gammaMeasure_eq_withDensity_kernel, Measure.map_add_right_withDensity,
      ← withDensity_smul' (ENNReal.ofReal (c i)) _ ENNReal.ofReal_ne_top]
    congr 1; ext x; simp [← ENNReal.ofReal_mul (hc i hi)]
  rw [Finset.sum_congr rfl hterm]
  exact withDensity_finset_sum_ofReal s _ (fun i _ ↦ measurable_const.mul
      ((measurable_childsGammaKernel _ _).comp (measurable_id.sub_const _)))
    (fun i hi _ ↦ mul_nonneg (hc i hi) (childsGammaKernel_nonneg
      (div_nonneg (Nat.cast_nonneg _) hθ) (Nat.cast_nonneg _)))

private lemma childsMeasureSum_eq_withDensity (n γ : ℕ) (T : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {w1 : ℕ → ℕ → ℝ} (hw1 : ∀ D k, 0 ≤ w1 D k) {w2 : ℝ} (hw2 : 0 ≤ w2)
    {w3 : ℕ → ℝ} (hw3 : ∀ k, 0 ≤ w3 k) : childsMeasureSum n γ T θ w1 w2 w3 =
      volume.withDensity fun x ↦ ENNReal.ofReal (childsKernelSum n γ T θ w1 w2 w3 x) := by
  have hk_nn : ∀ (d : ℕ) (x : ℝ), 0 ≤ childsGammaKernel x ((d : ℝ) / θ) (d : ℝ) := fun _ _ ↦
    childsGammaKernel_nonneg (div_nonneg (Nat.cast_nonneg _) hθ) (Nat.cast_nonneg _)
  have h1 : (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), ENNReal.ofReal (w1 D k) •
        ((gammaMeasure (D : ℝ) ((D : ℝ) / θ)).map (· + childsShift n D k T))) =
      volume.withDensity fun x ↦ ENNReal.ofReal (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
        w1 D k * childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ)) := by
    rw [Finset.sum_congr rfl fun D _ ↦ sum_smul_gammaMap_eq_withDensity _ (w1 D)
      (fun k _ ↦ hw1 D k) D θ hθ (childsShift n D · T)]
    exact withDensity_finset_sum_ofReal _ _ (fun D _ ↦ Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul ((measurable_childsGammaKernel _ _).comp (measurable_id.sub_const _)))
      (fun D _ _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw1 D k) (hk_nn D _))
  have h2 : ENNReal.ofReal w2 • gammaMeasure (γ : ℝ) ((γ : ℝ) / θ) = volume.withDensity fun x ↦
      ENNReal.ofReal (w2 * childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ)) := by
    rw [gammaMeasure_eq_withDensity_kernel,
      ← withDensity_smul' (ENNReal.ofReal w2) _ ENNReal.ofReal_ne_top]
    congr 1; ext x; simp [← ENNReal.ofReal_mul hw2]
  have hm1 : Measurable fun x ↦ ∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
      w1 D k * childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ) :=
    Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul ((measurable_childsGammaKernel _ _).comp (measurable_id.sub_const _))
  rw [childsMeasureSum, h1, h2, sum_smul_gammaMap_eq_withDensity (Finset.Icc 1 γ) w3
      (fun k _ ↦ hw3 k) γ θ hθ (childsShift n γ · T),
    withDensity_ofReal_add hm1 (fun _ ↦ Finset.sum_nonneg fun D _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hw1 D k) (hk_nn D _)) (fun _ ↦ mul_nonneg hw2 (hk_nn γ _)),
    withDensity_ofReal_add (hm1.fun_add ((measurable_childsGammaKernel _ _).const_mul w2))
      (fun _ ↦ add_nonneg (Finset.sum_nonneg fun D _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hw1 D k) (hk_nn D _)) (mul_nonneg hw2 (hk_nn γ _)))
      (fun _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw3 k) (hk_nn γ _))]; rfl

/-- `childsPosMeasure` equals `volume.withDensity` of `childsMleUnnormPosPDF`. -/
theorem childsPosMeasure_eq_withDensity (n γ : ℕ) (T : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    childsPosMeasure n γ T θ =
      volume.withDensity fun x ↦ ENNReal.ofReal (childsMleUnnormPosPDF n γ T θ x) := by
  rw [show childsPosMeasure n γ T θ = childsMeasureSum n γ T θ
        (fun D k ↦ max (childsCoeff n D T θ k) 0) 1 (fun k ↦ max (childsTerm3Coeff n γ T θ k) 0)
      by simp [childsPosMeasure_def, childsMeasureSum],
    show childsMleUnnormPosPDF n γ T θ = childsKernelSum n γ T θ
        (fun D k ↦ max (childsCoeff n D T θ k) 0) 1 (fun k ↦ max (childsTerm3Coeff n γ T θ k) 0)
      from funext fun _ ↦ by simp [childsMleUnnormPosPDF_def, childsKernelSum]]
  exact childsMeasureSum_eq_withDensity n γ T hθ (fun _ _ ↦ le_max_right _ _) zero_le_one
    (fun _ ↦ le_max_right _ _)

/-- `childsNegMeasure` equals `volume.withDensity` of `childsMleUnnormNegPDF`. -/
theorem childsNegMeasure_eq_withDensity (n γ : ℕ) (T : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    childsNegMeasure n γ T θ =
      volume.withDensity fun x ↦ ENNReal.ofReal (childsMleUnnormNegPDF n γ T θ x) := by
  rw [show childsNegMeasure n γ T θ = childsMeasureSum n γ T θ
        (fun D k ↦ max (-childsCoeff n D T θ k) 0) 0 (fun k ↦ max (-childsTerm3Coeff n γ T θ k) 0)
      by simp [childsNegMeasure_def, childsMeasureSum],
    show childsMleUnnormNegPDF n γ T θ = childsKernelSum n γ T θ
        (fun D k ↦ max (-childsCoeff n D T θ k) 0) 0 (fun k ↦ max (-childsTerm3Coeff n γ T θ k) 0)
      from funext fun _ ↦ by simp [childsMleUnnormNegPDF_def, childsKernelSum]]
  exact childsMeasureSum_eq_withDensity n γ T hθ (fun _ _ ↦ le_max_right _ _) le_rfl
    (fun _ ↦ le_max_right _ _)

/-- Characteristic function of a shifted Gamma measure `(gammaMeasure a r).map (· + s)`. -/
theorem charFun_gammaMeasure_map_add_const {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (s t : ℝ) :
    charFun ((gammaMeasure a r).map (· + s)) t = Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) *
      (1 - Complex.I * (t : ℂ) / (r : ℂ)) ^ (-(a : ℂ)) := by
  rw [charFun_map_add_const, TauCeti.Probability.charFun_gammaMeasure ha hr t]
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf

/-- Characteristic function of a shifted Gamma measure with rate `d / θ`. -/
theorem charFun_gammaMeasure_div_map_add_const {d : ℝ} (hd : 0 < d) {θ : ℝ} (hθ : 0 < θ)
    (s t : ℝ) : charFun ((gammaMeasure d (d / θ)).map (· + s)) t =
      Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) *
        (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (d : ℂ)) ^ (-(d : ℂ)) := by
  rw [charFun_gammaMeasure_map_add_const hd (div_pos hd hθ) s t]
  congr 2; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hd.ne', Complex.ofReal_ne_zero.mpr hθ.ne']

private lemma charFun_add_of_fin {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) : charFun (μ + ν) t = charFun μ t + charFun ν t := by
  have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Integrable (fun x : ℝ ↦ Complex.exp ((inner ℝ x t : ℂ) * Complex.I)) ρ := fun ρ _ ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [RCLike.inner_apply, conj_trivial, Complex.norm_exp_ofReal_mul_I])
  simp only [charFun_apply]; exact integral_add_measure (hint μ) (hint ν)

private lemma charFun_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) (t : ℝ) :
    charFun (∑ i ∈ s, μ i) t = ∑ i ∈ s, charFun (μ i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have _ := hμ a (Finset.mem_insert_self a s)
    have _ := isFiniteMeasure_finset_sum s μ fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, charFun_add_of_fin,
      ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)]

private lemma charFun_sum_smul_gammaMap {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ) (shift : ι → ℝ)
    (t : ℝ) : charFun (∑ i ∈ s, ENNReal.ofReal (c i) •
        ((gammaMeasure (d : ℝ) ((d : ℝ) / θ)).map (· + shift i))) t =
      ∑ i ∈ s, (c i : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (shift i : ℂ)) *
        (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (d : ℂ)) ^ (-(d : ℂ))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [charFun_finset_sum _ _ fun i _ ↦ isFiniteMeasure_smul_gammaMap hd hθ (c i) (shift i)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have _ : IsFiniteMeasure ((gammaMeasure (d : ℝ) ((d : ℝ) / θ)).map (· + shift i)) := by
    have _ := isProbabilityMeasure_gammaMeasure hd_pos (div_pos hd_pos hθ)
    exact Measure.isFiniteMeasure_map _ _
  simp only [charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal (hc i hi),
    Complex.real_smul]
  rw [← charFun_apply]
  simpa only [Complex.ofReal_natCast] using
    congrArg ((c i : ℂ) * ·) (charFun_gammaMeasure_div_map_add_const hd_pos hθ (shift i) t)

private lemma charFun_childsMeasureSum {n γ : ℕ} (hγ : 1 ≤ γ) (T : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {w1 : ℕ → ℕ → ℝ} (hw1 : ∀ D k, 0 ≤ w1 D k) {w2 : ℝ} (hw2 : 0 ≤ w2)
    {w3 : ℕ → ℝ} (hw3 : ∀ k, 0 ≤ w3 k) (t : ℝ) :
    charFun (childsMeasureSum n γ T θ w1 w2 w3) t =
      (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), (w1 D k : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (childsShift n D k T : ℂ)) *
          (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (D : ℂ)) ^ (-(D : ℂ)))) +
      (w2 : ℂ) * (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ)) +
      ∑ k ∈ Finset.Icc 1 γ, (w3 k : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (childsShift n γ k T : ℂ)) *
          (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ))) := by
  have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ
  have _ := isFiniteMeasure_finset_sum (Finset.Ico 1 γ) _ fun D hD ↦
    isFiniteMeasure_finset_sum (Finset.range (D + 1)) _ fun k _ ↦
      isFiniteMeasure_smul_gammaMap (Finset.mem_Ico.mp hD).1 hθ (w1 D k) (childsShift n D k T)
  have _ := isProbabilityMeasure_gammaMeasure hγ_pos (div_pos hγ_pos hθ)
  have _ : IsFiniteMeasure (ENNReal.ofReal w2 • gammaMeasure (γ : ℝ) ((γ : ℝ) / θ)) :=
    ⟨by simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)⟩
  have _ := isFiniteMeasure_finset_sum (Finset.Icc 1 γ) _ fun k _ ↦
    isFiniteMeasure_smul_gammaMap hγ hθ (w3 k) (childsShift n γ k T)
  rw [childsMeasureSum, charFun_add_of_fin, charFun_add_of_fin]
  congr 1
  · congr 1
    · rw [charFun_finset_sum _ _ fun D hD ↦ isFiniteMeasure_finset_sum _ _ fun k _ ↦
          isFiniteMeasure_smul_gammaMap (Finset.mem_Ico.mp hD).1 hθ (w1 D k) (childsShift n D k T)]
      exact Finset.sum_congr rfl fun D hD ↦
        charFun_sum_smul_gammaMap _ (fun _ _ ↦ hw1 D _) (Finset.mem_Ico.mp hD).1 hθ _ t
    · simp only [charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal hw2, Complex.real_smul]
      rw [← charFun_apply, TauCeti.Probability.charFun_gammaMeasure hγ_pos (div_pos hγ_pos hθ) t]
      congr 3; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hγ_pos.ne', Complex.ofReal_ne_zero.mpr hθ.ne']
  · exact charFun_sum_smul_gammaMap _ (fun _ _ ↦ hw3 _) hγ hθ _ t

/-- Closed-form characteristic function of the signed unnormalized Childs et al. (2003) measure
`childsPosMeasure - childsNegMeasure` matching Equation (16). -/
theorem charFun_childsPosMeasure_sub_charFun_childsNegMeasure
    {n γ : ℕ} (hγ : 1 ≤ γ) (T : ℝ) {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    charFun (childsPosMeasure n γ T θ) t - charFun (childsNegMeasure n γ T θ) t =
      (∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), (childsCoeff n D T θ k : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (childsShift n D k T : ℂ)) *
        (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (D : ℂ)) ^ (-(D : ℂ))) +
      (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ)) +
      ∑ k ∈ Finset.Icc 1 γ, (childsTerm3Coeff n γ T θ k : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (childsShift n γ k T : ℂ)) *
        (1 - Complex.I * (t : ℂ) * (θ : ℂ) / (γ : ℂ)) ^ (-(γ : ℂ)) := by
  have hsub : ∀ (s : Finset ℕ) (a : ℕ → ℝ) (b : ℕ → ℂ),
      (∑ i ∈ s, ((max (a i) 0 : ℝ) : ℂ) * b i) - (∑ i ∈ s, ((max (-a i) 0 : ℝ) : ℂ) * b i) =
        ∑ i ∈ s, (a i : ℂ) * b i := fun s a b ↦ by
    simp [← Finset.sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub,
      max_zero_sub_max_neg_zero_eq_self]
  rw [show childsPosMeasure n γ T θ = childsMeasureSum n γ T θ
        (fun D k ↦ max (childsCoeff n D T θ k) 0) 1 (fun k ↦ max (childsTerm3Coeff n γ T θ k) 0)
      by simp [childsPosMeasure_def, childsMeasureSum],
    show childsNegMeasure n γ T θ = childsMeasureSum n γ T θ
        (fun D k ↦ max (-childsCoeff n D T θ k) 0) 0 (fun k ↦ max (-childsTerm3Coeff n γ T θ k) 0)
      by simp [childsNegMeasure_def, childsMeasureSum],
    charFun_childsMeasureSum hγ T hθ (fun _ _ ↦ le_max_right _ _) zero_le_one
      (fun _ ↦ le_max_right _ _) t,
    charFun_childsMeasureSum hγ T hθ (fun _ _ ↦ le_max_right _ _) le_rfl
      (fun _ ↦ le_max_right _ _) t]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
  rw [show ∀ a1 m b1 a2 b2 : ℂ, (a1 + m + b1) - (a2 + b2) = (a1 - a2) + m + (b1 - b2) from
    fun _ _ _ _ _ ↦ by ring]
  congr 1
  · congr 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (hsub _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · exact (hsub _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)

end SignedDecomposition

/-! ### Combinatorial Identities -/

section Combinatorics

private lemma sum_neg_one_pow_choose_succ (d : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ) * f k =
      ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) * (f k - f (k + 1)) := by
  have h1 : ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) * f k =
      f 0 + ∑ k ∈ Finset.range d, (-1 : ℝ) ^ (k + 1) * (d.choose (k + 1) : ℝ) * f (k + 1) := by
    rw [Finset.sum_range_succ']; simp [add_comm]
  have h2 : ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) * f (k + 1) =
      (∑ k ∈ Finset.range d, (-1 : ℝ) ^ k * (d.choose k : ℝ) * f (k + 1)) +
        (-1 : ℝ) ^ d * f (d + 1) := by rw [Finset.sum_range_succ]; simp
  have h3 : ∑ k ∈ Finset.range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ) * f k =
      f 0 + (∑ k ∈ Finset.range d, (-1 : ℝ) ^ (k + 1) * ((d + 1).choose (k + 1) : ℝ) * f (k + 1)) +
        (-1 : ℝ) ^ (d + 1) * f (d + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp; ring
  have hmid : (∑ k ∈ Finset.range d, (-1 : ℝ) ^ (k + 1) * (d.choose (k + 1) : ℝ) * f (k + 1)) -
      (∑ k ∈ Finset.range d, (-1 : ℝ) ^ k * (d.choose k : ℝ) * f (k + 1)) =
      ∑ k ∈ Finset.range d, (-1 : ℝ) ^ (k + 1) * ((d + 1).choose (k + 1) : ℝ) * f (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
  rw [h3, show ∀ a s1 s2 b : ℝ, (a + s1) - (s2 + b) = a + (s1 - s2) - b from fun _ _ _ _ ↦ by ring,
    hmid, pow_succ]; ring

/-- Finite-difference annihilation of monomials of degree strictly below `d`. -/
theorem sum_neg_one_pow_choose_mul_pow_eq_zero {d m : ℕ} (hm : m < d) :
    ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) * (k : ℝ) ^ m = 0 := by
  induction d generalizing m with
  | zero => omega
  | succ d ih =>
    rw [sum_neg_one_pow_choose_succ]; cases m with
    | zero => simp
    | succ m =>
      have hdiff : ∀ k : ℕ, (k : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1) =
          -∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℝ) * (k : ℝ) ^ j := fun k ↦ by
        have hbin := add_pow (k : ℝ) 1 (m + 1)
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero] at hbin
        simp only [one_pow, mul_one, Nat.cast_one] at hbin
        rw [Finset.sum_congr rfl fun j _ ↦ mul_comm ((k : ℝ) ^ j) _] at hbin; push_cast; linarith
      simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hzero := ih (by have := Finset.mem_range.mp hj; omega : j < d)
      calc _ = ((m + 1).choose j : ℝ) *
          ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) * (k : ℝ) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [hzero, mul_zero]

private lemma sum_neg_one_pow_choose_mul_affine_pow_eq_zero {d m : ℕ} (hm : m < d) (a b : ℝ) :
    ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) * (a + b * (k : ℝ)) ^ m = 0 := by
  have hbin : ∀ k : ℕ, (a + b * (k : ℝ)) ^ m = ∑ j ∈ Finset.range (m + 1),
      ((m.choose j : ℝ) * a ^ (m - j) * b ^ j) * (k : ℝ) ^ j := fun k ↦ by
    rw [add_comm a (b * k), add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  simp_rw [hbin, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hzero := sum_neg_one_pow_choose_mul_pow_eq_zero
    (by have := Finset.mem_range.mp hj; omega : j < d)
  calc _ = ((m.choose j : ℝ) * a ^ (m - j) * b ^ j) *
      ∑ k ∈ Finset.range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) * (k : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [hzero, mul_zero]

private def childsTailPolyP (n γ : ℕ) (v : ℝ) : ℝ :=
  ∑ D ∈ Finset.range γ, (n.choose D : ℝ) * v ^ (n - D) * (1 - v) ^ D

private def childsTailPolyQ (n γ : ℕ) (v : ℝ) : ℝ :=
  (γ : ℝ) * (n.choose γ : ℝ) * ∑ j ∈ Finset.range γ,
    (-1 : ℝ) ^ j * ((γ - 1).choose j : ℝ) * v ^ (n - γ + 1 + j) / ((n - γ + 1 + j : ℕ) : ℝ)

private lemma childsTailPolyP_eq_childsTailPolyQ {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    (v : ℝ) : childsTailPolyP n γ v = childsTailPolyQ n γ v := by
  have hP : ∀ x : ℝ, HasDerivAt (childsTailPolyP n γ)
      ((γ : ℝ) * (n.choose γ : ℝ) * x ^ (n - γ) * (1 - x) ^ (γ - 1)) x := fun x ↦ by
    let tele : ℕ → ℝ := fun D ↦ (D : ℝ) * (n.choose D : ℝ) * x ^ (n - D) * (1 - x) ^ (D - 1)
    have hterm : ∀ D ∈ Finset.range γ, HasDerivAt
        (fun t : ℝ ↦ (n.choose D : ℝ) * t ^ (n - D) * (1 - t) ^ D) (tele (D + 1) - tele D) x := by
      intro D hD
      have hDn : D < n := lt_of_lt_of_le (Finset.mem_range.mp hD) hγn
      have h1 := hasDerivAt_pow (n - D) x
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ D) ((D : ℝ) * (1 - x) ^ (D - 1) * (-1)) x :=
        (hasDerivAt_pow D (1 - x)).comp x
          (by simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x))
      have hmul : HasDerivAt (fun t : ℝ ↦ (n.choose D : ℝ) * t ^ (n - D) * (1 - t) ^ D)
          ((n.choose D : ℝ) * ((((n - D : ℕ) : ℝ) * x ^ (n - D - 1)) * (1 - x) ^ D +
            x ^ (n - D) * ((D : ℝ) * (1 - x) ^ (D - 1) * (-1)))) x := by
        simpa only [mul_assoc] using (h1.fun_mul h2).const_mul (n.choose D : ℝ)
      refine hmul.congr_deriv ?_
      have hch : ((D + 1 : ℕ) : ℝ) * (n.choose (D + 1) : ℝ) =
          (n.choose D : ℝ) * ((n - D : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [Nat.choose_succ_right_eq n D] :
          (D + 1) * n.choose (D + 1) = n.choose D * (n - D))
      dsimp only [tele]; rw [show n - (D + 1) = n - D - 1 by omega, Nat.add_sub_cancel, hch]; ring
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_range_sub (f := tele) γ]; dsimp only [tele]; simp
  have hQ : ∀ x : ℝ, HasDerivAt (childsTailPolyQ n γ)
      ((γ : ℝ) * (n.choose γ : ℝ) * x ^ (n - γ) * (1 - x) ^ (γ - 1)) x := fun x ↦ by
    have hterm : ∀ j ∈ Finset.range γ, HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ j *
        ((γ - 1).choose j : ℝ) * t ^ (n - γ + 1 + j) / ((n - γ + 1 + j : ℕ) : ℝ))
        ((-1 : ℝ) ^ j * ((γ - 1).choose j : ℝ) * x ^ (n - γ + j)) x := fun j _ ↦ by
      have hp : (0 : ℝ) < ((n - γ + 1 + j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - γ + 1 + j)
      refine (((hasDerivAt_pow (n - γ + 1 + j) x).const_mul _).div_const _).congr_deriv ?_
      rw [show n - γ + 1 + j - 1 = n - γ + j by omega]; field_simp [hp.ne']
    refine ((HasDerivAt.fun_sum hterm).const_mul _).congr_deriv ?_
    have hadd := add_pow (-x) 1 (γ - 1)
    rw [show -x + 1 = 1 - x by ring, show (γ - 1) + 1 = γ by omega] at hadd
    have hbin : ∑ j ∈ Finset.range γ, (-1 : ℝ) ^ j * ((γ - 1).choose j : ℝ) * x ^ (n - γ + j) =
        x ^ (n - γ) * (1 - x) ^ (γ - 1) := by
      rw [hadd, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_add, neg_eq_neg_one_mul, mul_pow, one_pow, mul_one]; ring
    rw [hbin]; ring
  have hdiff : ∀ x : ℝ, HasDerivAt (fun t ↦ childsTailPolyP n γ t - childsTailPolyQ n γ t) 0 x :=
    fun x ↦ by simpa only [sub_self] using (hP x).fun_sub (hQ x)
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hdiff x).differentiableAt)
    (fun x ↦ (hdiff x).deriv) v 0
  have hP0 : childsTailPolyP n γ 0 = 0 := Finset.sum_eq_zero fun D hD ↦ by
    rw [zero_pow (by have := Finset.mem_range.mp hD; omega : n - D ≠ 0), mul_zero, zero_mul]
  have hQ0 : childsTailPolyQ n γ 0 = 0 := mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ by
    rw [zero_pow (by omega : n - γ + 1 + j ≠ 0), mul_zero, zero_div])
  linarith [hconst, hP0, hQ0]

/-- Beta-binomial alternating-sum identity for `1 ≤ γ ≤ n`. -/
theorem gamma_choose_sum_neg_one_pow_div_eq_one {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n) :
    (γ : ℝ) * (n.choose γ : ℝ) * ∑ j ∈ Finset.range γ,
      (-1 : ℝ) ^ j * ((γ - 1).choose j : ℝ) / ((n - γ + 1 + j : ℕ) : ℝ) = 1 := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hγ₁
  have hPQ := (childsTailPolyP_eq_childsTailPolyQ (by omega) hγn 1).symm
  have hP1 : childsTailPolyP n (g + 1) 1 = 1 := by
    rw [childsTailPolyP, Finset.sum_range_succ']
    rw [Finset.sum_eq_zero (s := Finset.range g) fun D _ ↦ by
      rw [sub_self, zero_pow (Nat.succ_ne_zero D), mul_zero]]
    simp
  rw [hP1, childsTailPolyQ] at hPQ; simpa only [one_pow, mul_one] using hPQ

end Combinatorics

/-! ### Support Vanishing and Left-Continuity -/

section SupportAndContinuity

/-- `childsMlePDF` vanishes on `(-∞, 0]` whenever `γ ≤ n` and `0 ≤ T`. -/
theorem childsMlePDF_eq_zero_of_nonpos {n γ : ℕ} (hγn : γ ≤ n) {T : ℝ}
    (hT : 0 ≤ T) (θ : ℝ) {x : ℝ} (hx : x ≤ 0) : childsMlePDF n γ T θ x = 0 := by
  rw [childsMlePDF_def, childsMleUnnormPDF_def]
  have h1 : ∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
      childsCoeff n D T θ k * childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ) =
      0 := Finset.sum_eq_zero fun D hD ↦ Finset.sum_eq_zero fun k _ ↦ by
    rw [childsGammaKernel_of_nonpos _ _ (sub_nonpos.mpr
      (hx.trans (childsShift_nonneg ((Finset.mem_Ico.mp hD).2.le.trans hγn) hT))), mul_zero]
  have h3 : ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k *
      childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [childsGammaKernel_of_nonpos _ _ (sub_nonpos.mpr (hx.trans (childsShift_nonneg hγn hT))),
        mul_zero]
  rw [h1, childsGammaKernel_of_nonpos _ _ hx, h3]; simp

private lemma exp_coeff_mul_exp_kernel_eq {n d k : ℕ} (hd₁ : 1 ≤ d) (hdn : d ≤ n)
    {T θ x : ℝ} (hθ : θ ≠ 0) :
    Real.exp (-T / θ) ^ (n - d + k) * Real.exp (-((d : ℝ) / θ) * (x - childsShift n d k T)) =
      Real.exp (-((d : ℝ) * x / θ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; rw [childsShift_def, Nat.cast_add, Nat.cast_sub hdn]; field_simp [hd_ne, hθ]; ring

private lemma childsMle_term1_eq_zero_of_gt_mul {n γ : ℕ} (hγn : γ ≤ n)
    {T θ x : ℝ} (hT : 0 < T) (hθ : 0 < θ) (hx : (n : ℝ) * T < x) :
    ∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), childsCoeff n D T θ k *
      childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ) = 0 := by
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  have hD1 : 1 ≤ D := (Finset.mem_Ico.mp hD).1
  have hDn : D ≤ n := (Finset.mem_Ico.mp hD).2.le.trans hγn
  let C : ℝ := (n.choose D : ℝ) *
    (((D : ℝ) / θ) ^ (D : ℝ) / Real.Gamma (D : ℝ) * Real.exp (-((D : ℝ) * x / θ)))
  have hrew : ∀ k ∈ Finset.range (D + 1),
      childsCoeff n D T θ k * childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ) =
        C * ((-1 : ℝ) ^ k * (D.choose k : ℝ) *
          ((x - ((n : ℝ) - (D : ℝ)) * T / (D : ℝ)) + (-T / (D : ℝ)) * (k : ℝ)) ^ (D - 1)) := by
    intro k hk
    have hx_s : 0 < x - childsShift n D k T := sub_pos.mpr
      ((childsShift_le_mul hD1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hT.le).trans_lt hx)
    rw [childsCoeff_def, childsGammaKernel_of_pos _ _ hx_s]
    have hexp := exp_coeff_mul_exp_kernel_eq hD1 hDn (k := k) (T := T) (θ := θ) (x := x) hθ.ne'
    have hrpow : (x - childsShift n D k T) ^ ((D : ℝ) - 1) =
        ((x - ((n : ℝ) - (D : ℝ)) * T / (D : ℝ)) + (-T / (D : ℝ)) * (k : ℝ)) ^ (D - 1) := by
      rw [show x - childsShift n D k T =
          (x - ((n : ℝ) - (D : ℝ)) * T / (D : ℝ)) + (-T / (D : ℝ)) * (k : ℝ) by
          rw [childsShift_def]; ring,
        show (D : ℝ) - 1 = ((D - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hD1, Nat.cast_one],
        Real.rpow_natCast]
    dsimp only [C]
    calc _ = (n.choose D : ℝ) * (((D : ℝ) / θ) ^ (D : ℝ) / Real.Gamma (D : ℝ) *
        (Real.exp (-T / θ) ^ (n - D + k) *
          Real.exp (-((D : ℝ) / θ) * (x - childsShift n D k T)))) *
        ((-1 : ℝ) ^ k * (D.choose k : ℝ) * (x - childsShift n D k T) ^ ((D : ℝ) - 1)) := by ring
      _ = _ := by rw [hexp, hrpow]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
    sum_neg_one_pow_choose_mul_affine_pow_eq_zero (by omega : D - 1 < D), mul_zero]

/-- `childsMlePDF` vanishes on `(n * T, ∞)` whenever `1 ≤ γ ≤ n`, `0 < T`, and `0 < θ`. -/
theorem childsMlePDF_eq_zero_of_gt_mul {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) {x : ℝ} (hx : (n : ℝ) * T < x) :
    childsMlePDF n γ T θ x = 0 := by
  rw [childsMlePDF_def, childsMleUnnormPDF_def, childsMle_term1_eq_zero_of_gt_mul hγn hT hθ hx]
  have hx_pos : 0 < x := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hT.le) hx
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hγ₁
  let P : ℝ := (((g + 1 : ℕ) : ℝ) / θ) ^ ((g + 1 : ℕ) : ℝ) /
    Real.Gamma ((g + 1 : ℕ) : ℝ) * Real.exp (-(((g + 1 : ℕ) : ℝ) * x / θ))
  have hshift_eq : ∑ k ∈ Finset.Icc 1 (g + 1), childsTerm3Coeff n (g + 1) T θ k *
        childsGammaKernel (x - childsShift n (g + 1) k T)
          (((g + 1 : ℕ) : ℝ) / θ) ((g + 1 : ℕ) : ℝ) =
      P * ∑ j ∈ Finset.range (g + 1), ((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
        ((-1 : ℝ) ^ (j + 1) * (g.choose j : ℝ) / ((n - (g + 1) + 1 + j : ℕ) : ℝ)) *
        (x + (-T / ((g + 1 : ℕ) : ℝ)) * ((n - (g + 1) + 1 : ℕ) + (j : ℝ))) ^ g := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ (by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ (by rw [Finset.mem_Icc] at hk₁ hk₂; omega))
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
        rw [Finset.mem_range] at hj; omega⟩, by omega⟩) ?_
    intro k hk; rw [Finset.mem_Icc] at hk
    have hx_s : 0 < x - childsShift n (g + 1) k T :=
      sub_pos.mpr ((childsShift_le_mul (by omega) hk.2 hT.le).trans_lt hx)
    rw [childsTerm3Coeff_def, childsGammaKernel_of_pos _ _ hx_s]
    have hexp := exp_coeff_mul_exp_kernel_eq (by omega) hγn (T := T) (θ := θ) (x := x) hθ.ne'
      (k := k)
    have hlin : x - childsShift n (g + 1) k T =
        x + (-T / ((g + 1 : ℕ) : ℝ)) * ((n - (g + 1) + 1 : ℕ) + ((k - 1 : ℕ) : ℝ)) := by
      rw [childsShift_def]
      have hsub1 : (n : ℝ) - ((g + 1 : ℕ) : ℝ) + (k : ℝ) =
          ((n - (g + 1) + 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add (n - (g + 1)) 1, Nat.cast_sub hγn, Nat.cast_sub hk.1, Nat.cast_one]; ring
      rw [hsub1]; ring
    have hrpow : (x - childsShift n (g + 1) k T) ^ (((g + 1 : ℕ) : ℝ) - 1) =
        (x + (-T / ((g + 1 : ℕ) : ℝ)) * ((n - (g + 1) + 1 : ℕ) + ((k - 1 : ℕ) : ℝ))) ^ g := by
      rw [hlin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
    dsimp only [P]
    calc _ = (((g + 1 : ℕ) : ℝ) / θ) ^ ((g + 1 : ℕ) : ℝ) / Real.Gamma ((g + 1 : ℕ) : ℝ) *
          (Real.exp (-T / θ) ^ (n - (g + 1) + k) *
            Real.exp (-(((g + 1 : ℕ) : ℝ) / θ) * (x - childsShift n (g + 1) k T))) *
          (((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
            ((-1 : ℝ) ^ k * (g.choose (k - 1) : ℝ) / ((n - (g + 1) + k : ℕ) : ℝ)) *
            (x - childsShift n (g + 1) k T) ^ (((g + 1 : ℕ) : ℝ) - 1)) := by
          rw [Nat.add_sub_cancel]; ring
      _ = _ := by
          rw [hexp, hrpow, show k - 1 + 1 = k by omega,
            show n - (g + 1) + k = n - (g + 1) + 1 + (k - 1) by omega]
  have hpow : ∀ j : ℕ, (x + (-T / ((g + 1 : ℕ) : ℝ)) * ((n - (g + 1) + 1 : ℕ) + (j : ℝ))) ^ g =
      ∑ m ∈ Finset.range (g + 1), (g.choose m : ℝ) * x ^ (g - m) * (-T / ((g + 1 : ℕ) : ℝ)) ^ m *
        ((n - (g + 1) + 1 : ℕ) + (j : ℝ)) ^ m := fun j ↦ by
    rw [add_comm x _, add_pow]; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
  have hbin_sum : (∑ j ∈ Finset.range (g + 1), ((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
      ((-1 : ℝ) ^ (j + 1) * (g.choose j : ℝ) / ((n - (g + 1) + 1 + j : ℕ) : ℝ)) *
      (x + (-T / ((g + 1 : ℕ) : ℝ)) * ((n - (g + 1) + 1 : ℕ) + (j : ℝ))) ^ g) = -(x ^ g) := by
    simp_rw [hpow, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_range_succ']
    have htail : ∑ m ∈ Finset.range g, ∑ j ∈ Finset.range (g + 1),
        ((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
          ((-1 : ℝ) ^ (j + 1) * (g.choose j : ℝ) / ((n - (g + 1) + 1 + j : ℕ) : ℝ)) *
          ((g.choose (m + 1) : ℝ) * x ^ (g - (m + 1)) * (-T / ((g + 1 : ℕ) : ℝ)) ^ (m + 1) *
            ((n - (g + 1) + 1 : ℕ) + (j : ℝ)) ^ (m + 1)) = 0 := Finset.sum_eq_zero fun m hm ↦ by
      let K : ℝ := -(((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
        (g.choose (m + 1) : ℝ) * x ^ (g - (m + 1)) * (-T / ((g + 1 : ℕ) : ℝ)) ^ (m + 1))
      have hinner : ∑ j ∈ Finset.range (g + 1),
          ((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
            ((-1 : ℝ) ^ (j + 1) * (g.choose j : ℝ) / ((n - (g + 1) + 1 + j : ℕ) : ℝ)) *
            ((g.choose (m + 1) : ℝ) * x ^ (g - (m + 1)) * (-T / ((g + 1 : ℕ) : ℝ)) ^ (m + 1) *
              ((n - (g + 1) + 1 : ℕ) + (j : ℝ)) ^ (m + 1)) =
          K * ∑ j ∈ Finset.range (g + 1), (-1 : ℝ) ^ j * (g.choose j : ℝ) *
            (((n - (g + 1) + 1 : ℕ) : ℝ) + 1 * (j : ℝ)) ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hden : ((n - (g + 1) + 1 + j : ℕ) : ℝ) = ((n - (g + 1) + 1 : ℕ) : ℝ) + (j : ℝ) := by
          push_cast; rfl
        have hne : ((n - (g + 1) + 1 : ℕ) : ℝ) + (j : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (n - (g + 1) + 1 + j : ℕ) := by
            exact_mod_cast (by omega : 0 < n - (g + 1) + 1 + j)
          linarith
        dsimp only [K]
        rw [hden, pow_succ (-1 : ℝ) j, pow_succ (((n - (g + 1) + 1 : ℕ) : ℝ) + (j : ℝ)) m, one_mul]
        field_simp [hne]
      rw [hinner, sum_neg_one_pow_choose_mul_affine_pow_eq_zero (Finset.mem_range.mp hm), mul_zero]
    have hhead : ∑ j ∈ Finset.range (g + 1), ((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
        ((-1 : ℝ) ^ (j + 1) * (g.choose j : ℝ) / ((n - (g + 1) + 1 + j : ℕ) : ℝ)) *
        ((g.choose 0 : ℝ) * x ^ (g - 0) * (-T / ((g + 1 : ℕ) : ℝ)) ^ 0 *
          ((n - (g + 1) + 1 : ℕ) + (j : ℝ)) ^ 0) = -(x ^ g) := by
      have hrew : ∀ j : ℕ, ((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
          ((-1 : ℝ) ^ (j + 1) * (g.choose j : ℝ) / ((n - (g + 1) + 1 + j : ℕ) : ℝ)) *
          ((g.choose 0 : ℝ) * x ^ (g - 0) * (-T / ((g + 1 : ℕ) : ℝ)) ^ 0 *
            ((n - (g + 1) + 1 : ℕ) + (j : ℝ)) ^ 0) =
          -(x ^ g) * (((g + 1 : ℕ) : ℝ) * (n.choose (g + 1) : ℝ) *
            ((-1 : ℝ) ^ j * (g.choose j : ℝ) / ((n - (g + 1) + 1 + j : ℕ) : ℝ))) := fun j ↦ by
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one,
          one_mul, pow_succ]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      have hbeta := gamma_choose_sum_neg_one_pow_div_eq_one (by omega : 1 ≤ g + 1) hγn
      rw [Nat.add_sub_cancel] at hbeta; rw [hbeta, mul_one]
    rw [htail, zero_add, hhead]
  have h3 : ∑ k ∈ Finset.Icc 1 (g + 1), childsTerm3Coeff n (g + 1) T θ k *
      childsGammaKernel (x - childsShift n (g + 1) k T) (((g + 1 : ℕ) : ℝ) / θ) ((g + 1 : ℕ) : ℝ) =
      -childsGammaKernel x (((g + 1 : ℕ) : ℝ) / θ) ((g + 1 : ℕ) : ℝ) := by
    rw [hshift_eq, hbin_sum, childsGammaKernel_of_pos _ _ hx_pos,
      show x ^ (((g + 1 : ℕ) : ℝ) - 1) = x ^ g by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast],
      show -(((g + 1 : ℕ) : ℝ) / θ) * x = -(((g + 1 : ℕ) : ℝ) * x / θ) by ring]
    dsimp only [P]; ring
  rw [h3, zero_add, add_neg_cancel, mul_zero]

private lemma continuousWithinAt_Iic_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (x : ℝ) (hf : ∀ i ∈ s, ContinuousWithinAt (f i) (Set.Iic x) x) :
    ContinuousWithinAt (fun y ↦ ∑ i ∈ s, f i y) (Set.Iic x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `childsMlePDF` is left-continuous at every point `x : ℝ`. -/
theorem continuousWithinAt_Iic_childsMlePDF (n γ : ℕ) (T θ x : ℝ) :
    ContinuousWithinAt (childsMlePDF n γ T θ) (Set.Iic x) x := by
  have hsub : ∀ s p t : ℝ,
      ContinuousWithinAt (fun y ↦ childsGammaKernel (y - s) p t) (Set.Iic x) x := fun s p t ↦
    (continuousWithinAt_Iic_childsGammaKernel (x - s) p t).comp (f := fun y ↦ y - s)
      (continuousWithinAt_id.fun_sub continuousWithinAt_const) fun _ hy ↦ sub_le_sub_right hy s
  refine continuousWithinAt_const.fun_mul (((continuousWithinAt_Iic_finset_sum _ _ x fun _ _ ↦
    continuousWithinAt_Iic_finset_sum _ _ x fun _ _ ↦ continuousWithinAt_const.fun_mul
      (hsub _ _ _)).fun_add
    (continuousWithinAt_Iic_childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ))).fun_add
    (continuousWithinAt_Iic_finset_sum _ _ x fun _ _ ↦
      continuousWithinAt_const.fun_mul (hsub _ _ _)))

end SupportAndContinuity

/-! ### Integrability and Exact Moments (Equations (16)--(18)) -/

section IntegrabilityAndMoments

private lemma integrable_smul_childsGammaKernel_sub_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (s : ℝ) {f : ℝ → ℝ} : Integrable (fun x ↦ f x * childsGammaKernel (x - s) r a) ↔
      Integrable (fun y ↦ f (y + s)) (gammaMeasure a r) := by
  have hshift : Integrable (fun x ↦ f x * childsGammaKernel (x - s) r a) ↔
      Integrable (fun y ↦ f (y + s) * childsGammaKernel y r a) :=
    ⟨fun h ↦ (h.comp_add_right s).congr (.of_forall fun _ ↦ by simp),
     fun h ↦ (h.comp_add_right (-s)).congr (.of_forall fun _ ↦ by simp [sub_eq_add_neg])⟩
  have hae : (fun y ↦ f (y + s) * childsGammaKernel y r a) =ᵐ[volume]
      fun y ↦ gammaPDFReal a r y • f (y + s) := by
    filter_upwards [childsGammaKernel_ae_eq_gammaPDFReal r a] with _ hy
    rw [hy, smul_eq_mul, mul_comm]
  rw [hshift, integrable_congr hae, TauCeti.Probability.integrable_gammaMeasure_iff ha hr]

private lemma integral_mul_childsGammaKernel_sub {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (s : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x * childsGammaKernel (x - s) r a = ∫ y, f (y + s) ∂gammaMeasure a r := by
  rw [← integral_add_right_eq_self (fun x ↦ f x * childsGammaKernel (x - s) r a) s]
  simp only [add_sub_cancel_right]
  have hae : (fun y ↦ f (y + s) * childsGammaKernel y r a) =ᵐ[volume]
      fun y ↦ gammaPDFReal a r y • f (y + s) := by
    filter_upwards [childsGammaKernel_ae_eq_gammaPDFReal r a] with _ hy
    rw [hy, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hae, TauCeti.Probability.integral_gammaMeasure_eq ha hr]

private lemma integrable_pow_mul_childsGammaKernel_sub {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (s : ℝ) (m : ℕ) (hm : m ≤ 2) :
    Integrable (fun x : ℝ ↦ x ^ m * childsGammaKernel (x - s) ((d : ℝ) / θ) (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hr_pos : 0 < (d : ℝ) / θ := div_pos hd_pos hθ
  refine (integrable_smul_childsGammaKernel_sub_iff hd_pos hr_pos s).mpr ?_
  have _ := isProbabilityMeasure_gammaMeasure hd_pos hr_pos
  have hi1 : Integrable (fun y : ℝ ↦ y) (gammaMeasure (d : ℝ) ((d : ℝ) / θ)) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hd_pos hr_pos 1
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · simp only [pow_zero]; exact integrable_const _
  · simp only [pow_one]; exact hi1.fun_add (integrable_const s)
  · exact (((TauCeti.Probability.integrable_pow_gammaMeasure hd_pos hr_pos 2).fun_add
      (hi1.const_mul (2 * s))).fun_add (integrable_const (s ^ 2))).congr
      (.of_forall fun _ ↦ by ring)

private lemma integrable_pow_mul_parts {n γ : ℕ} (hγ₁ : 1 ≤ γ) (T : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (m : ℕ) (hm : m ≤ 2) :
    Integrable (fun x : ℝ ↦ ∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
        childsCoeff n D T θ k *
          (x ^ m * childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ))) ∧
      Integrable (fun x : ℝ ↦ x ^ m * childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ)) ∧
      Integrable (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k *
        (x ^ m * childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ))) :=
  ⟨integrable_finsetSum _ fun D hD ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_pow_mul_childsGammaKernel_sub (Finset.mem_Ico.mp hD).1 hθ _ m hm).const_mul _,
   by simpa only [sub_zero] using integrable_pow_mul_childsGammaKernel_sub hγ₁ hθ 0 m hm,
   integrable_finsetSum _ fun k _ ↦
      (integrable_pow_mul_childsGammaKernel_sub hγ₁ hθ _ m hm).const_mul _⟩

private lemma integrable_pow_mul_childsMlePDF {n γ : ℕ} (hγ₁ : 1 ≤ γ) (T : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (m : ℕ) (hm : m ≤ 2) :
    Integrable (fun x : ℝ ↦ x ^ m * childsMlePDF n γ T θ x) := by
  obtain ⟨h1, h2, h3⟩ := integrable_pow_mul_parts (n := n) hγ₁ T hθ m hm
  refine (((h1.fun_add h2).fun_add h3).const_mul (1 - Real.exp (-T / θ) ^ n)⁻¹).congr
    (.of_forall fun _ ↦ ?_)
  dsimp only
  simp only [childsMlePDF_def, childsMleUnnormPDF_def, Finset.mul_sum, mul_add, mul_left_comm]

/-- `childsMlePDF n γ T θ` is integrable on `ℝ` whenever `1 ≤ γ` and `0 < θ`. -/
theorem integrable_childsMlePDF (n γ : ℕ) (hγ₁ : 1 ≤ γ) (T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (childsMlePDF n γ T θ) := by
  simpa using integrable_pow_mul_childsMlePDF hγ₁ T hθ 0 (by omega)

/-- `x ↦ x * childsMlePDF n γ T θ x` is integrable on `ℝ` whenever `1 ≤ γ` and `0 < θ`. -/
theorem integrable_mul_childsMlePDF (n γ : ℕ) (hγ₁ : 1 ≤ γ) (T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun x ↦ x * childsMlePDF n γ T θ x) := by
  simpa using integrable_pow_mul_childsMlePDF hγ₁ T hθ 1 (by omega)

/-- `x ↦ x ^ 2 * childsMlePDF n γ T θ x` is integrable on `ℝ` whenever `1 ≤ γ` and `0 < θ`. -/
theorem integrable_sq_mul_childsMlePDF (n γ : ℕ) (hγ₁ : 1 ≤ γ) (T : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun x ↦ x ^ 2 * childsMlePDF n γ T θ x) :=
  integrable_pow_mul_childsMlePDF hγ₁ T hθ 2 le_rfl

private lemma integral_pow_mul_childsMlePDF_eq {n γ : ℕ} (hγ₁ : 1 ≤ γ) (T : ℝ) {θ : ℝ}
    (hθ : 0 < θ) (m : ℕ) (hm : m ≤ 2) (val : ℕ → ℝ → ℝ)
    (hval : ∀ d : ℕ, 1 ≤ d → ∀ s : ℝ,
      ∫ y : ℝ, (y + s) ^ m ∂gammaMeasure (d : ℝ) ((d : ℝ) / θ) = val d s) :
    ∫ x : ℝ, x ^ m * childsMlePDF n γ T θ x =
      (1 - Real.exp (-T / θ) ^ n)⁻¹ * ((∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
        childsCoeff n D T θ k * val D (childsShift n D k T)) + val γ 0 +
        ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k * val γ (childsShift n γ k T)) := by
  have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ₁
  obtain ⟨hi1, hi2, hi3⟩ := integrable_pow_mul_parts (n := n) hγ₁ T hθ m hm
  have hpt : (fun x : ℝ ↦ x ^ m * childsMlePDF n γ T θ x) = fun x ↦
      (1 - Real.exp (-T / θ) ^ n)⁻¹ * ((∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1),
        childsCoeff n D T θ k *
          (x ^ m * childsGammaKernel (x - childsShift n D k T) ((D : ℝ) / θ) (D : ℝ))) +
        x ^ m * childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ) + ∑ k ∈ Finset.Icc 1 γ,
          childsTerm3Coeff n γ T θ k *
            (x ^ m * childsGammaKernel (x - childsShift n γ k T) ((γ : ℝ) / θ) (γ : ℝ))) := by
    ext x
    simp only [childsMlePDF_def, childsMleUnnormPDF_def, Finset.mul_sum, mul_add, mul_left_comm]
  rw [hpt, integral_const_mul, integral_add (hi1.fun_add hi2) hi3, integral_add hi1 hi2]
  congr 1; congr 1
  · congr 1
    · rw [integral_finsetSum _ fun D hD ↦ integrable_finsetSum _ fun k _ ↦
          (integrable_pow_mul_childsGammaKernel_sub (Finset.mem_Ico.mp hD).1 hθ _ m hm).const_mul _]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hD1 : 1 ≤ D := (Finset.mem_Ico.mp hD).1
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
      rw [integral_finsetSum _ fun k _ ↦
          (integrable_pow_mul_childsGammaKernel_sub hD1 hθ _ m hm).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul,
          integral_mul_childsGammaKernel_sub hD_pos (div_pos hD_pos hθ) _ (fun x ↦ x ^ m),
          hval D hD1 _]
    · rw [show ∫ x : ℝ, x ^ m * childsGammaKernel x ((γ : ℝ) / θ) (γ : ℝ) =
          ∫ y : ℝ, (y + 0) ^ m ∂gammaMeasure (γ : ℝ) ((γ : ℝ) / θ) by
        simpa only [sub_zero] using
          integral_mul_childsGammaKernel_sub hγ_pos (div_pos hγ_pos hθ) 0 (fun x ↦ x ^ m),
        hval γ hγ₁ 0]
  · rw [integral_finsetSum _ fun k _ ↦
        (integrable_pow_mul_childsGammaKernel_sub hγ₁ hθ _ m hm).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul,
        integral_mul_childsGammaKernel_sub hγ_pos (div_pos hγ_pos hθ) _ (fun x ↦ x ^ m),
        hval γ hγ₁ _]

/-- The normalized Childs et al. (2003) conditional MLE density integrates to `1` over `ℝ`. -/
theorem integral_childsMlePDF_eq_one {n γ : ℕ} (hγ₁ : 1 ≤ γ) (hγn : γ ≤ n)
    {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) : ∫ x, childsMlePDF n γ T θ x = 1 := by
  have h0 : ∫ x, (x : ℝ) ^ 0 * childsMlePDF n γ T θ x = (1 - Real.exp (-T / θ) ^ n)⁻¹ *
      ((∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), childsCoeff n D T θ k) + 1 +
        ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k) := by
    refine (integral_pow_mul_childsMlePDF_eq (n := n) hγ₁ T hθ 0 (by omega)
      (fun _ _ ↦ 1) ?_).trans (by simp)
    intro d hd _; have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have _ := isProbabilityMeasure_gammaMeasure hd_pos (div_pos hd_pos hθ); simp
  simp only [pow_zero, one_mul] at h0; rw [h0]
  set v := Real.exp (-T / θ)
  have h1 : ∑ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), childsCoeff n D T θ k =
      childsTailPolyP n γ v - v ^ n := by
    have hD_sum : ∀ D ∈ Finset.Ico 1 γ, ∑ k ∈ Finset.range (D + 1), childsCoeff n D T θ k =
        (n.choose D : ℝ) * v ^ (n - D) * (1 - v) ^ D := fun D hD ↦ by
      have hDn : D ≤ n := (Finset.mem_Ico.mp hD).2.le.trans hγn
      have hbin := add_pow (-v) 1 D; rw [show -v + 1 = 1 - v by ring] at hbin
      calc _ = (n.choose D : ℝ) * v ^ (n - D) *
          ∑ k ∈ Finset.range (D + 1), (-v) ^ k * 1 ^ (D - k) * (D.choose k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [childsCoeff_def, neg_eq_neg_one_mul, mul_pow, one_pow, mul_one,
              show n - D + k = (n - D) + k by omega, pow_add]; dsimp only [v]; ring
        _ = (n.choose D : ℝ) * v ^ (n - D) * (1 - v) ^ D := by rw [← hbin]
    rw [Finset.sum_congr rfl hD_sum]; obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hγ₁
    rw [childsTailPolyP, Finset.sum_range_succ']
    have hIco : ∑ D ∈ Finset.Ico 1 (g + 1), (n.choose D : ℝ) * v ^ (n - D) * (1 - v) ^ D =
        ∑ D ∈ Finset.range g, (n.choose (D + 1) : ℝ) * v ^ (n - (D + 1)) * (1 - v) ^ (D + 1) :=
      Finset.sum_bij (fun D _ ↦ D - 1)
        (fun D hD ↦ (by rw [Finset.mem_Ico] at hD; rw [Finset.mem_range]; omega))
        (fun D₁ h₁ D₂ h₂ heq ↦ (by rw [Finset.mem_Ico] at h₁ h₂; omega))
        (fun D hD ↦ ⟨D + 1, Finset.mem_Ico.mpr ⟨by omega, by
          rw [Finset.mem_range] at hD; omega⟩, by omega⟩)
        (fun D hD ↦ (by rw [Finset.mem_Ico] at hD; rw [show D - 1 + 1 = D by omega]))
    rw [hIco]; simp
  have h3 : ∑ k ∈ Finset.Icc 1 γ, childsTerm3Coeff n γ T θ k = -childsTailPolyQ n γ v := by
    rw [childsTailPolyQ, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ (by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega))
      (fun k₁ h₁ k₂ h₂ heq ↦ (by rw [Finset.mem_Icc] at h₁ h₂; omega))
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by
        rw [Finset.mem_range] at hj; omega⟩, by omega⟩) fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [hk_eq, pow_succ]
      ring
    rw [childsTerm3Coeff_def, show n - γ + k = n - γ + 1 + (k - 1) by omega, hpow]
    dsimp only [v]; ring
  have hv_lt : v ^ n < 1 := pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hθ)) (by omega)
  rw [h1, h3, childsTailPolyP_eq_childsTailPolyQ hγ₁ hγn v]
  field_simp [sub_ne_zero.mpr hv_lt.ne']; ring

/-- Exact first moment `∫ x, x * childsMlePDF n γ T θ x = childsMleMean n γ T θ` (Equation (17)).
-/
theorem integral_mul_childsMlePDF_eq_childsMleMean {n γ : ℕ} (hγ₁ : 1 ≤ γ)
    {T θ : ℝ} (hθ : 0 < θ) : ∫ x, x * childsMlePDF n γ T θ x = childsMleMean n γ T θ := by
  have h1 := integral_pow_mul_childsMlePDF_eq (n := n) hγ₁ T hθ 1 (by omega) (fun _ s ↦ θ + s) ?_
  · simpa only [pow_one, add_zero, childsMleMean_def] using h1
  · intro d hd s
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hr_pos : 0 < (d : ℝ) / θ := div_pos hd_pos hθ
    have _ := isProbabilityMeasure_gammaMeasure hd_pos hr_pos
    simp only [pow_one]
    rw [integral_add ((TauCeti.Probability.integrable_pow_gammaMeasure hd_pos hr_pos 1).congr
        (.of_forall fun _ ↦ pow_one _)) (integrable_const s),
      TauCeti.Probability.integral_id_gammaMeasure hd_pos hr_pos, integral_const, probReal_univ,
      one_smul, div_div_cancel₀ hd_pos.ne']

/-- Exact second raw moment `∫ x, x^2 * childsMlePDF n γ T θ x = childsMleSecondMoment n γ T θ`
(Equation (18)). -/
theorem integral_sq_mul_childsMlePDF_eq_childsMleSecondMoment {n γ : ℕ} (hγ₁ : 1 ≤ γ)
    {T θ : ℝ} (hθ : 0 < θ) :
    ∫ x, x ^ 2 * childsMlePDF n γ T θ x = childsMleSecondMoment n γ T θ := by
  have h2 := integral_pow_mul_childsMlePDF_eq (n := n) hγ₁ T hθ 2 le_rfl
    (fun d s ↦ θ ^ 2 / (d : ℝ) * (1 + (d : ℝ)) + 2 * s * θ + s ^ 2) ?_
  · rw [h2, childsMleSecondMoment_def]
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
  · intro d hd s
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hr_pos : 0 < (d : ℝ) / θ := div_pos hd_pos hθ
    have _ := isProbabilityMeasure_gammaMeasure hd_pos hr_pos
    have hi2 := TauCeti.Probability.integrable_pow_gammaMeasure hd_pos hr_pos 2
    have hi1 : Integrable (fun y : ℝ ↦ 2 * s * y) (gammaMeasure (d : ℝ) ((d : ℝ) / θ)) := by
      simpa only [pow_one] using
        (TauCeti.Probability.integrable_pow_gammaMeasure hd_pos hr_pos 1).const_mul (2 * s)
    rw [show (fun y : ℝ ↦ (y + s) ^ 2) = fun y ↦ y ^ 2 + 2 * s * y + s ^ 2 by ext y; ring,
      integral_add (hi2.fun_add hi1) (integrable_const (s ^ 2)), integral_add hi2 hi1,
      integral_const_mul, TauCeti.Probability.integral_sq_gammaMeasure hd_pos hr_pos,
      TauCeti.Probability.integral_id_gammaMeasure hd_pos hr_pos, integral_const, probReal_univ,
      one_smul]
    field_simp [hd_pos.ne', hθ.ne']; ring

end IntegrabilityAndMoments

end Papers.arxiv_2311_16693
