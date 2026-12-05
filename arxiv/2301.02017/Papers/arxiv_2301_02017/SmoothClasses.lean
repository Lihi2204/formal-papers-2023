module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.MainTheorems
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Kolmogorov–Nikolskii Asymptotics for Classes of Infinitely Differentiable Functions

Formalizes Section 4 of `arXiv:2301.02017`
for `smoothClassM` ($\mathfrak{M}$), `smoothClassMAlpha` ($\mathfrak{M}^\alpha$), and
`smoothClassMTail a₀`:

* Convexity & right-derivative API (`smoothClassMTail_*`, `smoothClassM_*`).
* `lemma_estimate_integral_psi_tail` & `lemma_estimate_integral_psi`
  (, `\eqref{Lemma_Estimate_Integral_psi_Inequality}`).
* Second-moment integrability & series asymptotics (`smoothClassMTail_series_asymp`,
  `sum_psi_asymp`, `sum_k_psi_asymp`, `sum_shift_mul_psi_asymp`).
* `theorem2_M_tail`, `theorem2_M`, `theorem2_M_asymptotic`.
* Generalized Poisson corollary `cor00` (, `\eqref{f112}`, `0 < r < 1`).
* Explicit weights `psiEx1`–`psiEx3` and Corollaries `cor3`–`cor5` (`\eqref{f13}`, `\eqref{f16}`,
  `\eqref{f20}`).
* Best-possibility ratio limit `limitCase_bestPossibility` (`\eqref{LimitCase_BestPossibility}`).

## Formalization Notes

None (note `lambdaChar` for `psiEx2` increases on `[2, ∞)` and for `psiEx3` on `[7, ∞)`, so
`cor4`/`cor5` apply `theorem2_M_tail` for large `n`; prose line 1409 prints `e^{-\alpha t^{-r}}`
for `e^{-\alpha t^r}`, and lines 1372, 1530 have harmless mid-display typos corrected on the next
lines).
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Finset Real

public section

local instance instFactTwoPiPosSmoothClasses : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Convexity, Strict Monotonicity, and Right-Derivative Calculus on `smoothClassMTail` -/

private lemma uIcc_subset_Ici_of_le {a x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
    Set.uIcc x y ⊆ Set.Ici a := fun _ ht ↦ (le_min hx hy).trans ht.1

private lemma tendsto_zero_of_nonneg_of_le {α : Type*} [Preorder α] {f b : α → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h0 : ∀ᶠ x in atTop, 0 ≤ f x)
    (hle : ∀ᶠ x in atTop, f x ≤ b x) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb h0 hle

/-- Every function `ψ ∈ smoothClassMTail a₀` is strictly antitone on `[a₀, ∞)`. -/
theorem smoothClassMTail_strictAntiOn {a₀ : ℝ} {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassMTail a₀) :
    StrictAntiOn ψ (Set.Ici a₀) := by
  obtain ⟨_, hpos, hconv, hlim⟩ := (mem_smoothClassMTail_iff a₀ ψ).mp hψ
  intro x hx y hy hxy
  by_contra hle; push Not at hle
  have hge : ∀ z : ℝ, y < z → ψ y ≤ ψ z := fun z hzy ↦ by
    have hsec := hconv.secant_mono hy hx (le_trans hy hzy.le) hxy.ne hzy.ne' (by linarith)
    rw [show (ψ x - ψ y) / (x - y) = (ψ y - ψ x) / (y - x) by
      rw [← neg_sub (ψ y), ← neg_sub y x, neg_div_neg_eq]] at hsec
    have hz := (div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hxy).le).trans hsec
    linarith [(div_nonneg_iff.mp hz).elim (·.1) fun h ↦ absurd h.2 (by linarith)]
  exact absurd (hpos y hy) (not_lt.mpr (ge_of_tendsto hlim
    (eventually_atTop.mpr ⟨y + 1, fun z (hz : y + 1 ≤ z) ↦ hge z (by linarith)⟩)))

/-- Every function `ψ ∈ smoothClassMTail a₀` is antitone on `[a₀, ∞)`. -/
theorem smoothClassMTail_antitoneOn {a₀ : ℝ} {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassMTail a₀) :
    AntitoneOn ψ (Set.Ici a₀) := (smoothClassMTail_strictAntiOn hψ).antitoneOn

/-- Every function `ψ ∈ smoothClassM` is strictly antitone on `[1, ∞)`. -/
theorem smoothClassM_strictAntiOn {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM) :
    StrictAntiOn ψ (Set.Ici 1) :=
  smoothClassMTail_strictAntiOn (smoothClassM.mem_smoothClassMTail hψ le_rfl)

/-- Every function `ψ ∈ smoothClassM` is antitone on `[1, ∞)`. -/
theorem smoothClassM_antitoneOn {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM) :
    AntitoneOn ψ (Set.Ici 1) := (smoothClassM_strictAntiOn hψ).antitoneOn

/-- For `ψ ∈ smoothClassMTail a₀` and `t > a₀`, `ψ` has right derivative `psiRightDeriv ψ t`
within `Ioi t`. -/
theorem smoothClassMTail_hasDerivWithinAt_rightDeriv {a₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) {t : ℝ} (ht : a₀ < t) :
    HasDerivWithinAt ψ (psiRightDeriv ψ t) (Set.Ioi t) t := by
  rw [psiRightDeriv_def]
  exact ((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.2.1.hasDerivWithinAt_rightDeriv_of_mem_interior
    (by rwa [interior_Ici])

private lemma psiRightDeriv_neg_of_diffWithin {a₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) {t : ℝ} (ht : a₀ ≤ t)
    (hd : DifferentiableWithinAt ℝ ψ (Set.Ioi t) t) : psiRightDeriv ψ t < 0 := by
  have hle : psiRightDeriv ψ t ≤ slope ψ t (t + 1) := by
    rw [psiRightDeriv_def]; exact ((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.2.1.rightDeriv_le_slope
      ht (Set.mem_Ici.mpr (by linarith)) (lt_add_one t) hd
  have hslope : slope ψ t (t + 1) = ψ (t + 1) - ψ t := by rw [slope_def_field]; ring
  linarith [smoothClassMTail_strictAntiOn hψ ht (Set.mem_Ici.mpr (by linarith)) (lt_add_one t)]

/-- For `ψ ∈ smoothClassMTail a₀` and `t > a₀`, `psiRightDeriv ψ t < 0`. -/
theorem smoothClassMTail_psiRightDeriv_neg {a₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) {t : ℝ} (ht : a₀ < t) : psiRightDeriv ψ t < 0 :=
  psiRightDeriv_neg_of_diffWithin hψ ht.le
    (smoothClassMTail_hasDerivWithinAt_rightDeriv hψ ht).differentiableWithinAt

/-- For `ψ ∈ smoothClassMTail a₀`, `psiRightDeriv ψ` is monotone on `(a₀, ∞)`. -/
theorem smoothClassMTail_monotoneOn_psiRightDeriv {a₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) : MonotoneOn (psiRightDeriv ψ) (Set.Ioi a₀) := by
  intro x hx y hy hxy; rw [psiRightDeriv_def, psiRightDeriv_def]
  exact ((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.2.1.monotoneOn_rightDeriv
    (by rwa [interior_Ici]) (by rwa [interior_Ici]) hxy

/-- For `ψ ∈ smoothClassMTail a₀` and `t > a₀`, `0 < lambdaChar ψ t`. -/
theorem smoothClassMTail_lambdaChar_pos_of_lt {a₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) {t : ℝ} (ht : a₀ < t) : 0 < lambdaChar ψ t := by
  rw [lambdaChar_def]; exact div_pos (((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.1 t ht.le)
    (abs_pos.mpr (smoothClassMTail_psiRightDeriv_neg hψ ht).ne)

/-- For `ψ ∈ smoothClassMTail a₀` with `0 ≤ a₀` and `t > a₀`, `0 < alphaChar ψ t`. -/
theorem smoothClassMTail_alphaChar_pos_of_lt {a₀ : ℝ} (ha₀ : 0 ≤ a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) {t : ℝ} (ht : a₀ < t) : 0 < alphaChar ψ t := by
  rw [alphaChar_eq_lambdaChar_div]
  exact div_pos (smoothClassMTail_lambdaChar_pos_of_lt hψ ht) (ha₀.trans_lt ht)

/-- When `AntitoneOn (alphaChar ψ) (Set.Ici a₀)` and `0 < a₀`, `ψ` is right-differentiable at the
left endpoint `a₀`. -/
theorem smoothClassMTail_differentiableWithinAt_left {a₀ : ℝ} (ha₀ : 0 < a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀)) :
    DifferentiableWithinAt ℝ ψ (Set.Ioi a₀) a₀ := by
  have hα1 := (smoothClassMTail_alphaChar_pos_of_lt ha₀.le hψ (lt_add_one a₀)).trans_le
    (hα_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith))
  have hne : psiRightDeriv ψ a₀ ≠ 0 := fun h0 ↦ by
    rw [alphaChar_def, h0, abs_zero, mul_zero, div_zero] at hα1; exact lt_irrefl 0 hα1
  exact by_contradiction fun hnot ↦ hne
    (by rw [psiRightDeriv_def]; exact derivWithin_zero_of_not_differentiableWithinAt hnot)

/-- When `AntitoneOn (alphaChar ψ) (Set.Ici a₀)` and `0 < a₀`, `ψ` has right derivative
`psiRightDeriv ψ t` at every `t ∈ Set.Ici a₀`. -/
theorem smoothClassMTail_hasDerivWithinAt_of_alphaChar_anti {a₀ : ℝ} (ha₀ : 0 < a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    {t : ℝ} (ht : a₀ ≤ t) : HasDerivWithinAt ψ (psiRightDeriv ψ t) (Set.Ioi t) t :=
  ht.eq_or_lt.elim (fun h ↦ h ▸ by rw [psiRightDeriv_def]; exact
    (smoothClassMTail_differentiableWithinAt_left ha₀ hψ hα_anti).hasDerivWithinAt)
    (smoothClassMTail_hasDerivWithinAt_rightDeriv hψ)

/-- When `AntitoneOn (alphaChar ψ) (Set.Ici a₀)` and `0 < a₀`, `psiRightDeriv ψ t < 0` on all of
`Set.Ici a₀`. -/
theorem smoothClassMTail_psiRightDeriv_neg_of_alphaChar_anti {a₀ : ℝ} (ha₀ : 0 < a₀)
    {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassMTail a₀)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀)) {t : ℝ} (ht : a₀ ≤ t) :
    psiRightDeriv ψ t < 0 :=
  ht.eq_or_lt.elim (fun h ↦ h ▸ psiRightDeriv_neg_of_diffWithin hψ le_rfl
    (smoothClassMTail_differentiableWithinAt_left ha₀ hψ hα_anti))
    (smoothClassMTail_psiRightDeriv_neg hψ)

/-- When `AntitoneOn (alphaChar ψ) (Set.Ici a₀)` and `0 < a₀`, `psiRightDeriv ψ` is monotone on
all of `Set.Ici a₀`. -/
theorem smoothClassMTail_monotoneOn_psiRightDeriv_of_alphaChar_anti {a₀ : ℝ} (ha₀ : 0 < a₀)
    {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassMTail a₀)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀)) :
    MonotoneOn (psiRightDeriv ψ) (Set.Ici a₀) := by
  have hconv := ((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.2.1; intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_gt
  · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · exact le_rfl
    · have h1 : psiRightDeriv ψ a₀ ≤ slope ψ a₀ y := by
        rw [psiRightDeriv_def]; exact hconv.rightDeriv_le_slope (Set.mem_Ici.mpr le_rfl) hy hxy_lt
          (smoothClassMTail_differentiableWithinAt_left ha₀ hψ hα_anti)
      have hy_int : y ∈ interior (Set.Ici a₀) := by rwa [interior_Ici]
      have h2 := hconv.slope_le_leftDeriv_of_mem_interior (Set.mem_Ici.mpr le_rfl) hy_int hxy_lt
      have h3 : derivWithin ψ (Set.Iio y) y ≤ psiRightDeriv ψ y := by
        rw [psiRightDeriv_def]; exact hconv.leftDeriv_le_rightDeriv_of_mem_interior hy_int
      exact h1.trans (h2.trans h3)
  · exact smoothClassMTail_monotoneOn_psiRightDeriv hψ hx_gt (hx_gt.trans_le hxy) hxy

/-- When `AntitoneOn (alphaChar ψ) (Set.Ici a₀)` and `0 < a₀`, `0 < lambdaChar ψ t` for all
`t ≥ a₀`. -/
theorem smoothClassMTail_lambdaChar_pos_of_alphaChar_anti {a₀ : ℝ} (ha₀ : 0 < a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    {t : ℝ} (ht : a₀ ≤ t) : 0 < lambdaChar ψ t := by
  rw [lambdaChar_def]; exact div_pos (((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.1 t ht)
    (abs_pos.mpr (smoothClassMTail_psiRightDeriv_neg_of_alphaChar_anti ha₀ hψ hα_anti ht).ne)

/-- When `AntitoneOn (alphaChar ψ) (Set.Ici a₀)` and `0 < a₀`, `0 < alphaChar ψ t` for all
`t ≥ a₀`. -/
theorem smoothClassMTail_alphaChar_pos_of_alphaChar_anti {a₀ : ℝ} (ha₀ : 0 < a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    {t : ℝ} (ht : a₀ ≤ t) : 0 < alphaChar ψ t := by
  rw [alphaChar_eq_lambdaChar_div]
  exact div_pos (smoothClassMTail_lambdaChar_pos_of_alphaChar_anti ha₀ hψ hα_anti ht)
    (ha₀.trans_le ht)

private lemma antitoneOn_Ici_of_hasDeriv_right_nonpos {a : ℝ} {g g' : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Ici a))
    (hderiv : ∀ t ∈ Set.Ioi a, HasDerivWithinAt g (g' t) (Set.Ioi t) t)
    (hint : ∀ x y : ℝ, a ≤ x → x ≤ y → IntervalIntegrable g' volume x y)
    (hnonpos : ∀ t ∈ Set.Ioi a, g' t ≤ 0) : AntitoneOn g (Set.Ici a) := fun x hx y hy hxy ↦ by
  have hsub := (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
    (hcont.mono fun _ ht ↦ hx.trans ht.1) (fun t ht ↦ hderiv t (lt_of_le_of_lt hx ht.1))
    (hint x y hx hxy)).symm
  have hle0 : ∫ t in x..y, g' t ≤ 0 := by
    rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonpos measurableSet_Ioo fun t ht ↦ hnonpos t (lt_of_le_of_lt hx ht.1)
  linarith

private lemma integral_neg_psiRightDeriv_eq_sub {ψ : ℝ → ℝ} {a R : ℝ} (haR : a ≤ R)
    (hcont : ContinuousOn ψ (Set.Icc a R))
    (hderiv : ∀ t ∈ Set.Ioo a R, HasDerivWithinAt ψ (psiRightDeriv ψ t) (Set.Ioi t) t)
    (hint_rD : IntervalIntegrable (psiRightDeriv ψ) volume a R) :
    ∫ t in a..R, -psiRightDeriv ψ t = ψ a - ψ R := by
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le haR hcont hderiv hint_rD]; ring

private lemma intervalIntegral_mul_neg_rightDeriv {ψ w w' : ℝ → ℝ} {a R : ℝ} (haR : a ≤ R)
    (hψ_cont : ContinuousOn ψ (Set.Icc a R))
    (hψ_deriv : ∀ t ∈ Set.Ioo a R, HasDerivWithinAt ψ (psiRightDeriv ψ t) (Set.Ioi t) t)
    (hψ'_int : IntervalIntegrable (psiRightDeriv ψ) volume a R)
    (hw_cont : ContinuousOn w (Set.Icc a R)) (hw_deriv : ∀ t ∈ Set.Ioo a R, HasDerivAt w (w' t) t)
    (hw'_int : IntervalIntegrable w' volume a R) :
    ∫ t in a..R, w t * (-psiRightDeriv ψ t) =
      w a * ψ a - w R * ψ R + ∫ t in a..R, w' t * ψ t := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (Set.uIcc_of_le haR ▸ hw_cont) (Set.uIcc_of_le haR ▸ hψ_cont)
    (fun t ht ↦ (hw_deriv t (by rwa [min_eq_left haR, max_eq_right haR] at ht)).hasDerivWithinAt)
    (fun t ht ↦ hψ_deriv t (by rwa [min_eq_left haR, max_eq_right haR] at ht)) hw'_int hψ'_int
  rw [show (fun t : ℝ ↦ w t * (-psiRightDeriv ψ t)) = fun t ↦ -(w t * psiRightDeriv ψ t) from
    funext fun _ ↦ by ring, intervalIntegral.integral_neg, hibp]; ring

/-! ### 2. Integral Estimate -/

private lemma psi_eq_lambdaChar_mul_neg_rightDeriv {ψ : ℝ → ℝ} {t : ℝ}
    (hneg : psiRightDeriv ψ t < 0) : ψ t = lambdaChar ψ t * (-psiRightDeriv ψ t) := by
  rw [lambdaChar_def, abs_of_neg hneg]; field_simp [hneg.ne]

private lemma psi_eq_alphaChar_mul_id_neg_rightDeriv {ψ : ℝ → ℝ} {t : ℝ}
    (ht : t ≠ 0) (hneg : psiRightDeriv ψ t < 0) :
    ψ t = alphaChar ψ t * (t * (-psiRightDeriv ψ t)) := by
  rw [alphaChar_eq_lambdaChar_div, psi_eq_lambdaChar_mul_neg_rightDeriv hneg]; field_simp [ht]

private lemma integral_pow_tail_bounds {a₀ : ℝ} (ha₀ : 0 < a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici a₀))
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀)) {a : ℝ} (ha : a₀ ≤ a)
    {p : ℕ} (hp : 1 ≤ p) (hα_lt : (p : ℝ) * alphaChar ψ a < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * ψ t) (Set.Ioi a) ∧
      a ^ (p - 1) * lambdaChar ψ a * ψ a ≤ ∫ t in Set.Ioi a, t ^ (p - 1) * ψ t ∧
      ∫ t in Set.Ioi a, t ^ (p - 1) * ψ t ≤
        (a ^ (p - 1) * lambdaChar ψ a * ψ a) / (1 - (p : ℝ) * alphaChar ψ a) := by
  obtain ⟨hcont, hpos, _, hlim⟩ := (mem_smoothClassMTail_iff a₀ ψ).mp hψ
  have ha_pos := ha₀.trans_le ha
  have hneg := fun t (ht : a₀ ≤ t) ↦
    smoothClassMTail_psiRightDeriv_neg_of_alphaChar_anti ha₀ hψ hα_anti ht
  have hmono_d := smoothClassMTail_monotoneOn_psiRightDeriv_of_alphaChar_anti ha₀ hψ hα_anti
  have hα_pos := smoothClassMTail_alphaChar_pos_of_alphaChar_anti ha₀ hψ hα_anti ha
  have hlam_pos := smoothClassMTail_lambdaChar_pos_of_alphaChar_anti ha₀ hψ hα_anti ha
  have hint_tψ : ∀ R : ℝ, a ≤ R → IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1) * ψ t) volume a R :=
    fun R hR ↦ ((hcont.mono (uIcc_subset_Ici_of_le ha (ha.trans hR))).intervalIntegrable
      ).continuousOn_mul (continuousOn_pow (p - 1))
  have hint_rD : ∀ R : ℝ, a ≤ R → IntervalIntegrable (psiRightDeriv ψ) volume a R :=
    fun R hR ↦ (hmono_d.mono (uIcc_subset_Ici_of_le ha (ha.trans hR))).intervalIntegrable
  have hp_split : ∀ t : ℝ, t ^ p = t ^ (p - 1) * t := fun t ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hlow_R : ∀ R : ℝ, a ≤ R →
      a ^ (p - 1) * lambdaChar ψ a * (ψ a - ψ R) ≤ ∫ t in a..R, t ^ (p - 1) * ψ t := fun R hR ↦ by
    have hftc := integral_neg_psiRightDeriv_eq_sub hR (hcont.mono fun _ ht ↦ ha.trans ht.1)
      (fun t ht ↦ smoothClassMTail_hasDerivWithinAt_rightDeriv hψ (ha.trans_lt ht.1)) (hint_rD R hR)
    calc a ^ (p - 1) * lambdaChar ψ a * (ψ a - ψ R) =
          ∫ t in a..R, (a ^ (p - 1) * lambdaChar ψ a) * (-psiRightDeriv ψ t) := by
            rw [← hftc, intervalIntegral.integral_const_mul]
      _ ≤ ∫ t in a..R, t ^ (p - 1) * ψ t := intervalIntegral.integral_mono_on hR
          ((hint_rD R hR).neg.const_mul _) (hint_tψ R hR) fun t ht ↦ by
            rw [psi_eq_lambdaChar_mul_neg_rightDeriv (hneg t (ha.trans ht.1)), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ ha_pos.le ht.1 _)
              (hlam_mono (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans ht.1)) ht.1)
              hlam_pos.le (pow_nonneg (ha_pos.trans_le ht.1).le _))
              (by linarith [hneg t (ha.trans ht.1)])
  have hup_R : ∀ R : ℝ, a ≤ R → ∫ t in a..R, t ^ (p - 1) * ψ t ≤
      (a ^ (p - 1) * lambdaChar ψ a * ψ a) / (1 - (p : ℝ) * alphaChar ψ a) := fun R hR ↦ by
    have hibp := intervalIntegral_mul_neg_rightDeriv (w' := fun t : ℝ ↦ (p : ℝ) * t ^ (p - 1)) hR
      (hcont.mono fun _ ht ↦ ha.trans ht.1)
      (fun t ht ↦ smoothClassMTail_hasDerivWithinAt_rightDeriv hψ (ha.trans_lt ht.1))
      (hint_rD R hR) (continuousOn_pow p) (fun t _ ↦ by simpa using hasDerivAt_pow p t)
      ((by fun_prop : Continuous (fun t : ℝ ↦ (p : ℝ) * t ^ (p - 1))).intervalIntegrable a R)
    have hmono : ∫ t in a..R, t ^ (p - 1) * ψ t ≤
        ∫ t in a..R, alphaChar ψ a * (t ^ p * (-psiRightDeriv ψ t)) := by
      refine intervalIntegral.integral_mono_on hR (hint_tψ R hR)
        (((hint_rD R hR).neg.continuousOn_mul (continuousOn_pow p)).const_mul _) fun t ht ↦ ?_
      have ht0 := ha.trans ht.1
      rw [show t ^ (p - 1) * ψ t = alphaChar ψ t * (t ^ p * (-psiRightDeriv ψ t)) by
        rw [psi_eq_alphaChar_mul_id_neg_rightDeriv (ha_pos.trans_le ht.1).ne' (hneg t ht0),
          hp_split]; ring]
      exact mul_le_mul_of_nonneg_right (hα_anti (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr ht0) ht.1)
        (mul_nonneg (pow_nonneg (ha_pos.trans_le ht.1).le p) (by linarith [hneg t ht0]))
    have hp_int : ∫ t in a..R, ((p : ℝ) * t ^ (p - 1)) * ψ t =
        (p : ℝ) * ∫ t in a..R, t ^ (p - 1) * ψ t := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
    have hR_nn : 0 ≤ R ^ p * ψ R :=
      mul_nonneg (pow_nonneg (ha_pos.trans_le hR).le p) (hpos R (ha.trans hR)).le
    have hstep : ∫ t in a..R, t ^ (p - 1) * ψ t ≤
        alphaChar ψ a * (a ^ p * ψ a + (p : ℝ) * ∫ t in a..R, t ^ (p - 1) * ψ t) := by
      rw [intervalIntegral.integral_const_mul, hibp, hp_int] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hα_pos.le)
    have hal_eq : alphaChar ψ a * (a ^ p * ψ a) = a ^ (p - 1) * lambdaChar ψ a * ψ a := by
      rw [alphaChar_eq_lambdaChar_div, hp_split a]; field_simp [ha_pos.ne']
    rw [le_div_iff₀ (sub_pos.mpr hα_lt)]; linarith
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * ψ t) (Set.Ioi a) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((a ^ (p - 1) * lambdaChar ψ a * ψ a) / (1 - (p : ℝ) * alphaChar ψ a)) a
      (fun R ↦ if haR : a ≤ R then Set.uIoc_of_le haR ▸ (hint_tψ R haR).1 else by
        change IntegrableOn _ (Set.Ioc a R) _
        rw [Set.Ioc_eq_empty fun h ↦ haR h.le]; exact integrableOn_empty)
      tendsto_id (eventually_atTop.mpr ⟨a, fun R hR ↦ ?_⟩)
    have heq : (∫ t in a..R, ‖t ^ (p - 1) * ψ t‖) = ∫ t in a..R, t ^ (p - 1) * ψ t :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le hR] at ht; rw [Real.norm_of_nonneg (mul_nonneg
          (pow_nonneg (ha_pos.trans ht.1).le _) (hpos t (ha.trans ht.1.le)).le)])
    exact heq.symm ▸ hup_R R hR
  have hlim_I := intervalIntegral_tendsto_integral_Ioi a hint_Ioi tendsto_id
  have hlim_lo : Tendsto (fun R : ℝ ↦ a ^ (p - 1) * lambdaChar ψ a * (ψ a - ψ R)) atTop
      (𝓝 (a ^ (p - 1) * lambdaChar ψ a * ψ a)) := by
    simpa using (tendsto_const_nhds.sub hlim).const_mul (a ^ (p - 1) * lambdaChar ψ a)
  exact ⟨hint_Ioi, le_of_tendsto_of_tendsto hlim_lo hlim_I (eventually_atTop.mpr ⟨a, hlow_R⟩),
    le_of_tendsto hlim_I (eventually_atTop.mpr ⟨a, hup_R⟩)⟩

/-- Tail version of Lemma `\ref{Lemma_Estimate_Integral_psi}` on `smoothClassMTail a₀`. -/
theorem lemma_estimate_integral_psi_tail {a₀ : ℝ} (ha₀ : 0 < a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici a₀))
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀)) {a : ℝ} (ha : a₀ ≤ a)
    (hα_lt : alphaChar ψ a < 1) :
    IntegrableOn ψ (Set.Ioi a) ∧ lambdaChar ψ a * ψ a ≤ ∫ t in Set.Ioi a, ψ t ∧
      ∫ t in Set.Ioi a, ψ t ≤ lambdaChar ψ a * ψ a * (1 + alphaChar ψ a / (1 - alphaChar ψ a)) := by
  have h1 := integral_pow_tail_bounds ha₀ hψ hlam_mono hα_anti ha (p := 1) le_rfl (by simpa)
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one] at h1
  exact ⟨h1.1, h1.2.1, h1.2.2.trans_eq (by field_simp [(sub_pos.mpr hα_lt).ne']; ring)⟩

/-- Lemma `\ref{Lemma_Estimate_Integral_psi}` (`\eqref{Lemma_Estimate_Integral_psi_Inequality}`):
for `ψ ∈ smoothClassM` with `λ` monotone and `α` antitone on `[1, ∞)`, `1 ≤ a`, and `α(a) < 1`. -/
theorem lemma_estimate_integral_psi {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1)) {a : ℝ} (ha : 1 ≤ a)
    (hα_lt : alphaChar ψ a < 1) :
    IntegrableOn ψ (Set.Ioi a) ∧ lambdaChar ψ a * ψ a ≤ ∫ t in Set.Ioi a, ψ t ∧
      ∫ t in Set.Ioi a, ψ t ≤ lambdaChar ψ a * ψ a * (1 + alphaChar ψ a / (1 - alphaChar ψ a)) :=
  lemma_estimate_integral_psi_tail zero_lt_one (smoothClassM.mem_smoothClassMTail hψ le_rfl)
    hlam_mono hα_anti ha hα_lt

/-! ### 3. Second-Moment Tail Estimates and Series Asymptotics -/

private lemma pow_mul_antitoneOn_of_alphaChar_le {a : ℝ} (ha_pos : 0 < a) {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici a)) (hpos : ∀ t : ℝ, a ≤ t → 0 < ψ t)
    (hderiv : ∀ t ∈ Set.Ioi a, HasDerivWithinAt ψ (psiRightDeriv ψ t) (Set.Ioi t) t)
    (hneg : ∀ t ∈ Set.Ioi a, psiRightDeriv ψ t < 0)
    (hint_rD : ∀ x y : ℝ, a ≤ x → x ≤ y → IntervalIntegrable (psiRightDeriv ψ) volume x y)
    (hα_le : ∀ t ∈ Set.Ioi a, alphaChar ψ t ≤ 1 / 4) {p : ℕ} (hp : p ≤ 3) :
    AntitoneOn (fun t : ℝ ↦ t ^ p * ψ t) (Set.Ici a) := by
  refine antitoneOn_Ici_of_hasDeriv_right_nonpos ((continuousOn_pow p).mul hcont)
    (fun t ht ↦ ((hasDerivAt_pow p t).hasDerivWithinAt).mul (hderiv t ht))
    (fun x y hx hxy ↦ (((continuousOn_const.mul (continuousOn_pow (p - 1))).mul
      (hcont.mono (uIcc_subset_Ici_of_le hx (hx.trans hxy)))).intervalIntegrable).add
      ((hint_rD x y hx hxy).continuousOn_mul (continuousOn_pow p))) fun t ht ↦ ?_
  have ht_pos := ha_pos.trans ht; have hneg_t := hneg t ht; have hα_t := hα_le t ht
  rw [alphaChar_def, abs_of_neg hneg_t, div_le_iff₀ (mul_pos ht_pos (by linarith))] at hα_t
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · simpa using hneg_t.le
  · rw [show (p : ℝ) * t ^ (p - 1) * ψ t + t ^ p * psiRightDeriv ψ t =
        t ^ (p - 1) * ((p : ℝ) * ψ t + t * psiRightDeriv ψ t) by
      rw [show t ^ p = t ^ (p - 1) * t by rw [← pow_succ, Nat.sub_add_cancel hp1]]; ring]
    have hp_le : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht_pos.le _) (by nlinarith [hpos t ht.le])

private lemma integrableOn_mul_self_of_pow3_antitone {a : ℝ} (ha_pos : 0 < a) {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici a)) (hpos : ∀ t : ℝ, a ≤ t → 0 < ψ t)
    (hanti3 : AntitoneOn (fun t : ℝ ↦ t ^ 3 * ψ t) (Set.Ici a)) :
    IntegrableOn (fun t : ℝ ↦ t * ψ t) (Set.Ioi a) ∧
      Tendsto (fun t : ℝ ↦ t ^ 2 * ψ t) atTop (𝓝 0) := by
  let C : ℝ := a ^ 3 * ψ a
  have hint_mul : IntegrableOn (fun t : ℝ ↦ t * ψ t) (Set.Ioi a) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha_pos).const_mul C).mono'
      (((continuousOn_id.mul (hcont.mono Set.Ioi_subset_Ici_self))).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos := ha_pos.trans ht
    have h3 := hanti3 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le
    rw [Real.norm_of_nonneg (mul_nonneg ht_pos.le (hpos t ht.le).le), Real.rpow_neg ht_pos.le,
      show t ^ (2 : ℝ) = t ^ (2 : ℕ) from by norm_cast]
    calc t * ψ t = (t ^ 3 * ψ t) * (t ^ 2)⁻¹ := by field_simp [ht_pos.ne']
      _ ≤ C * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr (sq_nonneg t))
  exact ⟨hint_mul, tendsto_zero_of_nonneg_of_le (tendsto_const_nhds.div_atTop tendsto_id)
    (eventually_atTop.mpr ⟨a, fun t ht ↦ mul_nonneg (sq_nonneg t) (hpos t ht).le⟩)
    (eventually_atTop.mpr ⟨a, fun t ht ↦ (le_div_iff₀ (ha_pos.trans_le ht)).mpr <|
      le_of_eq_of_le (by ring) (hanti3 (Set.mem_Ici.mpr le_rfl) ht ht)⟩)⟩

private lemma antitone_series_asymp_bounds (n : ℕ) {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Set.Ici (n : ℝ))) (hsum : Summable (fun k : ℕ ↦ f (k : ℝ)))
    (hint : IntegrableOn f (Set.Ioi (n : ℝ))) (hnn : ∀ t : ℝ, (n : ℝ) ≤ t → 0 ≤ f t) :
    ∫ t in Set.Ioi (n : ℝ), f t ≤ (∑' k : ℕ, f ((k + n : ℕ) : ℝ)) ∧
      (∑' k : ℕ, f ((k + n : ℕ) : ℝ)) ≤ f (n : ℝ) + ∫ t in Set.Ioi (n : ℝ), f t := by
  refine ⟨AntitoneOn.integral_le_tsum_comp_add n hanti hsum (fun t ht ↦ hnn t ht.le), ?_⟩
  have htail := AntitoneOn.tsum_comp_add_le_integral n hanti hint (fun t ht ↦ hnn t ht.le)
  have hsplit : (∑' k : ℕ, f ((k + n : ℕ) : ℝ)) =
      f (n : ℝ) + ∑' k : ℕ, f ((k + n + 1 : ℕ) : ℝ) := by
    rw [((summable_nat_add_iff n).mpr hsum).tsum_eq_zero_add, zero_add]
    exact congrArg _ (tsum_congr fun k ↦ by rw [Nat.add_right_comm])
  linarith

/-- For `p ≤ 3`, if `AntitoneOn (alphaChar ψ) (Set.Ici a₀)` and `alphaChar ψ a ≤ 1 / 4`, then
`t ↦ t ^ p * ψ t` is antitone on `[a, ∞)`. -/
theorem smoothClassMTail_pow_mul_antitoneOn {a₀ : ℝ} (ha₀ : 0 < a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    {a : ℝ} (ha : a₀ ≤ a) (hα_a : alphaChar ψ a ≤ 1 / 4) {p : ℕ} (hp : p ≤ 3) :
    AntitoneOn (fun t : ℝ ↦ t ^ p * ψ t) (Set.Ici a) := by
  obtain ⟨hcont, hpos, _, _⟩ := (mem_smoothClassMTail_iff a₀ ψ).mp hψ
  have hmono_d := smoothClassMTail_monotoneOn_psiRightDeriv_of_alphaChar_anti ha₀ hψ hα_anti
  refine pow_mul_antitoneOn_of_alphaChar_le (ha₀.trans_le ha)
    (hcont.mono (Set.Ici_subset_Ici.mpr ha)) (fun t ht ↦ hpos t (ha.trans ht))
    (fun t ht ↦ smoothClassMTail_hasDerivWithinAt_rightDeriv hψ (ha.trans_lt ht))
    (fun t ht ↦ smoothClassMTail_psiRightDeriv_neg hψ (ha.trans_lt ht))
    (fun x y hx hxy ↦ (hmono_d.mono (uIcc_subset_Ici_of_le (ha.trans hx)
      (ha.trans (hx.trans hxy)))).intervalIntegrable)
    (fun t ht ↦ (hα_anti (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans ht.le)) ht.le).trans
      hα_a) hp

/-- Under `alphaChar ψ (n : ℝ) ≤ 1 / 4`, `t ↦ t * ψ t` is integrable on `(n, ∞)`, `t^2 * ψ t → 0`,
and `k ↦ k * ψ k` is summable. -/
theorem smoothClassMTail_integrableOn_mul_self {a₀ : ℝ} (ha₀ : 1 ≤ a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    {n : ℕ} (hn : a₀ ≤ (n : ℝ)) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    IntegrableOn (fun t : ℝ ↦ t * ψ t) (Set.Ioi (n : ℝ)) ∧
      Tendsto (fun t : ℝ ↦ t ^ 2 * ψ t) atTop (𝓝 0) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * ψ (k : ℝ)) := by
  obtain ⟨hcont, hpos, _, _⟩ := (mem_smoothClassMTail_iff a₀ ψ).mp hψ
  have ha₀_pos := zero_lt_one.trans_le ha₀; have hn_pos := ha₀_pos.trans_le hn
  have hanti3 := smoothClassMTail_pow_mul_antitoneOn ha₀_pos hψ hα_anti hn hα_n (p := 3) (by decide)
  have hanti1 := smoothClassMTail_pow_mul_antitoneOn ha₀_pos hψ hα_anti hn hα_n (p := 1) (by decide)
  obtain ⟨hint_mul, hlim2⟩ := integrableOn_mul_self_of_pow3_antitone hn_pos
    (hcont.mono (Set.Ici_subset_Ici.mpr hn)) (fun t ht ↦ hpos t (hn.trans ht)) hanti3
  exact ⟨hint_mul, hlim2, AntitoneOn.summable_of_integrableOn_Ioi (N := n)
    (fun x hx y hy hxy ↦ by simpa only [pow_one] using hanti1 hx hy hxy) hint_mul
    fun t ht ↦ mul_nonneg (hn_pos.trans ht).le (hpos t (hn.trans ht.le)).le⟩

/-- Second-moment integral asymptotic `\eqref{Int2_t_psi}`: under `alphaChar ψ n ≤ 1 / 4`,
`∫ t in Set.Ioi n, t * ψ t = ψ n * n * lambdaChar ψ n * (1 + Θ₇ * alphaChar ψ n)` with
`0 ≤ Θ₇ ≤ 4`. -/
theorem smoothClassMTail_integral_mul_asymp {a₀ : ℝ} (ha₀ : 1 ≤ a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici a₀)) {n : ℕ} (hn : a₀ ≤ (n : ℝ))
    (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    ∃ Θ₇ : ℝ, (0 ≤ Θ₇ ∧ Θ₇ ≤ 4) ∧
      ∫ t in Set.Ioi (n : ℝ), t * ψ t =
        ψ (n : ℝ) * (n : ℝ) * lambdaChar ψ (n : ℝ) * (1 + Θ₇ * alphaChar ψ (n : ℝ)) := by
  have ha₀_pos := zero_lt_one.trans_le ha₀; have hpos := ((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.1
  obtain ⟨_, hI2_lo_raw, hI2_up_raw⟩ := integral_pow_tail_bounds ha₀_pos hψ hlam_mono hα_anti hn
    (p := 2) (by decide) (by norm_num; linarith)
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at hI2_lo_raw hI2_up_raw
  have hα_pos := smoothClassMTail_alphaChar_pos_of_alphaChar_anti ha₀_pos hψ hα_anti hn
  have hlam_pos := smoothClassMTail_lambdaChar_pos_of_alphaChar_anti ha₀_pos hψ hα_anti hn
  have hbase_pos := mul_pos (mul_pos (hpos (n : ℝ) hn) (ha₀_pos.trans_le hn)) hlam_pos
  let I₂ : ℝ := ∫ t in Set.Ioi (n : ℝ), t * ψ t
  have hI2_up : I₂ ≤
      ψ (n : ℝ) * (n : ℝ) * lambdaChar ψ (n : ℝ) * (1 + 4 * alphaChar ψ (n : ℝ)) := by
    have hcoeff : 1 / (1 - 2 * alphaChar ψ (n : ℝ)) ≤ 1 + 4 * alphaChar ψ (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [← mul_one_div] at hI2_up_raw
    nlinarith [mul_pos (mul_pos (ha₀_pos.trans_le hn) hlam_pos) (hpos (n : ℝ) hn)]
  let Θ₇ : ℝ := (I₂ / (ψ (n : ℝ) * (n : ℝ) * lambdaChar ψ (n : ℝ)) - 1) / alphaChar ψ (n : ℝ)
  refine ⟨Θ₇, ⟨div_nonneg (sub_nonneg.mpr ((one_le_div hbase_pos).mpr (by linarith [hI2_lo_raw])))
    hα_pos.le, by rw [div_le_iff₀ hα_pos, sub_le_iff_le_add', div_le_iff₀ hbase_pos]; linarith⟩, ?_⟩
  change I₂ = _; dsimp only [Θ₇]
  field_simp [hα_pos.ne', (hpos (n : ℝ) hn).ne', (ha₀_pos.trans_le hn).ne', hlam_pos.ne']; ring

/-- Combined tail series asymptotics `\eqref{Sum_psi(k)}`, `\eqref{Sum_k_psi}`, and `\eqref{form6}`
on `smoothClassMTail a₀` (`1 ≤ a₀`, `a₀ ≤ n`, `alphaChar ψ n ≤ 1 / 4`). -/
theorem smoothClassMTail_series_asymp {a₀ : ℝ} (ha₀ : 1 ≤ a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ (k : ℝ))
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici a₀))
    {n : ℕ} (hn : a₀ ≤ (n : ℝ)) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    (Summable fun k : ℕ ↦ (k : ℝ) * ψ (k : ℝ)) ∧
    ∃ Θ₄ Θ₅ Θ₆ Θ₇ : ℝ,
      (0 ≤ Θ₄ ∧ Θ₄ ≤ 1) ∧ (0 ≤ Θ₅ ∧ Θ₅ ≤ 4 / 3) ∧
      (0 ≤ Θ₆ ∧ Θ₆ ≤ 1) ∧ (0 ≤ Θ₇ ∧ Θ₇ ≤ 4) ∧
      (∑' k : ℕ, ψ ((k + n : ℕ) : ℝ)) =
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 + Θ₄ / lambdaChar ψ (n : ℝ) + Θ₅ * alphaChar ψ (n : ℝ)) ∧
      (∑' k : ℕ, ((k + n : ℕ) : ℝ) * ψ ((k + n : ℕ) : ℝ)) =
        ψ (n : ℝ) * (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 + Θ₇ * alphaChar ψ (n : ℝ) + Θ₆ / lambdaChar ψ (n : ℝ)) ∧
      (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) =
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          ((Θ₇ - Θ₅) * alphaChar ψ (n : ℝ) + (Θ₆ - Θ₄) / lambdaChar ψ (n : ℝ)) := by
  have hpos := ((mem_smoothClassMTail_iff a₀ ψ).mp hψ).2.1
  have ha₀_pos := zero_lt_one.trans_le ha₀; have hn_pos := ha₀_pos.trans_le hn
  have hα_lt : alphaChar ψ (n : ℝ) < 1 := hα_n.trans_lt (by norm_num)
  obtain ⟨hint_ψ, hI1_lo, hI1_up⟩ :=
    lemma_estimate_integral_psi_tail ha₀_pos hψ hlam_mono hα_anti hn hα_lt
  obtain ⟨hint_mul, _, hsum_mul⟩ := smoothClassMTail_integrableOn_mul_self ha₀ hψ hα_anti hn hα_n
  obtain ⟨Θ₇, hΘ₇, hI2_eq⟩ := smoothClassMTail_integral_mul_asymp ha₀ hψ hα_anti hlam_mono hn hα_n
  have hsum_ψ := summable_of_nat_mul_summable hnonneg hsum_mul; have hψ_pos := hpos (n : ℝ) hn
  have hlam_pos := smoothClassMTail_lambdaChar_pos_of_alphaChar_anti ha₀_pos hψ hα_anti hn
  have hα_pos := smoothClassMTail_alphaChar_pos_of_alphaChar_anti ha₀_pos hψ hα_anti hn
  let I₁ : ℝ := ∫ t in Set.Ioi (n : ℝ), ψ t; let I₂ : ℝ := ∫ t in Set.Ioi (n : ℝ), t * ψ t
  let S₁ : ℝ := ∑' k : ℕ, ψ ((k + n : ℕ) : ℝ)
  let S₂ : ℝ := ∑' k : ℕ, ((k + n : ℕ) : ℝ) * ψ ((k + n : ℕ) : ℝ)
  obtain ⟨hI1_le_S1, hS1_le⟩ := antitone_series_asymp_bounds n
    ((smoothClassMTail_antitoneOn hψ).mono (Set.Ici_subset_Ici.mpr hn))
    hsum_ψ hint_ψ (fun t ht ↦ (hpos t (hn.trans ht)).le)
  have hanti1 := smoothClassMTail_pow_mul_antitoneOn ha₀_pos hψ hα_anti hn hα_n (p := 1) (by decide)
  obtain ⟨hI2_le_S2, hS2_le⟩ := antitone_series_asymp_bounds n
    (fun x hx y hy hxy ↦ by simpa only [pow_one] using hanti1 hx hy hxy) hsum_mul hint_mul
    (fun t ht ↦ mul_nonneg (hn_pos.trans_le ht).le (hpos t (hn.trans ht)).le)
  let Θ₄ : ℝ := (S₁ - I₁) / ψ (n : ℝ)
  let Θ₅ : ℝ := (I₁ / (ψ (n : ℝ) * lambdaChar ψ (n : ℝ)) - 1) / alphaChar ψ (n : ℝ)
  let Θ₆ : ℝ := (S₂ - I₂) / ((n : ℝ) * ψ (n : ℝ))
  have hΘ₄ : 0 ≤ Θ₄ ∧ Θ₄ ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hI1_le_S1) hψ_pos.le, (div_le_one hψ_pos).mpr (by linarith)⟩
  have hΘ₅ : 0 ≤ Θ₅ ∧ Θ₅ ≤ 4 / 3 := by
    have hbase := mul_pos hψ_pos hlam_pos
    refine ⟨div_nonneg (sub_nonneg.mpr ((one_le_div hbase).mpr (by linarith))) hα_pos.le, ?_⟩
    rw [div_le_iff₀ hα_pos, sub_le_iff_le_add', div_le_iff₀ hbase]
    have hrat : alphaChar ψ (n : ℝ) / (1 - alphaChar ψ (n : ℝ)) ≤
        (4 / 3) * alphaChar ψ (n : ℝ) := by rw [div_le_iff₀ (sub_pos.mpr hα_lt)]; nlinarith
    exact hI1_up.trans (by nlinarith [hbase])
  have hΘ₆ : 0 ≤ Θ₆ ∧ Θ₆ ≤ 1 := ⟨div_nonneg (sub_nonneg.mpr hI2_le_S2)
    (mul_pos hn_pos hψ_pos).le, (div_le_one (mul_pos hn_pos hψ_pos)).mpr (by linarith)⟩
  have hS1_eq : S₁ = ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
      (1 + Θ₄ / lambdaChar ψ (n : ℝ) + Θ₅ * alphaChar ψ (n : ℝ)) := by
    have hI1 : I₁ = ψ (n : ℝ) * lambdaChar ψ (n : ℝ) * (1 + Θ₅ * alphaChar ψ (n : ℝ)) := by
      dsimp only [Θ₅]; field_simp [hα_pos.ne', hψ_pos.ne', hlam_pos.ne']; ring
    have h1 : S₁ = I₁ + Θ₄ * ψ (n : ℝ) := by dsimp only [Θ₄]; field_simp [hψ_pos.ne']; ring
    rw [h1, hI1]; field_simp [hlam_pos.ne']; ring
  have hS2_eq : S₂ = ψ (n : ℝ) * (n : ℝ) * lambdaChar ψ (n : ℝ) *
      (1 + Θ₇ * alphaChar ψ (n : ℝ) + Θ₆ / lambdaChar ψ (n : ℝ)) := by
    have h1 : S₂ = I₂ + Θ₆ * ((n : ℝ) * ψ (n : ℝ)) := by
      dsimp only [Θ₆]; field_simp [hn_pos.ne', hψ_pos.ne']; ring
    rw [h1, show I₂ = ∫ t in Set.Ioi (n : ℝ), t * ψ t from rfl, hI2_eq]; field_simp [hlam_pos.ne']
  have hshift_eq : (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) =
      ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
        ((Θ₇ - Θ₅) * alphaChar ψ (n : ℝ) + (Θ₆ - Θ₄) / lambdaChar ψ (n : ℝ)) := by
    rw [tsum_nat_mul_shift_eq_sub hnonneg hsum_mul n]
    change (1 / (n : ℝ)) * (S₂ - (n : ℝ) * S₁) = _; rw [hS2_eq, hS1_eq]
    field_simp [hn_pos.ne', hlam_pos.ne']; ring
  exact ⟨hsum_mul, Θ₄, Θ₅, Θ₆, Θ₇, hΘ₄, hΘ₅, hΘ₆, hΘ₇, hS1_eq, hS2_eq, hshift_eq⟩

private lemma smoothClassM_nonneg_nat {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM) :
    ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ (k : ℝ) :=
  fun k hk ↦ (((mem_smoothClassM_iff ψ).mp hψ).2.1 (k : ℝ) (Nat.one_le_cast.mpr hk)).le

/-- Series asymptotic `\eqref{Sum_psi(k)}` on `smoothClassM`. -/
theorem sum_psi_asymp {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    ∃ Θ₄ Θ₅ : ℝ, (0 ≤ Θ₄ ∧ Θ₄ ≤ 1) ∧ (0 ≤ Θ₅ ∧ Θ₅ ≤ 4 / 3) ∧
      (∑' k : ℕ, ψ ((k + n : ℕ) : ℝ)) = ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
        (1 + Θ₄ / lambdaChar ψ (n : ℝ) + Θ₅ * alphaChar ψ (n : ℝ)) :=
  let ⟨_, Θ₄, Θ₅, _, _, hΘ₄, hΘ₅, _, _, hS1, _, _⟩ := smoothClassMTail_series_asymp le_rfl
    (smoothClassM.mem_smoothClassMTail hψ le_rfl) (smoothClassM_nonneg_nat hψ) hα_anti hlam_mono
    (Nat.one_le_cast.mpr hn) hα_n; ⟨Θ₄, Θ₅, hΘ₄, hΘ₅, hS1⟩

/-- Second-moment series asymptotic `\eqref{Sum_k_psi}` on `smoothClassM`. -/
theorem sum_k_psi_asymp {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    ∃ Θ₆ Θ₇ : ℝ, (0 ≤ Θ₆ ∧ Θ₆ ≤ 1) ∧ (0 ≤ Θ₇ ∧ Θ₇ ≤ 4) ∧
      (∑' k : ℕ, ((k + n : ℕ) : ℝ) * ψ ((k + n : ℕ) : ℝ)) =
        ψ (n : ℝ) * (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 + Θ₇ * alphaChar ψ (n : ℝ) + Θ₆ / lambdaChar ψ (n : ℝ)) :=
  let ⟨_, _, _, Θ₆, Θ₇, _, _, hΘ₆, hΘ₇, _, hS2, _⟩ := smoothClassMTail_series_asymp le_rfl
    (smoothClassM.mem_smoothClassMTail hψ le_rfl) (smoothClassM_nonneg_nat hψ) hα_anti hlam_mono
    (Nat.one_le_cast.mpr hn) hα_n; ⟨Θ₆, Θ₇, hΘ₆, hΘ₇, hS2⟩

/-- Shifted second-moment series identity `\eqref{form6}` on `smoothClassM`. -/
theorem sum_shift_mul_psi_asymp {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    ∃ Θ₄ Θ₅ Θ₆ Θ₇ : ℝ, (0 ≤ Θ₄ ∧ Θ₄ ≤ 1) ∧ (0 ≤ Θ₅ ∧ Θ₅ ≤ 4 / 3) ∧
      (0 ≤ Θ₆ ∧ Θ₆ ≤ 1) ∧ (0 ≤ Θ₇ ∧ Θ₇ ≤ 4) ∧
      (1 / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) =
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          ((Θ₇ - Θ₅) * alphaChar ψ (n : ℝ) + (Θ₆ - Θ₄) / lambdaChar ψ (n : ℝ)) :=
  let ⟨_, Θ₄, Θ₅, Θ₆, Θ₇, hΘ₄, hΘ₅, hΘ₆, hΘ₇, _, _, hshift⟩ := smoothClassMTail_series_asymp le_rfl
    (smoothClassM.mem_smoothClassMTail hψ le_rfl) (smoothClassM_nonneg_nat hψ) hα_anti hlam_mono
    (Nat.one_le_cast.mpr hn) hα_n; ⟨Θ₄, Θ₅, Θ₆, Θ₇, hΘ₄, hΘ₅, hΘ₆, hΘ₇, hshift⟩

/-! ### 4. Theorem `theorem2_M` (, `\eqref{Theorem2Asymp}`) -/

private lemma xi_abs_le {ξ₁ ξ₂ : ℝ} (hξ₁ : -1 ≤ ξ₁ ∧ ξ₁ ≤ 1 + 1 / Real.pi)
    (hξ₂ : -4 ≤ ξ₂ ∧ ξ₂ ≤ (4 / 3) * (1 + 1 / Real.pi)) : |ξ₁| ≤ 2 ∧ |ξ₂| ≤ 4 := by
  have hpi : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Tail version of Theorem `\ref{theorem2_M}` on `smoothClassMTail a₀`. -/
theorem theorem2_M_tail {a₀ : ℝ} (ha₀ : 1 ≤ a₀) {ψ : ℝ → ℝ}
    (hψ : ψ ∈ smoothClassMTail a₀) (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ (k : ℝ))
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici a₀))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici a₀))
    (β : ℝ) {n : ℕ} (hn : a₀ ≤ (n : ℝ)) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    ∃ ξ₁ ξ₂ : ℝ, (-1 ≤ ξ₁ ∧ ξ₁ ≤ 1 + 1 / Real.pi) ∧
      (-4 ≤ ξ₂ ∧ ξ₂ ≤ (4 / 3) * (1 + 1 / Real.pi)) ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ ψ (k : ℝ)) β) =
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 / Real.pi + ξ₁ / lambdaChar ψ (n : ℝ) + ξ₂ * alphaChar ψ (n : ℝ)) := by
  have hn1 : 1 ≤ n := by exact_mod_cast (ha₀.trans hn)
  obtain ⟨hsum_mul, Θ₄, Θ₅, Θ₆, Θ₇, hΘ₄, hΘ₅, hΘ₆, hΘ₇, hS1, _, hshift⟩ :=
    smoothClassMTail_series_asymp ha₀ hψ hnonneg hα_anti hlam_mono hn hα_n
  obtain ⟨Θ₂, hΘ₂, hthm1⟩ := theorem1 hnonneg hsum_mul β hn1
  let ξ₁ : ℝ := Θ₄ / Real.pi + Θ₂ * (Θ₆ - Θ₄); let ξ₂ : ℝ := Θ₅ / Real.pi + Θ₂ * (Θ₇ - Θ₅)
  refine ⟨ξ₁, ξ₂, ⟨by have := div_nonneg hΘ₄.1 Real.pi_pos.le; nlinarith,
    by have := div_le_div_of_nonneg_right hΘ₄.2 Real.pi_pos.le; nlinarith⟩,
    ⟨by have := div_nonneg hΘ₅.1 Real.pi_pos.le; nlinarith, by
      have hpi := div_le_div_of_nonneg_right hΘ₅.2 Real.pi_pos.le
      have hprod : Θ₂ * (Θ₇ - Θ₅) ≤ 4 / 3 := by nlinarith
      linarith [show (4 / 3) / Real.pi + 4 / 3 = (4 / 3) * (1 + 1 / Real.pi) by ring]⟩, ?_⟩
  rw [hthm1, show (Θ₂ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) =
    Θ₂ * ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) from by ring, hS1, hshift]
  dsimp only [ξ₁, ξ₂]; ring

/-- **Theorem `theorem2_M`** (, `\eqref{Theorem2Asymp}`):
for `ψ ∈ smoothClassM` with `α` antitone and `λ` monotone on `[1, ∞)`, `β ∈ ℝ`, and `1 ≤ n`
satisfying `α(n) ≤ 1 / 4`. -/
theorem theorem2_M {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4) :
    ∃ ξ₁ ξ₂ : ℝ, (-1 ≤ ξ₁ ∧ ξ₁ ≤ 1 + 1 / Real.pi) ∧
      (-4 ≤ ξ₂ ∧ ξ₂ ≤ (4 / 3) * (1 + 1 / Real.pi)) ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ ψ (k : ℝ)) β) =
        ψ (n : ℝ) * lambdaChar ψ (n : ℝ) *
          (1 / Real.pi + ξ₁ / lambdaChar ψ (n : ℝ) + ξ₂ * alphaChar ψ (n : ℝ)) :=
  theorem2_M_tail le_rfl (smoothClassM.mem_smoothClassMTail hψ le_rfl)
    (smoothClassM_nonneg_nat hψ) hα_anti hlam_mono β (Nat.one_le_cast.mpr hn) hα_n

/-- Asymptotic consequence of `theorem2_M`: when `α(t) ↓ 0` and `λ(t) ↑ ∞`,
`ℰ_n(C^ψ_{β,1})_C / (ψ(n) λ(n)) → 1 / π` as `n → ∞`. -/
theorem theorem2_M_asymptotic {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hα_anti : AntitoneOn (alphaChar ψ) (Set.Ici 1))
    (hα_lim : Tendsto (alphaChar ψ) atTop (𝓝 0))
    (hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici 1))
    (hlam_lim : Tendsto (lambdaChar ψ) atTop atTop) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ ψ (k : ℝ)) β) /
      (ψ (n : ℝ) * lambdaChar ψ (n : ℝ))) atTop (𝓝 (1 / Real.pi)) := by
  have hpos := ((mem_smoothClassM_iff ψ).mp hψ).2.1
  have htail := smoothClassM.mem_smoothClassMTail hψ le_rfl
  let err : ℕ → ℝ := fun n ↦ 2 / lambdaChar ψ (n : ℝ) + 4 * alphaChar ψ (n : ℝ)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (hlam_lim.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ 4 * alphaChar ψ (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (hα_lim.comp tendsto_natCast_atTop_atTop).const_mul 4
    simpa only [err, Function.comp_def, add_zero] using h1.add h2
  have hdiff : ∀ᶠ n : ℕ in atTop,
      |kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ ψ (k : ℝ)) β) /
        (ψ (n : ℝ) * lambdaChar ψ (n : ℝ)) - 1 / Real.pi| ≤ err n := by
    filter_upwards [eventually_ge_atTop 1, (hα_lim.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hα_n
    obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, heq⟩ := theorem2_M hψ hα_anti hlam_mono β hn hα_n
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hlam_pos :=
      smoothClassMTail_lambdaChar_pos_of_alphaChar_anti zero_lt_one htail hα_anti hn_r
    have hα_pos := smoothClassMTail_alphaChar_pos_of_alphaChar_anti zero_lt_one htail hα_anti hn_r
    rw [show kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ ψ (k : ℝ)) β) /
        (ψ (n : ℝ) * lambdaChar ψ (n : ℝ)) - 1 / Real.pi =
        ξ₁ / lambdaChar ψ (n : ℝ) + ξ₂ * alphaChar ψ (n : ℝ) by
      rw [heq]; field_simp [(hpos (n : ℝ) hn_r).ne', hlam_pos.ne']; ring]
    obtain ⟨hξ₁_abs, hξ₂_abs⟩ := xi_abs_le hξ₁ hξ₂
    grw [abs_add_le, abs_div, abs_mul, abs_of_pos hlam_pos, abs_of_pos hα_pos]
    dsimp only [err]; gcongr
  simpa only [zero_add] using (((tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Real.norm_eq_abs] using tendsto_zero_of_nonneg_of_le herr_lim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hdiff)).add
    (tendsto_const_nhds (x := 1 / Real.pi))).congr fun _ ↦ sub_add_cancel _ _)

/-! ### 5. Shared Convexity Constructor and Corollary `cor00` ($0 < r < 1$) -/

private lemma convexOn_Ici_of_deriv_eq_neg_mul {a₀ : ℝ} {f g : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici a₀))
    (hderiv : ∀ t ∈ Set.Ici a₀, HasDerivAt f (-(g t * f t)) t)
    (hg_nn : ∀ t ∈ Set.Ici a₀, 0 ≤ g t) (hf_nn : ∀ t ∈ Set.Ici a₀, 0 ≤ f t)
    (hg_anti : AntitoneOn g (Set.Ici a₀)) : ConvexOn ℝ (Set.Ici a₀) f := by
  have hf_anti : AntitoneOn f (Set.Ici a₀) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ici a₀) hcont (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ neg_nonpos.mpr
      (mul_nonneg (hg_nn t (interior_subset ht)) (hf_nn t (interior_subset ht)))
  have hmono_d : MonotoneOn (deriv f) (interior (Set.Ici a₀)) := fun x hx y hy hxy ↦ by
    have hx' := interior_subset hx; have hy' := interior_subset hy
    rw [(hderiv x hx').deriv, (hderiv y hy').deriv, neg_le_neg_iff]
    exact mul_le_mul (hg_anti hx' hy' hxy) (hf_anti hx' hy' hxy) (hf_nn y hy') (hg_nn x hx')
  exact hmono_d.convexOn_of_deriv (convex_Ici a₀) hcont
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)

private lemma smoothClassMTail_of_deriv_eq_neg_mul {a₀ : ℝ} {ψ g : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Ici a₀)) (hpos : ∀ t ∈ Set.Ici a₀, 0 < ψ t)
    (hderiv : ∀ t ∈ Set.Ici a₀, HasDerivAt ψ (-(g t * ψ t)) t)
    (hg_pos : ∀ t ∈ Set.Ici a₀, 0 < g t) (hg_anti : AntitoneOn g (Set.Ici a₀))
    (hlim : Tendsto ψ atTop (𝓝 0)) :
    ψ ∈ smoothClassMTail a₀ ∧ (∀ t ∈ Set.Ici a₀, lambdaChar ψ t = 1 / g t) ∧
      (∀ t ∈ Set.Ici a₀, alphaChar ψ t = 1 / (t * g t)) ∧
      MonotoneOn (lambdaChar ψ) (Set.Ici a₀) := by
  have hconv := convexOn_Ici_of_deriv_eq_neg_mul hcont hderiv (fun t ht ↦ (hg_pos t ht).le)
    (fun t ht ↦ (hpos t ht).le) hg_anti
  have hlam_eq : ∀ t ∈ Set.Ici a₀, lambdaChar ψ t = 1 / g t := fun t ht ↦ by
    have hr_eq : psiRightDeriv ψ t = -(g t * ψ t) := by
      rw [psiRightDeriv_def]
      exact (hderiv t ht).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)
    rw [lambdaChar_def, hr_eq, abs_neg, abs_of_pos (mul_pos (hg_pos t ht) (hpos t ht))]
    field_simp [(hpos t ht).ne', (hg_pos t ht).ne']
  have hα_eq : ∀ t ∈ Set.Ici a₀, alphaChar ψ t = 1 / (t * g t) := fun t ht ↦ by
    rw [alphaChar_eq_lambdaChar_div, hlam_eq t ht, div_div, mul_comm (g t) t]
  have hlam_mono : MonotoneOn (lambdaChar ψ) (Set.Ici a₀) := fun x hx y hy hxy ↦ by
    rw [hlam_eq x hx, hlam_eq y hy]
    exact one_div_le_one_div_of_le (hg_pos y hy) (hg_anti hx hy hxy)
  exact ⟨(mem_smoothClassMTail_iff a₀ ψ).mpr ⟨hcont, hpos, hconv, hlim⟩, hlam_eq, hα_eq, hlam_mono⟩

/-- Generalized Poisson weights `t ↦ exp (-α t^r)` (`α > 0`, `0 < r < 1`) lie in
`smoothClassM` with explicit `lambdaChar` and `alphaChar` monotonicity properties. -/
theorem generalizedPoisson_smoothClassM {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r) (hr1 : r < 1) :
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (-α * t ^ r)
    ψ ∈ smoothClassM ∧ (∀ t : ℝ, 1 ≤ t → lambdaChar ψ t = t ^ (1 - r) / (α * r)) ∧
      (∀ t : ℝ, 1 ≤ t → alphaChar ψ t = 1 / (α * r * t ^ r)) ∧
      MonotoneOn (lambdaChar ψ) (Set.Ici 1) ∧ AntitoneOn (alphaChar ψ) (Set.Ici 1) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-α * t ^ r); let g : ℝ → ℝ := fun t ↦ α * r * t ^ (r - 1)
  have hcont : ContinuousOn ψ (Set.Ici 1) := (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hr0.le))).continuousOn
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt ψ (-(g t * ψ t)) t := fun t ht ↦ by
    refine ((Real.hasDerivAt_rpow_const (p := r)
      (Or.inl (zero_lt_one.trans_le ht).ne')).const_mul (-α)).exp.congr_deriv ?_
    dsimp only [ψ, g]; ring
  have hg_anti : AntitoneOn g (Set.Ici 1) := fun x hx _ _ hxy ↦ by
    have hx_pos := zero_lt_one.trans_le hx; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show r - 1 = -(1 - r) from by ring, Real.rpow_neg hx_pos.le,
      Real.rpow_neg (hx_pos.trans_le hxy).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_le_rpow hx_pos.le hxy (by linarith))
  obtain ⟨hmem_tail, hlam_g, hα_g, hlam_mono⟩ := smoothClassMTail_of_deriv_eq_neg_mul
    hcont (fun _ _ ↦ Real.exp_pos _) hderiv
    (fun t ht ↦ mul_pos (mul_pos hα hr0) (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)) hg_anti
    (Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop hr0).const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
  have hlam_eq : ∀ t : ℝ, 1 ≤ t → lambdaChar ψ t = t ^ (1 - r) / (α * r) := fun t ht ↦ by
    rw [hlam_g t ht]; dsimp only [g]
    rw [div_eq_mul_inv, mul_inv, mul_comm (α * r)⁻¹, ← mul_assoc,
      ← Real.rpow_neg (zero_lt_one.trans_le ht).le, neg_sub, one_mul, div_eq_mul_inv]
  have hα_eq : ∀ t : ℝ, 1 ≤ t → alphaChar ψ t = 1 / (α * r * t ^ r) := fun t ht ↦ by
    have ht_pos := zero_lt_one.trans_le ht; rw [hα_g t ht]; dsimp only [g]
    rw [show t * (α * r * t ^ (r - 1)) = α * r * (t ^ (1 : ℝ) * t ^ (r - 1)) by
      rw [Real.rpow_one]; ring, ← Real.rpow_add ht_pos, add_sub_cancel]
  exact ⟨(mem_smoothClassM_iff ψ).mpr ((mem_smoothClassMTail_iff 1 ψ).mp hmem_tail), hlam_eq, hα_eq,
    hlam_mono, fun x hx y hy hxy ↦ by
      rw [hα_eq x hx, hα_eq y hy]; have := Real.rpow_le_rpow (zero_le_one.trans hx) hxy hr0.le
      exact one_div_le_one_div_of_le (mul_pos (mul_pos hα hr0)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) r)) (by gcongr)⟩

/-- **Corollary `cor00`** (, `\eqref{f112}`): for `0 < r < 1`, `α > 0`, `β ∈ ℝ`,
and `n ≥ max 1 ((4 / (α r)) ^ (1 / r))`,
`ℰ_n(C^{α, r}_{β, 1})_C = exp (-α n^r) n^{1 - r} *
  (1 / (π α r) + C * (1 / ((α r)^2 n^r) + 1 / n^{1 - r}))` with `|C| ≤ 4`. -/
theorem cor00 {α r : ℝ} (hα : 0 < α) (hr0 : 0 < r) (hr1 : r < 1) (β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hbound : (4 / (α * r)) ^ (1 / r) ≤ (n : ℝ)) :
    ∃ C : ℝ, |C| ≤ 4 ∧
      kolmogorovNikolskyFourier n (generalizedPoissonUnitBall α r β) =
        Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) *
          (1 / (Real.pi * α * r) +
            C * (1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r))) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-α * t ^ r)
  obtain ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti⟩ := generalizedPoisson_smoothClassM hα hr0 hr1
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; have hn_pos := zero_lt_one.trans_le hn_r
  have hcond : 4 ≤ α * r * (n : ℝ) ^ r := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbound hr0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one,
      div_le_iff₀ (mul_pos hα hr0)] at hpow; linarith
  have hα_n : alphaChar ψ (n : ℝ) ≤ 1 / 4 := by
    rw [hα_eq (n : ℝ) hn_r, div_le_div_iff₀
      (mul_pos (mul_pos hα hr0) (Real.rpow_pos_of_pos hn_pos r)) (by positivity)]; linarith
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hthm⟩ := theorem2_M hmem hα_anti hlam_mono β hn hα_n
  rw [show (fun k : ℕ ↦ ψ (k : ℝ)) = generalizedPoissonSeq α r from
    funext fun k ↦ (generalizedPoissonSeq_apply α r k).symm,
    ← generalizedPoissonUnitBall_def] at hthm
  let err : ℝ := 1 / ((α * r) ^ 2 * (n : ℝ) ^ r) + 1 / (n : ℝ) ^ (1 - r)
  have h1_pos := Real.rpow_pos_of_pos hn_pos (1 - r)
  have h2_pos := mul_pos (sq_pos_of_pos (mul_pos hα hr0)) (Real.rpow_pos_of_pos hn_pos r)
  have herr_pos := add_pos (one_div_pos.mpr h2_pos) (one_div_pos.mpr h1_pos)
  let C : ℝ := (ξ₁ / (n : ℝ) ^ (1 - r) + ξ₂ / ((α * r) ^ 2 * (n : ℝ) ^ r)) / err
  refine ⟨C, ?_, ?_⟩
  · obtain ⟨hξ₁_2, hξ₂_abs⟩ := xi_abs_le hξ₁ hξ₂
    have hξ₁_abs : |ξ₁| ≤ 4 := hξ₁_2.trans (by norm_num)
    dsimp only [C]; rw [abs_div, abs_of_pos herr_pos, div_le_iff₀ herr_pos]
    calc |ξ₁ / (n : ℝ) ^ (1 - r) + ξ₂ / ((α * r) ^ 2 * (n : ℝ) ^ r)|
        ≤ |ξ₁| / (n : ℝ) ^ (1 - r) + |ξ₂| / ((α * r) ^ 2 * (n : ℝ) ^ r) := by
          grw [abs_add_le, abs_div, abs_div, abs_of_pos h1_pos, abs_of_pos h2_pos]
      _ ≤ 4 / (n : ℝ) ^ (1 - r) + 4 / ((α * r) ^ 2 * (n : ℝ) ^ r) := by gcongr
      _ = 4 * err := by dsimp only [err]; ring
  · rw [hthm, hlam_eq (n : ℝ) hn_r, hα_eq (n : ℝ) hn_r]
    change Real.exp (-α * (n : ℝ) ^ r) * ((n : ℝ) ^ (1 - r) / (α * r)) *
        (1 / Real.pi + ξ₁ / ((n : ℝ) ^ (1 - r) / (α * r)) + ξ₂ * (1 / (α * r * (n : ℝ) ^ r))) =
      Real.exp (-α * (n : ℝ) ^ r) * (n : ℝ) ^ (1 - r) * (1 / (Real.pi * α * r) + C * err)
    rw [show C * err = ξ₁ / (n : ℝ) ^ (1 - r) + ξ₂ / ((α * r) ^ 2 * (n : ℝ) ^ r) from
      div_mul_cancel₀ _ herr_pos.ne']
    field_simp [hα.ne', hr0.ne', Real.pi_ne_zero, h1_pos.ne',
      (Real.rpow_pos_of_pos hn_pos r).ne']; ring

/-! ### 6. Explicit Examples and Corollaries `cor3`, `cor4`, `cor5` -/

/-- First explicit smooth weight `\eqref{psi_1}`: `ψ(t) = (t + 2) ^ (-log (log (t + 2)))`. -/
def psiEx1 (t : ℝ) : ℝ := (t + 2) ^ (-Real.log (Real.log (t + 2)))
/-- Definitional formula for `psiEx1`. -/
theorem psiEx1_def (t : ℝ) : psiEx1 t = (t + 2) ^ (-Real.log (Real.log (t + 2))) := by rfl
/-- Pointwise evaluation formula for `psiEx1`. -/
@[simp, grind =]
theorem psiEx1_apply (t : ℝ) : psiEx1 t = (t + 2) ^ (-Real.log (Real.log (t + 2))) := by rfl

/-- Second explicit smooth weight `\eqref{psi_2}`: `ψ(t) = exp (-log (t + 1) ^ 2)`. -/
def psiEx2 (t : ℝ) : ℝ := Real.exp (-Real.log (t + 1) ^ 2)
/-- Definitional formula for `psiEx2`. -/
theorem psiEx2_def (t : ℝ) : psiEx2 t = Real.exp (-Real.log (t + 1) ^ 2) := by rfl
/-- Pointwise evaluation formula for `psiEx2`. -/
@[simp, grind =]
theorem psiEx2_apply (t : ℝ) : psiEx2 t = Real.exp (-Real.log (t + 1) ^ 2) := by rfl

/-- Third explicit smooth weight `\eqref{psi_3}`: `ψ(t) = exp (-(t + 2) / log (t + 2))`. -/
def psiEx3 (t : ℝ) : ℝ := Real.exp (-(t + 2) / Real.log (t + 2))
/-- Definitional formula for `psiEx3`. -/
theorem psiEx3_def (t : ℝ) : psiEx3 t = Real.exp (-(t + 2) / Real.log (t + 2)) := by rfl
/-- Pointwise evaluation formula for `psiEx3`. -/
@[simp, grind =]
theorem psiEx3_apply (t : ℝ) : psiEx3 t = Real.exp (-(t + 2) / Real.log (t + 2)) := by rfl

private lemma one_lt_log_add_two {t : ℝ} (ht : 1 ≤ t) : 1 < Real.log (t + 2) :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))

private lemma two_lt_log_add_two {t : ℝ} (ht : 7 ≤ t) : 2 < Real.log (t + 2) := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by nlinarith [Real.exp_pos 1])

private lemma one_lt_log_add_one {t : ℝ} (ht : 2 ≤ t) : 1 < Real.log (t + 1) :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))

private lemma alphaChar_div_div_anti_tendsto {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {ψ D : ℝ → ℝ}
    (hD_pos : ∀ t ∈ Set.Ici a, 0 < D t) (hD_mono : MonotoneOn D (Set.Ici a))
    (hD_top : Tendsto D atTop atTop)
    (hα_eq : ∀ t : ℝ, a ≤ t → alphaChar ψ t = ((t + c) / t) / D t) :
    AntitoneOn (alphaChar ψ) (Set.Ici a) ∧ Tendsto (alphaChar ψ) atTop (𝓝 0) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, tendsto_zero_of_nonneg_of_le
    ((tendsto_const_nhds (x := 1 + c / a)).div_atTop hD_top)
    (eventually_atTop.mpr ⟨a, fun t ht ↦ by
      rw [hα_eq t ht]
      exact div_nonneg (div_nonneg (by linarith) (ha.trans_le ht).le) (hD_pos t ht).le⟩)
    (eventually_atTop.mpr ⟨a, fun t ht ↦ by
      rw [hα_eq t ht, add_div, div_self (ha.trans_le ht).ne']
      exact div_le_div_of_nonneg_right (by gcongr) (hD_pos t ht).le⟩)⟩
  rw [hα_eq x hx, hα_eq y hy]
  have hx0 := ha.trans_le hx
  have hrat : (y + c) / y ≤ (x + c) / x := by
    rw [add_div, div_self (hx0.trans_le hxy).ne', add_div, div_self hx0.ne']; gcongr
  exact div_le_div₀ (div_nonneg (by linarith) hx0.le) hrat (hD_pos x hx) (hD_mono hx hy hxy)

private lemma abs_lin_comb_le {a b c x₁ x₂ M : ℝ} (ha : |a| ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hcM : c ≤ M) (hx₁ : |x₁| ≤ 2) (hx₂ : |x₂| ≤ 4) :
    |a + x₁ * b + x₂ * c| ≤ 3 + 4 * M := by
  have h1 : |x₁ * b| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hb]; exact (mul_le_mul hx₁ hb1 hb zero_le_two).trans_eq (mul_one 2)
  have h2 : |x₂ * c| ≤ 4 * M := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul hx₂ hcM hc (by norm_num)
  grw [abs_add_le, abs_add_le]; linarith

private lemma tendsto_log_div_self : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero).congr'
    (eventually_atTop.mpr ⟨1, fun x _ ↦ by rw [Real.rpow_one]⟩)

private lemma tendsto_log_add_sq_div_natCast (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + c) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).tendsto_div_nhds_zero).congr'
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by simp only [Real.rpow_one, Real.rpow_two]⟩)
  have h2 := h1.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := c)))
  have h3 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + c / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    exact (add_zero (1 : ℝ) ▸ hinv).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by field_simp [(Nat.cast_pos.mpr hn).ne']⟩)
  refine (by simpa using h2.mul h3 : Tendsto (fun n : ℕ ↦
    (Real.log ((n : ℝ) + c) ^ 2 / ((n : ℝ) + c)) * (((n : ℝ) + c) / (n : ℝ))) atTop (𝓝 0)).congr'
    ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (max 1 (-c)) + 1)] with n hn
  have hn_r : (Nat.ceil (max 1 (-c)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hle := Nat.le_ceil (max 1 (-c))
  have hc0 : (n : ℝ) + c ≠ 0 := by linarith [le_max_right (1 : ℝ) (-c)]
  have hn0 : (n : ℝ) ≠ 0 := by linarith [le_max_left (1 : ℝ) (-c)]
  field_simp [hc0, hn0]

private lemma psiEx1_properties :
    psiEx1 ∈ smoothClassM ∧
      (∀ t : ℝ, 1 ≤ t → lambdaChar psiEx1 t = (t + 2) / (1 + Real.log (Real.log (t + 2)))) ∧
      (∀ t : ℝ, 1 ≤ t →
        alphaChar psiEx1 t = ((t + 2) / t) / (1 + Real.log (Real.log (t + 2)))) ∧
      MonotoneOn (lambdaChar psiEx1) (Set.Ici 1) ∧
      AntitoneOn (alphaChar psiEx1) (Set.Ici 1) ∧ Tendsto (alphaChar psiEx1) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ (1 + Real.log (Real.log (t + 2))) / (t + 2)
  have hlog2_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < Real.log (t + 2) :=
    fun t ht ↦ zero_lt_one.trans (one_lt_log_add_two (Set.mem_Ici.mp ht))
  have hll_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < Real.log (Real.log (t + 2)) :=
    fun t ht ↦ Real.log_pos (one_lt_log_add_two (Set.mem_Ici.mp ht))
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt psiEx1 (-(g t * psiEx1 t)) t := fun t ht ↦ by
    have ht1 := Set.mem_Ici.mp ht; have ht2 : 0 < t + 2 := by linarith
    have hl := (hlog2_pos t ht).ne'
    have hf : HasDerivAt (fun x : ℝ ↦ x + 2) 1 t := (hasDerivAt_id' t).add_const 2
    have hll : HasDerivAt (fun x : ℝ ↦ -Real.log (Real.log (x + 2)))
        (-(1 / (t + 2) / Real.log (t + 2))) t := by
      simpa only [one_div] using (((hf.log ht2.ne').congr_deriv (one_mul _)).log hl).fun_neg
    refine (hf.rpow hll ht2).congr_deriv ?_
    rw [show (t + 2) ^ (-Real.log (Real.log (t + 2)) - 1) = psiEx1 t / (t + 2) by
      rw [Real.rpow_sub ht2, Real.rpow_one, psiEx1_def]]
    dsimp only [g, psiEx1]; field_simp [ht2.ne', hl]; ring
  have hg_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g
      (((1 / (t + 2) / Real.log (t + 2)) * (t + 2) -
        (1 + Real.log (Real.log (t + 2))) * 1) / (t + 2) ^ 2) t := fun t ht ↦ by
    have ht1 := Set.mem_Ici.mp ht
    have hf : HasDerivAt (fun x : ℝ ↦ x + 2) 1 t := (hasDerivAt_id' t).add_const 2
    simpa only [one_div] using ((((hf.log (by linarith)).congr_deriv (one_mul _)).log
      (hlog2_pos t ht).ne').const_add 1).fun_div hf (by linarith)
  have hg_anti : AntitoneOn g (Set.Ici 1) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
      have hl1 := one_lt_log_add_two (Set.mem_Ici.mp (interior_subset ht))
      have hll0 := Real.log_pos hl1
      have hdiv_lt : 1 / Real.log (t + 2) < 1 := (div_lt_one (zero_lt_one.trans hl1)).mpr hl1
      rw [show (1 / (t + 2) / Real.log (t + 2)) * (t + 2) = 1 / Real.log (t + 2) by
        field_simp [(by linarith [Set.mem_Ici.mp (interior_subset ht)] : t + 2 ≠ 0)]]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hll_top : Tendsto (fun t : ℝ ↦ Real.log (Real.log (t + 2))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_id.atTop_add tendsto_const_nhds))
  have hlim : Tendsto psiEx1 atTop (𝓝 0) := tendsto_zero_of_nonneg_of_le
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (Real.rpow_pos_of_pos (by linarith) _).le⟩)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ), hll_top.eventually_ge_atTop 1] with t ht h1
        change psiEx1 t ≤ (t + 2)⁻¹; rw [psiEx1_apply, ← Real.rpow_neg_one (t + 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  obtain ⟨hmem_tail, hlam_g, hα_g, hlam_mono⟩ := smoothClassMTail_of_deriv_eq_neg_mul
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp ht]) _) hderiv
    (fun t ht ↦ div_pos (by linarith [hll_pos t ht]) (by linarith [Set.mem_Ici.mp ht]))
    hg_anti hlim
  have hlam_eq : ∀ t : ℝ, 1 ≤ t →
      lambdaChar psiEx1 t = (t + 2) / (1 + Real.log (Real.log (t + 2))) :=
    fun t ht ↦ by rw [hlam_g t ht]; dsimp only [g]; rw [one_div_div]
  have hα_eq : ∀ t : ℝ, 1 ≤ t →
      alphaChar psiEx1 t = ((t + 2) / t) / (1 + Real.log (Real.log (t + 2))) := fun t ht ↦ by
    rw [hα_g t ht]; dsimp only [g]; field_simp [(by linarith : t ≠ 0), (by linarith : t + 2 ≠ 0)]
  obtain ⟨hα_anti, hα_lim⟩ := alphaChar_div_div_anti_tendsto zero_lt_one (by norm_num)
    (D := fun t ↦ 1 + Real.log (Real.log (t + 2))) (fun t ht ↦ by linarith [hll_pos t ht])
    (fun u hu _ _ huv ↦ by
      have := Set.mem_Ici.mp hu; have := hlog2_pos u hu; dsimp only; gcongr)
    (tendsto_atTop_add_const_left _ 1 hll_top) hα_eq
  exact ⟨(mem_smoothClassM_iff psiEx1).mpr ((mem_smoothClassMTail_iff 1 psiEx1).mp hmem_tail),
    hlam_eq, hα_eq, hlam_mono, hα_anti, hα_lim⟩

private lemma psiEx2_properties :
    psiEx2 ∈ smoothClassMTail 2 ∧
      (∀ t : ℝ, 2 ≤ t → lambdaChar psiEx2 t = (t + 1) / (2 * Real.log (t + 1))) ∧
      (∀ t : ℝ, 2 ≤ t → alphaChar psiEx2 t = ((t + 1) / t) / (2 * Real.log (t + 1))) ∧
      MonotoneOn (lambdaChar psiEx2) (Set.Ici 2) ∧
      AntitoneOn (alphaChar psiEx2) (Set.Ici 2) ∧ Tendsto (alphaChar psiEx2) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ 2 * Real.log (t + 1) / (t + 1)
  have hlog_pos : ∀ t ∈ Set.Ici (2 : ℝ), 0 < Real.log (t + 1) :=
    fun t ht ↦ zero_lt_one.trans (one_lt_log_add_one (Set.mem_Ici.mp ht))
  have hderiv : ∀ t ∈ Set.Ici (2 : ℝ), HasDerivAt psiEx2 (-(g t * psiEx2 t)) t := fun t ht ↦ by
    have ht2 := Set.mem_Ici.mp ht
    have hf : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (t + 1)) t :=
      (((hasDerivAt_id' t).add_const 1).log (by linarith)).congr_deriv (by ring)
    refine ((hf.fun_pow 2).fun_neg.exp).congr_deriv ?_
    dsimp only [g, psiEx2]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hg_anti : AntitoneOn g (Set.Ici 2) := fun x hx _ _ hxy ↦ by
    have hx_e : Real.exp 1 ≤ x + 1 := Real.exp_one_lt_d9.le.trans (by linarith [Set.mem_Ici.mp hx])
    dsimp only [g]; rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.log_div_self_antitoneOn hx_e (hx_e.trans (by linarith)) (by linarith)) zero_le_two
  have hl_top : Tendsto (fun t : ℝ ↦ Real.log (t + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  obtain ⟨hmem, hlam_g, hα_g, hlam_mono⟩ := smoothClassMTail_of_deriv_eq_neg_mul
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) (fun _ _ ↦ Real.exp_pos _) hderiv
    (fun t ht ↦ div_pos (by linarith [hlog_pos t ht]) (by linarith [Set.mem_Ici.mp ht])) hg_anti
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((hl_top.atTop_mul_atTop₀ hl_top).congr fun t ↦ (sq _).symm)))
  have hlam_eq : ∀ t : ℝ, 2 ≤ t → lambdaChar psiEx2 t = (t + 1) / (2 * Real.log (t + 1)) :=
    fun t ht ↦ by rw [hlam_g t ht]; dsimp only [g]; rw [one_div_div]
  have hα_eq : ∀ t : ℝ, 2 ≤ t → alphaChar psiEx2 t = ((t + 1) / t) / (2 * Real.log (t + 1)) :=
    fun t ht ↦ by
      rw [hα_g t ht]; dsimp only [g]; field_simp [(by linarith : t ≠ 0), (by linarith : t + 1 ≠ 0)]
  obtain ⟨hα_anti, hα_lim⟩ := alphaChar_div_div_anti_tendsto zero_lt_two zero_le_one
    (D := fun t ↦ 2 * Real.log (t + 1)) (fun t ht ↦ by linarith [hlog_pos t ht])
    (fun u hu _ _ huv ↦ by have := Set.mem_Ici.mp hu; dsimp only; gcongr)
    (hl_top.const_mul_atTop zero_lt_two) hα_eq
  exact ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_lim⟩

private lemma psiEx3_properties :
    psiEx3 ∈ smoothClassMTail 7 ∧
      (∀ t : ℝ, 7 ≤ t → lambdaChar psiEx3 t = Real.log (t + 2) ^ 2 / (Real.log (t + 2) - 1)) ∧
      (∀ t : ℝ, 7 ≤ t →
        alphaChar psiEx3 t = Real.log (t + 2) ^ 2 / (t * (Real.log (t + 2) - 1))) ∧
      MonotoneOn (lambdaChar psiEx3) (Set.Ici 7) ∧
      AntitoneOn (alphaChar psiEx3) (Set.Ici 7) ∧ Tendsto (alphaChar psiEx3) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ (Real.log (t + 2) - 1) / Real.log (t + 2) ^ 2
  have hlog2 : ∀ t ∈ Set.Ici (7 : ℝ), 2 < Real.log (t + 2) :=
    fun t ht ↦ two_lt_log_add_two (Set.mem_Ici.mp ht)
  have hderiv : ∀ t ∈ Set.Ici (7 : ℝ), HasDerivAt psiEx3 (-(g t * psiEx3 t)) t := fun t ht ↦ by
    have ht7 := Set.mem_Ici.mp ht
    have hl : Real.log (t + 2) ≠ 0 := (by linarith [hlog2 t ht] : 0 < Real.log (t + 2)).ne'
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x + 2)) (1 / (t + 2)) t :=
      (((hasDerivAt_id' t).add_const 2).log (by linarith)).congr_deriv (by ring)
    refine (((((hasDerivAt_id' t).add_const 2).fun_neg).fun_div hlog hl).exp).congr_deriv ?_
    dsimp only [g, psiEx3]; field_simp [hl, (by linarith : t + 2 ≠ 0)]; ring
  have hg_anti : AntitoneOn g (Set.Ici 7) := fun x hx y hy hxy ↦ by
    have hux := hlog2 x hx; have huy := hlog2 y hy
    have hu_le : Real.log (x + 2) ≤ Real.log (y + 2) :=
      Real.log_le_log (by linarith [Set.mem_Ici.mp hx]) (by linarith)
    dsimp only [g]; rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
    have hprod : 0 < (Real.log (x + 2) - 1) * (Real.log (y + 2) - 1) - 1 := by nlinarith
    nlinarith
  have hc : Tendsto (fun t : ℝ ↦ Real.log (t + 2) / (t + 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      tendsto_log_div_self.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hinv_top : Tendsto (fun t : ℝ ↦ (t + 2) / Real.log (t + 2)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc
      (eventually_atTop.mpr ⟨7, fun t ht ↦ div_pos (by linarith [two_lt_log_add_two ht])
        (by linarith)⟩))).congr fun t ↦ by dsimp only [Function.comp_def]; rw [inv_div]
  obtain ⟨hmem, hlam_g, hα_g, hlam_mono⟩ := smoothClassMTail_of_deriv_eq_neg_mul
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) (fun _ _ ↦ Real.exp_pos _) hderiv
    (fun t ht ↦ div_pos (by linarith [hlog2 t ht]) (sq_pos_of_pos (by linarith [hlog2 t ht])))
    hg_anti (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hinv_top).congr
      fun t ↦ by dsimp only [Function.comp_def]; ring))
  have hlam_eq : ∀ t : ℝ, 7 ≤ t →
      lambdaChar psiEx3 t = Real.log (t + 2) ^ 2 / (Real.log (t + 2) - 1) :=
    fun t ht ↦ by rw [hlam_g t ht]; dsimp only [g]; rw [one_div_div]
  have hα_eq : ∀ t : ℝ, 7 ≤ t →
      alphaChar psiEx3 t = Real.log (t + 2) ^ 2 / (t * (Real.log (t + 2) - 1)) := fun t ht ↦ by
    rw [hα_g t ht]; dsimp only [g]
    field_simp [(by linarith : t ≠ 0), (by linarith [hlog2 t ht] : Real.log (t + 2) - 1 ≠ 0)]
  have hratio_anti : AntitoneOn (fun t : ℝ ↦ Real.log (t + 2) / t) (Set.Ici 7) := by
    have hd : ∀ t ∈ Set.Ici (7 : ℝ), HasDerivAt (fun x : ℝ ↦ Real.log (x + 2) / x)
        ((1 / (t + 2) * t - Real.log (t + 2) * 1) / t ^ 2) t := fun t ht ↦ by
      have ht7 := Set.mem_Ici.mp ht
      exact ((((hasDerivAt_id' t).add_const 2).log (by linarith)).fun_div
        (hasDerivAt_id' t) (by linarith)).congr_deriv (by ring)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 7)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht7 := Set.mem_Ici.mp (interior_subset ht); have hlt2 := two_lt_log_add_two ht7
    have h1 : 1 / (t + 2) * t ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hα_anti : AntitoneOn (alphaChar psiEx3) (Set.Ici 7) := fun x hx y hy hxy ↦ by
    rw [hα_eq x hx, hα_eq y hy]
    have hx7 := Set.mem_Ici.mp hx; have hy7 := Set.mem_Ici.mp hy
    have hlx := hlog2 x hx; have hly := hlog2 y hy
    have hsplit : ∀ t : ℝ, 7 ≤ t → Real.log (t + 2) ^ 2 / (t * (Real.log (t + 2) - 1)) =
        (Real.log (t + 2) / t) * (1 + 1 / (Real.log (t + 2) - 1)) := fun t ht ↦ by
      have := hlog2 t ht
      field_simp [(by linarith : t ≠ 0), (by linarith : Real.log (t + 2) - 1 ≠ 0)]; ring
    rw [hsplit x hx7, hsplit y hy7]
    exact mul_le_mul (hratio_anti hx hy hxy) (by gcongr; linarith)
      (add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith)))
      (div_nonneg (by linarith) (by linarith))
  have hα_lim : Tendsto (alphaChar psiEx3) atTop (𝓝 0) := tendsto_zero_of_nonneg_of_le
    (by simpa only [mul_zero] using hc.const_mul 4)
    (eventually_atTop.mpr ⟨7, fun t ht ↦ by
      rw [hα_eq t ht]; have := two_lt_log_add_two ht
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))⟩)
    (eventually_atTop.mpr ⟨7, fun t ht ↦ by
      rw [hα_eq t ht]; have hlt2 := two_lt_log_add_two ht
      have hpos3 := mul_nonneg (by linarith : 0 ≤ Real.log (t + 2))
        (mul_nonneg (by linarith : 0 ≤ 3 * t - 2) (by linarith : 0 ≤ Real.log (t + 2) - 2))
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith⟩)
  exact ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_lim⟩

/-- **Corollary `cor3`** (, `\eqref{f13}`): for `ψ(k) = (k + 2)^(-ln ln (k + 2))`,
`ℰ_n(C^ψ_{β, 1})_C = (1 / π) ψ(n) n / ln ln (n + 2) + O(1) ψ(n) n / (ln ln (n + 2))^2`
as `n → ∞`. -/
theorem cor3 (β : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ C : ℝ, |C| ≤ 10 ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ psiEx1 (k : ℝ)) β) =
        (1 / Real.pi) * psiEx1 (n : ℝ) * ((n : ℝ) / Real.log (Real.log ((n : ℝ) + 2))) +
        C * psiEx1 (n : ℝ) * ((n : ℝ) / Real.log (Real.log ((n : ℝ) + 2)) ^ 2) := by
  obtain ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_lim⟩ := psiEx1_properties
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 2))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hll_sq_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 2)) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := tendsto_zero_of_nonneg_of_le (tendsto_log_add_sq_div_natCast 2)
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hL1 := one_lt_log_add_two (Nat.one_le_cast.mpr hn)
      have hll_nn := (Real.log_pos hL1).le
      have hle : Real.log (Real.log ((n : ℝ) + 2)) ≤ Real.log ((n : ℝ) + 2) :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hL1)).trans (by linarith)
      gcongr⟩)
  filter_upwards [eventually_ge_atTop 10, (hα_lim.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)), hll_top.eventually_ge_atTop 1,
    hll_sq_div.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hα_n hll1 hsq1
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hthm⟩ := theorem2_M hmem hα_anti hlam_mono β (by omega) hα_n
  let L : ℝ := Real.log (Real.log ((n : ℝ) + 2))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hll1
  have hL2_le_n : 2 * L ≤ (n : ℝ) := by nlinarith [(div_le_one (by linarith)).mp hsq1]
  let C : ℝ := ((2 * L - (n : ℝ)) * L / (Real.pi * (n : ℝ) * (1 + L))) +
    ξ₁ * (L ^ 2 / (n : ℝ)) + ξ₂ * (((n : ℝ) + 2) ^ 2 / (n : ℝ) ^ 2 * (L / (1 + L)) ^ 2)
  refine ⟨C, ?_, ?_⟩
  · obtain ⟨hξ₁_abs, hξ₂_abs⟩ := xi_abs_le hξ₁ hξ₂
    have ht1 : |(2 * L - (n : ℝ)) * L / (Real.pi * (n : ℝ) * (1 + L))| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.pi * (n : ℝ) * (1 + L)),
        abs_of_pos hL_pos, div_le_one (by positivity)]
      have hmul : |2 * L - (n : ℝ)| * L ≤ (n : ℝ) * (1 + L) :=
        mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) hL_pos.le (by linarith)
      nlinarith [Real.two_le_pi, mul_pos (zero_lt_one.trans_le hn_r) hL_pos]
    have hsq_rat : ((n : ℝ) + 2) ^ 2 / (n : ℝ) ^ 2 ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hL1 : (L / (1 + L)) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (by positivity)]; nlinarith
    have hprod : ((n : ℝ) + 2) ^ 2 / (n : ℝ) ^ 2 * (L / (1 + L)) ^ 2 ≤ 3 / 2 := by nlinarith
    exact (abs_lin_comb_le ht1 (by positivity) hsq1 (by positivity) hprod hξ₁_abs hξ₂_abs).trans
      (by norm_num)
  · rw [hthm, hlam_eq (n : ℝ) hn_r, hα_eq (n : ℝ) hn_r]
    change psiEx1 (n : ℝ) * (((n : ℝ) + 2) / (1 + L)) *
        (1 / Real.pi + ξ₁ / (((n : ℝ) + 2) / (1 + L)) +
          ξ₂ * ((((n : ℝ) + 2) / (n : ℝ)) / (1 + L))) =
      (1 / Real.pi) * psiEx1 (n : ℝ) * ((n : ℝ) / L) + C * psiEx1 (n : ℝ) * ((n : ℝ) / L ^ 2)
    dsimp only [C]; field_simp [Real.pi_ne_zero, hL_pos.ne', (by linarith : (n : ℝ) ≠ 0),
      (by linarith : (n : ℝ) + 2 ≠ 0), (by linarith : 1 + L ≠ 0)]; ring

/-- **Corollary `cor4`** (, `\eqref{f16}`): for `ψ(k) = exp (-ln^2 (k + 1))`,
`ℰ_n(C^ψ_{β, 1})_C = (1 / (2 π)) ψ(n) n / ln (n + 1) + O(1) ψ(n) n / (ln (n + 1))^2`
as `n → ∞`. -/
theorem cor4 (β : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ C : ℝ, |C| ≤ 7 ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ psiEx2 (k : ℝ)) β) =
        (1 / (2 * Real.pi)) * psiEx2 (n : ℝ) * ((n : ℝ) / Real.log ((n : ℝ) + 1)) +
        C * psiEx2 (n : ℝ) * ((n : ℝ) / Real.log ((n : ℝ) + 1) ^ 2) := by
  obtain ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_lim⟩ := psiEx2_properties
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ psiEx2 (k : ℝ) := fun k _ ↦ (Real.exp_pos _).le
  filter_upwards [eventually_ge_atTop 2, (hα_lim.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    (tendsto_log_add_sq_div_natCast 1).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hα_n hsq1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hthm⟩ :=
    theorem2_M_tail (by norm_num) hmem hnonneg hα_anti hlam_mono β hn2 hα_n
  let L : ℝ := Real.log ((n : ℝ) + 1)
  have hL_pos : 0 < L := zero_lt_one.trans (one_lt_log_add_one hn2)
  have hL_le_n : L ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  let C : ℝ := L / (2 * Real.pi * (n : ℝ)) + ξ₁ * (L ^ 2 / (n : ℝ)) +
    ξ₂ * (((n : ℝ) + 1) ^ 2 / (4 * (n : ℝ) ^ 2))
  refine ⟨C, ?_, ?_⟩
  · obtain ⟨hξ₁_abs, hξ₂_abs⟩ := xi_abs_le hξ₁ hξ₂
    have ht1 : |L / (2 * Real.pi * (n : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith [Real.two_le_pi]
    have hrat : ((n : ℝ) + 1) ^ 2 / (4 * (n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact (abs_lin_comb_le ht1 (by positivity) hsq1 (by positivity) hrat hξ₁_abs hξ₂_abs).trans
      (by norm_num)
  · rw [hthm, hlam_eq (n : ℝ) hn2, hα_eq (n : ℝ) hn2]
    change psiEx2 (n : ℝ) * (((n : ℝ) + 1) / (2 * L)) *
        (1 / Real.pi + ξ₁ / (((n : ℝ) + 1) / (2 * L)) +
          ξ₂ * ((((n : ℝ) + 1) / (n : ℝ)) / (2 * L))) =
      (1 / (2 * Real.pi)) * psiEx2 (n : ℝ) * ((n : ℝ) / L) + C * psiEx2 (n : ℝ) * ((n : ℝ) / L ^ 2)
    dsimp only [C]; field_simp [Real.pi_ne_zero, hL_pos.ne', (by linarith : (n : ℝ) ≠ 0),
      (by linarith : (n : ℝ) + 1 ≠ 0)]; ring

/-- **Corollary `cor5`** (, `\eqref{f20}`): for `ψ(k) = exp (-(k + 2) / ln (k + 2))`,
`ℰ_n(C^ψ_{β, 1})_C = (1 / π) ψ(n) ln (n + 2) + O(1) ψ(n)` as `n → ∞`. -/
theorem cor5 (β : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ C : ℝ, |C| ≤ 7 ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall (fun k : ℕ ↦ psiEx3 (k : ℝ)) β) =
        (1 / Real.pi) * psiEx3 (n : ℝ) * Real.log ((n : ℝ) + 2) + C * psiEx3 (n : ℝ) := by
  obtain ⟨hmem, hlam_eq, hα_eq, hlam_mono, hα_anti, hα_lim⟩ := psiEx3_properties
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ psiEx3 (k : ℝ) := fun k _ ↦ (Real.exp_pos _).le
  filter_upwards [eventually_ge_atTop 7, (hα_lim.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    (tendsto_log_add_sq_div_natCast 2).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hα_n hsq4
  have hn7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨ξ₁, ξ₂, hξ₁, hξ₂, hthm⟩ :=
    theorem2_M_tail (by norm_num) hmem hnonneg hα_anti hlam_mono β hn7 hα_n
  let L : ℝ := Real.log ((n : ℝ) + 2)
  have hL2 := two_lt_log_add_two hn7
  have hL1_pos : 0 < L - 1 := by linarith
  let C : ℝ := L / (Real.pi * (L - 1)) + ξ₁ * 1 + ξ₂ * (L ^ 4 / ((n : ℝ) * (L - 1) ^ 2))
  refine ⟨C, ?_, ?_⟩
  · obtain ⟨hξ₁_abs, hξ₂_abs⟩ := xi_abs_le hξ₁ hξ₂
    have ht1 : |L / (Real.pi * (L - 1))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; nlinarith [Real.two_le_pi]
    have hrat : L ^ 4 / ((n : ℝ) * (L - 1) ^ 2) ≤ 1 := by
      have h4L : 4 * L ^ 2 ≤ (n : ℝ) := by linarith [(div_le_iff₀ (by positivity)).mp hsq4]
      rw [div_le_one (by positivity)]
      nlinarith [show L ^ 2 ≤ 4 * (L - 1) ^ 2 by nlinarith, sq_nonneg L]
    exact (abs_lin_comb_le ht1 zero_le_one le_rfl (by positivity) hrat hξ₁_abs hξ₂_abs).trans
      (by norm_num)
  · rw [hthm, hlam_eq (n : ℝ) hn7, hα_eq (n : ℝ) hn7]
    change psiEx3 (n : ℝ) * (L ^ 2 / (L - 1)) *
        (1 / Real.pi + ξ₁ / (L ^ 2 / (L - 1)) + ξ₂ * (L ^ 2 / ((n : ℝ) * (L - 1)))) =
      (1 / Real.pi) * psiEx3 (n : ℝ) * L + C * psiEx3 (n : ℝ)
    dsimp only [C]; field_simp [Real.pi_ne_zero, (by linarith : L ≠ 0), hL1_pos.ne',
      (by linarith : (n : ℝ) ≠ 0)]; ring

/-! ### 7. Best-Possibility Ratio Limit -/

/-- Best-possibility ratio limit `\eqref{LimitCase_BestPossibility}` (Section 4):
for `ψ ∈ smoothClassM` differentiable on `[1, ∞)` with `α(ψ; t) → 0` and `λ(ψ; t) → ∞`,
`∑' k, k * ψ k` converges and
`((1 / n) * ∑' k, k * ψ (k + n)) / ∑' k, ψ (k + n) → 0` as `n → ∞`. -/
theorem limitCase_bestPossibility {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    (hdiff : DifferentiableOn ℝ ψ (Set.Ici 1))
    (hα : Tendsto (alphaChar ψ) atTop (𝓝 0))
    (hlam : Tendsto (lambdaChar ψ) atTop atTop) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ψ (k : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) /
        ∑' k : ℕ, ψ ((k + n : ℕ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hcont, hpos, _, hlim⟩ := (mem_smoothClassM_iff ψ).mp hψ
  have htail := smoothClassM.mem_smoothClassMTail hψ le_rfl
  have hderiv_gt : ∀ u : ℝ, 1 < u → HasDerivWithinAt ψ (psiRightDeriv ψ u) (Set.Ioi u) u := by
    intro u h; have hd := (hdiff u h.le).differentiableAt (Ici_mem_nhds h)
    rw [psiRightDeriv_def, hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)]
    exact hd.hasDerivAt.hasDerivWithinAt
  have hint_rD : ∀ x y : ℝ, 1 < x → x ≤ y → IntervalIntegrable (psiRightDeriv ψ) volume x y :=
    fun x y hx hxy ↦ ((smoothClassMTail_monotoneOn_psiRightDeriv htail).mono fun _ ht ↦
      hx.trans_le ((le_min le_rfl hxy).trans (Set.mem_Icc.mp ht).1)).intervalIntegrable
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hα.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let T₀ : ℝ := max M₀ 2; have hT₀_ge2 : 2 ≤ T₀ := le_max_right _ _
  have hanti_pow : ∀ {p : ℕ}, p ≤ 3 → AntitoneOn (fun u : ℝ ↦ u ^ p * ψ u) (Set.Ici T₀) :=
    fun hp ↦ pow_mul_antitoneOn_of_alphaChar_le (by linarith)
      (hcont.mono (Set.Ici_subset_Ici.mpr (by linarith))) (fun t ht ↦ hpos t (by linarith))
      (fun t ht ↦ hderiv_gt t (by linarith [Set.mem_Ioi.mp ht]))
      (fun t ht ↦ smoothClassMTail_psiRightDeriv_neg htail (by linarith [Set.mem_Ioi.mp ht]))
      (fun x y hx hxy ↦ hint_rD x y (by linarith) hxy)
      (fun t ht ↦ hM₀ t ((le_max_left M₀ 2).trans ht.le)) hp
  obtain ⟨hint_mul_T₀, _⟩ := integrableOn_mul_self_of_pow3_antitone (by linarith)
    (hcont.mono (Set.Ici_subset_Ici.mpr (by linarith))) (fun t ht ↦ hpos t (by linarith))
    (hanti_pow (p := 3) (by decide))
  have hint_mul_ge : ∀ t : ℝ, T₀ ≤ t → IntegrableOn (fun u : ℝ ↦ u * ψ u) (Set.Ioi t) :=
    fun t ht ↦ hint_mul_T₀.mono_set (Set.Ioi_subset_Ioi ht)
  have hint_ψ_ge : ∀ t : ℝ, T₀ ≤ t → IntegrableOn ψ (Set.Ioi t) := fun t ht ↦
    (hint_mul_ge t ht).mono' ((hcont.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by linarith)))).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu1 : 1 ≤ u := by linarith [Set.mem_Ioi.mp hu]
          rw [Real.norm_of_nonneg (hpos u hu1).le]; exact le_mul_of_one_le_left (hpos u hu1).le hu1)
  let N₀ : ℕ := max (Nat.ceil T₀) 2
  have hN₀_ge : T₀ ≤ (N₀ : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast le_max_left _ 2)
  have hsum_mul : Summable (fun k : ℕ ↦ (k : ℝ) * ψ (k : ℝ)) :=
    AntitoneOn.summable_of_integrableOn_Ioi (N := N₀)
      (fun x hx y hy hxy ↦ by simpa only [pow_one] using
        (hanti_pow (p := 1) (by decide)) (hN₀_ge.trans hx) (hN₀_ge.trans hy) hxy)
      (hint_mul_ge (N₀ : ℝ) hN₀_ge) fun u hu ↦
        mul_nonneg (by linarith [Set.mem_Ioi.mp hu]) (hpos u (by linarith [Set.mem_Ioi.mp hu])).le
  have hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ (k : ℝ) :=
    fun k hk ↦ (hpos (k : ℝ) (Nat.one_le_cast.mpr hk)).le
  have hsum_ψ := summable_of_nat_mul_summable hnonneg hsum_mul
  have hpieceA : ∀ M : ℝ,
      ∃ T₁ : ℝ, T₀ ≤ T₁ ∧ ∀ t : ℝ, T₁ ≤ t → M * ψ t ≤ ∫ u in Set.Ioi t, ψ u := fun M ↦ by
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hlam.eventually_ge_atTop M)
    refine ⟨max T₀ B, le_max_left _ _, fun t ht ↦ ?_⟩
    have ht_T₀ := (le_max_left T₀ B).trans ht; have ht_B := (le_max_right T₀ B).trans ht
    refine le_of_tendsto_of_tendsto (by simpa using (tendsto_const_nhds.sub hlim).const_mul M)
      (intervalIntegral_tendsto_integral_Ioi t (hint_ψ_ge t ht_T₀) tendsto_id)
      (eventually_atTop.mpr ⟨t, fun R hR ↦ ?_⟩)
    have hftc := integral_neg_psiRightDeriv_eq_sub hR
      (hcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      (fun u hu ↦ hderiv_gt u (by linarith [hu.1])) (hint_rD t R (by linarith) hR)
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hR ((hint_rD t R (by linarith) hR).neg.const_mul M)
      (hcont.mono (uIcc_subset_Ici_of_le (by linarith) (by linarith))).intervalIntegrable
      fun u hu ↦ by
        have hneg := smoothClassMTail_psiRightDeriv_neg (t := u) htail (by linarith [hu.1])
        rw [psi_eq_lambdaChar_mul_neg_rightDeriv hneg]
        exact mul_le_mul_of_nonneg_right (hB u (ht_B.trans hu.1)) (by linarith)
  have hpieceB : ∀ δ : ℝ, 0 < δ → ∃ T₂ : ℝ, T₀ ≤ T₂ ∧ ∀ t : ℝ, T₂ ≤ t →
      (1 - 2 * δ) * ((∫ u in Set.Ioi t, u * ψ u) - t * ∫ u in Set.Ioi t, ψ u) ≤
        δ * t * ∫ u in Set.Ioi t, ψ u := fun δ hδ ↦ by
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hα.eventually (eventually_le_nhds hδ))
    refine ⟨max T₀ B, le_max_left _ _, fun t ht ↦ ?_⟩
    have ht_T₀ := (le_max_left T₀ B).trans ht; have ht_B := (le_max_right T₀ B).trans ht
    let hi1 := intervalIntegral_tendsto_integral_Ioi t (hint_ψ_ge t ht_T₀) tendsto_id
    refine le_of_tendsto_of_tendsto (((intervalIntegral_tendsto_integral_Ioi t
      (hint_mul_ge t ht_T₀) tendsto_id).sub (hi1.const_mul t)).const_mul (1 - 2 * δ))
      (hi1.const_mul (δ * t)) (eventually_atTop.mpr ⟨t, fun R hR ↦ ?_⟩)
    change (1 - 2 * δ) * ((∫ u in t..R, u * ψ u) - t * ∫ u in t..R, ψ u) ≤ δ * t * ∫ u in t..R, ψ u
    have hint_ψR : IntervalIntegrable ψ volume t R :=
      (hcont.mono (uIcc_subset_Ici_of_le (by linarith) (by linarith))).intervalIntegrable
    have hint_uψR : IntervalIntegrable (fun u : ℝ ↦ u * ψ u) volume t R :=
      hint_ψR.continuousOn_mul continuousOn_id
    have hint_dR := hint_rD t R (by linarith) hR
    let w : ℝ → ℝ := fun u ↦ u ^ 2 - t * u; let w' : ℝ → ℝ := fun u ↦ 2 * u - t
    have hibp := intervalIntegral_mul_neg_rightDeriv (w := w) (w' := w') hR
      (hcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      (fun u hu ↦ hderiv_gt u (by linarith [hu.1])) hint_dR
      (by fun_prop : ContinuousOn w (Set.Icc t R))
      (fun u _ ↦ ((hasDerivAt_pow 2 u).fun_sub ((hasDerivAt_id' u).const_mul t)).congr_deriv
        (by dsimp only [w']; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]))
      ((by fun_prop : Continuous w').intervalIntegrable t R)
    have hw_t : w t * ψ t = 0 := by dsimp only [w]; ring
    have hw_R : 0 ≤ w R * ψ R := mul_nonneg (by dsimp only [w]; nlinarith) (hpos R (by linarith)).le
    have hmono : ∫ u in t..R, (u - t) * ψ u ≤ ∫ u in t..R, δ * (w u * (-psiRightDeriv ψ u)) :=
      intervalIntegral.integral_mono_on hR
        (hint_ψR.continuousOn_mul (continuousOn_id.sub continuousOn_const))
        ((hint_dR.neg.continuousOn_mul (by fun_prop : ContinuousOn w (Set.uIcc t R))).const_mul δ)
        fun u hu ↦ by
          have hneg := smoothClassMTail_psiRightDeriv_neg (t := u) htail (by linarith [hu.1])
          rw [show (u - t) * ψ u = alphaChar ψ u * (w u * (-psiRightDeriv ψ u)) by
            rw [psi_eq_alphaChar_mul_id_neg_rightDeriv (by linarith [hu.1]) hneg]; dsimp only [w]
            ring]
          exact mul_le_mul_of_nonneg_right (hB u (ht_B.trans hu.1))
            (mul_nonneg (by dsimp only [w]; nlinarith [hu.1]) (by linarith))
    have hsub_eq : ∫ u in t..R, (u - t) * ψ u = (∫ u in t..R, u * ψ u) - t * ∫ u in t..R, ψ u := by
      rw [show (fun u : ℝ ↦ (u - t) * ψ u) = fun u ↦ u * ψ u - t * ψ u from funext fun _ ↦ by ring,
        intervalIntegral.integral_sub hint_uψR (hint_ψR.const_mul t),
        intervalIntegral.integral_const_mul]
    have hw'_eq : ∫ u in t..R, w' u * ψ u =
        2 * ((∫ u in t..R, u * ψ u) - t * ∫ u in t..R, ψ u) + t * ∫ u in t..R, ψ u := by
      rw [show (fun u : ℝ ↦ w' u * ψ u) = fun u ↦ 2 * (u * ψ u) - t * ψ u from
          funext fun u ↦ by dsimp only [w']; ring,
        intervalIntegral.integral_sub (hint_uψR.const_mul 2) (hint_ψR.const_mul t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    rw [intervalIntegral.integral_const_mul, hibp, hw_t, hw'_eq, hsub_eq] at hmono
    linarith [hmono, mul_nonneg hδ.le hw_R]
  refine ⟨hsum_mul, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 6) (1 / 8); obtain ⟨T₁, hT₁_T₀, hT₁⟩ := hpieceA (3 / ε)
  obtain ⟨T₂, _, hT₂⟩ := hpieceB δ (lt_min (by positivity) (by norm_num))
  refine ⟨Nat.ceil (max T₁ T₂) + 1, fun n hn ↦ ?_⟩
  have hceil : max T₁ T₂ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hn)
  have hn_T₁ := (le_max_left T₁ T₂).trans hceil; have hn_T₂ := (le_max_right T₁ T₂).trans hceil
  have hn_T₀ := hT₁_T₀.trans hn_T₁; have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let I₁ : ℝ := ∫ u in Set.Ioi (n : ℝ), ψ u; let I₂ : ℝ := ∫ u in Set.Ioi (n : ℝ), u * ψ u
  let S₁ : ℝ := ∑' k : ℕ, ψ ((k + n : ℕ) : ℝ)
  let S₂ : ℝ := ∑' k : ℕ, ((k + n : ℕ) : ℝ) * ψ ((k + n : ℕ) : ℝ)
  have hI1_ge_M := hT₁ (n : ℝ) hn_T₁
  have hI1_pos : 0 < I₁ := (mul_pos (by positivity) (hpos (n : ℝ) (by linarith))).trans_le hI1_ge_M
  obtain ⟨hI1_le_S1, _⟩ := antitone_series_asymp_bounds n
    ((smoothClassM_antitoneOn hψ).mono (Set.Ici_subset_Ici.mpr (by linarith)))
    hsum_ψ (hint_ψ_ge (n : ℝ) hn_T₀) (fun t ht ↦ (hpos t (by linarith)).le)
  have hanti_mul : AntitoneOn (fun u : ℝ ↦ u * ψ u) (Set.Ici (n : ℝ)) := fun x hx y hy hxy ↦
    by simpa only [pow_one] using
      (hanti_pow (p := 1) (by decide)) (hn_T₀.trans hx) (hn_T₀.trans hy) hxy
  obtain ⟨_, hS2_le⟩ := antitone_series_asymp_bounds n hanti_mul hsum_mul
    (hint_mul_ge (n : ℝ) hn_T₀) (fun t ht ↦ mul_nonneg (by linarith) (hpos t (by linarith)).le)
  have hS1_pos : 0 < S₁ := hI1_pos.trans_le hI1_le_S1
  have hratio_nn : 0 ≤ ((1 / (n : ℝ)) * ∑' k : ℕ, (k : ℝ) * ψ ((k + n : ℕ) : ℝ)) / S₁ :=
    div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k)
      (hpos _ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])).le)) hS1_pos.le
  have hpart1 : ψ (n : ℝ) / I₁ ≤ ε / 3 := (div_le_iff₀ hI1_pos).mpr <|
    calc ψ (n : ℝ) = (ε / 3) * ((3 / ε) * ψ (n : ℝ)) := by field_simp [hε.ne']
      _ ≤ (ε / 3) * I₁ := mul_le_mul_of_nonneg_left hI1_ge_M (by positivity)
  have hI2_ge : 0 ≤ I₂ - (n : ℝ) * I₁ := sub_nonneg.mpr <| (integral_const_mul (n : ℝ) ψ ▸
    setIntegral_mono_on ((hint_ψ_ge (n : ℝ) hn_T₀).const_mul (n : ℝ)) (hint_mul_ge (n : ℝ) hn_T₀)
      measurableSet_Ioi fun u hu ↦ mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp hu).le
        (hpos u (by linarith [Set.mem_Ioi.mp hu])).le)
  have hpart2 : (I₂ - (n : ℝ) * I₁) / ((n : ℝ) * I₁) ≤ ε / 3 := by
    rw [div_le_iff₀ (mul_pos hn_pos hI1_pos)]; have hB_t := hT₂ (n : ℝ) hn_T₂
    have := min_le_left (ε / 6) (1 / 8); have := min_le_right (ε / 6) (1 / 8)
    nlinarith [mul_pos hn_pos hI1_pos]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn, tsum_nat_mul_shift_eq_sub hnonneg hsum_mul n,
    show (1 / (n : ℝ)) * (S₂ - (n : ℝ) * S₁) / S₁ = (S₂ - (n : ℝ) * S₁) / ((n : ℝ) * S₁) by
      dsimp only [S₁, S₂]; ring]
  calc (S₂ - (n : ℝ) * S₁) / ((n : ℝ) * S₁)
      ≤ ((n : ℝ) * ψ (n : ℝ) + (I₂ - (n : ℝ) * I₁)) / ((n : ℝ) * S₁) :=
        div_le_div_of_nonneg_right (by nlinarith [hS2_le, hI1_le_S1]) (mul_pos hn_pos hS1_pos).le
    _ ≤ ((n : ℝ) * ψ (n : ℝ) + (I₂ - (n : ℝ) * I₁)) / ((n : ℝ) * I₁) := by
        gcongr; exact add_nonneg (mul_nonneg hn_pos.le (hpos (n : ℝ) (by linarith)).le) hI2_ge
    _ = ψ (n : ℝ) / I₁ + (I₂ - (n : ℝ) * I₁) / ((n : ℝ) * I₁) := by
        field_simp [hn_pos.ne', hI1_pos.ne']
    _ ≤ ε / 3 + ε / 3 := add_le_add hpart1 hpart2
    _ < ε := by linarith

end

end

end Papers.arxiv_2301_02017
