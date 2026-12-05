module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_10331.BestItemChoosing

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Exact Mean Cost in the Choosing-the-Best-Item Model

This module completes Section 7.1 (`\label{sec:Gumbel}`, lines 722–748) of David J. Aldous and
F. Thomas Bruss, *Gambling under unknown probabilities as a proxy for real world decisions under
uncertainty* (`arXiv:2312.10331`), evaluating the triple-integral expected regret
`E[X_{(1)} - Y] = σ² / 2` in closed form for every `σ > 0` (with limit `0` as `σ → 0⁺`).

## Main declarations

* `Papers.«arxiv-2312.10331».bestItemDensityAt` — joint integrand in the triple-integral formula
  for the expected regret of selecting the item with largest perceived utility (lines 722–725).
* `Papers.«arxiv-2312.10331».bestItemMeanCostIntegral` — triple-integral expected regret
  `E[X_{(1)} - Y]` under `N(0, σ²)` perception errors.
* `Papers.«arxiv-2312.10331».bestItemMeanCostIntegral_eq` — closed-form evaluation
  `bestItemMeanCostIntegral σ = σ² / 2` for all `σ > 0`, establishing the exact `O(σ²)`
  error-squared scaling (lines 746–747).
* `Papers.«arxiv-2312.10331».tendsto_bestItemMeanCostIntegral_right` — small-noise limit
  `bestItemMeanCostIntegral σ → 0` as `σ → 0⁺`.

## Source correspondence

* Section 7.1 (`\label{sec:Gumbel}`), lines 722–725 and 746–748 of
  `paper_Nov.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_10331

/-! ### Exact evaluation of the triple-integral mean cost (lines 722–725) -/

/-- Joint density integrand in the triple-integral formula for the mean cost of choosing the
perceived-best item (lines 722–725). -/
def bestItemDensityAt (σ x₁ x y : ℝ) : ℝ :=
  gumbelPDFReal 0 1 x₁ * cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
    Real.exp (- ∫ u in Set.Ioo x x₁, Real.exp (-u) *
      (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
    (Real.exp (- ∫ u in Set.Iic x, Real.exp (-u) *
      (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
      ∫ u in Set.Iic x, Real.exp (-u) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y - u))

theorem bestItemDensityAt_def (σ x₁ x y : ℝ) :
    bestItemDensityAt σ x₁ x y =
      gumbelPDFReal 0 1 x₁ * cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
        Real.exp (- ∫ u in Set.Ioo x x₁, Real.exp (-u) *
          (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
        (Real.exp (- ∫ u in Set.Iic x, Real.exp (-u) *
          (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
          ∫ u in Set.Iic x, Real.exp (-u) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (y - u)) :=
  rfl

/-- Exact triple-integral formula for the mean cost `E[X_{(1)} - Y]` of choosing the item of
largest perceived utility under `N(0, σ²)` perception errors (lines 722–725). -/
def bestItemMeanCostIntegral (σ : ℝ) : ℝ :=
  ∫ x₁ : ℝ, ∫ x in Set.Iio x₁, ∫ y : ℝ, bestItemDensityAt σ x₁ x y

theorem bestItemMeanCostIntegral_def (σ : ℝ) :
    bestItemMeanCostIntegral σ =
      ∫ x₁ : ℝ, ∫ x in Set.Iio x₁, ∫ y : ℝ, bestItemDensityAt σ x₁ x y :=
  rfl

private def bestItemR (σ w : ℝ) : ℝ :=
  Real.exp (-w + σ ^ 2 / 2) *
    (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (w - σ ^ 2))

private def bestItemA (σ w : ℝ) : ℝ :=
  cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) w + bestItemR σ w

private def bestItemB (σ w : ℝ) : ℝ :=
  σ ^ 2 * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ w - (w - σ ^ 2) * bestItemR σ w

private lemma integrableOn_Iic_and_integral_of_hasDerivAt_of_nonneg {f f' : ℝ → ℝ} {b m : ℝ}
    (hderiv : ∀ x ∈ Set.Iic b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Iic b, 0 ≤ f' x) (hbot : Tendsto f atBot (𝓝 m)) :
    IntegrableOn f' (Set.Iic b) ∧ ∫ x in Set.Iic b, f' x = f b - m := by
  have hcont : ContinuousOn f (Set.Iic b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hfi : ∀ a : ℝ, IntegrableOn f' (Set.Ioc a b) volume := fun a ↦ by
    rcases le_or_gt a b with hab | hba
    · exact intervalIntegral.integrableOn_deriv_of_nonneg (a := a) (b := b)
        (hcont.mono Icc_subset_Iic_self)
        (fun y hy ↦ hderiv y hy.2.le) (fun y hy ↦ hnonneg y hy.2.le)
    · rw [Ioc_eq_empty_of_le hba.le]; exact integrableOn_empty
  have ht : Tendsto (fun a : ℝ ↦ ∫ x in a..b, ‖f' x‖) atBot (𝓝 (f b - m)) := by
    refine ((tendsto_const_nhds (x := f b)).sub hbot).congr' ?_
    filter_upwards [Iic_mem_atBot b] with a (hab : a ≤ b)
    have hnorm : ∫ x in a..b, ‖f' x‖ = ∫ x in a..b, f' x := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        Real.norm_of_nonneg (hnonneg x hx.2)
    rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hcont.mono Icc_subset_Iic_self) (fun y hy ↦ hderiv y hy.2.le)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hfi a))]
  have hint := integrableOn_Iic_of_intervalIntegral_norm_tendsto (f b - m) b hfi tendsto_id ht
  exact ⟨hint, integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hbot⟩

private lemma integral_of_hasDerivAt_of_nonneg_univ {f f' : ℝ → ℝ} {m n : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hnonneg : ∀ x, 0 ≤ f' x)
    (hbot : Tendsto f atBot (𝓝 m)) (htop : Tendsto f atTop (𝓝 n)) :
    Integrable f' volume ∧ ∫ x, f' x = n - m := by
  have hint_pos := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x _ ↦ hderiv x)
    (fun x _ ↦ hnonneg x) htop
  have hval_pos := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ ↦ hderiv x)
    (fun x _ ↦ hnonneg x) htop
  obtain ⟨hint_neg, hval_neg⟩ := integrableOn_Iic_and_integral_of_hasDerivAt_of_nonneg
    (fun x _ ↦ hderiv x) (fun x _ ↦ hnonneg x) hbot
  have hint : Integrable f' volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hint_neg.union hint_pos
  have hval : ∫ x, f' x = n - m := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos,
      hval_neg, hval_pos]
    ring
  exact ⟨hint, hval⟩

private lemma tendsto_gaussianPDFReal_cocompact (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal m v) (cocompact ℝ) (𝓝 0) := by
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h1 : Tendsto (fun x : ℝ ↦ -((x - m) ^ 2) / (2 * (v : ℝ))) (cocompact ℝ) atBot := by
    refine tendsto_atBot.mpr fun B ↦ ?_
    let R : ℝ := √(max (-B * (2 * (v : ℝ))) 0)
    refine mem_cocompact.mpr ⟨Set.Icc (m - R) (m + R), isCompact_Icc, fun x hx ↦ ?_⟩
    have hgt : R < |x - m| := by
      by_contra! hle
      exact hx ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
    have hsq : -B * (2 * (v : ℝ)) ≤ (x - m) ^ 2 := by
      calc -B * (2 * (v : ℝ)) ≤ max (-B * (2 * (v : ℝ))) 0 := le_max_left _ _
        _ = R ^ 2 := (Real.sq_sqrt (le_max_right _ _)).symm
        _ ≤ |x - m| ^ 2 := by gcongr
        _ = (x - m) ^ 2 := sq_abs _
    rw [Set.mem_ofPred_eq, neg_div, neg_le]
    exact (le_div_iff₀ (mul_pos two_pos hvpos)).mpr (by linarith)
  have h0 := (Real.tendsto_exp_atBot.comp h1).const_mul (√(2 * π * (v : ℝ)))⁻¹
  rw [mul_zero] at h0
  exact h0.congr fun x ↦ by simp [gaussianPDFReal_def]

private lemma bestItemDensityAt_eq_closed {σ x₁ x y : ℝ} (hσ : 0 < σ) (hx : x < x₁) :
    bestItemDensityAt σ x₁ x y =
      Real.exp (-x₁) * Real.exp (-Real.exp (-x₁) * bestItemA σ (y - x₁)) *
        cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
        (Real.exp (-y + σ ^ 2 / 2) *
          (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hint := integrable_exp_neg_mul_one_sub_cdf_gaussianReal hσ y
  have hdisj : Disjoint (Set.Iic x) (Set.Ioo x x₁) :=
    Set.disjoint_left.mpr fun _ hu1 hu2 ↦ not_le_of_gt hu2.1 hu1
  have hunion : Set.Iic x ∪ Set.Ioo x x₁ = Set.Iio x₁ := by
    ext u
    exact ⟨fun h ↦ h.elim (fun hle ↦ lt_of_le_of_lt hle hx) (fun h2 ↦ h2.2),
      fun hlt ↦ le_or_gt u x |>.imp id fun hgt ↦ ⟨hgt, hlt⟩⟩
  have hsum : (∫ u in Set.Ioo x x₁, Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))) +
      (∫ u in Set.Iic x, Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))) =
      ∫ u in Set.Iic x₁, Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u)) := by
    rw [add_comm, ← setIntegral_union hdisj measurableSet_Ioo hint.integrableOn hint.integrableOn,
      hunion, setIntegral_congr_set Iio_ae_eq_Iic]
  have hcomb :
      Real.exp (- ∫ u in Set.Ioo x x₁, Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))) *
      Real.exp (- ∫ u in Set.Iic x, Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))) =
      Real.exp (- ∫ u in Set.Iic x₁, Real.exp (-u) * (1 - cdf (gaussianReal 0 v) (y - u))) := by
    rw [← Real.exp_add, ← neg_add, hsum]
  rw [bestItemDensityAt_def, integral_Iic_exp_neg_mul_gaussianPDFReal hσ x y]
  dsimp only [v] at hcomb
  calc gumbelPDFReal 0 1 x₁ * cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
          Real.exp (- ∫ u in Set.Ioo x x₁, Real.exp (-u) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
          (Real.exp (- ∫ u in Set.Iic x, Real.exp (-u) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
            (Real.exp (-y + σ ^ 2 / 2) *
              (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))))
      = gumbelPDFReal 0 1 x₁ *
          (Real.exp (- ∫ u in Set.Ioo x x₁, Real.exp (-u) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
          Real.exp (- ∫ u in Set.Iic x, Real.exp (-u) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u)))) *
          cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
          (Real.exp (-y + σ ^ 2 / 2) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))) := by ring
    _ = gumbelPDFReal 0 1 x₁ *
          Real.exp (- ∫ u in Set.Iic x₁, Real.exp (-u) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - u))) *
          cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
          (Real.exp (-y + σ ^ 2 / 2) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))) := by rw [hcomb]
    _ = Real.exp (-x₁) * Real.exp (-Real.exp (-x₁) * bestItemA σ (y - x₁)) *
          cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
          (Real.exp (-y + σ ^ 2 / 2) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))) := by
      rw [gumbelPDFReal_of_pos one_pos, div_one, sub_zero, div_one,
        integral_Iic_exp_neg_mul_one_sub_cdf hσ x₁ y]
      have hsplit : Real.exp (-y + σ ^ 2 / 2) =
          Real.exp (-x₁) * Real.exp (-(y - x₁) + σ ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp : Real.exp (-Real.exp (-x₁)) *
          Real.exp (-(-Real.exp (-x₁) *
            (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁)) +
            Real.exp (-y + σ ^ 2 / 2) *
              (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁ - σ ^ 2)))) =
          Real.exp (-Real.exp (-x₁) * bestItemA σ (y - x₁)) := by
        rw [← Real.exp_add, hsplit]; simp only [bestItemA, bestItemR]; congr 1; ring
      calc Real.exp (-x₁) * Real.exp (-Real.exp (-x₁)) *
              Real.exp (-(-Real.exp (-x₁) *
                (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁)) +
                Real.exp (-y + σ ^ 2 / 2) *
                  (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁ - σ ^ 2)))) *
              cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
              (Real.exp (-y + σ ^ 2 / 2) *
                (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2)))
          = Real.exp (-x₁) * (Real.exp (-Real.exp (-x₁)) *
              Real.exp (-(-Real.exp (-x₁) *
                (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁)) +
                Real.exp (-y + σ ^ 2 / 2) *
                  (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁ - σ ^ 2))))) *
              cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
              (Real.exp (-y + σ ^ 2 / 2) *
                (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))) := by ring
        _ = Real.exp (-x₁) * Real.exp (-Real.exp (-x₁) * bestItemA σ (y - x₁)) *
              cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x₁) *
              (Real.exp (-y + σ ^ 2 / 2) *
                (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))) := by rw [hexp]

private lemma integral_Iio_one_sub_cdf_tail {σ : ℝ} (hσ : 0 < σ) (x₁ y : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (-y + σ ^ 2 / 2) *
      (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2))) (Set.Iio x₁) ∧
    ∫ x in Set.Iio x₁, Real.exp (-y + σ ^ 2 / 2) *
      (1 - cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (y - x - σ ^ 2)) =
      Real.exp (-x₁) * bestItemB σ (y - x₁) ∧ 0 ≤ bestItemB σ (y - x₁) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  let m : ℝ := y - σ ^ 2
  have hcdf_eq (x : ℝ) : 1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2) = cdf (gaussianReal m v) x := by
    rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv, cdf_gaussianReal_eq_cdf_zero_one m hv, sub_zero,
      show (x - m) / √(v : ℝ) = -((y - x - σ ^ 2) / √(v : ℝ)) by simp [m]; ring,
      cdf_gaussianReal_zero_one_neg]
  let F₁ : ℝ → ℝ := fun x ↦ (x - m) * cdf (gaussianReal m v) x + σ ^ 2 * gaussianPDFReal m v x
  have hderiv : ∀ x, HasDerivAt F₁ (cdf (gaussianReal m v) x) x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).sub_const m).mul (hasDerivAt_cdf_gaussianReal m hv x)
    have h2 := (hasDerivAt_gaussianPDFReal m v x).const_mul (σ ^ 2)
    refine (h1.add h2).congr_deriv ?_
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    simp only [id_eq]
    rw [hv_coe]; field_simp [pow_ne_zero 2 hσ.ne']; ring
  have hbot : Tendsto F₁ atBot (𝓝 0) := by
    have hlim := ((tendsto_mul_exp_atBot 2 two_pos 1).add
      ((tendsto_mul_exp_atBot 2 two_pos 0).const_mul |m|)).const_mul
        (Real.exp (2 * (v : ℝ) - 2 * m))
    simp only [mul_zero, add_zero] at hlim
    have h1 : Tendsto (fun x ↦ (x - m) * cdf (gaussianReal m v) x) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun x ↦ ?_) hlim)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _)]
      have habs : |x - m| ≤ |x| + |m| := by simpa [sub_eq_add_neg] using abs_add_le x (-m)
      calc |x - m| * cdf (gaussianReal m v) x
          ≤ (|x| + |m|) * (Real.exp (2 * (v : ℝ) - 2 * m) * Real.exp (2 * x)) :=
            mul_le_mul habs (cdf_gaussianReal_le_exp m hv x) (cdf_nonneg _ _) (by positivity)
        _ = Real.exp (2 * (v : ℝ) - 2 * m) *
              (|x| ^ 1 * Real.exp (2 * x) + |m| * (|x| ^ 0 * Real.exp (2 * x))) := by
            simp only [pow_zero, pow_one, one_mul]; ring
    have h2 : Tendsto (fun x ↦ σ ^ 2 * gaussianPDFReal m v x) atBot (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_gaussianPDFReal_cocompact m hv).mono_left atBot_le_cocompact).const_mul (σ ^ 2)
    simpa only [add_zero] using h1.add h2
  obtain ⟨hint, hval⟩ := integrableOn_Iic_and_integral_of_hasDerivAt_of_nonneg
    (fun x _ ↦ hderiv x) (fun x _ ↦ cdf_nonneg _ _) hbot
  have hint_io : IntegrableOn (fun x ↦ Real.exp (-y + σ ^ 2 / 2) *
      (1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2))) (Set.Iio x₁) := by
    simp_rw [hcdf_eq]; rw [integrableOn_congr_set_ae Iio_ae_eq_Iic]; exact hint.const_mul _
  have heval : ∫ x in Set.Iio x₁, Real.exp (-y + σ ^ 2 / 2) *
      (1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2)) =
      Real.exp (-x₁) * bestItemB σ (y - x₁) := by
    simp_rw [hcdf_eq]
    rw [integral_const_mul, setIntegral_congr_set Iio_ae_eq_Iic, hval]
    have hpdf_eq := (exp_neg_mul_gaussianPDFReal_eq hσ x₁ y).symm
    change Real.exp (-y + σ ^ 2 / 2) * gaussianPDFReal m v x₁ =
      Real.exp (-x₁) * gaussianPDFReal 0 v (y - x₁) at hpdf_eq
    have hsplit : Real.exp (-y + σ ^ 2 / 2) =
        Real.exp (-x₁) * Real.exp (-(y - x₁) + σ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [F₁]; simp only [sub_zero]
    rw [mul_add, mul_left_comm (Real.exp (-y + σ ^ 2 / 2)) (σ ^ 2) _, hpdf_eq,
      ← hcdf_eq x₁, mul_left_comm (Real.exp (-y + σ ^ 2 / 2)) (x₁ - m) _, hsplit]
    simp only [bestItemB, bestItemR, m]; ring
  have hnonneg : 0 ≤ Real.exp (-x₁) * bestItemB σ (y - x₁) := by
    rw [← heval]
    exact setIntegral_nonneg measurableSet_Iio fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one _ _))
  exact ⟨hint_io, heval, (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hnonneg⟩

private lemma bestItemB_nonneg {σ : ℝ} (hσ : 0 < σ) (w : ℝ) : 0 ≤ bestItemB σ w := by
  simpa [sub_zero] using (integral_Iio_one_sub_cdf_tail hσ 0 w).2.2

private lemma integral_exp_neg_two_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    Integrable (fun x₁ : ℝ ↦ Real.exp (-2 * x₁) * Real.exp (-a * Real.exp (-x₁))) ∧
    ∫ x₁ : ℝ, Real.exp (-2 * x₁) * Real.exp (-a * Real.exp (-x₁)) = 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ ((a * Real.exp (-x) + 1) / a ^ 2) * Real.exp (-a * Real.exp (-x))
  have hderiv : ∀ x, HasDerivAt F (Real.exp (-2 * x) * Real.exp (-a * Real.exp (-x))) x :=
    fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ (a * Real.exp (-t) + 1) / a ^ 2)
        (-(a * Real.exp (-x)) / a ^ 2) x := by
      convert ((((hasDerivAt_neg x).exp).const_mul a).add_const 1).div_const (a ^ 2) using 1; ring
    have h2 : HasDerivAt (fun t ↦ Real.exp (-a * Real.exp (-t)))
        (a * Real.exp (-x) * Real.exp (-a * Real.exp (-x))) x := by
      convert (((hasDerivAt_neg x).exp).const_mul (-a)).exp using 1; ring
    convert h1.mul h2 using 1
    rw [show (-2 : ℝ) * x = -x + -x by ring, Real.exp_add]; field_simp [ha.ne']; ring
  have htop : Tendsto F atTop (𝓝 (1 / a ^ 2)) := by
    have h_exp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hlim : Tendsto F atTop (𝓝 (((a * 0 + 1) / a ^ 2) * Real.exp (-a * 0))) :=
      (((h_exp.const_mul a).add_const 1).div_const (a ^ 2)).mul
        (Real.continuous_exp.continuousAt.tendsto.comp (h_exp.const_mul (-a)))
    simpa [F, mul_zero, zero_add, Real.exp_zero, mul_one] using hlim
  have hbot : Tendsto F atBot (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ ↦ a * Real.exp (-x)) atBot atTop :=
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop ha
    have h1 : Tendsto (fun u : ℝ ↦ (u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
      have hp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
      simp only [pow_one, pow_zero, one_mul, add_zero] at hp
      exact hp.congr fun u ↦ by ring
    have hlim := (h1.comp hu).div_const (a ^ 2)
    rw [zero_div] at hlim
    exact hlim.congr fun x ↦ by simp only [F, Function.comp_apply, neg_mul]; ring
  have hres := integral_of_hasDerivAt_of_nonneg_univ hderiv
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hbot htop
  exact ⟨hres.1, by simpa only [sub_zero] using hres.2⟩

private lemma integral_bestItem_ratio {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun w : ℝ ↦ cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) w *
      bestItemB σ w / bestItemA σ w ^ 2) ∧
    ∫ w : ℝ, cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) w * bestItemB σ w /
      bestItemA σ w ^ 2 = σ ^ 2 / 2 := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := nnreal_sq_ne_zero hσ
  have hR_pos (w : ℝ) : 0 < bestItemR σ w :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (cdf_gaussianReal_lt_one 0 hv _))
  have hA_pos (w : ℝ) : 0 < bestItemA σ w := add_pos (cdf_gaussianReal_pos 0 hv w) (hR_pos w)
  have hexp_pdf (w : ℝ) :
      Real.exp (-w + σ ^ 2 / 2) * gaussianPDFReal 0 v (w - σ ^ 2) = gaussianPDFReal 0 v w := by
    have hsq := exp_neg_mul_gaussianPDFReal_eq hσ 0 w
    change Real.exp (-0) * gaussianPDFReal 0 v (w - 0) =
      Real.exp (-w + σ ^ 2 / 2) * gaussianPDFReal (w - σ ^ 2) v 0 at hsq
    rw [neg_zero, Real.exp_zero, one_mul, sub_zero] at hsq
    rw [hsq]
    congr 1; rw [gaussianPDFReal_def, gaussianPDFReal_def]; simp only [sub_zero]; congr 2; ring
  let H : ℝ → ℝ := fun w ↦ Real.log (bestItemA σ w) - bestItemB σ w / bestItemA σ w
  have hderiv : ∀ w, HasDerivAt H
      (cdf (gaussianReal 0 v) w * bestItemB σ w / bestItemA σ w ^ 2) w := fun w ↦ by
    have hR' : HasDerivAt (bestItemR σ) (-bestItemR σ w - gaussianPDFReal 0 v w) w := by
      have ha := hasDerivAt_exp_neg_add_const (σ ^ 2 / 2) w
      have hb := hasDerivAt_one_sub_cdf_sub hv (σ ^ 2) w
      refine (ha.mul hb).congr_deriv ?_
      dsimp only [bestItemR]
      rw [mul_neg, neg_mul, ← hexp_pdf w]
      ring
    have hA' : HasDerivAt (bestItemA σ) (-bestItemR σ w) w := by
      refine ((hasDerivAt_cdf_gaussianReal 0 hv w).add hR').congr_deriv ?_
      ring
    have hB' : HasDerivAt (bestItemB σ) (-bestItemB σ w - bestItemR σ w) w := by
      have hp : HasDerivAt (fun t ↦ σ ^ 2 * gaussianPDFReal 0 v t)
          (-w * gaussianPDFReal 0 v w) w := by
        refine ((hasDerivAt_gaussianPDFReal 0 v w).const_mul (σ ^ 2)).congr_deriv ?_
        have hv_coe : (v : ℝ) = σ ^ 2 := rfl
        rw [hv_coe, sub_zero]; field_simp [pow_ne_zero 2 hσ.ne']
      have hq : HasDerivAt (fun t ↦ (t - σ ^ 2) * bestItemR σ t)
          (bestItemR σ w + (w - σ ^ 2) * (-bestItemR σ w - gaussianPDFReal 0 v w)) w := by
        refine (((hasDerivAt_id w).sub_const (σ ^ 2)).mul hR').congr_deriv ?_
        simp only [id_eq, one_mul]
      refine (hp.sub hq).congr_deriv ?_
      dsimp only [bestItemB, bestItemR]
      ring
    have hlog := hA'.log (hA_pos w).ne'
    have hdiv := hB'.div hA' (hA_pos w).ne'
    refine (hlog.sub hdiv).congr_deriv ?_
    have hsub : bestItemA σ w - bestItemR σ w = cdf (gaussianReal 0 v) w := by
      change cdf (gaussianReal 0 v) w + bestItemR σ w - bestItemR σ w = _; ring
    field_simp [(hA_pos w).ne']; rw [← hsub]; ring
  have hR_bd (w : ℝ) : bestItemR σ w ≤ Real.exp (σ ^ 2 / 2) * Real.exp (-w) := by
    calc bestItemR σ w ≤ Real.exp (-w + σ ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (cdf_nonneg _ _)) (Real.exp_pos _).le
      _ = Real.exp (σ ^ 2 / 2) * Real.exp (-w) := by rw [mul_one, add_comm, Real.exp_add]
  have htop : Tendsto H atTop (𝓝 0) := by
    have hR_lim : Tendsto (bestItemR σ) atTop (𝓝 0) := by
      have hbd := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (Real.exp (σ ^ 2 / 2))
      rw [mul_zero] at hbd
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun w ↦ by rw [Real.norm_eq_abs, abs_of_pos (hR_pos w)]; exact hR_bd w) hbd)
    have hwR_lim : Tendsto (fun w ↦ (w - σ ^ 2) * bestItemR σ w) atTop (𝓝 0) := by
      have hbd := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (σ ^ 2))).const_mul
          (Real.exp (σ ^ 2 / 2))
      simp only [mul_zero, add_zero] at hbd
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd)
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with w (hw : 0 ≤ w)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hR_pos w)]
      have hw_le : |w - σ ^ 2| ≤ w + σ ^ 2 := by
        calc |w - σ ^ 2| = |w + -(σ ^ 2)| := by ring_nf
          _ ≤ |w| + |-(σ ^ 2)| := abs_add_le _ _
          _ = w + σ ^ 2 := by rw [abs_of_nonneg hw, abs_neg, abs_of_nonneg (sq_nonneg σ)]
      calc |w - σ ^ 2| * bestItemR σ w
          ≤ (w + σ ^ 2) * (Real.exp (σ ^ 2 / 2) * Real.exp (-w)) :=
            mul_le_mul hw_le (hR_bd w) (hR_pos w).le (by positivity)
        _ = Real.exp (σ ^ 2 / 2) *
              (w ^ 1 * Real.exp (-w) + σ ^ 2 * (w ^ 0 * Real.exp (-w))) := by
            simp only [pow_one, pow_zero, one_mul]; ring
    have hA_lim : Tendsto (bestItemA σ) atTop (𝓝 1) := by
      have hadd := (tendsto_cdf_atTop (gaussianReal 0 v)).add hR_lim
      rw [add_zero] at hadd
      exact hadd.congr fun x ↦ rfl
    have hphi_lim := (tendsto_gaussianPDFReal_cocompact 0 hv).mono_left atTop_le_cocompact
    have hB_lim : Tendsto (bestItemB σ) atTop (𝓝 0) := by
      have hsub := (hphi_lim.const_mul (σ ^ 2)).sub hwR_lim
      rw [mul_zero, sub_zero] at hsub
      exact hsub.congr fun x ↦ rfl
    simpa [Real.log_one, zero_div, sub_zero] using
      (hA_lim.log one_ne_zero).sub (hB_lim.div hA_lim one_ne_zero)
  have hbot : Tendsto H atBot (𝓝 (-(σ ^ 2 / 2))) := by
    have hHeq (w : ℝ) : H w = -(σ ^ 2 / 2) +
        Real.log (1 - cdf (gaussianReal 0 v) (w - σ ^ 2)) +
        Real.log (1 + cdf (gaussianReal 0 v) w / bestItemR σ w) -
        σ ^ 2 * gaussianPDFReal 0 v w / bestItemA σ w -
        (w - σ ^ 2) * cdf (gaussianReal 0 v) w / bestItemA σ w := by
      have h1 : bestItemA σ w = bestItemR σ w * (1 + cdf (gaussianReal 0 v) w / bestItemR σ w) := by
        change cdf (gaussianReal 0 v) w + bestItemR σ w = _; field_simp [(hR_pos w).ne']; ring
      have h2 : Real.log (bestItemR σ w) =
          (-w + σ ^ 2 / 2) + Real.log (1 - cdf (gaussianReal 0 v) (w - σ ^ 2)) := by
        dsimp only [bestItemR]
        rw [Real.log_mul (Real.exp_pos _).ne' (sub_pos.mpr (cdf_gaussianReal_lt_one 0 hv _)).ne',
          Real.log_exp]
      have hlogA : Real.log (bestItemA σ w) = (-w + σ ^ 2 / 2) +
          Real.log (1 - cdf (gaussianReal 0 v) (w - σ ^ 2)) +
          Real.log (1 + cdf (gaussianReal 0 v) w / bestItemR σ w) := by
        rw [h1, Real.log_mul (hR_pos w).ne'
          (add_pos one_pos (div_pos (cdf_gaussianReal_pos 0 hv w) (hR_pos w))).ne', h2]
      have hBA : bestItemB σ w / bestItemA σ w =
          σ ^ 2 * gaussianPDFReal 0 v w / bestItemA σ w - (w - σ ^ 2) +
            (w - σ ^ 2) * cdf (gaussianReal 0 v) w / bestItemA σ w := by
        have hRA : bestItemR σ w = bestItemA σ w - cdf (gaussianReal 0 v) w := by
          change _ = cdf (gaussianReal 0 v) w + bestItemR σ w - _; ring
        change (σ ^ 2 * gaussianPDFReal 0 v w - (w - σ ^ 2) * bestItemR σ w) / bestItemA σ w = _
        rw [hRA]; field_simp [(hA_pos w).ne']; ring
      dsimp only [H]; rw [hlogA, hBA]; ring
    have hR_lb : ∀ᶠ w in atBot, (1 / 2 : ℝ) * Real.exp (-w + σ ^ 2 / 2) ≤ bestItemR σ w := by
      filter_upwards [Iic_mem_atBot (σ ^ 2)] with w (hw : w ≤ σ ^ 2)
      have hle : cdf (gaussianReal 0 v) (w - σ ^ 2) ≤ 1 / 2 := by
        rw [← cdf_gaussianReal_self 0 hv]; exact (cdf (gaussianReal 0 v)).mono (by linarith)
      have hsub : (1 / 2 : ℝ) ≤ 1 - cdf (gaussianReal 0 v) (w - σ ^ 2) := by linarith
      calc (1 / 2 : ℝ) * Real.exp (-w + σ ^ 2 / 2)
          = Real.exp (-w + σ ^ 2 / 2) * (1 / 2) := mul_comm _ _
        _ ≤ Real.exp (-w + σ ^ 2 / 2) * (1 - cdf (gaussianReal 0 v) (w - σ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
    have h_cdf_bot := (tendsto_cdf_atBot (gaussianReal 0 v)).comp
      (tendsto_atBot_add_const_right atBot (-(σ ^ 2)) tendsto_id)
    have h1sub : Tendsto (fun w ↦ 1 - cdf (gaussianReal 0 v) (w - σ ^ 2)) atBot (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).sub h_cdf_bot
      rw [sub_zero] at h
      exact h
    have ht1 : Tendsto (fun w ↦ Real.log (1 - cdf (gaussianReal 0 v) (w - σ ^ 2))) atBot (𝓝 0) := by
      have h := h1sub.log one_ne_zero
      rw [Real.log_one] at h
      exact h
    have h_rat : Tendsto (fun w ↦ cdf (gaussianReal 0 v) w / bestItemR σ w) atBot (𝓝 0) := by
      have hbd := Real.tendsto_exp_atBot.const_mul (2 * Real.exp (-(σ ^ 2 / 2)))
      rw [mul_zero] at hbd
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd)
      filter_upwards [hR_lb] with w hwR
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (cdf_nonneg _ _) (hR_pos w).le)]
      calc cdf (gaussianReal 0 v) w / bestItemR σ w
          ≤ 1 / ((1 / 2) * Real.exp (-w + σ ^ 2 / 2)) :=
            div_le_div₀ zero_le_one (cdf_le_one _ _) (mul_pos (by norm_num) (Real.exp_pos _)) hwR
        _ = 2 * Real.exp (-(σ ^ 2 / 2)) * Real.exp w := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_neg]; field_simp
    have h1add : Tendsto (fun w ↦ 1 + cdf (gaussianReal 0 v) w / bestItemR σ w) atBot (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).add h_rat
      rw [add_zero] at h
      exact h
    have ht2 : Tendsto (fun w ↦ Real.log (1 + cdf (gaussianReal 0 v) w / bestItemR σ w))
        atBot (𝓝 0) := by
      have h := h1add.log one_ne_zero
      rw [Real.log_one] at h
      exact h
    have hA_lb : ∀ᶠ w in atBot, (1 / 2 : ℝ) ≤ bestItemA σ w := by
      filter_upwards [hR_lb, Iic_mem_atBot (0 : ℝ)] with w hwR (hw0 : w ≤ 0)
      have hneg : 0 ≤ -w + σ ^ 2 / 2 := by
        have hw' : 0 ≤ -w := neg_nonneg.mpr hw0
        positivity
      have h1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-w + σ ^ 2 / 2) := by
        linarith [Real.one_le_exp hneg]
      exact h1.trans (hwR.trans (le_add_of_nonneg_left (cdf_nonneg _ _)))
    have ht3 : Tendsto (fun w ↦ σ ^ 2 * gaussianPDFReal 0 v w / bestItemA σ w) atBot (𝓝 0) := by
      have hbd := ((tendsto_gaussianPDFReal_cocompact 0 hv).mono_left atBot_le_cocompact).const_mul
        (2 * σ ^ 2)
      rw [mul_zero] at hbd
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd)
      filter_upwards [hA_lb] with w hwA
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg σ)
        (gaussianPDFReal_nonneg _ _ _)) (hA_pos w).le)]
      calc σ ^ 2 * gaussianPDFReal 0 v w / bestItemA σ w
          ≤ σ ^ 2 * gaussianPDFReal 0 v w / (1 / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg σ) (gaussianPDFReal_nonneg _ _ _))
              (by norm_num) hwA
        _ = 2 * σ ^ 2 * gaussianPDFReal 0 v w := by ring
    have ht4 : Tendsto (fun w ↦ (w - σ ^ 2) * cdf (gaussianReal 0 v) w / bestItemA σ w)
        atBot (𝓝 0) := by
      have hbd := ((tendsto_mul_exp_atBot 1 one_pos 1).add
        ((tendsto_mul_exp_atBot 1 one_pos 0).const_mul (σ ^ 2))).const_mul
          (2 * Real.exp (-(σ ^ 2 / 2)))
      simp only [mul_zero, add_zero] at hbd
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd)
      filter_upwards [hR_lb] with w hwR
      have hwA : (1 / 2) * Real.exp (-w + σ ^ 2 / 2) ≤ bestItemA σ w :=
        hwR.trans (le_add_of_nonneg_left (cdf_nonneg (gaussianReal 0 v) w))
      have hw_le : |w - σ ^ 2| ≤ |w| + σ ^ 2 :=
        (abs_sub w (σ ^ 2)).trans_eq (by rw [abs_of_nonneg (sq_nonneg σ)])
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hA_pos w),
        abs_of_nonneg (cdf_nonneg _ _)]
      calc |w - σ ^ 2| * cdf (gaussianReal 0 v) w / bestItemA σ w
          ≤ (|w| + σ ^ 2) * 1 / ((1 / 2) * Real.exp (-w + σ ^ 2 / 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul hw_le (cdf_le_one _ _) (cdf_nonneg _ _)
              (by positivity)) (mul_pos (by norm_num) (Real.exp_pos _)) hwA
        _ = 2 * Real.exp (-(σ ^ 2 / 2)) *
              (|w| ^ 1 * Real.exp (1 * w) + σ ^ 2 * (|w| ^ 0 * Real.exp (1 * w))) := by
            rw [Real.exp_add, Real.exp_neg]
            simp only [pow_one, pow_zero, one_mul, mul_one]
            field_simp
            rw [← Real.exp_add]
            norm_num
    have hsum := ((((tendsto_const_nhds (x := -(σ ^ 2 / 2))).add ht1).add ht2).sub ht3).sub ht4
    simp only [add_zero, sub_zero] at hsum
    exact hsum.congr fun w ↦ (hHeq w).symm
  have hnonneg : ∀ w, 0 ≤ cdf (gaussianReal 0 v) w * bestItemB σ w / bestItemA σ w ^ 2 :=
    fun w ↦ div_nonneg (mul_nonneg (cdf_nonneg _ _) (bestItemB_nonneg hσ w)) (sq_nonneg _)
  have hres := integral_of_hasDerivAt_of_nonneg_univ hderiv hnonneg hbot htop
  exact ⟨hres.1, by simpa using hres.2⟩

private lemma measurable_bestItemR (σ : ℝ) : Measurable (bestItemR σ) :=
  (Real.measurable_exp.comp (measurable_id.neg.add_const _)).mul
    (measurable_const.sub ((cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).mono.measurable.comp
      (measurable_id.sub_const _)))

private lemma measurable_bestItemA (σ : ℝ) : Measurable (bestItemA σ) :=
  (cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).mono.measurable.add (measurable_bestItemR σ)

private lemma measurable_bestItemB (σ : ℝ) : Measurable (bestItemB σ) :=
  (measurable_const.mul (measurable_gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).sub
    ((measurable_id.sub_const _).mul (measurable_bestItemR σ))

/-- Exact closed-form evaluation of the Section 7.1 triple-integral mean cost (lines 722–725):
for every `σ > 0`, `bestItemMeanCostIntegral σ = σ² / 2`. -/
theorem bestItemMeanCostIntegral_eq {σ : ℝ} (hσ_pos : 0 < σ) :
    bestItemMeanCostIntegral σ = σ ^ 2 / 2 := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let g : ℝ → ℝ → ℝ → ℝ := fun x₁ x y ↦
    Real.exp (-x₁) * Real.exp (-Real.exp (-x₁) * bestItemA σ (y - x₁)) *
      cdf (gaussianReal 0 v) (y - x₁) * (Real.exp (-y + σ ^ 2 / 2) *
        (1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2)))
  have hg_nonneg (x₁ x y : ℝ) : 0 ≤ g x₁ x y :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (cdf_nonneg _ _))
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one _ _)))
  have hm_cdf : Measurable (cdf (gaussianReal 0 v)) := (cdf (gaussianReal 0 v)).mono.measurable
  have hg_real_meas (x₁ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ g x₁ p.1 p.2) :=
    ((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_bestItemA σ).comp (measurable_snd.sub_const x₁))))).mul
      (hm_cdf.comp (measurable_snd.sub_const x₁))).mul
      ((Real.measurable_exp.comp (measurable_snd.neg.add_const _)).mul
        (measurable_const.sub (hm_cdf.comp ((measurable_snd.sub measurable_fst).sub_const _))))
  have hxw_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-2 * p.1) *
      Real.exp (-bestItemA σ p.2 * Real.exp (-p.1)) *
      cdf (gaussianReal 0 v) p.2 * bestItemB σ p.2)) :=
    (((((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (Real.measurable_exp.comp (((measurable_bestItemA σ).comp measurable_snd).neg.mul
        (Real.measurable_exp.comp measurable_fst.neg)))).mul
      (hm_cdf.comp measurable_snd)).mul
        ((measurable_bestItemB σ).comp measurable_snd))).ennreal_ofReal
  have hinner_x₁ (x₁ : ℝ) :
      (∫⁻ x in Set.Iio x₁, ∫⁻ y, ENNReal.ofReal (g x₁ x y)) =
        ∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (-2 * x₁) *
          Real.exp (-bestItemA σ w * Real.exp (-x₁)) *
          cdf (gaussianReal 0 v) w * bestItemB σ w) := by
    rw [lintegral_lintegral_swap (hg_real_meas x₁).ennreal_ofReal.aemeasurable]
    have hy_eval (y : ℝ) : (∫⁻ x in Set.Iio x₁, ENNReal.ofReal (g x₁ x y)) =
        ENNReal.ofReal (Real.exp (-2 * x₁) * Real.exp (-bestItemA σ (y - x₁) * Real.exp (-x₁)) *
          cdf (gaussianReal 0 v) (y - x₁) * bestItemB σ (y - x₁)) := by
      let c : ℝ := Real.exp (-x₁) * Real.exp (-Real.exp (-x₁) * bestItemA σ (y - x₁)) *
        cdf (gaussianReal 0 v) (y - x₁)
      have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (cdf_nonneg _ _)
      have hmul_x : (fun x : ℝ ↦ ENNReal.ofReal (g x₁ x y)) = fun x : ℝ ↦ ENNReal.ofReal c *
          ENNReal.ofReal (Real.exp (-y + σ ^ 2 / 2) *
            (1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2))) := by
        ext x; exact ENNReal.ofReal_mul hc0
      have hmeas_tail : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-y + σ ^ 2 / 2) *
          (1 - cdf (gaussianReal 0 v) (y - x - σ ^ 2)))) :=
        (measurable_const.mul (measurable_const.sub
          (hm_cdf.comp ((measurable_const.sub measurable_id).sub_const _)))).ennreal_ofReal
      have htail := integral_Iio_one_sub_cdf_tail hσ_pos x₁ y
      have hexp2 : Real.exp (-x₁) * Real.exp (-x₁) = Real.exp (-2 * x₁) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hmul_x, lintegral_const_mul _ hmeas_tail,
        ← ofReal_integral_eq_lintegral_ofReal htail.1 (ae_of_all _ fun x ↦
          mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (cdf_le_one _ _))),
        htail.2.1, ← ENNReal.ofReal_mul hc0]
      congr 1; dsimp only [c]
      calc Real.exp (-x₁) * Real.exp (-Real.exp (-x₁) * bestItemA σ (y - x₁)) *
              cdf (gaussianReal 0 v) (y - x₁) * (Real.exp (-x₁) * bestItemB σ (y - x₁))
          = (Real.exp (-x₁) * Real.exp (-x₁)) *
              Real.exp (-bestItemA σ (y - x₁) * Real.exp (-x₁)) *
              cdf (gaussianReal 0 v) (y - x₁) * bestItemB σ (y - x₁) := by ring_nf
        _ = Real.exp (-2 * x₁) * Real.exp (-bestItemA σ (y - x₁) * Real.exp (-x₁)) *
              cdf (gaussianReal 0 v) (y - x₁) * bestItemB σ (y - x₁) := by rw [hexp2]
    simp_rw [hy_eval]
    have hmeas_w : Measurable (fun w : ℝ ↦ ENNReal.ofReal (Real.exp (-2 * x₁) *
        Real.exp (-bestItemA σ w * Real.exp (-x₁)) * cdf (gaussianReal 0 v) w * bestItemB σ w)) :=
      hxw_meas.comp ((measurable_const (a := x₁)).prodMk measurable_id)
    exact (measurePreserving_sub_right volume x₁).lintegral_comp hmeas_w
  have htonelli : (∫⁻ x₁ : ℝ, ∫⁻ x in Set.Iio x₁, ∫⁻ y : ℝ, ENNReal.ofReal (g x₁ x y)) =
      ENNReal.ofReal (σ ^ 2 / 2) := by
    simp_rw [hinner_x₁]
    rw [lintegral_lintegral_swap hxw_meas.aemeasurable]
    have hw_eval (w : ℝ) : (∫⁻ x₁ : ℝ, ENNReal.ofReal (Real.exp (-2 * x₁) *
        Real.exp (-bestItemA σ w * Real.exp (-x₁)) * cdf (gaussianReal 0 v) w * bestItemB σ w)) =
        ENNReal.ofReal (cdf (gaussianReal 0 v) w * bestItemB σ w / bestItemA σ w ^ 2) := by
      have hv := nnreal_sq_ne_zero hσ_pos
      have hA_pos : 0 < bestItemA σ w := add_pos (cdf_gaussianReal_pos 0 hv w)
        (mul_pos (Real.exp_pos _) (sub_pos.mpr (cdf_gaussianReal_lt_one 0 hv _)))
      let d : ℝ := cdf (gaussianReal 0 v) w * bestItemB σ w
      have hmul : (fun x₁ : ℝ ↦ ENNReal.ofReal (Real.exp (-2 * x₁) *
          Real.exp (-bestItemA σ w * Real.exp (-x₁)) * cdf (gaussianReal 0 v) w * bestItemB σ w)) =
          fun x₁ : ℝ ↦ ENNReal.ofReal (Real.exp (-2 * x₁) *
            Real.exp (-bestItemA σ w * Real.exp (-x₁))) * ENNReal.ofReal d := by
        ext x₁
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
        congr 1; dsimp only [d]; ring
      have hres_x₁ := integral_exp_neg_two_mul_exp_neg hA_pos
      rw [hmul, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hres_x₁.1
          (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        hres_x₁.2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [d]; ring
    simp_rw [hw_eval]
    have hres_rat := integral_bestItem_ratio hσ_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hres_rat.1
      (ae_of_all _ fun w ↦ div_nonneg (mul_nonneg (cdf_nonneg _ _) (bestItemB_nonneg hσ_pos w))
        (sq_nonneg _)), hres_rat.2]
  let T₁ : ℝ → ℝ≥0∞ := fun x₁ ↦ ∫⁻ x in Set.Iio x₁, ∫⁻ y : ℝ, ENNReal.ofReal (g x₁ x y)
  have hT₁_meas : Measurable T₁ := by
    rw [show T₁ = fun x₁ ↦ ∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (-2 * x₁) *
        Real.exp (-bestItemA σ w * Real.exp (-x₁)) * cdf (gaussianReal 0 v) w * bestItemB σ w) from
      funext hinner_x₁]
    exact hxw_meas.lintegral_prod_right'
  have hT₁_lt : ∀ᵐ x₁ : ℝ, T₁ x₁ < ⊤ := MeasureTheory.ae_lt_top hT₁_meas
    (by rw [show (∫⁻ x₁, T₁ x₁) = ENNReal.ofReal (σ ^ 2 / 2) from htonelli]
        exact ENNReal.ofReal_ne_top)
  have hae_x₁ : (fun x₁ : ℝ ↦ ∫ x in Set.Iio x₁, ∫ y : ℝ, bestItemDensityAt σ x₁ x y) =ᵐ[volume]
      fun x₁ ↦ (T₁ x₁).toReal := by
    filter_upwards [hT₁_lt] with x₁ hx₁_lt
    let T₂ : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y : ℝ, ENNReal.ofReal (g x₁ x y)
    have hT₂_meas : Measurable T₂ := (hg_real_meas x₁).ennreal_ofReal.lintegral_prod_right'
    have hT₂_lt : ∀ᵐ x ∂volume.restrict (Set.Iio x₁), T₂ x < ⊤ :=
      MeasureTheory.ae_lt_top hT₂_meas hx₁_lt.ne
    have hae_x : (fun x : ℝ ↦ ∫ y : ℝ, bestItemDensityAt σ x₁ x y) =ᵐ[volume.restrict (Set.Iio x₁)]
        fun x ↦ (T₂ x).toReal := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      have hcongr_y : (fun y ↦ bestItemDensityAt σ x₁ x y) = fun y ↦ g x₁ x y :=
        funext fun y ↦ bestItemDensityAt_eq_closed hσ_pos hx
      have hy_meas : Measurable (fun y ↦ g x₁ x y) :=
        (hg_real_meas x₁).comp (measurable_const.prodMk measurable_id)
      rw [hcongr_y]
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hg_nonneg x₁ x))
        hy_meas.aestronglyMeasurable
    rw [integral_congr_ae (μ := volume.restrict (Set.Iio x₁)) hae_x,
      integral_toReal hT₂_meas.aemeasurable hT₂_lt]
  rw [bestItemMeanCostIntegral_def, integral_congr_ae hae_x₁,
    integral_toReal hT₁_meas.aemeasurable hT₁_lt, htonelli, ENNReal.toReal_ofReal (by positivity)]

/-- Small-noise limit for the Section 7.1 mean cost: `bestItemMeanCostIntegral σ → 0` as
`σ → 0⁺`. -/
theorem tendsto_bestItemMeanCostIntegral_right :
    Tendsto bestItemMeanCostIntegral (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun σ : ℝ ↦ σ ^ 2 / 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2 / 2)) :=
      ((continuous_pow 2).div_const 2).continuousAt.tendsto
    norm_num at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact (bestItemMeanCostIntegral_eq hσ).symm

end Papers.arxiv_2312_10331
