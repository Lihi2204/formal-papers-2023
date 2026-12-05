module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import Papers.arxiv_2311_08061.BlestKendallRepresentations
public import Papers.arxiv_2311_08061.DurbinStuartBounds
public import Papers.arxiv_2311_08061.RankCorrelationBounds

import PaperLib.Statistics.Dependence.Concordance.Spearman
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2311_08061.CumCopulaExtropy

/-!
# Rank-Correlation Bounds on Cumulative and Survival Copula Extropy

This module formalizes Propositions 5.7--5.8, Remark 5.3, Example 5.4, and Example 5.5
(lines 1068--1176 of Saha and Kayal, `arXiv:2311.08061v1`), proving:
1. Upper bounds on `CCEx` and `SCEx` in terms of Spearman's `ρ` (`\label{pro5.7}`,
   `\label{eq5.5}`), Kendall's `τ` (`\label{prop5.8}`), and Blest's `η` (`\label{prop5.7}`,
   `\label{eq5.10}`).
2. Closed-form verification on the FGM copula (`\label{ex5.4}`) and exact closed-form evaluations
   of `weightedCumExtropy`, `weightedSqCumExtropy`, and `blestEta` on the Cuadras--Augé copula
   correcting Example 5.5 (`\label{ex5.5}`).

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.cumExtropy_le_spearmanRho`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_le_spearmanRho`:
  Proposition 5.7 (`\label{pro5.7}`) and Remark 5.3 Spearman bounds.
* `Papers.«arxiv-2311.08061».Copula.example5_4_fgm_closedForm_le`:
  closed-form Example 5.4 (`\label{ex5.4}`) verification for `FGM`.
* `Papers.«arxiv-2311.08061».Copula.cumExtropy_le_min_kendallTau`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_le_min_kendallTau`:
  Proposition 5.8 (`\label{prop5.8}`) and Remark 5.3 Kendall bounds.
* `Papers.«arxiv-2311.08061».Copula.cumExtropy_sub_weightedSqCumExtropy_le_blestEta`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_sub_weightedCumExtropy_le_blestEta`,
  `Papers.«arxiv-2311.08061».Copula.survExtropy_sub_weightedSqCumExtropy_survival_le`:
  Proposition 5.7 [L1119] (`\label{eq5.10}`) and Remark 5.3 Blest bounds.
* `Papers.«arxiv-2311.08061».Copula.weightedCumExtropy_cuadrasAuge`,
  `Papers.«arxiv-2311.08061».Copula.weightedSqCumExtropy_cuadrasAuge`,
  `Papers.«arxiv-2311.08061».Copula.blestEta_cuadrasAuge`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_sub_weightedSqCumExtropy_cuadrasAuge_le`,
  `Papers.«arxiv-2311.08061».Copula.cumExtropy_sub_weightedCumExtropy_cuadrasAuge_le`,
  `Papers.«arxiv-2311.08061».Copula.example5_5_cuadrasAuge_ne_printed`:
  exact Cuadras--Augé evaluations, bound verification, and printed-formula refutations for
  Example 5.5 (`\label{ex5.5}`) and Table 10.

## Source correspondence

* `\label{pro5.7}`, `\label{eq5.5}`, `\label{ex5.4}`, `\label{prop5.8}`, `\label{prop5.7}`,
  `\label{eq5.10}`, `\label{ex5.5}`, Table 10, and Remark 5.3 (`\label{eq5.17}`, `\label{eq5.18}`)
  in `paper-ss-modified.tex`:
  `Copula.cumExtropy_le_spearmanRho`, `Copula.survExtropy_le_spearmanRho`,
  `Copula.example5_4_fgm_closedForm_le`, `Copula.cumExtropy_le_min_kendallTau`,
  `Copula.survExtropy_le_min_kendallTau`, `Copula.cumExtropy_sub_weightedSqCumExtropy_le_blestEta`,
  `Copula.cumExtropy_sub_weightedCumExtropy_le_blestEta`,
  `Copula.survExtropy_sub_weightedSqCumExtropy_survival_le`,
  `Copula.weightedCumExtropy_cuadrasAuge`, `Copula.weightedSqCumExtropy_cuadrasAuge`,
  `Copula.blestEta_cuadrasAuge`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma integrable_of_continuous_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_unitInterval_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ u : unitInterval, f u) = ∫ u in (0 : ℝ)..1, f u := by
  have hmp := unitInterval.measurePreserving_coe
  have hme := unitInterval.measurableEmbedding_coe
  have h1 : (∫ u : unitInterval, f u) = ∫ u in Set.Icc (0 : ℝ) 1, f u :=
    (hme.integral_map (μ := volume) f).symm.trans (by rw [hmp.map_eq])
  rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma integral_prod_unitInterval_eq_iterated (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun z : ℝ × ℝ ↦ F z.1 z.2)) :
    (∫ p : unitInterval × unitInterval, F p.1 p.2) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F u v := by
  have hc : Continuous (fun p : unitInterval × unitInterval ↦ F p.1 p.2) :=
    hF.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  rw [Measure.volume_eq_prod unitInterval unitInterval,
    MeasureTheory.integral_prod _ (integrable_of_continuous_compact hc)]
  simp_rw [integral_unitInterval_eq_intervalIntegral]
  exact integral_unitInterval_eq_intervalIntegral (fun u ↦ ∫ v in (0 : ℝ)..1, F u v)

private lemma integral_rpow_unit {r : ℝ} (hr : -1 < r) :
    (∫ x in (0 : ℝ)..1, x ^ r) = 1 / (r + 1) := by
  have hr_ne : r + 1 ≠ 0 := by linarith
  rw [integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow hr_ne, sub_zero]

namespace Copula

/-! ### 1. Rank-Correlation Upper Bounds on CCEx and SCEx -/

/-- **Proposition 5.7 (`\label{pro5.7}`, `\label{eq5.5}`)**: for any copula `C`,
`cumExtropy C ≤ (1 / 48) * (C.spearmanRho + 3)`. -/
theorem cumExtropy_le_spearmanRho (C : Copula) :
    cumExtropy C ≤ (1 / 48 : ℝ) * (C.spearmanRho + 3) := by
  rw [cumExtropy_def, spearmanRho_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C.continuous_uncurry.pow 2)
  have h2 : Integrable (fun p : unitInterval × unitInterval ↦ C p.1 p.2) volume :=
    integrable_of_continuous_compact C.continuous_uncurry
  have hle : (∫ p : unitInterval × unitInterval, (C p.1 p.2) ^ 2) ≤
      ∫ p : unitInterval × unitInterval, C p.1 p.2 :=
    integral_mono h1 h2 fun p ↦ by nlinarith [C.nonneg p.1 p.2, C.le_one p.1 p.2]
  linarith

/-- **Remark 5.3 (Spearman bound for `SCEx`)**: for any copula `C`,
`survExtropy C ≤ (1 / 48) * (C.spearmanRho + 3)`. -/
theorem survExtropy_le_spearmanRho (C : Copula) :
    survExtropy C ≤ (1 / 48 : ℝ) * (C.spearmanRho + 3) := by
  rw [survExtropy_def, ← C.spearmanRho_survival]
  exact cumExtropy_le_spearmanRho C.survival

/-- **Example 5.4 (`\label{ex5.4}`)**: for the FGM copula `fgm θ hθ` (`θ ∈ [-1, 1]`),
`cumExtropy (fgm θ hθ) ≤ (1 / 48) * ((fgm θ hθ).spearmanRho + 3)`. -/
theorem cumExtropy_fgm_le_spearmanRho (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    cumExtropy (fgm θ hθ) ≤ (1 / 48 : ℝ) * ((fgm θ hθ).spearmanRho + 3) :=
  cumExtropy_le_spearmanRho (fgm θ hθ)

/-- **Example 5.4 (`\label{ex5.4}`)**: closed-form `CCEx` and Spearman's `ρ` on `fgm θ hθ`
(`θ ∈ [-1, 1]`), validating `cumExtropy (fgm θ hθ) ≤ (1 / 48) * ((fgm θ hθ).spearmanRho + 3)`. -/
theorem example5_4_fgm_closedForm_le (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).spearmanRho = θ / 3 ∧
      cumExtropy (fgm θ hθ) = (1 / 4 : ℝ) * (1 / 9 + θ / 72 + θ ^ 2 / 900) ∧
      cumExtropy (fgm θ hθ) ≤ (1 / 48 : ℝ) * ((fgm θ hθ).spearmanRho + 3) :=
  ⟨spearmanRho_fgm θ hθ, cumExtropy_fgm θ hθ, cumExtropy_fgm_le_spearmanRho θ hθ⟩

/-- **Proposition 5.8 (`\label{prop5.8}`)**: for any copula `C`,
`cumExtropy C ≤ min ((1 / 96) * (3 * τ + 7)) ((1 / 96) * (8 - (1 - τ)^2))` where
`τ = kendallTau C.measure`. -/
theorem cumExtropy_le_min_kendallTau (C : Copula) :
    cumExtropy C ≤
      min ((1 / 96 : ℝ) * (3 * kendallTau C.measure + 7))
        ((1 / 96 : ℝ) * (8 - (1 - kendallTau C.measure) ^ 2)) := by
  have hrho := cumExtropy_le_spearmanRho C
  have hdan := (daniels_ineq C).1
  have hds := (durbinStuart_ineq C).2
  refine le_min ?_ ?_ <;> linarith

/-- **Remark 5.3 (Kendall bound for `SCEx`)**: for any copula `C`,
`survExtropy C ≤ min ((1 / 96) * (3 * τ + 7)) ((1 / 96) * (8 - (1 - τ)^2))` where
`τ = kendallTau C.measure`. -/
theorem survExtropy_le_min_kendallTau (C : Copula) :
    survExtropy C ≤
      min ((1 / 96 : ℝ) * (3 * kendallTau C.measure + 7))
        ((1 / 96 : ℝ) * (8 - (1 - kendallTau C.measure) ^ 2)) := by
  have hrho := survExtropy_le_spearmanRho C
  have hdan := (daniels_ineq C).1
  have hds := (durbinStuart_ineq C).2
  refine le_min ?_ ?_ <;> linarith

/-- **Proposition 5.7 [L1119] (`\label{prop5.7}`, `\label{eq5.10}`)**: for any copula `C`,
`cumExtropy C - weightedSqCumExtropy C ≤ (1 / 96) * (blestEta C + 2)`. -/
theorem cumExtropy_sub_weightedSqCumExtropy_le_blestEta (C : Copula) :
    cumExtropy C - weightedSqCumExtropy C ≤ (1 / 96 : ℝ) * (blestEta C + 2) := by
  rw [cumExtropy_def, weightedSqCumExtropy_def, blestEta_def]
  have h1 : Integrable (fun p : unitInterval × unitInterval ↦ (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact (C.continuous_uncurry.pow 2)
  have h2 :
      Integrable (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) * (C p.1 p.2) ^ 2) volume :=
    integrable_of_continuous_compact
      ((continuous_subtype_val.comp continuous_fst).mul (C.continuous_uncurry.pow 2))
  have h3 :
      Integrable (fun p : unitInterval × unitInterval ↦ (1 - (p.1 : ℝ)) * C p.1 p.2) volume :=
    integrable_of_continuous_compact
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        C.continuous_uncurry)
  have hfun : (fun p : unitInterval × unitInterval ↦
      (C p.1 p.2) ^ 2 - (p.1 : ℝ) * (C p.1 p.2) ^ 2) =
      fun p ↦ (1 - (p.1 : ℝ)) * (C p.1 p.2) ^ 2 := by ext p; ring
  have hle : (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * (C p.1 p.2) ^ 2) ≤
      ∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * C p.1 p.2 := by
    refine integral_mono
      (h1.sub h2 |>.congr (Filter.Eventually.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; ring))
      h3 fun p ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (unitInterval.one_sub_nonneg p.1)
    nlinarith [C.nonneg p.1 p.2, C.le_one p.1 p.2]
  have hsub : (1 / 4 : ℝ) * (∫ p : unitInterval × unitInterval, (C p.1 p.2) ^ 2) -
      (1 / 4 : ℝ) * (∫ p : unitInterval × unitInterval, (p.1 : ℝ) * (C p.1 p.2) ^ 2) =
      (1 / 4 : ℝ) * (∫ p : unitInterval × unitInterval, (1 - (p.1 : ℝ)) * (C p.1 p.2) ^ 2) := by
    rw [← mul_sub, ← integral_sub h1 h2, hfun]
  linarith

/-- **Blest upper bound with linearly weighted `CCEx`** (combining `\label{eq5.10}` with
`weightedSqCumExtropy C ≤ weightedCumExtropy C`):
`cumExtropy C - weightedCumExtropy C ≤ (1 / 96) * (blestEta C + 2)`. -/
theorem cumExtropy_sub_weightedCumExtropy_le_blestEta (C : Copula) :
    cumExtropy C - weightedCumExtropy C ≤ (1 / 96 : ℝ) * (blestEta C + 2) := by
  linarith [cumExtropy_sub_weightedSqCumExtropy_le_blestEta C,
    weightedSqCumExtropy_le_weightedCumExtropy C]

/-- Exact evaluation of `weightedCumExtropy` on the independence copula (`= 1 / 24`). -/
@[simp] theorem weightedCumExtropy_indep :
    weightedCumExtropy ProbabilityTheory.Copula.indep = 1 / 24 := by
  have h := blestEta_eq_sub_weightedCumExtropy ProbabilityTheory.Copula.indep
  rw [blestEta_indep, spearmanRho_indep] at h
  linarith

/-- At the independence copula, `cumExtropy - weightedCumExtropy = -1 / 72 < 0`, showing that
the linear difference in `\label{prop5.7}` can be negative while `\label{eq5.10}` holds. -/
theorem cumExtropy_sub_weightedCumExtropy_indep_neg :
    cumExtropy ProbabilityTheory.Copula.indep -
        weightedCumExtropy ProbabilityTheory.Copula.indep = -1 / 72 ∧
      cumExtropy ProbabilityTheory.Copula.indep -
        weightedCumExtropy ProbabilityTheory.Copula.indep < 0 := by
  rw [cumExtropy_indep, weightedCumExtropy_indep]
  constructor <;> norm_num

/-- **Remark 5.3 (Blest-type bound for `SCEx`)**: applying `\label{eq5.10}` to `C.survival` gives
`survExtropy C - weightedSqCumExtropy C.survival ≤ (1 / 96) * (blestEta C.survival + 2)`. -/
theorem survExtropy_sub_weightedSqCumExtropy_survival_le (C : Copula) :
    survExtropy C - weightedSqCumExtropy C.survival ≤
      (1 / 96 : ℝ) * (blestEta C.survival + 2) := by
  rw [survExtropy_def]
  exact cumExtropy_sub_weightedSqCumExtropy_le_blestEta C.survival

/-! ### 2. Example 5.5: Exact Cuadras--Augé Evaluations -/

private lemma cuadrasAuge_min_eq_min_mul_max {α u v : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (u ^ (1 - α) * v) (u * v ^ (1 - α)) = min u v * max u v ^ (1 - α) := by
  have hle_case : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      min (y ^ (1 - α) * x) (y * x ^ (1 - α)) = x * y ^ (1 - α) := by
    intro x y hx hxy
    have hy : 0 ≤ y := le_trans hx hxy
    refine (min_eq_left ?_).trans (mul_comm _ _)
    have hx_decomp : x = x ^ α * x ^ (1 - α) := by
      rw [← Real.rpow_add' hx (by norm_num : α + (1 - α) ≠ 0), add_sub_cancel, Real.rpow_one]
    have hy_decomp : y = y ^ α * y ^ (1 - α) := by
      rw [← Real.rpow_add' hy (by norm_num : α + (1 - α) ≠ 0), add_sub_cancel, Real.rpow_one]
    have hpow : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx hxy hα.1
    have hnn : 0 ≤ y ^ (1 - α) * x ^ (1 - α) :=
      mul_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg hx _)
    calc y ^ (1 - α) * x = x ^ α * (y ^ (1 - α) * x ^ (1 - α)) := by
          (conv_lhs => rw [hx_decomp]); ring
      _ ≤ y ^ α * (y ^ (1 - α) * x ^ (1 - α)) := mul_le_mul_of_nonneg_right hpow hnn
      _ = y * x ^ (1 - α) := by
          (conv_rhs => rw [hy_decomp]); ring
  rcases le_total v u with hvu | huv
  · rw [min_eq_right hvu, max_eq_left hvu, mul_comm v, hle_case hv hvu, mul_comm]
  · rw [min_eq_left huv, max_eq_right huv]
    calc min (u ^ (1 - α) * v) (u * v ^ (1 - α))
        = min (v ^ (1 - α) * u) (v * u ^ (1 - α)) := by
          rw [min_comm, mul_comm (u ^ (1 - α)) v, mul_comm u (v ^ (1 - α))]
      _ = u * v ^ (1 - α) := hle_case hu huv

/-- **Example 5.5 (`\label{ex5.5}`, linearly weighted `CCEx` of Cuadras--Augé)**:
for `α ∈ [0, 1]`, `weightedCumExtropy (cuadrasAuge α hα) = 5 / (24 * (5 - α))`. -/
theorem weightedCumExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    weightedCumExtropy (cuadrasAuge α hα) = 5 / (24 * (5 - α)) := by
  have h5a : 5 - α ≠ 0 := by linarith [hα.2]
  have h2a : 2 - α ≠ 0 := by linarith [hα.2]
  rw [weightedCumExtropy_def]
  simp_rw [cuadrasAuge_eq_min]
  have hker : (fun p : unitInterval × unitInterval ↦
      (p.1 : ℝ) * min ((p.1 : ℝ) ^ (1 - α) * (p.2 : ℝ)) ((p.1 : ℝ) * (p.2 : ℝ) ^ (1 - α))) =
      fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) * (min (p.1 : ℝ) (p.2 : ℝ) * max (p.1 : ℝ) (p.2 : ℝ) ^ (1 - α)) := by
    ext p
    rw [cuadrasAuge_min_eq_min_mul_max hα (unitInterval.nonneg p.1) (unitInterval.nonneg p.2)]
  rw [hker, integral_prod_unitInterval_eq_iterated
    (fun u v : ℝ ↦ u * (min u v * max u v ^ (1 - α)))
    (continuous_fst.mul ((continuous_fst.min continuous_snd).mul
      ((continuous_fst.max continuous_snd).rpow_const
        (fun _ ↦ Or.inr (by linarith [hα.2])))))]
  have hinner : ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      (∫ v in (0 : ℝ)..1, u * (min u v * max u v ^ (1 - α))) =
        (-α / (2 * (2 - α))) * u ^ (4 - α) + (1 / (2 - α)) * u ^ 2 := fun u hu ↦ by
    have hu_pos : 0 < u := hu.1
    have hu_le : u ≤ 1 := hu.2
    have hc_all : Continuous (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α))) :=
      continuous_const.mul ((continuous_const.min continuous_id).mul
        ((continuous_const.max continuous_id).rpow_const
          (fun _ ↦ Or.inr (by linarith [hα.2]))))
    have hi_left : IntervalIntegrable (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α))) volume 0 u :=
      hc_all.intervalIntegrable 0 u
    have hi_right : IntervalIntegrable (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α))) volume u 1 :=
      hc_all.intervalIntegrable u 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_left hi_right
    have hleft : (∫ v in (0 : ℝ)..u, u * (min u v * max u v ^ (1 - α))) =
        u ^ (4 - α) / 2 := by
      have hcongr : Set.EqOn (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α)))
          (fun v : ℝ ↦ u ^ (2 - α) * v) (Set.uIcc 0 u) := by
        intro v hv
        dsimp only
        rw [Set.uIcc_of_le hu_pos.le] at hv
        rw [min_eq_right hv.2, max_eq_left hv.2]
        have hpow : u * (v * u ^ (1 - α)) = (u ^ (1 : ℝ) * u ^ (1 - α)) * v := by
          rw [Real.rpow_one]; ring
        rw [hpow, ← Real.rpow_add hu_pos]
        have hexp : (1 : ℝ) + (1 - α) = 2 - α := by ring
        rw [hexp]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_id]
      have hpow2 : u ^ (2 - α) * ((u ^ 2 - 0 ^ 2) / 2) =
          (u ^ (2 - α) * u ^ (2 : ℝ)) / 2 := by
        rw [Real.rpow_two]; ring
      rw [hpow2, ← Real.rpow_add hu_pos]
      have hexp2 : (2 - α) + 2 = 4 - α := by ring
      rw [hexp2]
    have hright : (∫ v in u..1, u * (min u v * max u v ^ (1 - α))) =
        (u ^ 2 - u ^ (4 - α)) / (2 - α) := by
      have hcongr : Set.EqOn (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α)))
          (fun v : ℝ ↦ u ^ 2 * v ^ (1 - α)) (Set.uIcc u 1) := by
        intro v hv
        dsimp only
        rw [Set.uIcc_of_le hu_le] at hv
        rw [min_eq_left hv.1, max_eq_right hv.1]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith [hα.2])), Real.one_rpow]
      have hexp : 1 - α + 1 = 2 - α := by ring
      rw [hexp]
      have hpow2 : u ^ 2 * ((1 - u ^ (2 - α)) / (2 - α)) =
          (u ^ 2 - u ^ (2 : ℝ) * u ^ (2 - α)) / (2 - α) := by
        rw [Real.rpow_two]; ring
      rw [hpow2, ← Real.rpow_add hu_pos]
      have hexp2 : (2 : ℝ) + (2 - α) = 4 - α := by ring
      rw [hexp2]
    rw [← hsplit, hleft, hright]
    field_simp
    ring
  have houter : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, u * (min u v * max u v ^ (1 - α))) =
      ∫ u in (0 : ℝ)..1, ((-α / (2 * (2 - α))) * u ^ (4 - α) + (1 / (2 - α)) * u ^ 2) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall
      fun u hu ↦ by rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu; exact hinner u hu)
  rw [houter]
  have hi1 : IntervalIntegrable
      (fun u : ℝ ↦ (-α / (2 * (2 - α))) * u ^ (4 - α)) volume 0 1 :=
    (continuous_const.mul (continuous_id.rpow_const
      (fun _ ↦ Or.inr (by linarith [hα.2])))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ (1 / (2 - α)) * u ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 / (2 - α)) * u ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_unit (by linarith [hα.2]),
    integral_pow]
  have hexp : 4 - α + 1 = 5 - α := by ring
  rw [hexp]
  field_simp
  ring

/-- **Example 5.5 (`\label{ex5.5}`, quadratically weighted `CCEx` of Cuadras--Augé)**:
for `α ∈ [0, 1]`, `weightedSqCumExtropy (cuadrasAuge α hα) = 7 / (48 * (7 - 2 * α))`. -/
theorem weightedSqCumExtropy_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    weightedSqCumExtropy (cuadrasAuge α hα) = 7 / (48 * (7 - 2 * α)) := by
  have h72a : 7 - 2 * α ≠ 0 := by linarith [hα.2]
  have h32a : 3 - 2 * α ≠ 0 := by linarith [hα.2]
  rw [weightedSqCumExtropy_def]
  simp_rw [cuadrasAuge_eq_min]
  have hker : (fun p : unitInterval × unitInterval ↦
      (p.1 : ℝ) *
        (min ((p.1 : ℝ) ^ (1 - α) * (p.2 : ℝ)) ((p.1 : ℝ) * (p.2 : ℝ) ^ (1 - α))) ^ 2) =
      fun p : unitInterval × unitInterval ↦
        (p.1 : ℝ) * (min (p.1 : ℝ) (p.2 : ℝ) * max (p.1 : ℝ) (p.2 : ℝ) ^ (1 - α)) ^ 2 := by
    ext p
    rw [cuadrasAuge_min_eq_min_mul_max hα (unitInterval.nonneg p.1) (unitInterval.nonneg p.2)]
  rw [hker, integral_prod_unitInterval_eq_iterated
    (fun u v : ℝ ↦ u * (min u v * max u v ^ (1 - α)) ^ 2)
    (continuous_fst.mul (((continuous_fst.min continuous_snd).mul
      ((continuous_fst.max continuous_snd).rpow_const
        (fun _ ↦ Or.inr (by linarith [hα.2])))).pow 2))]
  have hinner : ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
      (∫ v in (0 : ℝ)..1, u * (min u v * max u v ^ (1 - α)) ^ 2) =
        (-2 * α / (3 * (3 - 2 * α))) * u ^ (6 - 2 * α) + (1 / (3 - 2 * α)) * u ^ 3 :=
    fun u hu ↦ by
    have hu_pos : 0 < u := hu.1
    have hu_le : u ≤ 1 := hu.2
    have hc_all : Continuous (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α)) ^ 2) :=
      continuous_const.mul (((continuous_const.min continuous_id).mul
        ((continuous_const.max continuous_id).rpow_const
          (fun _ ↦ Or.inr (by linarith [hα.2])))).pow 2)
    have hi_left :
        IntervalIntegrable (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α)) ^ 2) volume 0 u :=
      hc_all.intervalIntegrable 0 u
    have hi_right :
        IntervalIntegrable (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α)) ^ 2) volume u 1 :=
      hc_all.intervalIntegrable u 1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_left hi_right
    have hleft : (∫ v in (0 : ℝ)..u, u * (min u v * max u v ^ (1 - α)) ^ 2) =
        u ^ (6 - 2 * α) / 3 := by
      have hcongr : Set.EqOn (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α)) ^ 2)
          (fun v : ℝ ↦ u ^ (3 - 2 * α) * v ^ 2) (Set.uIcc 0 u) := by
        intro v hv
        dsimp only
        rw [Set.uIcc_of_le hu_pos.le] at hv
        rw [min_eq_right hv.2, max_eq_left hv.2]
        have hsq : (v * u ^ (1 - α)) ^ 2 = u ^ ((1 - α) * (2 : ℝ)) * v ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ (1 - α)) 2, ← Real.rpow_mul hu_pos.le]
          norm_num [mul_comm]
        have hpow : u * (v * u ^ (1 - α)) ^ 2 =
            (u ^ (1 : ℝ) * u ^ ((1 - α) * (2 : ℝ))) * v ^ 2 := by
          rw [hsq, Real.rpow_one]; ring
        rw [hpow, ← Real.rpow_add hu_pos]
        have hexp : (1 : ℝ) + (1 - α) * 2 = 3 - 2 * α := by ring
        rw [hexp]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_pow]
      have hpow2 : u ^ (3 - 2 * α) * ((u ^ (2 + 1) - 0 ^ (2 + 1)) / (↑(2 : ℕ) + 1)) =
          (u ^ (3 - 2 * α) * u ^ (3 : ℝ)) / 3 := by
        rw [← Real.rpow_natCast u 3]; norm_num; ring
      rw [hpow2, ← Real.rpow_add hu_pos]
      have hexp2 : (3 - 2 * α) + 3 = 6 - 2 * α := by ring
      rw [hexp2]
    have hright : (∫ v in u..1, u * (min u v * max u v ^ (1 - α)) ^ 2) =
        (u ^ 3 - u ^ (6 - 2 * α)) / (3 - 2 * α) := by
      have hcongr : Set.EqOn (fun v : ℝ ↦ u * (min u v * max u v ^ (1 - α)) ^ 2)
          (fun v : ℝ ↦ u ^ 3 * v ^ (2 - 2 * α)) (Set.uIcc u 1) := by
        intro v hv
        dsimp only
        rw [Set.uIcc_of_le hu_le] at hv
        rw [min_eq_left hv.1, max_eq_right hv.1]
        have hv_pos : 0 ≤ v := le_trans hu_pos.le hv.1
        have hsq : (u * v ^ (1 - α)) ^ 2 = u ^ 2 * v ^ ((1 - α) * (2 : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (v ^ (1 - α)) 2, ← Real.rpow_mul hv_pos]
          norm_num
        have hexp : (1 - α) * (2 : ℝ) = 2 - 2 * α := by ring
        rw [hsq, hexp]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith [hα.2])), Real.one_rpow]
      have hexp : 2 - 2 * α + 1 = 3 - 2 * α := by ring
      rw [hexp]
      have hpow2 : u ^ 3 * ((1 - u ^ (3 - 2 * α)) / (3 - 2 * α)) =
          (u ^ 3 - u ^ (3 : ℝ) * u ^ (3 - 2 * α)) / (3 - 2 * α) := by
        rw [← Real.rpow_natCast u 3]; ring
      rw [hpow2, ← Real.rpow_add hu_pos]
      have hexp2 : (3 : ℝ) + (3 - 2 * α) = 6 - 2 * α := by ring
      rw [hexp2]
    rw [← hsplit, hleft, hright]
    field_simp
    ring
  have houter : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, u * (min u v * max u v ^ (1 - α)) ^ 2) =
      ∫ u in (0 : ℝ)..1,
        ((-2 * α / (3 * (3 - 2 * α))) * u ^ (6 - 2 * α) + (1 / (3 - 2 * α)) * u ^ 3) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall
      fun u hu ↦ by rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu; exact hinner u hu)
  rw [houter]
  have hi1 : IntervalIntegrable
      (fun u : ℝ ↦ (-2 * α / (3 * (3 - 2 * α))) * u ^ (6 - 2 * α)) volume 0 1 :=
    (continuous_const.mul (continuous_id.rpow_const
      (fun _ ↦ Or.inr (by linarith [hα.2])))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ (1 / (3 - 2 * α)) * u ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 / (3 - 2 * α)) * u ^ 3).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow_unit (by linarith [hα.2]),
    integral_pow]
  have hexp : 6 - 2 * α + 1 = 7 - 2 * α := by ring
  rw [hexp]
  field_simp
  ring

/-- **Example 5.5 (`\label{ex5.5}`, Blest's rank correlation of Cuadras--Augé)**:
for `α ∈ [0, 1]`, `blestEta (cuadrasAuge α hα) = 24 / (4 - α) - 20 / (5 - α) - 2`. -/
theorem blestEta_cuadrasAuge (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    blestEta (cuadrasAuge α hα) = 24 / (4 - α) - 20 / (5 - α) - 2 := by
  have h5a : 5 - α ≠ 0 := by linarith [hα.2]
  have h4a : 4 - α ≠ 0 := by linarith [hα.2]
  have h2a : 2 - α ≠ 0 := by linarith [hα.2]
  have hint_cop : (∫ p : unitInterval × unitInterval, (cuadrasAuge α hα) p.1 p.2) =
      1 / (4 - α) := by
    simp_rw [cuadrasAuge_eq_min]
    have hker : (fun p : unitInterval × unitInterval ↦
        min ((p.1 : ℝ) ^ (1 - α) * (p.2 : ℝ)) ((p.1 : ℝ) * (p.2 : ℝ) ^ (1 - α))) =
        fun p : unitInterval × unitInterval ↦
          min (p.1 : ℝ) (p.2 : ℝ) * max (p.1 : ℝ) (p.2 : ℝ) ^ (1 - α) := by
      ext p
      rw [cuadrasAuge_min_eq_min_mul_max hα (unitInterval.nonneg p.1) (unitInterval.nonneg p.2)]
    rw [hker, integral_prod_unitInterval_eq_iterated
      (fun u v : ℝ ↦ min u v * max u v ^ (1 - α))
      ((continuous_fst.min continuous_snd).mul
        ((continuous_fst.max continuous_snd).rpow_const
          (fun _ ↦ Or.inr (by linarith [hα.2]))))]
    have hinner : ∀ u : ℝ, u ∈ Set.Ioc (0 : ℝ) 1 →
        (∫ v in (0 : ℝ)..1, min u v * max u v ^ (1 - α)) =
          (-α / (2 * (2 - α))) * u ^ (3 - α) + (1 / (2 - α)) * u := fun u hu ↦ by
      have hu_pos : 0 < u := hu.1
      have hu_le : u ≤ 1 := hu.2
      have hc_all : Continuous (fun v : ℝ ↦ min u v * max u v ^ (1 - α)) :=
        (continuous_const.min continuous_id).mul
          ((continuous_const.max continuous_id).rpow_const
            (fun _ ↦ Or.inr (by linarith [hα.2])))
      have hi_left : IntervalIntegrable (fun v : ℝ ↦ min u v * max u v ^ (1 - α)) volume 0 u :=
        hc_all.intervalIntegrable 0 u
      have hi_right : IntervalIntegrable (fun v : ℝ ↦ min u v * max u v ^ (1 - α)) volume u 1 :=
        hc_all.intervalIntegrable u 1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_left hi_right
      have hleft : (∫ v in (0 : ℝ)..u, min u v * max u v ^ (1 - α)) =
          u ^ (3 - α) / 2 := by
        have hcongr : Set.EqOn (fun v : ℝ ↦ min u v * max u v ^ (1 - α))
            (fun v : ℝ ↦ u ^ (1 - α) * v) (Set.uIcc 0 u) := by
          intro v hv
          dsimp only
          rw [Set.uIcc_of_le hu_pos.le] at hv
          rw [min_eq_right hv.2, max_eq_left hv.2]
          ring
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_id]
        have hpow2 : u ^ (1 - α) * ((u ^ 2 - 0 ^ 2) / 2) =
            (u ^ (1 - α) * u ^ (2 : ℝ)) / 2 := by
          rw [Real.rpow_two]; ring
        rw [hpow2, ← Real.rpow_add hu_pos]
        have hexp2 : (1 - α) + 2 = 3 - α := by ring
        rw [hexp2]
      have hright : (∫ v in u..1, min u v * max u v ^ (1 - α)) =
          (u - u ^ (3 - α)) / (2 - α) := by
        have hcongr : Set.EqOn (fun v : ℝ ↦ min u v * max u v ^ (1 - α))
            (fun v : ℝ ↦ u * v ^ (1 - α)) (Set.uIcc u 1) := by
          intro v hv
          dsimp only
          rw [Set.uIcc_of_le hu_le] at hv
          rw [min_eq_left hv.1, max_eq_right hv.1]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith [hα.2])), Real.one_rpow]
        have hexp : 1 - α + 1 = 2 - α := by ring
        rw [hexp]
        have hpow2 : u * ((1 - u ^ (2 - α)) / (2 - α)) =
            (u - u ^ (1 : ℝ) * u ^ (2 - α)) / (2 - α) := by
          rw [Real.rpow_one]; ring
        rw [hpow2, ← Real.rpow_add hu_pos]
        have hexp2 : (1 : ℝ) + (2 - α) = 3 - α := by ring
        rw [hexp2]
      rw [← hsplit, hleft, hright]
      field_simp
      ring
    have houter : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, min u v * max u v ^ (1 - α)) =
        ∫ u in (0 : ℝ)..1, ((-α / (2 * (2 - α))) * u ^ (3 - α) + (1 / (2 - α)) * u) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall
        fun u hu ↦ by rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu; exact hinner u hu)
    rw [houter]
    have hi1 : IntervalIntegrable
        (fun u : ℝ ↦ (-α / (2 * (2 - α))) * u ^ (3 - α)) volume 0 1 :=
      (continuous_const.mul (continuous_id.rpow_const
        (fun _ ↦ Or.inr (by linarith [hα.2])))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (1 / (2 - α)) * u) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 / (2 - α)) * u).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_rpow_unit (by linarith [hα.2]),
      integral_id]
    have hexp : 3 - α + 1 = 4 - α := by ring
    rw [hexp]
    field_simp
    ring
  rw [blestEta_eq_sub_weightedCumExtropy, spearmanRho_def, hint_cop,
    weightedCumExtropy_cuadrasAuge α hα]
  field_simp
  ring

/-- **Example 5.5 (`\label{ex5.5}`, verification of `\label{eq5.10}` on Cuadras--Augé)**:
for `α ∈ [0, 1]`, `cumExtropy (cuadrasAuge α hα) - weightedSqCumExtropy (cuadrasAuge α hα) ≤
(1 / 96) * (blestEta (cuadrasAuge α hα) + 2)`. -/
theorem cumExtropy_sub_weightedSqCumExtropy_cuadrasAuge_le (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cumExtropy (cuadrasAuge α hα) - weightedSqCumExtropy (cuadrasAuge α hα) ≤
      (1 / 96 : ℝ) * (blestEta (cuadrasAuge α hα) + 2) :=
  cumExtropy_sub_weightedSqCumExtropy_le_blestEta (cuadrasAuge α hα)

/-- **Example 5.5 (`\label{ex5.5}`, linear `\label{eq5.10}` on Cuadras--Augé)**:
for `α ∈ [0, 1]`, `cumExtropy (cuadrasAuge α hα) - weightedCumExtropy (cuadrasAuge α hα) ≤
(1 / 96) * (blestEta (cuadrasAuge α hα) + 2)`. -/
theorem cumExtropy_sub_weightedCumExtropy_cuadrasAuge_le (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cumExtropy (cuadrasAuge α hα) - weightedCumExtropy (cuadrasAuge α hα) ≤
      (1 / 96 : ℝ) * (blestEta (cuadrasAuge α hα) + 2) :=
  cumExtropy_sub_weightedCumExtropy_le_blestEta (cuadrasAuge α hα)

/-- Refutation of Example 5.5 and Table 10's printed formulas at `α = 1 / 2`: single-branch
Cuadras--Augé formulas `1 / (12 * (2 - α))`, `1 / (12 * (3 - α))` (against both linear and
quadratic weighted `CCEx`), `4 / (2 - α) - 2`, and Table 10 entries `0.02222` and `0.02778`. -/
theorem example5_5_cuadrasAuge_ne_printed :
    let hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let C : Copula := cuadrasAuge (1 / 2) hhalf
    cumExtropy C ≠ 1 / (12 * (2 - (1 / 2 : ℝ))) ∧
      weightedCumExtropy C ≠ 1 / (12 * (3 - (1 / 2 : ℝ))) ∧
      weightedSqCumExtropy C ≠ 1 / (12 * (3 - (1 / 2 : ℝ))) ∧
      blestEta C ≠ 4 / (2 - (1 / 2 : ℝ)) - 2 ∧
      cumExtropy C - weightedSqCumExtropy C ≠ 2222 / 100000 ∧
      cumExtropy C - weightedCumExtropy C ≠ 2222 / 100000 ∧
      (1 / 96 : ℝ) * (blestEta C + 2) ≠ 2778 / 100000 := by
  dsimp only
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cumExtropy_cuadrasAuge (1 / 2) hhalf, weightedCumExtropy_cuadrasAuge (1 / 2) hhalf,
    weightedSqCumExtropy_cuadrasAuge (1 / 2) hhalf, blestEta_cuadrasAuge (1 / 2) hhalf]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end Copula

end Papers.arxiv_2311_08061

end

end
