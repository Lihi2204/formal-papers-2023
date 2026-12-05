module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2304_07888.CutoffBounds
public import Papers.arxiv_2304_07888.Defs
public import Papers.arxiv_2304_07888.WeightedAverage

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Maximum Principle in Unbounded Domains and Monotonicity on the Upper Half-Space

This module formalizes Theorem 1.4 (`maximum_principle_unbounded_domain`) and Corollary 1.5
(`vertSlideDiff_neg_upperHalfSpace`, `monotonicity_upperHalfSpace`) from Sections 1 and 3 of
`arXiv:2304.07888`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.07888».maximum_principle_unbounded_domain`: maximum principle on arbitrary
  (possibly unbounded and disconnected) open sets `Ω ⊂ ℝ^n` satisfying
  `HasUniformExteriorDensity Ω cBar`.
* `Papers.«arxiv-2304.07888».vertSlideDiff_neg_upperHalfSpace`,
  `Papers.«arxiv-2304.07888».monotonicity_upperHalfSpace`: Corollary 1.5 establishing strict
  vertical monotonicity `u(x, t) < u(x + λ e_n, t)` on `ℝ^n_+ × ℝ`.

## Source correspondence

* Theorem 1.4 (`\label{MPUB}`, `\eqref{MPUB1}`–`\eqref{MPUB3}`): `main.tex:544-565`, `838-938`.
* Corollary 1.5 (`\label{Application}`, `\eqref{AP1}`–`\eqref{AP3}`): `main.tex:590-606`,
  `943-993`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. Maximum Principle in Unbounded Domains (Theorem 1.4) -/

private theorem exteriorCone_annular_gap_lower {n : ℕ} [NeZero n] {s : ℝ}
    (hs₀ : 0 < s) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {cBar A ε R r r_rat ω_n : ℝ} (hA_pos : 0 < A) (hε_nn : 0 ≤ ε)
    (hR_pos : 0 < R) (hr_pos : 0 < r)
    (hr_eq : r = R * r_rat) (hr_lt_R : r < R)
    (hω_eq : ω_n = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_slow : FractionalHeat.MemSlowlyIncreasing s v)
    (hv_le_add : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, v p ≤ A + ε)
    {x₀ xb : EuclideanSpace ℝ (Fin n)} {tb : ℝ}
    (hxb_r : ‖xb - x₀‖ ≤ r)
    (hR_ann : (cBar / 4) ≤
      (volume ((Metric.ball x₀ (3 * R) \ Metric.ball x₀ (3 * r)) ∩ Ωᶜ)).toReal /
        (volume (Metric.ball x₀ (3 * R))).toReal)
    (hv_nonpos_ext : ∀ y ∈ (Metric.ball xb (2 * r))ᶜ ∩ Ωᶜ, ∀ τ : ℝ, v (y, τ) ≤ 0) :
    exteriorConeConst n s * (2 * r_rat) ^ (2 * s) *
        Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) *
        (9 * (1 - r_rat ^ 2)) / (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * (cBar / 4) *
        ((3 : ℝ) ^ n * ω_n) * A ≤
      exteriorConeConst n s * (2 * r) ^ (2 * s) *
        ((A + ε) *
          (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
            Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
              (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)) -
          (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
            v (y, τ) * Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
              (tb - τ) ^ ((n : ℝ) / 2 + 1 + s))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let C₀ : ℝ := exteriorConeConst n s
  have hC₀_pos : 0 < C₀ := exteriorConeConst_pos hs₀
  have hr2_pos : 0 < (2 * r) ^ (2 * s) := Real.rpow_pos_of_pos (by positivity) _
  have hr_rat_pos : 0 < r_rat := by
    have : 0 < R * r_rat := hr_eq ▸ hr_pos
    exact pos_of_mul_pos_right this hR_pos.le
  have hr_rat_lt1 : r_rat < 1 := by
    have hlt : R * r_rat < R * 1 := by linarith [hr_eq, hr_lt_R]
    exact lt_of_mul_lt_mul_left hlt hR_pos.le
  let kern : E × ℝ → ℝ := fun q ↦
    Real.exp (-‖xb - q.1‖ ^ 2 / (4 * (tb - q.2))) /
      (tb - q.2) ^ ((n : ℝ) / 2 + 1 + s)
  let A_ann : Set E :=
    (Metric.ball x₀ (3 * R) \ Metric.ball x₀ (3 * r)) ∩ Ωᶜ
  let T_ann : Set ℝ := Set.Icc (tb - (3 * R) ^ 2) (tb - (3 * r) ^ 2)
  have hA_ann_sub_compl_ball : A_ann ⊆ (Metric.ball xb (2 * r))ᶜ := by
    intro y hy
    rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
    have hy_out : 3 * r ≤ ‖y - x₀‖ := by
      have hnot : y ∉ Metric.ball x₀ (3 * r) := hy.1.2
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hnot
    have htri : ‖y - x₀‖ ≤ ‖y - xb‖ + ‖xb - x₀‖ := by
      calc
        ‖y - x₀‖ = ‖(y - xb) + (xb - x₀)‖ := by abel_nf
        _ ≤ ‖y - xb‖ + ‖xb - x₀‖ := norm_add_le _ _
    linarith
  let B_ext : Set (E × ℝ) := (Metric.ball xb (2 * r))ᶜ ×ˢ Set.Iio (tb - (2 * r) ^ 2)
  have hmB_ext : MeasurableSet B_ext := measurableSet_ball.compl.prod measurableSet_Iio
  let P_ann : Set (E × ℝ) := A_ann ×ˢ T_ann
  have hmA_ann : MeasurableSet A_ann :=
    (measurableSet_ball.diff measurableSet_ball).inter hΩ_open.measurableSet.compl
  have hmT_ann : MeasurableSet T_ann := measurableSet_Icc
  have hmP_ann : MeasurableSet P_ann := hmA_ann.prod hmT_ann
  have hT_sub : T_ann ⊆ Set.Iio (tb - (2 * r) ^ 2) := by
    intro τ hτ
    have hlt : (2 * r) ^ 2 < (3 * r) ^ 2 := by nlinarith
    have hτ_le : τ ≤ tb - (3 * r) ^ 2 := hτ.2
    exact lt_of_le_of_lt hτ_le (by linarith)
  have hP_sub : P_ann ⊆ B_ext := Set.prod_mono hA_ann_sub_compl_ball hT_sub
  let F_gap : E × ℝ → ℝ := fun q ↦ ((A + ε) - v q) * kern q
  have hkern_int : IntegrableOn kern B_ext volume :=
    integrableOn_exteriorCone hs₀ xb tb (by positivity)
  have hv_kern_int : IntegrableOn (fun q : E × ℝ ↦ v q * kern q) B_ext volume := by
    have hsub : B_ext ⊆ Set.univ ×ˢ Set.Iio ((xb, tb).2 - (2 * r) ^ 2) :=
      Set.prod_mono (subset_univ _) Subset.rfl
    have h1 := (hv_slow.integrableOn_Iio_sub_sq hs₀ (xb, tb) (r := 2 * r)
      (by positivity)).mono_set hsub
    refine h1.congr_fun (fun q _ ↦ ?_) hmB_ext
    simp [kern, FractionalHeat.masterKernel_apply]
  have hgap_int : IntegrableOn F_gap B_ext volume := by
    have hrew : F_gap = fun q ↦ (A + ε) * kern q - v q * kern q := by
      ext q; simp [F_gap]; ring
    rw [hrew]
    exact (hkern_int.const_mul (A + ε)).sub hv_kern_int
  have hpr : ((volume.restrict (Metric.ball xb (2 * r))ᶜ).prod
      (volume.restrict (Set.Iio (tb - (2 * r) ^ 2)))) =
      (volume : Measure (E × ℝ)).restrict B_ext := Measure.prod_restrict _ _
  have hgap_prod : Integrable F_gap
      ((volume.restrict (Metric.ball xb (2 * r))ᶜ).prod
        (volume.restrict (Set.Iio (tb - (2 * r) ^ 2)))) := by
    rwa [hpr]
  have hkern_prod : Integrable kern
      ((volume.restrict (Metric.ball xb (2 * r))ᶜ).prod
        (volume.restrict (Set.Iio (tb - (2 * r) ^ 2)))) := by
    rwa [hpr]
  have hvkern_prod : Integrable (fun q : E × ℝ ↦ v q * kern q)
      ((volume.restrict (Metric.ball xb (2 * r))ᶜ).prod
        (volume.restrict (Set.Iio (tb - (2 * r) ^ 2)))) := by
    rwa [hpr]
  have hgap_eq_joint :
      (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
        F_gap (y, τ)) = ∫ q in B_ext, F_gap q := by
    have hsym := integral_prod_symm F_gap hgap_prod
    rw [hpr] at hsym
    exact hsym.symm
  have hgap_fub :
      (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
        F_gap (y, τ)) =
      (A + ε) *
          (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
            Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
              (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)) -
        (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
          v (y, τ) * Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
            (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by
    have hsym1 := integral_prod_symm kern hkern_prod
    have hsym2 := integral_prod_symm (fun q : E × ℝ ↦ v q * kern q) hvkern_prod
    rw [hpr] at hsym1 hsym2
    have hI_v_eq :
        (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
          v (y, τ) * Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
            (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)) =
        ∫ q in B_ext, v q * kern q := by
      have h1 :
          (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
            v (y, τ) * Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
              (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)) =
          ∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
            v (y, τ) * kern (y, τ) := by
        refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦
          setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
        simp [kern, mul_div_assoc]
      exact h1.trans hsym2.symm
    have hsplit : ∫ q in B_ext, F_gap q =
        (A + ε) * (∫ q in B_ext, kern q) - ∫ q in B_ext, v q * kern q := by
      have hrew : F_gap = fun q ↦ (A + ε) * kern q - v q * kern q := by
        ext q; simp [F_gap]; ring
      rw [hrew, integral_sub (hkern_int.const_mul (A + ε)) hv_kern_int, integral_const_mul]
    rw [hgap_eq_joint, hsplit, ← hI_v_eq]
    have hI_cone_eq :
        (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
          Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
            (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)) =
        ∫ q in B_ext, kern q := hsym1.symm
    rw [hI_cone_eq]
  have hgap_nn : 0 ≤ᵐ[volume.restrict B_ext] F_gap := by
    refine (ae_restrict_iff' hmB_ext).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
    have hq2 : q.2 < tb - (2 * r) ^ 2 := hq.2
    have h2r_sq : 0 < (2 * r) ^ 2 := sq_pos_of_pos (by positivity)
    have hδ : 0 < tb - q.2 := by linarith
    have hk_nn : 0 ≤ kern q :=
      div_nonneg (Real.exp_nonneg _) (Real.rpow_pos_of_pos hδ _).le
    exact mul_nonneg (sub_nonneg.mpr (hv_le_add q)) hk_nn
  have hmono_P : ∫ q in P_ann, F_gap q ≤ ∫ q in B_ext, F_gap q :=
    setIntegral_mono_set hgap_int hgap_nn hP_sub.eventuallySubset
  have hP_fin_A : volume A_ann ≠ ⊤ :=
    ((measure_mono (inter_subset_left.trans Set.sdiff_subset)).trans_lt
      measure_ball_lt_top).ne
  have hP_lt_top : volume P_ann < ⊤ := by
    change ((volume : Measure E).prod volume) (A_ann ×ˢ T_ann) < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hP_fin_A.lt_top (by simp [T_ann, Real.volume_Icc])
  let k_min : ℝ :=
    Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) /
      ((3 * R) ^ ((n : ℝ) + 2 + 2 * s))
  have hk_min_nn : 0 ≤ k_min := by positivity
  have hP_low : ∀ q ∈ P_ann, A * k_min ≤ F_gap q := by
    rintro ⟨y, τ⟩ ⟨hyA, hτT⟩
    have hy_ext : v (y, τ) ≤ 0 :=
      hv_nonpos_ext y ⟨hA_ann_sub_compl_ball hyA, hyA.2⟩ τ
    have hgap_ge : A ≤ (A + ε) - v (y, τ) := by linarith
    have hδ_ge : (3 * r) ^ 2 ≤ tb - τ := by linarith [hτT.2]
    have hδ_le : tb - τ ≤ (3 * R) ^ 2 := by linarith [hτT.1]
    have hδ_pos : 0 < tb - τ := by
      have : 0 < (3 * r) ^ 2 := by positivity
      linarith
    have hyx0 : ‖y - x₀‖ < 3 * R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hyA.1.1
    have hdist_lt : ‖xb - y‖ < R * (3 + r_rat) := by
      calc
        ‖xb - y‖ = ‖(xb - x₀) - (y - x₀)‖ := by abel_nf
        _ ≤ ‖xb - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
        _ < r + 3 * R := by linarith
        _ = R * (3 + r_rat) := by rw [hr_eq]; ring
    have hsq_le : ‖xb - y‖ ^ 2 ≤ R ^ 2 * (3 + r_rat) ^ 2 := by
      have hle : ‖xb - y‖ ^ 2 ≤ (R * (3 + r_rat)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdist_lt.le 2
      linarith [show (R * (3 + r_rat)) ^ 2 = R ^ 2 * (3 + r_rat) ^ 2 by ring]
    have hden_4_ge : 36 * r_rat ^ 2 * R ^ 2 ≤ 4 * (tb - τ) := by
      calc
        36 * r_rat ^ 2 * R ^ 2 = 4 * (3 * (R * r_rat)) ^ 2 := by ring
        _ = 4 * (3 * r) ^ 2 := by rw [← hr_eq]
        _ ≤ 4 * (tb - τ) := by linarith
    have hexp_ge : Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) ≤
        Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      have hdiv1 : ‖xb - y‖ ^ 2 / (4 * (tb - τ)) ≤
          (R ^ 2 * (3 + r_rat) ^ 2) / (36 * r_rat ^ 2 * R ^ 2) :=
        div_le_div₀ (by positivity) hsq_le (by positivity) hden_4_ge
      have hR2_ne : R ^ 2 ≠ 0 := (sq_pos_of_pos hR_pos).ne'
      have heq : (R ^ 2 * (3 + r_rat) ^ 2) / (36 * r_rat ^ 2 * R ^ 2) =
          (3 + r_rat) ^ 2 / (36 * r_rat ^ 2) := by
        field_simp [hR2_ne]
      exact hdiv1.trans_eq heq
    have hpow_le : (tb - τ) ^ ((n : ℝ) / 2 + 1 + s) ≤ (3 * R) ^ ((n : ℝ) + 2 + 2 * s) := by
      have hexp_nn : 0 ≤ (n : ℝ) / 2 + 1 + s := by positivity
      have h1 : (tb - τ) ^ ((n : ℝ) / 2 + 1 + s) ≤ ((3 * R) ^ 2) ^ ((n : ℝ) / 2 + 1 + s) :=
        Real.rpow_le_rpow hδ_pos.le hδ_le hexp_nn
      have h2 : ((3 * R) ^ 2) ^ ((n : ℝ) / 2 + 1 + s) = (3 * R) ^ ((n : ℝ) + 2 + 2 * s) := by
        rw [← Real.rpow_natCast (3 * R) 2, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      exact h1.trans_eq h2
    have hkern_ge : k_min ≤ kern (y, τ) :=
      div_le_div₀ (Real.exp_nonneg _) hexp_ge (Real.rpow_pos_of_pos hδ_pos _) hpow_le
    exact mul_le_mul hgap_ge hkern_ge hk_min_nn (by linarith)
  have hP_const : (∫ _ in P_ann, A * k_min) ≤ ∫ q in P_ann, F_gap q :=
    setIntegral_mono_on (integrableOn_const hP_lt_top.ne) (hgap_int.mono_set hP_sub) hmP_ann
      hP_low
  have hvol_A_ann : (cBar / 4) * ((3 : ℝ) ^ n * R ^ n * ω_n) ≤ (volume A_ann).toReal := by
    have hvol3R_pos : 0 < (volume (Metric.ball x₀ (3 * R))).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne'
        measure_ball_lt_top.ne
    have hvol3R : (volume (Metric.ball x₀ (3 * R))).toReal = (3 : ℝ) ^ n * R ^ n * ω_n := by
      rw [Measure.addHaar_ball_of_pos volume x₀ (by positivity : 0 < 3 * R),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (3 * R) ^ n), mul_pow, hω_eq]
    have hmul : (cBar / 4) * (volume (Metric.ball x₀ (3 * R))).toReal ≤ (volume A_ann).toReal :=
      (le_div_iff₀ hvol3R_pos).mp hR_ann
    rwa [hvol3R] at hmul
  have hvol_T_ann : (volume T_ann).toReal = R ^ 2 * (9 * (1 - r_rat ^ 2)) := by
    have hle : tb - (3 * R) ^ 2 ≤ tb - (3 * r) ^ 2 := by nlinarith
    have hT_eq : (volume T_ann).toReal = (tb - (3 * r) ^ 2) - (tb - (3 * R) ^ 2) := by
      rw [show T_ann = Set.Icc (tb - (3 * R) ^ 2) (tb - (3 * r) ^ 2) from rfl, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    rw [hT_eq, hr_eq]
    ring
  have hvol_P_ann :
      (cBar / 4) * ((3 : ℝ) ^ n * R ^ n * ω_n) * (R ^ 2 * (9 * (1 - r_rat ^ 2))) ≤
        (volume P_ann).toReal := by
    have hP_vol : volume P_ann = volume A_ann * volume T_ann := by
      change ((volume : Measure E).prod volume) (A_ann ×ˢ T_ann) = _
      exact Measure.prod_prod A_ann T_ann
    rw [hP_vol, ENNReal.toReal_mul, hvol_T_ann]
    have hT_nn : 0 ≤ R ^ 2 * (9 * (1 - r_rat ^ 2)) := by nlinarith [sq_nonneg r_rat]
    exact mul_le_mul_of_nonneg_right hvol_A_ann hT_nn
  have hP_eval : ∫ _ in P_ann, A * k_min = (volume P_ann).toReal * (A * k_min) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have h2r_eq : (2 * r) ^ (2 * s) = R ^ (2 * s) * (2 * r_rat) ^ (2 * s) := by
    rw [hr_eq, show 2 * (R * r_rat) = R * (2 * r_rat) by ring,
      Real.mul_rpow hR_pos.le (by positivity)]
  have h3R_eq : (3 * R) ^ ((n : ℝ) + 2 + 2 * s) =
      (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * R ^ ((n : ℝ) + 2 + 2 * s) :=
    Real.mul_rpow (by norm_num) hR_pos.le
  have hR_cancel : R ^ (2 * s) * (R ^ n * R ^ 2) / R ^ ((n : ℝ) + 2 + 2 * s) = 1 := by
    have hRn : (R ^ n : ℝ) = R ^ (n : ℝ) := (Real.rpow_natCast R n).symm
    have hR2 : (R ^ 2 : ℝ) = R ^ (2 : ℝ) := by norm_num
    rw [hRn, hR2, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
    have hexp : 2 * s + ((n : ℝ) + 2) = (n : ℝ) + 2 + 2 * s := by ring
    rw [hexp, div_self (Real.rpow_pos_of_pos hR_pos _).ne']
  have hlow_prod :
      C₀ * (2 * r_rat) ^ (2 * s) * Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) *
          (9 * (1 - r_rat ^ 2)) / (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * (cBar / 4) *
          ((3 : ℝ) ^ n * ω_n) * A ≤
        C₀ * (2 * r) ^ (2 * s) * ((volume P_ann).toReal * (A * k_min)) := by
    calc
      C₀ * (2 * r_rat) ^ (2 * s) * Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) *
          (9 * (1 - r_rat ^ 2)) / (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * (cBar / 4) *
          ((3 : ℝ) ^ n * ω_n) * A
        = C₀ * (2 * r_rat) ^ (2 * s) * Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) *
            (9 * (1 - r_rat ^ 2)) / (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * (cBar / 4) *
            ((3 : ℝ) ^ n * ω_n) * A * 1 := (mul_one _).symm
      _ = C₀ * (2 * r_rat) ^ (2 * s) * Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) *
            (9 * (1 - r_rat ^ 2)) / (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * (cBar / 4) *
            ((3 : ℝ) ^ n * ω_n) * A *
            (R ^ (2 * s) * (R ^ n * R ^ 2) / R ^ ((n : ℝ) + 2 + 2 * s)) := by
          rw [hR_cancel]
      _ = C₀ * (R ^ (2 * s) * (2 * r_rat) ^ (2 * s)) *
            (((cBar / 4) * ((3 : ℝ) ^ n * R ^ n * ω_n) * (R ^ 2 * (9 * (1 - r_rat ^ 2)))) *
              (A * (Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) /
                ((3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * R ^ ((n : ℝ) + 2 + 2 * s))))) := by ring
      _ = C₀ * (2 * r) ^ (2 * s) *
            (((cBar / 4) * ((3 : ℝ) ^ n * R ^ n * ω_n) * (R ^ 2 * (9 * (1 - r_rat ^ 2)))) *
              (A * k_min)) := by
          rw [← h2r_eq, ← h3R_eq]
      _ ≤ C₀ * (2 * r) ^ (2 * s) * ((volume P_ann).toReal * (A * k_min)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hvol_P_ann (mul_nonneg hA_pos.le hk_min_nn))
            (mul_nonneg hC₀_pos.le hr2_pos.le)
  calc
    C₀ * (2 * r_rat) ^ (2 * s) * Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) *
        (9 * (1 - r_rat ^ 2)) / (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * (cBar / 4) *
        ((3 : ℝ) ^ n * ω_n) * A
      ≤ C₀ * (2 * r) ^ (2 * s) * ((volume P_ann).toReal * (A * k_min)) := hlow_prod
    _ = C₀ * (2 * r) ^ (2 * s) * ∫ _ in P_ann, A * k_min := by rw [hP_eval]
    _ ≤ C₀ * (2 * r) ^ (2 * s) * ∫ q in B_ext, F_gap q :=
        mul_le_mul_of_nonneg_left (hP_const.trans hmono_P) (mul_nonneg hC₀_pos.le hr2_pos.le)
    _ = C₀ * (2 * r) ^ (2 * s) *
          ((A + ε) *
            (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
              Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
                (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)) -
            (∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
              v (y, τ) * Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
                (tb - τ) ^ ((n : ℝ) / 2 + 1 + s))) := by
        rw [← hgap_eq_joint, hgap_fub]

/-- **Theorem 1.4 (Maximum principle in unbounded domains)**: let `Ω ⊂ ℝ^n` (`[NeZero n]`) be a
possibly unbounded, possibly disconnected open set satisfying `HasUniformExteriorDensity Ω cBar`.
Suppose `u ∈ IsLocalParabolicHolder α (Ω ×ˢ Set.univ) ∩ MemSlowlyIncreasing s` (`0 < s < 1`,
`s < α`) is upper semicontinuous on `closure Ω ×ˢ Set.univ`, bounded from above on `Ω ×ˢ Set.univ`,
satisfies `(∂_t - Δ)^s u(x, t) ≤ 0` at every point `(x, t) ∈ Ω × ℝ` where `u(x, t) > 0`, and
`u(x, t) ≤ 0` on `Ωᶜ × ℝ`. Then `u(x, t) ≤ 0` throughout `Ω × ℝ`. -/
theorem maximum_principle_unbounded_domain {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {cBar : ℝ} (hΩ_dens : HasUniformExteriorDensity Ω cBar)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.univ) u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    (hu_usc : UpperSemicontinuousOn u (closure Ω ×ˢ Set.univ))
    (hu_bdd : BddAbove (u '' (Ω ×ˢ Set.univ)))
    (h_pde : ∀ x ∈ Ω, ∀ t : ℝ, 0 < u (x, t) →
      FractionalHeat.masterOperator s u (x, t) ≤ 0)
    (h_ext : ∀ x ∈ Ωᶜ, ∀ t : ℝ, u (x, t) ≤ 0) :
    ∀ x ∈ Ω, ∀ t : ℝ, u (x, t) ≤ 0 := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x', hx', t', hu_pos'⟩ := hneg
  let E := EuclideanSpace ℝ (Fin n)
  let S_dom : Set (E × ℝ) := Ω ×ˢ Set.univ
  have hS_ne : (u '' S_dom).Nonempty := ⟨u (x', t'), (x', t'), ⟨hx', trivial⟩, rfl⟩
  let A : ℝ := sSup (u '' S_dom)
  have hA_pos : 0 < A := hu_pos'.trans_le (le_csSup hu_bdd ⟨(x', t'), ⟨hx', trivial⟩, rfl⟩)
  let C₀ : ℝ := exteriorConeConst n s
  have hC₀_pos : 0 < C₀ := exteriorConeConst_pos hs₀
  have hCns_pos : 0 < FractionalHeat.masterConst n s :=
    FractionalHeat.masterConst_pos n hs₀ hs₁
  let C_op : ℝ :=
    (C₀ / FractionalHeat.masterConst n s) * (2 : ℝ) ^ (2 * s) * canonicalCutoffBound n s
  have hC_op_nn : 0 ≤ C_op :=
    mul_nonneg (mul_nonneg (div_nonneg hC₀_pos.le hCns_pos.le) (by positivity))
      (canonicalCutoffBound_pos n s).le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let r_rat : ℝ := (2 : ℝ) ^ (-(1 / (n : ℝ)))
  have hr_rat_pos : 0 < r_rat := Real.rpow_pos_of_pos two_pos _
  have hr_rat_lt1 : r_rat < 1 := by
    change (2 : ℝ) ^ (-(1 / (n : ℝ))) < 1
    rw [Real.rpow_neg two_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by positivity))
  let ω_n : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hcBar_pos : 0 < cBar := ((hasUniformExteriorDensity_iff Ω cBar).mp hΩ_dens).1
  let c_low : ℝ :=
    C₀ * (2 * r_rat) ^ (2 * s) * Real.exp (-((3 + r_rat) ^ 2) / (36 * r_rat ^ 2)) *
      (9 * (1 - r_rat ^ 2)) / (3 : ℝ) ^ ((n : ℝ) + 2 + 2 * s) * (cBar / 4) *
      ((3 : ℝ) ^ n * ω_n)
  have hc_low_pos : 0 < c_low := by
    have h1 : 0 < 1 - r_rat ^ 2 := by nlinarith [sq_nonneg r_rat]
    positivity
  let δ_ε : ℝ := min (A / 4) (c_low * A / (2 * (C_op + 2)))
  have hδ_ε_pos : 0 < δ_ε := lt_min (by positivity) (by positivity)
  obtain ⟨_, ⟨⟨x₀, t₀⟩, hx₀t₀_mem, rfl⟩, hA_lt⟩ :=
    (lt_csSup_iff hu_bdd hS_ne).mp (by linarith : A - δ_ε < A)
  have hx₀ : x₀ ∈ Ω := hx₀t₀_mem.1
  have hu_le_A : ∀ x ∈ Ω, ∀ t : ℝ, u (x, t) ≤ A := fun x hx t ↦
    le_csSup hu_bdd ⟨(x, t), ⟨hx, trivial⟩, rfl⟩
  have hε_lt_δ : A - u (x₀, t₀) < δ_ε := by linarith
  let ε : ℝ := A - u (x₀, t₀)
  have hε_nn : 0 ≤ ε := by linarith [hu_le_A x₀ hx₀ t₀]
  have hε_lt_A4 : ε < A / 4 := hε_lt_δ.trans_le (min_le_left _ _)
  have hε_contr : (C_op + 1) * ε < c_low * A := by
    have h1 : ε < c_low * A / (2 * (C_op + 2)) := hε_lt_δ.trans_le (min_le_right _ _)
    have h2 : (C_op + 2) * ε < c_low * A / 2 := by
      have hpos : 0 < C_op + 2 := by linarith
      calc
        (C_op + 2) * ε < (C_op + 2) * (c_low * A / (2 * (C_op + 2))) :=
          mul_lt_mul_of_pos_left h1 hpos
        _ = c_low * A / 2 := by field_simp [hpos.ne']
    nlinarith [mul_pos hc_low_pos hA_pos]
  obtain ⟨R₀, _, hR₀⟩ := exists_annular_exterior_density_radius hΩ_dens hx₀
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_ge : R₀ ≤ R := le_max_left R₀ 1
  let r : ℝ := rScale n R
  have hr_pos : 0 < r := rScale_pos hR_pos
  have hr_eq : r = R * r_rat := by
    change rScale n R = R * (2 : ℝ) ^ (-(1 / (n : ℝ)))
    rw [rScale_apply, Real.rpow_neg two_pos.le, div_eq_mul_inv]
  let η : E × ℝ → ℝ := rescaleCutoff (canonicalCutoff n) x₀ t₀ r
  let v : E × ℝ → ℝ := u + ε • η
  have hsupp_cyl : Function.support (canonicalCutoff n) ⊆ parabolicCyl 0 0 1 := by
    rw [parabolicCyl_def]
    simpa using support_canonicalCutoff_subset n
  have hη_supp : ∀ p ∉ parabolicCyl x₀ t₀ r, η p = 0 :=
    fun p hp ↦ rescaleCutoff_eq_zero_of_notMem_parabolicCyl hsupp_cyl x₀ t₀ hr_pos hp
  have hη_Icc : ∀ p, η p ∈ Set.Icc 0 1 := fun p ↦ by
    simpa [η, rescaleCutoff_apply] using canonicalCutoff_mem_Icc n _
  have hη_center : η (x₀, t₀) = 1 := by
    simp [η]
  have hv_center : v (x₀, t₀) = A := by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hη_center, mul_one, ε]
    ring
  have hv_le_add : ∀ p : E × ℝ, v p ≤ A + ε := fun ⟨y, τ⟩ ↦ by
    have hu_y : u (y, τ) ≤ A := by
      by_cases hy : y ∈ Ω
      · exact hu_le_A y hy τ
      · exact (h_ext y hy τ).trans hA_pos.le
    have hη_y : ε * η (y, τ) ≤ ε :=
      mul_le_of_le_one_right hε_nn (hη_Icc (y, τ)).2
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  let K : Set (E × ℝ) :=
    (closure Ω ∩ Metric.closedBall x₀ r) ×ˢ Set.Icc (t₀ - r ^ 2) (t₀ + r ^ 2)
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall x₀ r).inter_left isClosed_closure).prod isCompact_Icc
  have hx₀t₀_K : (x₀, t₀) ∈ K :=
    ⟨⟨subset_closure hx₀, Metric.mem_closedBall_self hr_pos.le⟩,
      ⟨by linarith [sq_pos_of_pos hr_pos], by linarith [sq_pos_of_pos hr_pos]⟩⟩
  have hK_ne : K.Nonempty := ⟨(x₀, t₀), hx₀t₀_K⟩
  have hK_sub : K ⊆ closure Ω ×ˢ Set.univ :=
    Set.prod_mono inter_subset_left (subset_univ _)
  have hη_eq_comp :
      η = fun q : E × ℝ ↦ canonicalCutoff n (r⁻¹ • (q.1 - x₀), (r ^ 2)⁻¹ * (q.2 - t₀)) := by
    ext q
    simp [η, rescaleCutoff_apply]
  have hη_cont : Continuous η := by
    rw [hη_eq_comp]
    refine (contDiff_canonicalCutoff n).continuous.comp ?_
    exact ((continuous_fst.sub continuous_const).const_smul r⁻¹).prodMk
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have hv_usc : UpperSemicontinuousOn v K :=
    (hu_usc.mono hK_sub).add (hη_cont.continuousOn.const_smul ε).upperSemicontinuousOn
  obtain ⟨⟨xb, tb⟩, hxb_K, hmax_K⟩ := hv_usc.exists_isMaxOn hK_ne hK_comp
  have hv_max_ge : A ≤ v (xb, tb) := by
    calc
      A = v (x₀, t₀) := hv_center.symm
      _ ≤ v (xb, tb) := hmax_K hx₀t₀_K
  have hv_max_global : ∀ y : E, ∀ τ : ℝ, v (y, τ) ≤ v (xb, tb) := by
    intro y τ
    by_cases hK_mem : (y, τ) ∈ K
    · exact hmax_K hK_mem
    · by_cases hyΩ : y ∈ Ω
      · have hnot_cyl : (y, τ) ∉ parabolicCyl x₀ t₀ r := fun hcyl ↦ by
          rw [mem_parabolicCyl] at hcyl
          exact hK_mem ⟨⟨subset_closure hyΩ, Metric.ball_subset_closedBall hcyl.1⟩,
            ⟨hcyl.2.1.le, hcyl.2.2.le⟩⟩
        have hη0 : η (y, τ) = 0 := hη_supp (y, τ) hnot_cyl
        have hvy : v (y, τ) = u (y, τ) := by
          simp [v, hη0]
        rw [hvy]
        exact (hu_le_A y hyΩ τ).trans hv_max_ge
      · have hu_y : u (y, τ) ≤ 0 := h_ext y hyΩ τ
        have hη_y : ε * η (y, τ) ≤ ε :=
          mul_le_of_le_one_right hε_nn (hη_Icc (y, τ)).2
        have hv_y : v (y, τ) ≤ ε := by
          simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        exact hv_y.trans (by linarith : ε ≤ v (xb, tb))
  have hub_pos : 0 < u (xb, tb) := by
    have hηb : ε * η (xb, tb) ≤ ε :=
      mul_le_of_le_one_right hε_nn (hη_Icc (xb, tb)).2
    have hvb : v (xb, tb) = u (xb, tb) + ε * η (xb, tb) := by simp [v]
    linarith
  have hxb_Ω : xb ∈ Ω := by
    by_contra hnot
    linarith [h_ext xb hnot tb]
  have hpde_u : FractionalHeat.masterOperator s u (xb, tb) ≤ 0 :=
    h_pde xb hxb_Ω tb hub_pos
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := by
    rw [hη_eq_comp]
    refine (contDiff_canonicalCutoff n).comp ?_
    exact ((contDiff_fst.sub contDiff_const).const_smul r⁻¹).prodMk
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  have hη_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.univ) η :=
    (ParabolicHolder.IsLocalParabolicHolder.of_contDiff (hs₀.trans hα) hη_smooth).mono_isOpen
      (hΩ_open.prod isOpen_univ) (subset_univ _)
  have hη_cpt : HasCompactSupport η := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall x₀ r).prod (isCompact_Icc (a := t₀ - r ^ 2) (b := t₀ + r ^ 2)))
      fun p hp ↦ ?_
    have hp_cyl : p ∈ parabolicCyl x₀ t₀ r := by
      by_contra hnot
      exact (Function.mem_support.mp hp) (hη_supp p hnot)
    rw [mem_parabolicCyl] at hp_cyl
    exact ⟨Metric.ball_subset_closedBall hp_cyl.1, ⟨hp_cyl.2.1.le, hp_cyl.2.2.le⟩⟩
  have hη_slow : FractionalHeat.MemSlowlyIncreasing s η :=
    FractionalHeat.MemSlowlyIncreasing.of_hasCompactSupport hη_smooth.continuous hη_cpt
  have hv_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.univ) v :=
    hu_loc.add (hη_loc.smul ε)
  have hv_slow : FractionalHeat.MemSlowlyIncreasing s v :=
    hu_slow.add (hη_slow.smul ε)
  have hpde_v : FractionalHeat.masterOperator s v (xb, tb) ≤
      ε * (canonicalCutoffBound n s / r ^ (2 * s)) := by
    rw [show v = u + ε • η from rfl,
      FractionalHeat.masterOperator_add hs₀ hs₁ hα hu_loc hu_slow (hη_loc.smul ε)
        (hη_slow.smul ε) ⟨hxb_Ω, trivial⟩,
      FractionalHeat.masterOperator_smul]
    have hη_op : FractionalHeat.masterOperator s η (xb, tb) ≤
        canonicalCutoffBound n s / r ^ (2 * s) :=
      (abs_le.mp (abs_masterOperator_canonicalRescaleCutoff_le n hs₀ hs₁ x₀ t₀ hr_pos
        (xb, tb))).2
    have hmul : ε * FractionalHeat.masterOperator s η (xb, tb) ≤
        ε * (canonicalCutoffBound n s / r ^ (2 * s)) :=
      mul_le_mul_of_nonneg_left hη_op hε_nn
    linarith
  have hwai := weighted_average_inequality hs₀ hs₁ hα hv_loc hv_slow
    (U := Ω ×ˢ Set.univ) ⟨hxb_Ω, trivial⟩ (fun y τ _ ↦ hv_max_global y τ)
    (r := 2 * r) (by positivity)
  have hr2_pos : 0 < (2 * r) ^ (2 * s) := Real.rpow_pos_of_pos (by positivity) _
  have hterm1_le :
      (C₀ / FractionalHeat.masterConst n s) * (2 * r) ^ (2 * s) *
        FractionalHeat.masterOperator s v (xb, tb) ≤ C_op * ε := by
    have hcoef_nn : 0 ≤ (C₀ / FractionalHeat.masterConst n s) * (2 * r) ^ (2 * s) :=
      mul_nonneg (div_nonneg hC₀_pos.le hCns_pos.le) hr2_pos.le
    have hpow_div : (2 * r) ^ (2 * s) / r ^ (2 * s) = (2 : ℝ) ^ (2 * s) := by
      rw [Real.mul_rpow zero_le_two hr_pos.le, mul_div_cancel_right₀ _
        (Real.rpow_pos_of_pos hr_pos _).ne']
    calc
      (C₀ / FractionalHeat.masterConst n s) * (2 * r) ^ (2 * s) *
          FractionalHeat.masterOperator s v (xb, tb)
        ≤ (C₀ / FractionalHeat.masterConst n s) * (2 * r) ^ (2 * s) *
            (ε * (canonicalCutoffBound n s / r ^ (2 * s))) :=
          mul_le_mul_of_nonneg_left hpde_v hcoef_nn
      _ = (C₀ / FractionalHeat.masterConst n s) * ((2 * r) ^ (2 * s) / r ^ (2 * s)) *
            canonicalCutoffBound n s * ε := by ring
      _ = C_op * ε := by rw [hpow_div]
  have hunit := weighted_average_measure_eq_one hs₀ xb tb (r := 2 * r) (by positivity)
  let I_cone : ℝ := ∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
    Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) / (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)
  let I_v : ℝ := ∫ τ in Set.Iio (tb - (2 * r) ^ 2), ∫ y in (Metric.ball xb (2 * r))ᶜ,
    v (y, τ) * Real.exp (-‖xb - y‖ ^ 2 / (4 * (tb - τ))) /
      (tb - τ) ^ ((n : ℝ) / 2 + 1 + s)
  have hxb_r : ‖xb - x₀‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxb_K.1.2
  have hv_nonpos_ext : ∀ y ∈ (Metric.ball xb (2 * r))ᶜ ∩ Ωᶜ, ∀ τ : ℝ, v (y, τ) ≤ 0 := by
    intro y hy τ
    have hy_out : y ∉ Metric.ball x₀ r := by
      intro hmem
      have hyx0 : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
      have htri : ‖y - xb‖ ≤ ‖y - x₀‖ + ‖xb - x₀‖ := by
        calc
          ‖y - xb‖ = ‖(y - x₀) - (xb - x₀)‖ := by abel_nf
          _ ≤ ‖y - x₀‖ + ‖xb - x₀‖ := norm_sub_le _ _
      have hyxb : 2 * r ≤ ‖xb - y‖ := by
        have hnot : y ∉ Metric.ball xb (2 * r) := hy.1
        rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hnot
        exact hnot
      rw [norm_sub_rev] at hyxb
      linarith
    have hnot_cyl : (y, τ) ∉ parabolicCyl x₀ t₀ r := fun hcyl ↦ by
      rw [mem_parabolicCyl] at hcyl
      exact hy_out hcyl.1
    have hη0 : η (y, τ) = 0 := hη_supp (y, τ) hnot_cyl
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hη0, mul_zero, add_zero]
    exact h_ext y hy.2 τ
  have hr_lt_R : r < R := by linarith [three_mul_rScale_lt hR_pos (n := n)]
  have hlow_gap : c_low * A ≤ C₀ * (2 * r) ^ (2 * s) * ((A + ε) * I_cone - I_v) := by
    simpa [c_low, C₀, I_cone, I_v, r] using
      exteriorCone_annular_gap_lower hs₀ hΩ_open hA_pos hε_nn hR_pos hr_pos hr_eq hr_lt_R rfl
        hv_slow hv_le_add hxb_r (hR₀ R hR_ge) hv_nonpos_ext
  have hterm2_le : C₀ * (2 * r) ^ (2 * s) * I_v ≤ A + ε - c_low * A := by
    have hsplit :
        C₀ * (2 * r) ^ (2 * s) * I_v =
          (A + ε) * (C₀ * (2 * r) ^ (2 * s) * I_cone) -
            C₀ * (2 * r) ^ (2 * s) * ((A + ε) * I_cone - I_v) := by
      ring
    have hunit' : C₀ * (2 * r) ^ (2 * s) * I_cone = 1 := hunit
    rw [hunit', mul_one] at hsplit
    linarith
  have hv_le_rhs : v (xb, tb) ≤ A + (C_op + 1) * ε - c_low * A := by
    have h1 : v (xb, tb) ≤
        (C₀ / FractionalHeat.masterConst n s) * (2 * r) ^ (2 * s) *
          FractionalHeat.masterOperator s v (xb, tb) +
        C₀ * (2 * r) ^ (2 * s) * I_v := hwai
    linarith
  linarith

/-! ### 2. Strict Monotonicity on the Upper Half-Space (Corollary 1.5) -/

/-- **Corollary 1.5 (sliding difference form)**: let `0 < s < 1` and `s < α`, and let `u` be
bounded on `ℝ^n × ℝ`, locally parabolically Hölder of order `α` on `upperHalfSpace n ×ˢ univ`,
and continuous up to the boundary `closure (upperHalfSpace n) ×ˢ univ`. If `u > 0` on
`upperHalfSpace n × ℝ`, `u = 0` outside `upperHalfSpace n × ℝ`, and
`(∂_t - Δ)^s u(x, t) = f t (u (x, t))` on `upperHalfSpace n × ℝ` for a nonlinearity `f t`
that is antitone in its second argument for each fixed `t ∈ ℝ`, then `vertSlideDiff u lam (x, t)
< 0` for every `lam > 0`, `x ∈ upperHalfSpace n`, and `t ∈ ℝ`. -/
theorem vertSlideDiff_neg_upperHalfSpace {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α (upperHalfSpace n ×ˢ Set.univ) u)
    (hu_cont : ContinuousOn u (closure (upperHalfSpace n) ×ˢ Set.univ))
    (hu_bdd : BddAbove (u '' (upperHalfSpace n ×ˢ Set.univ)))
    {f : ℝ → ℝ → ℝ} (hf_anti : ∀ t : ℝ, Antitone (f t))
    (h_pde : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ,
      FractionalHeat.masterOperator s u (x, t) = f t (u (x, t)))
    (h_pos : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ, 0 < u (x, t))
    (h_ext : ∀ x ∈ (upperHalfSpace n)ᶜ, ∀ t : ℝ, u (x, t) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ x ∈ upperHalfSpace n, ∀ t : ℝ, vertSlideDiff u lam (x, t) < 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let K₁ : Set (E × ℝ) := closure (upperHalfSpace n) ×ˢ Set.univ
  let K₂ : Set (E × ℝ) := (upperHalfSpace n)ᶜ ×ˢ Set.univ
  have hK₁_closed : IsClosed K₁ := isClosed_closure.prod isClosed_univ
  have hK₂_closed : IsClosed K₂ := (isOpen_upperHalfSpace n).isClosed_compl.prod isClosed_univ
  have hK₂_cont : ContinuousOn u K₂ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun q hq ↦ h_ext q.1 hq.1 q.2
  have huniv : K₁ ∪ K₂ = Set.univ := by
    ext ⟨y, τ⟩
    simp only [K₁, K₂, mem_union, mem_prod, mem_univ, and_true, mem_compl_iff, iff_true]
    by_cases hy : y ∈ upperHalfSpace n
    · exact Or.inl (subset_closure hy)
    · exact Or.inr hy
  have hu_glob_cont : Continuous u := by
    rw [← continuousOn_univ, ← huniv]
    exact hu_cont.union_of_isClosed hK₂_cont hK₁_closed hK₂_closed
  let M : ℝ := max (sSup (u '' (upperHalfSpace n ×ˢ Set.univ))) 1
  have hu_nn : ∀ p : E × ℝ, 0 ≤ u p := fun ⟨y, τ⟩ ↦ by
    by_cases hy : y ∈ upperHalfSpace n
    · exact (h_pos y hy τ).le
    · exact (h_ext y hy τ).symm.le
  have hu_abs_bdd : ∀ p : E × ℝ, |u p| ≤ M := fun ⟨y, τ⟩ ↦ by
    rw [abs_of_nonneg (hu_nn (y, τ))]
    by_cases hy : y ∈ upperHalfSpace n
    · exact (le_csSup hu_bdd ⟨(y, τ), ⟨hy, trivial⟩, rfl⟩).trans (le_max_left _ 1)
    · rw [h_ext y hy τ]
      exact zero_le_one.trans (le_max_right _ 1)
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀ hu_glob_cont.aestronglyMeasurable
      (M := M) hu_abs_bdd
  let w : E × ℝ → ℝ := vertSlideDiff u lam
  have hmaps : ∀ p ∈ upperHalfSpace n ×ˢ (Set.univ : Set ℝ),
      (p.1 + lam • basisLast n, p.2) ∈ upperHalfSpace n ×ˢ (Set.univ : Set ℝ) := by
    rintro ⟨y, τ⟩ ⟨hy, _⟩
    refine ⟨?_, trivial⟩
    rw [mem_upperHalfSpace] at hy ⊢
    simp only [lastCoord_add, lastCoord_smul, lastCoord_basisLast, mul_one]
    linarith
  have hw_loc : ParabolicHolder.IsLocalParabolicHolder α (upperHalfSpace n ×ˢ Set.univ) w := by
    dsimp only [w]
    rw [vertSlideDiff_eq_slideDiff]
    exact isLocalParabolicHolder_slideDiff_of_mapsTo (basisLast n) lam hmaps hu_loc
  have hw_slow : FractionalHeat.MemSlowlyIncreasing s w := by
    dsimp only [w]
    rw [vertSlideDiff_eq_slideDiff]
    exact memSlowlyIncreasing_slideDiff hs₀ (basisLast n) lam hu_slow
  have hw_cont : Continuous w := by
    have heq : w = fun p : E × ℝ ↦ u p - u (p.1 + lam • basisLast n, p.2) := by
      ext p; simp [w]
    rw [heq]
    exact hu_glob_cont.sub
      (hu_glob_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
  have hw_usc : UpperSemicontinuousOn w (closure (upperHalfSpace n) ×ˢ Set.univ) :=
    hw_cont.continuousOn.upperSemicontinuousOn
  have hw_bdd : BddAbove (w '' (upperHalfSpace n ×ˢ Set.univ)) := by
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    simp only [w, vertSlideDiff_apply]
    have h1 := (abs_le.mp (hu_abs_bdd p)).2
    have h2 := (abs_le.mp (hu_abs_bdd (p.1 + lam • basisLast n, p.2))).1
    linarith
  have hu_slide_loc :
      ParabolicHolder.IsLocalParabolicHolder α (upperHalfSpace n ×ˢ Set.univ)
        (slideFun u (basisLast n) lam) :=
    (isLocalParabolicHolder_slideFun (basisLast n) lam hu_loc).mono_isOpen
      ((isOpen_upperHalfSpace n).prod isOpen_univ) (fun _ hp ↦ hmaps _ hp)
  have hw_eq_sub : w = u - slideFun u (basisLast n) lam := by
    ext p
    simp [w]
  have hw_op : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ,
      FractionalHeat.masterOperator s w (x, t) =
        f t (u (x, t)) - f t (u (x + lam • basisLast n, t)) := by
    intro x hx t
    rw [hw_eq_sub,
      FractionalHeat.masterOperator_sub hs₀ hs₁ hα hu_loc hu_slow hu_slide_loc
        (memSlowlyIncreasing_slideFun hs₀ (basisLast n) lam hu_slow) ⟨hx, trivial⟩,
      masterOperator_slideFun, h_pde x hx t,
      h_pde (x + lam • basisLast n) (hmaps (x, t) ⟨hx, trivial⟩).1 t]
  have h_pde_w : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ, 0 < w (x, t) →
      FractionalHeat.masterOperator s w (x, t) ≤ 0 := by
    intro x hx t hw_pos
    rw [hw_op x hx t]
    have hlt : u (x + lam • basisLast n, t) ≤ u (x, t) := by
      simp only [w, vertSlideDiff_apply] at hw_pos
      linarith
    linarith [hf_anti t hlt]
  have h_ext_w : ∀ x ∈ (upperHalfSpace n)ᶜ, ∀ t : ℝ, w (x, t) ≤ 0 := by
    intro x hx t
    simp only [w, vertSlideDiff_apply, h_ext x hx t, zero_sub, neg_nonpos]
    exact hu_nn (x + lam • basisLast n, t)
  have hw_le_in : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ, w (x, t) ≤ 0 :=
    maximum_principle_unbounded_domain hs₀ hs₁ hα (isOpen_upperHalfSpace n)
      (hasUniformExteriorDensity_upperHalfSpace n) hw_loc hw_slow hw_usc hw_bdd h_pde_w h_ext_w
  have hw_le_glob : ∀ y : E, ∀ τ : ℝ, w (y, τ) ≤ 0 := fun y τ ↦ by
    by_cases hy : y ∈ upperHalfSpace n
    · exact hw_le_in y hy τ
    · exact h_ext_w y hy τ
  intro x hx t
  refine lt_of_le_of_ne (hw_le_in x hx t) ?_
  intro hw_zero
  have hu_eq : u (x, t) = u (x + lam • basisLast n, t) := by
    simp only [vertSlideDiff_apply] at hw_zero
    linarith
  have hmax : ∀ y : E, ∀ τ < t, w (y, τ) ≤ w (x, t) := fun y τ _ ↦ by
    have hwx : w (x, t) = 0 := hw_zero
    rw [hwx]
    exact hw_le_glob y τ
  have hop_nn : 0 ≤ FractionalHeat.masterOperator s w (x, t) :=
    FractionalHeat.masterOperator_nonneg_of_past_max s hmax
  have hop_zero : FractionalHeat.masterOperator s w (x, t) = 0 := by
    rw [hw_op x hx t, hu_eq, sub_self]
  let V : Set (E × ℝ) := Set.univ ×ˢ Set.Iio t
  have heq_past := FractionalHeat.eq_on_past_of_masterOperator_eq_zero hs₀ hs₁ hα hw_loc hw_slow
    (⟨hx, trivial⟩ : (x, t) ∈ upperHalfSpace n ×ˢ Set.univ) hmax hop_zero
    (V := V) Subset.rfl (isOpen_univ.prod isOpen_Iio) hw_cont.continuousOn
  let q : E × ℝ := (splitCoords (initCoords x) (-lam / 2), t - 1)
  have hq_V : q ∈ V := ⟨trivial, show q.2 < t by simp [q]⟩
  have hq_eq : w q = 0 := (heq_past q hq_V).trans hw_zero
  have hq1_out : q.1 ∈ (upperHalfSpace n)ᶜ := by
    rw [mem_compl_iff, mem_upperHalfSpace, lastCoord_splitCoords]
    linarith
  have hq1_shift_in : q.1 + lam • basisLast n ∈ upperHalfSpace n := by
    rw [mem_upperHalfSpace, lastCoord_add, lastCoord_splitCoords, lastCoord_smul,
      lastCoord_basisLast, mul_one]
    linarith
  have hq_neg : w q < 0 := by
    have huq0 : u q = 0 := h_ext q.1 hq1_out q.2
    simp only [w, vertSlideDiff_apply, huq0, zero_sub, neg_lt_zero]
    exact h_pos (q.1 + lam • basisLast n) hq1_shift_in q.2
  linarith

/-- **Corollary 1.5 (strict vertical monotonicity on `ℝ^n_+ × ℝ`)**: under the hypotheses of
`vertSlideDiff_neg_upperHalfSpace`, for every fixed `x' ∈ ℝ^{n-1}` and `t ∈ ℝ`, the map
`x_n ↦ u(x', x_n, t)` is strictly increasing on `(0, +∞)`. -/
theorem monotonicity_upperHalfSpace {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α (upperHalfSpace n ×ˢ Set.univ) u)
    (hu_cont : ContinuousOn u (closure (upperHalfSpace n) ×ˢ Set.univ))
    (hu_bdd : BddAbove (u '' (upperHalfSpace n ×ˢ Set.univ)))
    {f : ℝ → ℝ → ℝ} (hf_anti : ∀ t : ℝ, Antitone (f t))
    (h_pde : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ,
      FractionalHeat.masterOperator s u (x, t) = f t (u (x, t)))
    (h_pos : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ, 0 < u (x, t))
    (h_ext : ∀ x ∈ (upperHalfSpace n)ᶜ, ∀ t : ℝ, u (x, t) = 0)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    StrictMonoOn (fun xn : ℝ ↦ u (splitCoords x' xn, t)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hneg := vertSlideDiff_neg_upperHalfSpace hs₀ hs₁ hα hu_loc hu_cont hu_bdd hf_anti
    h_pde h_pos h_ext (sub_pos.mpr hab) (splitCoords x' a)
    (by rw [mem_upperHalfSpace, lastCoord_splitCoords]; exact ha) t
  have hshift : splitCoords x' a + (b - a) • basisLast n = splitCoords x' b := by
    rw [← shiftLast_apply, shiftLast_splitCoords]
    ring_nf
  simp only [vertSlideDiff_apply, hshift, sub_neg] at hneg
  exact hneg

end

end Papers.arxiv_2304_07888
