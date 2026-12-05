module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.VarianceEstimates
public import Papers.arxiv_2304_08674.TypicalLowerBound
public import Papers.arxiv_2304_08674.CuspidalWeights

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# Integer Density Results for the Hasse-Exceptional Set (Theorem 1.1 and Remark 1.3)

Formalization of the integer-value parts of Theorem 1.1 and Remark 1.3 (H1 and H2) from
Sections 1 and 4 of Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*
(`arXiv:2304.08674v1`, `main.tex`), proved under standard Lean
axioms. For Theorem 1.1 (Part 2) and Remark 1.3 (H2), the cuspidal scale parameter is set to
$R = X^{\delta' / (100 k')}$ to match the sharp Sobolev bound $\|\nu^\star\|_{k', \infty}
\ll_{k'} R^{2 k'}$ proved in `CuspidalWeights`.

## Main declarations

- `Papers.arxiv_2304_08674.hasseExceptionalSet_density_zero`
- `Papers.arxiv_2304_08674.exists_pos_card_hasseExceptionalSet_le`
- `Papers.arxiv_2304_08674.exists_tendsto_card_bounded_solutions_ge_of_soft`
- `Papers.arxiv_2304_08674.card_solutions_ge_mul_log_almost_every_int`

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  - `\label{THM:main-result-on-integer-values}` (`main.tex:314--320, 2010--2065`):
    `hasseExceptionalSet_density_zero`, `exists_pos_card_hasseExceptionalSet_le`.
  - Remark 1.3, H1 (`main.tex:371--375`): `exists_tendsto_card_bounded_solutions_ge_of_soft`.
  - Remark 1.3, H2 (`main.tex:376`): `card_solutions_ge_mul_log_almost_every_int`.

## Formalization Notes

None.
-/

public section

open Diophantine Filter Finset Function
open scoped ContDiff Topology

namespace Papers.arxiv_2304_08674

attribute [local instance] Classical.propDecidable

/-! ### 1. Cuspidal Weight Setup, Real-Density Bridge, and Variance Markov Inequality -/

private noncomputable def nuStar (R : ℝ) : (Fin 3 → ℝ) → ℝ :=
  cuspidalWeight stdCuspidalW0 stdCuspidalW2 R

private lemma nuStar_regularity (R : ℝ) :
    ContDiff ℝ ∞ (nuStar R) ∧ HasCompactSupport (nuStar R) ∧
      IsVeryCleanWeight (nuStar R) ∧ IsPermSymmetricWeight (nuStar R) :=
  ⟨contDiff_cuspidalWeight contDiff_stdCuspidalW0 contDiff_stdCuspidalW2
      hasCompactSupport_stdCuspidalW2 tsupport_stdCuspidalW2_subset_Ioi R,
    hasCompactSupport_cuspidalWeight stdCuspidalW0 hasCompactSupport_stdCuspidalW2
      tsupport_stdCuspidalW2_subset_Ioi R,
    isVeryCleanWeight_cuspidalWeight stdCuspidalW0 hasCompactSupport_stdCuspidalW2
      tsupport_stdCuspidalW2_subset_Ioi R,
    isPermSymmetricWeight_cuspidalWeight stdCuspidalW0 stdCuspidalW2 R⟩

private lemma isAnnularSupportBound_nuStar (R : ℝ) :
    IsAnnularSupportBound (nuStar R) (annularSupportBound (nuStar R)) :=
  isAnnularSupportBound_annularSupportBound (nuStar_regularity R).2.1
    (nuStar_regularity R).2.2.1.zero_notMem_tsupport

private lemma exists_nuStar_constants :
    ∃ c_lb C_l2 C_inf : ℝ, ∃ C_B : ℕ, 0 < c_lb ∧ 0 ≤ C_l2 ∧ 0 < C_inf ∧ 1 ≤ C_B ∧
      (∀ {R : ℝ}, 2 ≤ R → ∀ {X : ℝ}, 0 < X → ∀ {a : ℝ}, |a| ≤ X ^ 3 →
        c_lb * Real.log R ≤ fiberRealDensity a (nuStar R) X) ∧
      (∀ {R : ℝ}, 2 ≤ R → l2NormSq (nuStar R) ≤ C_l2 * Real.log R) ∧
      (∀ {R : ℝ}, 2 ≤ R → ∀ y : Fin 3 → ℝ, nuStar R y ≤ C_inf) ∧
      (∀ {R : ℝ}, 2 ≤ R → annularSupportBound (nuStar R) ≤ C_B * Nat.ceil R) := by
  obtain ⟨c_lb, hc_lb, hfib⟩ := exists_mul_log_le_fiberRealDensity_cuspidalWeight
    contDiff_stdCuspidalW0.continuous (fun _ ↦ stdCuspidalW0_ge_one)
    contDiff_stdCuspidalW2.continuous hasCompactSupport_stdCuspidalW2 stdCuspidalW2_nonneg
    (fun _ ↦ stdCuspidalW2_ge_one) tsupport_stdCuspidalW2_subset_Ioi
  obtain ⟨C_l2, hC_l2, hl2⟩ := exists_l2NormSq_cuspidalWeight_le
    contDiff_stdCuspidalW0.continuous hasCompactSupport_stdCuspidalW0
    contDiff_stdCuspidalW2.continuous hasCompactSupport_stdCuspidalW2
    tsupport_stdCuspidalW2_subset_Ioi
  obtain ⟨C₀, _, hC₀⟩ := exists_sobolevSupNorm_zero_cuspidalWeight_le
    contDiff_stdCuspidalW0.continuous hasCompactSupport_stdCuspidalW0
    contDiff_stdCuspidalW2.continuous hasCompactSupport_stdCuspidalW2
    tsupport_stdCuspidalW2_subset_Ioi
  obtain ⟨C_B, hC_B, hB⟩ := exists_annularSupportBound_cuspidalWeight_le stdCuspidalW0
    hasCompactSupport_stdCuspidalW2 tsupport_stdCuspidalW2_subset_Ioi
  exact ⟨c_lb, C_l2, max C₀ 1, C_B, hc_lb, hC_l2, by positivity, hC_B, hfib, hl2,
    fun hR y ↦ (le_abs_self _).trans ((abs_apply_le_sobolevSupNorm_zero
      (nuStar_regularity _).1.continuous (nuStar_regularity _).2.1 y).trans
      ((hC₀ hR).trans (le_max_left _ _))), hB⟩

private lemma repCountWeighted_eq_zero_of_hasseExceptionalSet {a : ℤ}
    (ha : a ∈ hasseExceptionalSet) (R X : ℝ) : repCountWeighted a (nuStar R) X = 0 := by
  obtain ⟨_, hno⟩ := mem_hasseExceptionalSet_iff.mp ha
  rw [repCountWeighted_def]
  exact (tsum_congr fun y ↦ ite_eq_right_iff.mpr fun hya ↦ (hno ⟨y, hya⟩).elim).trans tsum_zero

private lemma filter_hasseExceptionalSet_subset (A : ℕ) {R X t : ℝ} (ht : 0 < t) :
    (Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet) ⊆
      (Finset.Icc (-(A : ℤ)) A).filter fun a ↦
        ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧ repCountWeighted a (nuStar R) X < t := fun a ha ↦ by
  obtain ⟨ha_icc, ha_exc⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha_icc, (mem_hasseExceptionalSet_iff.mp ha_exc).1, by
    rwa [repCountWeighted_eq_zero_of_hasseExceptionalSet ha_exc]⟩

private lemma repCountWeighted_le_card_box_mul {a : ℤ} {R : ℝ} (hR : 2 ≤ R) {X : ℕ}
    (hX : 1 ≤ X) {C_inf : ℝ} (hInf : ∀ {R' : ℝ}, 2 ≤ R' → ∀ y, nuStar R' y ≤ C_inf) :
    let B := annularSupportBound (nuStar R)
    let Box := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-((B * X : ℕ) : ℤ)) (B * X : ℕ)
    repCountWeighted a (nuStar R) (X : ℝ) ≤
      ((Box.filter fun y ↦ sumThreeCubes y = a).card : ℝ) * C_inf := by
  intro B Box
  rw [repCountWeighted_eq_sum_Icc_of_isAnnularSupportBound a (isAnnularSupportBound_nuStar R)
    (by exact_mod_cast hX) (M := ((B * X : ℕ) : ℤ)) (by push_cast; exact le_rfl),
    ← Finset.sum_filter]
  exact (Finset.sum_le_sum fun _ _ ↦ hInf hR _).trans (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma sum_variance_le_approxVariance (ν : (Fin 3 → ℝ) → ℝ) {B : ℕ}
    (hB : IsAnnularSupportBound ν B) {X K : ℕ} (hX : 1 ≤ X) (S : Finset ℤ) :
    ∑ a ∈ S, (repCountWeighted a ν (X : ℝ) -
      truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 ≤
      approxVariance ν X K 1 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set M : ℕ := Nat.ceil (3 * ((B : ℝ) * (X : ℝ)) ^ 3)
  have hsupp : ∀ a : ℤ, a ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) →
      (repCountWeighted a ν (X : ℝ) -
        truncatedSingularSeries a K * fiberRealDensity (a : ℝ) ν (X : ℝ)) ^ 2 = 0 := fun a ha ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
    have hgt_int : (M : ℤ) < |a| := by
      rcases ha with h | h <;> [rw [abs_of_neg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega
    have hgt : 3 * ((B : ℝ) * (X : ℝ)) ^ 3 < |(a : ℝ)| :=
      (Nat.le_ceil _).trans_lt (show (M : ℝ) < |(a : ℝ)| by exact_mod_cast hgt_int)
    have hf : fiberRealDensity (a : ℝ) ν (X : ℝ) = 0 :=
      fiberRealDensity_eq_zero_of_abs_gt hB hXpos (by
        rw [abs_div, abs_of_pos (pow_pos hXpos 3), lt_div_iff₀ (pow_pos hXpos 3)]
        linarith [show 3 * (B : ℝ) ^ 3 * (X : ℝ) ^ 3 = 3 * ((B : ℝ) * (X : ℝ)) ^ 3 by ring])
    simp [repCountWeighted_eq_zero_of_abs_gt hB hXpos hgt, hf]
  rw [approxVariance_one]
  exact (summable_of_ne_finset_zero hsupp).sum_le_tsum S (fun _ _ ↦ sq_nonneg _)

private lemma ceil_cbrt_bounds {A : ℕ} (hA : 1 ≤ A) :
    let X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
    1 ≤ X ∧ (A : ℝ) ≤ (X : ℝ) ^ 3 ∧ (X : ℝ) ^ 3 ≤ 8 * (A : ℝ) ∧
      (X : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) := by
  dsimp only; set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  have hcbrt3 : ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (A : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg A)]; norm_num
  have h1 : (1 : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast hA) (by norm_num)
  have hX_le : (X : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) := by
    linarith [Nat.ceil_lt_add_one (a := (A : ℝ) ^ ((1 : ℝ) / 3)) (by positivity)]
  exact ⟨Nat.ceil_pos.mpr (by positivity),
    hcbrt3 ▸ pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 3,
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le 3).trans_eq (by rw [mul_pow, hcbrt3]; norm_num),
    hX_le⟩

private lemma card_small_repCount_div_le {A K : ℕ} (hA : 1 ≤ A) {R η c_lb : ℝ}
    (hR : 2 ≤ R) (hη : 0 < η) (hc_lb : 0 < c_lb)
    (hfib : ∀ {a : ℝ}, |a| ≤ (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ 3 →
      c_lb * Real.log R ≤
        fiberRealDensity a (nuStar R) (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)))) :
    let X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
    (((Finset.Icc (-(A : ℤ)) A).filter fun a ↦
        ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
          repCountWeighted a (nuStar R) (X : ℝ) < (c_lb / 2) * η * Real.log R).card : ℝ) /
        (A : ℝ) ≤
      (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) / (A : ℝ) +
        (32 / (c_lb ^ 2 * η ^ 2 * Real.log R ^ 2)) *
          (((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1) := by
  dsimp only; set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  obtain ⟨hX1, hX_lb, hX_ub, _⟩ := ceil_cbrt_bounds hA
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  set T : ℝ := (c_lb / 2) * η * Real.log R
  have hT : 0 < T := by positivity
  set E_bad := (Finset.Icc (-(A : ℤ)) A).filter fun a ↦
    ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧ repCountWeighted a (nuStar R) (X : ℝ) < T
  set E_small := (Finset.Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)
  set E_var := E_bad.filter (· ∉ smallSingularSeriesSet K η)
  have hsub : E_bad ⊆ E_small ∪ E_var := fun a ha ↦ by
    by_cases hs : a ∈ smallSingularSeriesSet K η
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hs⟩)
  have hvar_bd : (E_var.card : ℝ) * T ^ 2 ≤ approxVariance (nuStar R) X K 1 := by
    rw [show (E_var.card : ℝ) * T ^ 2 = ∑ _a ∈ E_var, T ^ 2 by rw [Finset.sum_const, nsmul_eq_mul]]
    refine (Finset.sum_le_sum fun a ha ↦ ?_).trans
      (sum_variance_le_approxVariance (nuStar R) (isAnnularSupportBound_nuStar R) hX1 E_var)
    obtain ⟨ha_bad, ha_nots⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha_icc, hmod, hN_lt⟩ := Finset.mem_filter.mp ha_bad
    have h1 := Finset.mem_Icc.mp ha_icc
    have hσ := hfib (a := (a : ℝ))
      ((abs_le.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩).trans hX_lb)
    have hs_gt : η < |truncatedSingularSeries a K| := by
      by_contra! hle; exact ha_nots (mem_smallSingularSeriesSet_iff.mpr ⟨hmod, hle⟩)
    have hN_nn : 0 ≤ repCountWeighted a (nuStar R) (X : ℝ) := by
      rw [repCountWeighted_def]; exact tsum_nonneg fun y ↦ by
        split_ifs
        exacts [cuspidalWeight_nonneg stdCuspidalW0_nonneg stdCuspidalW2_nonneg R _, le_rfl]
    have hdiff : T ≤ |repCountWeighted a (nuStar R) (X : ℝ) -
        truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ)| := by
      rcases lt_abs.mp hs_gt with hs1 | hs2
      · have hprod : c_lb * η * Real.log R ≤
            truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ) :=
          (by ring : c_lb * η * Real.log R = η * (c_lb * Real.log R)).le.trans
            (mul_le_mul hs1.le hσ (by positivity) (by linarith))
        exact (by dsimp only [T] at hN_lt ⊢; linarith :
            T ≤ truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ) -
              repCountWeighted a (nuStar R) (X : ℝ)).trans
          (by rw [abs_sub_comm]; exact le_abs_self _)
      · have hprod : c_lb * η * Real.log R ≤
            -(truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ)) :=
          (by ring : c_lb * η * Real.log R = η * (c_lb * Real.log R)).le.trans
            ((mul_le_mul hs2.le hσ (by positivity) (by linarith)).trans_eq (by ring))
        exact (by dsimp only [T] at hN_lt ⊢; linarith :
            T ≤ repCountWeighted a (nuStar R) (X : ℝ) -
              truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ)).trans
          (le_abs_self _)
    simpa only [sq_abs] using pow_le_pow_left₀ hT.le hdiff 2
  have hvar_div : (E_var.card : ℝ) / (A : ℝ) ≤
      (32 / (c_lb ^ 2 * η ^ 2 * Real.log R ^ 2)) *
        (((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1) := by
    have hvar_nn : 0 ≤ ((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1 := by
      rw [approxVariance_one]; exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
    have h1 : (E_var.card : ℝ) / (A : ℝ) ≤ ((X : ℝ) ^ 3 / (A : ℝ)) * (T ^ 2)⁻¹ *
        (((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1) := by
      have h2 := (div_le_div_iff_of_pos_right hApos).mpr ((le_div_iff₀ (pow_pos hT 2)).mpr hvar_bd)
      rw [div_div] at h2
      exact h2.trans_eq (by have := hXpos.ne'; have := hApos.ne'; have := hT.ne'; field_simp)
    have hXA : (X : ℝ) ^ 3 / (A : ℝ) ≤ 8 := (div_le_iff₀ hApos).mpr hX_ub
    exact h1.trans ((by gcongr : _ ≤ (8 * (T ^ 2)⁻¹) * _).trans_eq
      (by dsimp only [T]; field_simp; ring))
  have hcard : (E_bad.card : ℝ) / (A : ℝ) ≤
      (E_small.card : ℝ) / (A : ℝ) + (E_var.card : ℝ) / (A : ℝ) := by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hApos.le
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

/-! ### 2. Elementary Logarithm, Power, and Floor-Power Asymptotic Helpers -/

private lemma tendsto_const_mul_zero {α : Type*} {l : Filter α} {f : α → ℝ} (c : ℝ)
    (hf : Tendsto f l (nhds 0)) : Tendsto (fun x ↦ c * f x) l (nhds 0) := by
  simpa only [mul_zero] using tendsto_const_nhds.mul hf

private lemma tendsto_rpow_natCast_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun A : ℕ ↦ (A : ℝ) ^ α) atTop atTop :=
  (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop

private lemma tendsto_ceil_cbrt_nat_atTop :
    Tendsto (fun A : ℕ ↦ Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N ^ 3, fun A hA ↦ by
    have hN : (N : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (N : ℝ) = ((N : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hA) (by norm_num)
    exact_mod_cast hN.trans (Nat.le_ceil _)⟩

private lemma tendsto_const_mul_log_pow_rpow_neg (C : ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun A : ℕ ↦ C * (Real.log (A : ℝ)) ^ m * (A : ℝ) ^ (-c)) atTop (nhds 0) := by
  set α : ℝ := c / (2 * max (m : ℝ) 1)
  have hα : 0 < α := by positivity
  have h0 : Tendsto (fun A : ℕ ↦ (Real.log (A : ℝ)) ^ m * (A : ℝ) ^ (-c)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_mul_zero ((α⁻¹) ^ m)
      ((tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop))
    · filter_upwards [eventually_ge_atTop 1] with A hA
      exact mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hA)) m) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with A hA
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hApos : (0 : ℝ) < (A : ℝ) := by linarith
      have hlog : Real.log (A : ℝ) ≤ α⁻¹ * (A : ℝ) ^ α := (le_inv_mul_iff₀ hα).mpr
        ((Real.log_rpow hApos α).symm ▸ (Real.log_le_sub_one_of_pos (by positivity)).trans
          (by linarith))
      have hpow : (Real.log (A : ℝ)) ^ m ≤ (α⁻¹) ^ m * ((A : ℝ) ^ α) ^ m := by
        simpa [mul_pow] using pow_le_pow_left₀ (Real.log_nonneg hA1) hlog m
      have hAm : ((A : ℝ) ^ α) ^ m ≤ (A : ℝ) ^ (c / 2) := by
        rw [← Real.rpow_natCast ((A : ℝ) ^ α) m, ← Real.rpow_mul hApos.le]
        refine Real.rpow_le_rpow_of_exponent_le hA1 ?_
        have hM0 : max (m : ℝ) 1 ≠ 0 := by positivity
        exact (mul_le_mul_of_nonneg_left (le_max_left (m : ℝ) 1) hα.le).trans_eq
          (by dsimp only [α]; field_simp)
      exact (mul_le_mul_of_nonneg_right
        (hpow.trans (mul_le_mul_of_nonneg_left hAm (by positivity))) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hApos]; congr 2; ring)
  exact (tendsto_const_mul_zero C h0).congr fun _ ↦ by ring

private lemma floor_rpow_bounds {A : ℕ} {γ : ℝ} (h2 : 2 ≤ (A : ℝ) ^ γ) :
    let K := Nat.floor ((A : ℝ) ^ γ)
    2 ≤ K ∧ (K : ℝ) ≤ (A : ℝ) ^ γ ∧ (A : ℝ) ^ γ / 2 ≤ (K : ℝ) ∧
      ∀ {c : ℝ}, 0 ≤ c → (K : ℝ) ^ (-c) ≤ 2 ^ c * (A : ℝ) ^ (-(γ * c)) := by
  intro K
  have hK2 : 2 ≤ K := Nat.le_floor (by simpa using h2)
  have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hK_lb : (A : ℝ) ^ γ / 2 ≤ (K : ℝ) := by linarith [Nat.lt_floor_add_one ((A : ℝ) ^ γ)]
  refine ⟨hK2, Nat.floor_le (by positivity), hK_lb, fun {c} hc ↦ ?_⟩
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hK_lb (by linarith)).trans_eq (by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg A),
      div_eq_mul_inv, Real.rpow_neg (by norm_num), inv_inv, mul_comm]; congr 2; ring)

private lemma tendsto_floor_rpow_neg {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    Tendsto (fun A : ℕ ↦ (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-c)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hc).comp <| tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨A₁, hA₁⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_natCast_atTop hγ) (max B 0 + 1)
    exact ⟨A₁, fun A hA ↦ by
      linarith [hA₁ A hA, Nat.lt_floor_add_one ((A : ℝ) ^ γ), le_max_left B 0]⟩

private lemma tendsto_typ_err {α γ : ℝ} (hγ : 0 < γ) (hα : α < γ * 60) (η : ℝ) :
    Tendsto (fun A : ℕ ↦
      (A : ℝ) ^ α * (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(60 : ℝ)) +
      η ^ (-(8 : ℝ)) * (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(32 : ℝ)) +
      (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(1 : ℝ) / 24)) atTop (nhds 0) := by
  have h1 : Tendsto (fun A : ℕ ↦ (A : ℝ) ^ α * (Nat.floor ((A : ℝ) ^ γ) : ℝ) ^ (-(60 : ℝ)))
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_const_mul_zero ((2 : ℝ) ^ (60 : ℝ))
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop))
    filter_upwards [((tendsto_rpow_natCast_atTop hγ).eventually (eventually_ge_atTop 2)).and
      (eventually_ge_atTop 1)] with A ⟨h2, hA1⟩
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have hK := (floor_rpow_bounds h2).2.2.2 (c := (60 : ℝ)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hApos]; congr 2; ring)
  have h2 := tendsto_const_mul_zero (η ^ (-(8 : ℝ)))
    (tendsto_floor_rpow_neg hγ (by norm_num : (0 : ℝ) < 32))
  have h3 := tendsto_floor_rpow_neg hγ (by norm_num : (0 : ℝ) < 1 / 24)
  simpa only [add_zero, neg_div] using (h1.add h2).add h3

private lemma le_log_rpow_neg_of_mul_log_le {x y ε : ℝ} (hx1 : 1 ≤ Real.log x) (hε : 0 < ε)
    (h : y * Real.log x ≤ 1) : y ≤ (Real.log x) ^ (-(1 - ε)) :=
  (by rw [Real.rpow_neg_one, ← one_div]; exact (le_div_iff₀ (by linarith)).mpr h :
    y ≤ (Real.log x) ^ (-(1 : ℝ))).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))

/-! ### 3. Qualitative Density Zero (Theorem 1.1, Part 1) and Remark 1.3 (H1) -/

private lemma exists_fixed_R_small_repCount_density_le
    (hHLH : SixCubesSoftHLHConjecture 1) :
    ∃ c_lb : ℝ, 0 < c_lb ∧ ∃ C_u : ℝ, 0 < C_u ∧
      ∀ {R : ℝ}, 2 ≤ R → ∃ A₀ : ℕ, 1 ≤ A₀ ∧ ∀ {A : ℕ}, A₀ ≤ A →
        let X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
        (((Finset.Icc (-(A : ℤ)) A).filter fun a ↦
            ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
              repCountWeighted a (nuStar R) (X : ℝ) <
                (c_lb / 2) * (Real.log R) ^ ((3 : ℝ) / 4)).card : ℝ) / (A : ℝ) ≤
          C_u * (Real.log R) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨c_lb, C_l2, _, _, hc_lb, hC_l2, _, _, hfib, hl2, _, _⟩ := exists_nuStar_constants
  obtain ⟨C_var, hC_var, hVar⟩ := exists_inv_cube_mul_approxVariance_one_le_of_soft hHLH
  obtain ⟨C_typ, hC_typ, hTyp⟩ :=
    exists_pos_card_smallSingularSeriesSet_le 40 (by decide) (ε := (1 : ℝ) / 6) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_u : ℝ := C_typ * ((Real.log 2) ^ (-(35 : ℝ) / 2) + 1) +
    (32 * C_var * (C_l2 + 2)) / c_lb ^ 2
  refine ⟨c_lb, hc_lb, C_u, by positivity, fun {R} hR ↦ ?_⟩
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le hlog2 hlogR
  set η : ℝ := (Real.log R) ^ (-(1 : ℝ) / 4)
  have hη : 0 < η := by positivity
  have hreg := nuStar_regularity R
  obtain ⟨f, hf_tend, hf_bd⟩ := hVar (nuStar R) hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
  set C_sob : ℝ :=
    sobolevSupNorm 100 (nuStar R) ^ 2 * (annularSupportBound (nuStar R) : ℝ) ^ 5000
  have hsob_tend : Tendsto
      (fun A : ℕ ↦ C_sob * (Nat.floor ((A : ℝ) ^ ((1 : ℝ) / 240)) : ℝ) ^ (-(1 : ℝ) / 2))
      atTop (nhds 0) := by
    simpa only [neg_div] using tendsto_const_mul_zero C_sob
      (tendsto_floor_rpow_neg (by norm_num : (0 : ℝ) < 1 / 240) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop (2 ^ 240)).and
    (((hf_tend.comp tendsto_ceil_cbrt_nat_atTop).eventually (Iic_mem_nhds hlogR_pos)).and
      ((hsob_tend.eventually (Iic_mem_nhds hlogR_pos)).and
        ((tendsto_typ_err (α := (1 : ℝ) / 6) (γ := (1 : ℝ) / 240)
            (by norm_num) (by norm_num) η).eventually
          (Iic_mem_nhds (by positivity : 0 < (Real.log R) ^ (-(1 : ℝ) / 2))))))
  refine ⟨max A₀ 1, le_max_right _ _, fun {A} hA ↦ ?_⟩
  obtain ⟨hA_240, hf_le, hsob_le, htyp_le⟩ := hA₀ A ((le_max_left A₀ 1).trans hA)
  set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  set K := Nat.floor ((A : ℝ) ^ ((1 : ℝ) / 240))
  have hA1 : 1 ≤ A := (le_max_right A₀ 1).trans hA
  obtain ⟨hX1, hX_lb, _, _⟩ := ceil_cbrt_bounds hA1
  have hA_pow : (2 : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 240) := by
    rw [show (2 : ℝ) = ((2 : ℝ) ^ (240 : ℕ)) ^ ((1 : ℝ) / 240) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hA_240) (by norm_num)
  obtain ⟨hK2, hK_le, _, _⟩ := floor_rpow_bounds hA_pow
  have hK240 : K ^ (6 * 40) ≤ A := by
    have h1 : (K : ℝ) ^ (240 : ℕ) ≤ (A : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 240).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg A)]; norm_num)
    exact_mod_cast h1
  have hKX : (K : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
    calc (K : ℝ) ≤ ((X : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 240) :=
          hK_le.trans (Real.rpow_le_rpow (Nat.cast_nonneg A) hX_lb (by norm_num))
      _ = (X : ℝ) ^ ((1 : ℝ) / 80) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]; norm_num
      _ ≤ (X : ℝ) ^ ((9 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
  have hη_log : η * Real.log R = (Real.log R) ^ ((3 : ℝ) / 4) := by
    dsimp only [η]; conv_lhs => rhs; rw [← Real.rpow_one (Real.log R)]
    rw [← Real.rpow_add hlogR_pos]; congr 1; norm_num
  have hη72 : η ^ ((1.8 : ℝ) * 40) ≤
      (Real.log 2) ^ (-(35 : ℝ) / 2) * (Real.log R) ^ (-(1 : ℝ) / 2) := by
    rw [show η ^ ((1.8 : ℝ) * 40) =
        (Real.log R) ^ (-(35 : ℝ) / 2) * (Real.log R) ^ (-(1 : ℝ) / 2) by
      dsimp only [η]; rw [← Real.rpow_mul hlogR_pos.le, ← Real.rpow_add hlogR_pos]
      congr 1; norm_num]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hlog2 hlogR (by norm_num))
      (by positivity)
  have htyp_bd : (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ smallSingularSeriesSet K η)).card : ℝ) /
      (A : ℝ) ≤ C_typ * ((Real.log 2) ^ (-(35 : ℝ) / 2) + 1) * (Real.log R) ^ (-(1 : ℝ) / 2) := by
    have h1 := hTyp hA1 (by omega : 1 ≤ K) hK240 hη
    rw [show -(1.5 : ℝ) * ((40 : ℕ) : ℝ) = -(60 : ℝ) by norm_num,
      show -(0.2 : ℝ) * ((40 : ℕ) : ℝ) = -(8 : ℝ) by norm_num,
      show -(0.8 : ℝ) * ((40 : ℕ) : ℝ) = -(32 : ℝ) by norm_num] at h1
    have h2 : η ^ ((1.8 : ℝ) * ((40 : ℕ) : ℝ)) + (A : ℝ) ^ ((1 : ℝ) / 6) * (K : ℝ) ^ (-(60 : ℝ)) +
        η ^ (-(8 : ℝ)) * (K : ℝ) ^ (-(32 : ℝ)) + (K : ℝ) ^ (-(1 : ℝ) / 24) ≤
        ((Real.log 2) ^ (-(35 : ℝ) / 2) + 1) * (Real.log R) ^ (-(1 : ℝ) / 2) := by
      have hη72' : η ^ ((1.8 : ℝ) * ((40 : ℕ) : ℝ)) ≤
          (Real.log 2) ^ (-(35 : ℝ) / 2) * (Real.log R) ^ (-(1 : ℝ) / 2) := by simpa using hη72
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC_typ.le).trans_eq (by ring))
  have hvar_bd : (32 / (c_lb ^ 2 * η ^ 2 * Real.log R ^ 2)) *
      (((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1) ≤
      ((32 * C_var * (C_l2 + 2)) / c_lb ^ 2) * (Real.log R) ^ (-(1 : ℝ) / 2) := by
    have hsob_le' : (K : ℝ) ^ (-(1 : ℝ) / 2) * sobolevSupNorm 100 (nuStar R) ^ 2 *
        (annularSupportBound (nuStar R) : ℝ) ^ 5000 ≤ Real.log R := by
      simpa only [C_sob, mul_comm, mul_assoc, mul_left_comm] using hsob_le
    have hf_le' : f X ≤ Real.log R := hf_le
    have hV2 : ((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1 ≤
        C_var * ((C_l2 + 2) * Real.log R) :=
      (hf_bd hX1 (by omega : 1 ≤ K) hKX).trans (mul_le_mul_of_nonneg_left
        (by linarith [hl2 hR, hsob_le', hf_le']) hC_var.le)
    have hη2 : Real.log R / (η ^ 2 * Real.log R ^ 2) = (Real.log R) ^ (-(1 : ℝ) / 2) := by
      dsimp only [η]; rw [← Real.rpow_natCast ((Real.log R) ^ (-(1 : ℝ) / 4)) 2,
        ← Real.rpow_natCast (Real.log R) 2, ← Real.rpow_mul hlogR_pos.le,
        ← Real.rpow_add hlogR_pos]
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log R)]
      rw [← Real.rpow_sub hlogR_pos]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_left hV2 (by positivity)).trans_eq
      (by rw [← hη2]; ring)
  have hbridge := card_small_repCount_div_le (K := K) hA1 hR hη hc_lb (hfib hR (by positivity))
  rw [mul_assoc (c_lb / 2) η (Real.log R), hη_log] at hbridge
  dsimp only [C_u]; linarith

/-- Under `SixCubesSoftHLHConjecture 1`, the Hasse-exceptional set `hasseExceptionalSet` has
asymptotic density zero in $\mathbb{Z}$. -/
theorem hasseExceptionalSet_density_zero (hHLH : SixCubesSoftHLHConjecture 1) :
    Filter.Tendsto
      (fun A : ℕ ↦
        (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) /
          (2 * (A : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  obtain ⟨c_lb, _, C_u, _, hdens⟩ := exists_fixed_R_small_repCount_density_le hHLH
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlim : Tendsto (fun R : ℝ ↦ C_u * (Real.log R) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) := by
    simpa only [Function.comp_apply, neg_div] using tendsto_const_mul_zero C_u
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds (half_pos hε)))
  set R := max R₁ 2
  obtain ⟨A₀, hA₀1, hA₀⟩ := hdens (le_max_right R₁ 2)
  refine ⟨A₀, fun A hA ↦ ?_⟩
  have hA1 : 1 ≤ A := hA₀1.trans hA
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith [le_max_right R₁ 2])
  have hsub := filter_hasseExceptionalSet_subset A (R := R)
    (X := (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ))
    (t := (c_lb / 2) * (Real.log R) ^ ((3 : ℝ) / 4)) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h1 : (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) /
      (2 * (A : ℝ) + 1) ≤
      (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) / (A : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  have h2_card :
      (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) / (A : ℝ) ≤
      (((Finset.Icc (-(A : ℤ)) A).filter fun a ↦
        ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
          repCountWeighted a (nuStar R) (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) <
            (c_lb / 2) * (Real.log R) ^ ((3 : ℝ) / 4)).card : ℝ) / (A : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  have h2 := h2_card.trans (by simpa only [R] using hA₀ hA)
  exact (h1.trans h2).trans_lt ((hR₁ R (le_max_left _ _)).trans_lt (half_lt_self hε))

private def iterThr (K_thr : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => iterThr K_thr m + 1 + K_thr (m + 1)

private lemma le_iterThr (K_thr : ℕ → ℕ) : ∀ m, m ≤ iterThr K_thr m
  | 0 => le_rfl
  | m + 1 => by simp only [iterThr]; have := le_iterThr K_thr m; omega

private lemma finite_bounded_solutions (a : ℤ) (B : ℝ) :
    Finite {y : Fin 3 → ℤ // sumThreeCubes y = a ∧ ∀ i : Fin 3, (|y i| : ℝ) ≤ B} := by
  set M : ℤ := (Nat.ceil (max B 0) : ℤ)
  set Box := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-M) M
  refine Finite.of_injective (fun y ↦ (⟨y.1, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩ : ↥Box))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥Box → _) h))
  have hi : |(y.1 i : ℝ)| ≤ (M : ℝ) := by
    have h0 : (|y.1 i| : ℝ) ≤ ((Nat.ceil (max B 0) : ℕ) : ℝ) :=
      (y.2.2 i).trans ((le_max_left B 0).trans (Nat.le_ceil _))
    simpa only [Int.cast_abs, M, Int.cast_natCast] using h0
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (abs_le.mp hi).1, by exact_mod_cast (abs_le.mp hi).2⟩

/-- Under `SixCubesSoftHLHConjecture 1`, for any function $h : \mathbb{Z} \to \mathbb{R}$ with
$h(a) \to \infty$ as $|a| \to \infty$, there exists $f : \mathbb{Z} \to \mathbb{R}$ with
$f(a) \to \infty$ as $|a| \to \infty$ such that almost all locally admissible integers
$a \not\equiv \pm 4 \pmod 9$ have at least $f(a)$ solutions $(y_0, y_1, y_2) \in \mathbb{Z}^3$ to
$y_0^3 + y_1^3 + y_2^3 = a$ with $|y_i| \le h(a) |a|^{1/3}$. -/
theorem exists_tendsto_card_bounded_solutions_ge_of_soft
    (hHLH : SixCubesSoftHLHConjecture 1) (h : ℤ → ℝ)
    (hh : Filter.Tendsto h Filter.cofinite Filter.atTop) :
    ∃ f : ℤ → ℝ, Filter.Tendsto f Filter.cofinite Filter.atTop ∧
      Filter.Tendsto
        (fun A : ℕ ↦
          (((Finset.Icc (-(A : ℤ)) A).filter fun a ↦
            ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
              (Nat.card {y : Fin 3 → ℤ // sumThreeCubes y = a ∧
                ∀ i : Fin 3, (|y i| : ℝ) ≤ h a * (|a| : ℝ) ^ ((1 : ℝ) / 3)} : ℝ) <
                f a).card : ℝ) / (2 * (A : ℝ) + 1))
        Filter.atTop (nhds 0) := by
  obtain ⟨c_lb, hc_lb, C_u, hC_u, hdens⟩ := exists_fixed_R_small_repCount_density_le hHLH
  obtain ⟨_, _, C_inf, C_B, _, _, hC_inf, _, _, _, hInf, hB_bd⟩ := exists_nuStar_constants
  have hstep : ∀ m : ℕ, ∃ K : ℕ,
      (∀ {A : ℕ}, K ≤ A →
        let X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
        (((Finset.Icc (-(A : ℤ)) A).filter fun a ↦
            ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
              repCountWeighted a (nuStar (m + 2 : ℝ)) (X : ℝ) <
                (c_lb / 2) * (Real.log (m + 2 : ℝ)) ^ ((3 : ℝ) / 4)).card : ℝ) / (A : ℝ) ≤
          C_u * (Real.log (m + 2 : ℝ)) ^ (-(1 : ℝ) / 2)) ∧
      (∀ a : ℤ, K ≤ a.natAbs → 4 * (C_B : ℝ) * (Nat.ceil (m + 2 : ℝ) : ℝ) ≤ h a) := fun m ↦ by
    obtain ⟨A₀, _, hA₀⟩ := hdens (R := (m + 2 : ℝ)) (by linarith)
    set C_h : ℝ := 4 * (C_B : ℝ) * (Nat.ceil (m + 2 : ℝ) : ℝ)
    have hfin : ({a : ℤ | h a < C_h}).Finite := by
      simpa [Set.compl_def, not_le] using mem_cofinite.mp (hh (Ici_mem_atTop C_h))
    refine ⟨max A₀ (hfin.toFinset.sup Int.natAbs + 1),
      fun hA ↦ hA₀ ((le_max_left _ _).trans hA), fun a ha ↦ ?_⟩
    by_contra! hlt
    have := Finset.le_sup (f := Int.natAbs) (hfin.mem_toFinset.mpr hlt)
    have := (le_max_right A₀ _).trans ha; omega
  choose K_thr hK_dens hK_h using hstep
  let K₀ : ℕ → ℕ := iterThr K_thr
  let mOfK : ℕ → ℕ := fun k ↦ ((Finset.range (k + 1)).filter (fun m : ℕ ↦ K₀ m ≤ k)).sup id
  have hmOfK_spec : ∀ k : ℕ, K₀ (mOfK k) ≤ k := fun k ↦ by
    have hne : ((Finset.range (k + 1)).filter (fun m : ℕ ↦ K₀ m ≤ k)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), by simp [K₀, iterThr]⟩⟩
    obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup _ hne id
    change K₀ (((Finset.range (k + 1)).filter (fun m : ℕ ↦ K₀ m ≤ k)).sup id) ≤ k
    rw [heq]; exact (Finset.mem_filter.mp hm).2
  have hmOfK_ge : ∀ {M k : ℕ}, K₀ M ≤ k → M ≤ mOfK k := fun {M k} hMk ↦
    Finset.le_sup (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_iterThr K_thr M).trans hMk)), hMk⟩)
  have hmOfK_thr : ∀ {k : ℕ}, 1 ≤ mOfK k → K_thr (mOfK k) ≤ k := fun {k} hm1 ↦ by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : mOfK k ≠ 0)
    rw [Nat.succ_eq_add_one] at hm'
    have := hmOfK_spec k; rw [hm'] at this ⊢; dsimp only [K₀, iterThr] at this; omega
  let mOfA : ℤ → ℕ := fun a ↦ if a = 0 then 0 else mOfK (Nat.log 2 a.natAbs)
  let f : ℤ → ℝ := fun a ↦
    if mOfA a = 0 then 0 else (c_lb / (2 * C_inf)) * (Real.log (mOfA a + 2 : ℝ)) ^ ((3 : ℝ) / 4)
  refine ⟨f, ?_, ?_⟩
  · rw [tendsto_atTop]; intro B
    have hlog_add2 : Tendsto (fun m : ℕ ↦ (Real.log ((m : ℝ) + 2)) ^ ((3 : ℝ) / 4))
        atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (Real.tendsto_log_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (tendsto_atTop.mp hlog_add2 (max ((2 * C_inf / c_lb) * max B 1) 1))
    set M := max M₀ 1
    rw [eventually_cofinite]
    refine ((Set.finite_Icc (-((2 ^ K₀ M : ℕ) : ℤ)) ((2 ^ K₀ M : ℕ) : ℤ)).subset
      fun a ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha; exact ⟨by omega, by omega⟩ :
      ({a : ℤ | a.natAbs < 2 ^ K₀ M}).Finite).subset fun a ha ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at ha ⊢; by_contra! hle
    have ha0 : a ≠ 0 := by rintro rfl; simp at hle
    have hm_ge : M ≤ mOfA a := by
      rw [show mOfA a = mOfK (Nat.log 2 a.natAbs) from
        ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
      exact hmOfK_ge ((Nat.le_log_iff_pow_le (by decide) (Int.natAbs_ne_zero.mpr ha0)).mpr hle)
    have h1 : (2 * C_inf / c_lb) * B ≤ (Real.log ((mOfA a : ℝ) + 2)) ^ ((3 : ℝ) / 4) :=
      ((mul_le_mul_of_nonneg_left (le_max_left B 1) (by positivity)).trans (le_max_left _ 1)).trans
        (hM₀ (mOfA a) ((le_max_left M₀ 1).trans hm_ge))
    have h2 : B ≤ f a := by
      dsimp only [f]
      rw [ite_eq_right_iff.mpr (fun h ↦ by have := (le_max_right M₀ 1).trans hm_ge; omega)]
      have : c_lb ≠ 0 := hc_lb.ne'; have : C_inf ≠ 0 := hC_inf.ne'
      exact (by field_simp : B = (c_lb / (2 * C_inf)) * ((2 * C_inf / c_lb) * B)).le.trans
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    linarith
  · rw [Metric.tendsto_atTop]; intro ε hε
    have hlim_M : Tendsto (fun M : ℕ ↦ C_u * (Real.log ((M : ℝ) + 2)) ^ (-(1 : ℝ) / 2))
        atTop (nhds 0) := by
      simpa only [Function.comp_apply, neg_div] using tendsto_const_mul_zero C_u
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (Real.tendsto_log_atTop.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))
    obtain ⟨M₀, hM₀⟩ :=
      eventually_atTop.mp (hlim_M.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 8)))
    set M_ε : ℕ := max M₀ 1
    have hM_ε1 : 1 ≤ M_ε := le_max_right M₀ 1
    have hlogM_bd : C_u * (Real.log ((M_ε : ℝ) + 2)) ^ (-(1 : ℝ) / 2) ≤ ε / 8 :=
      hM₀ M_ε (le_max_left _ _)
    set N_small : ℕ := 2 * 2 ^ K₀ M_ε + 1
    refine ⟨max (Nat.ceil ((2 * (N_small : ℝ)) / ε)) 1, fun A hA ↦ ?_⟩
    have hA1 : 1 ≤ A := (le_max_right _ _).trans hA
    have hA_small : (N_small : ℝ) / (2 * (A : ℝ) + 1) < ε / 2 := by
      have hceil : (Nat.ceil ((2 * (N_small : ℝ)) / ε) : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans hA
      have h1 : 2 * (N_small : ℝ) ≤ ε * (A : ℝ) :=
        ((div_le_iff₀ hε).mp ((Nat.le_ceil _).trans hceil)).trans_eq (mul_comm _ _)
      rw [div_lt_iff₀ (by positivity : 0 < 2 * (A : ℝ) + 1)]
      nlinarith [show (0 : ℝ) < (N_small : ℝ) by positivity]
    set E := (Finset.Icc (-(A : ℤ)) A).filter fun a ↦
      ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
        (Nat.card {y : Fin 3 → ℤ // sumThreeCubes y = a ∧
          ∀ i : Fin 3, (|y i| : ℝ) ≤ h a * (|a| : ℝ) ^ ((1 : ℝ) / 3)} : ℝ) < f a
    set B_s : ℕ := 2 ^ K₀ M_ε
    set E_small := Finset.Icc (-(B_s : ℤ)) (B_s : ℤ)
    set K_top := Nat.log 2 A
    let E_shell : ℕ → Finset ℤ := fun k ↦
      let A_k : ℕ := 2 ^ (k + 1)
      let X_k : ℕ := Nat.ceil ((A_k : ℝ) ^ ((1 : ℝ) / 3))
      let R_k : ℝ := (mOfK k + 2 : ℝ)
      (Finset.Icc (-(A_k : ℤ)) (A_k : ℤ)).filter fun a ↦
        ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
          repCountWeighted a (nuStar R_k) (X_k : ℝ) <
            (c_lb / 2) * (Real.log R_k) ^ ((3 : ℝ) / 4)
    have hcover : E ⊆ E_small ∪ (Finset.Icc (K₀ M_ε) K_top).biUnion E_shell := fun a ha ↦ by
      obtain ⟨ha_icc, hmod, hcard_lt⟩ := Finset.mem_filter.mp ha
      have ha_leA : a.natAbs ≤ A := by have := Finset.mem_Icc.mp ha_icc; omega
      by_cases hsmall : a.natAbs ≤ B_s
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · push Not at hsmall
        have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hsmall
        have ha_abs0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
        set k := Nat.log 2 a.natAbs
        have hk_ge : K₀ M_ε ≤ k :=
          (Nat.le_log_iff_pow_le (by decide) ha_abs0).mpr hsmall.le
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, Nat.log_mono_right ha_leA⟩, ?_⟩)
        set m := mOfK k; have hm1 : 1 ≤ m := hM_ε1.trans (hmOfK_ge hk_ge)
        set A_k : ℕ := 2 ^ (k + 1); set X_k : ℕ := Nat.ceil ((A_k : ℝ) ^ ((1 : ℝ) / 3))
        set R_k : ℝ := (m + 2 : ℝ); have hR2 : 2 ≤ R_k := by dsimp only [R_k]; linarith
        have ha_Ak : a ∈ Finset.Icc (-(A_k : ℤ)) (A_k : ℤ) := by
          have : a.natAbs < A_k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a.natAbs
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hX_ub_a : (X_k : ℝ) ≤ 4 * (|a| : ℝ) ^ ((1 : ℝ) / 3) := by
          have ha_pos : (0 : ℝ) < (|a| : ℝ) := by exact_mod_cast (abs_pos.mpr ha0)
          have hAk_le : (A_k : ℝ) ≤ 2 * (|a| : ℝ) := by
            have hpow : (2 ^ k : ℝ) ≤ (|a| : ℝ) := by
              have hle := Nat.pow_log_le_self 2 ha_abs0
              exact (by exact_mod_cast hle : (2 ^ k : ℝ) ≤ (a.natAbs : ℝ)).trans_eq
                (by rw [← Int.cast_natCast a.natAbs, Int.natCast_natAbs, Int.cast_abs])
            change ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 2 * (|a| : ℝ); push_cast [pow_succ']; linarith
          have hX_le2 := (ceil_cbrt_bounds (Nat.one_le_pow (k + 1) 2 (by decide))).2.2.2
          have h2c : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
              (Real.rpow_one 2)
          have ha13_nn : 0 ≤ (|a| : ℝ) ^ ((1 : ℝ) / 3) := by positivity
          calc (X_k : ℝ) ≤ 2 * (2 * (|a| : ℝ)) ^ ((1 : ℝ) / 3) := hX_le2.trans (by gcongr)
            _ = 2 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (|a| : ℝ) ^ ((1 : ℝ) / 3)) := by
                rw [Real.mul_rpow (by norm_num) ha_pos.le]
            _ ≤ 4 * (|a| : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith
        have hh_ge : 4 * (C_B : ℝ) * (Nat.ceil R_k : ℝ) ≤ h a := hK_h m a
          ((hmOfK_thr hm1).trans ((Nat.lt_pow_self (by decide)).le.trans
            (Nat.pow_log_le_self 2 ha_abs0)))
        set B_R := annularSupportBound (nuStar R_k)
        set Box := Fintype.piFinset fun _ : Fin 3 ↦
          Finset.Icc (-((B_R * X_k : ℕ) : ℤ)) (B_R * X_k : ℕ)
        set T_a := Box.filter fun y ↦ sumThreeCubes y = a
        have hT_sub : ∀ y ∈ T_a, sumThreeCubes y = a ∧
            ∀ i : Fin 3, (|y i| : ℝ) ≤ h a * (|a| : ℝ) ^ ((1 : ℝ) / 3) := fun y hy ↦ by
          obtain ⟨hy_box, hya⟩ := Finset.mem_filter.mp hy
          refine ⟨hya, fun i ↦ ?_⟩
          have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy_box i)
          have h1 : (|y i| : ℝ) ≤ (B_R : ℝ) * (X_k : ℝ) := by
            have h2 : |(y i : ℝ)| ≤ ((B_R * X_k : ℕ) : ℝ) :=
              abs_le.mpr ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
            simpa only [Nat.cast_mul, Int.cast_abs] using h2
          have hB_le : (B_R : ℝ) ≤ (C_B : ℝ) * (Nat.ceil R_k : ℝ) := by exact_mod_cast hB_bd hR2
          calc (|y i| : ℝ) ≤ ((C_B : ℝ) * (Nat.ceil R_k : ℝ)) * (4 * (|a| : ℝ) ^ ((1 : ℝ) / 3)) :=
                h1.trans (mul_le_mul hB_le hX_ub_a (by positivity) (by positivity))
            _ = (4 * (C_B : ℝ) * (Nat.ceil R_k : ℝ)) * (|a| : ℝ) ^ ((1 : ℝ) / 3) := by ring
            _ ≤ h a * (|a| : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
        have hfin_sol := finite_bounded_solutions a (h a * (|a| : ℝ) ^ ((1 : ℝ) / 3))
        have hT_le_card : T_a.card ≤ Nat.card {y : Fin 3 → ℤ // sumThreeCubes y = a ∧
              ∀ i : Fin 3, (|y i| : ℝ) ≤ h a * (|a| : ℝ) ^ ((1 : ℝ) / 3)} := by
          let := Fintype.ofFinite {y : Fin 3 → ℤ // sumThreeCubes y = a ∧
            ∀ i : Fin 3, (|y i| : ℝ) ≤ h a * (|a| : ℝ) ^ ((1 : ℝ) / 3)}
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe T_a]
          exact Fintype.card_le_of_injective (fun y : ↥T_a ↦ (⟨y.1, hT_sub y.1 y.2⟩ :
            {y : Fin 3 → ℤ // sumThreeCubes y = a ∧
              ∀ i : Fin 3, (|y i| : ℝ) ≤ h a * (|a| : ℝ) ^ ((1 : ℝ) / 3)}))
            (fun _ _ heq ↦ Subtype.ext (by simpa only [Subtype.mk.injEq] using heq))
        have hf_eq : f a = (c_lb / (2 * C_inf)) * (Real.log R_k) ^ ((3 : ℝ) / 4) := by
          have hm_eq : mOfA a = m := by simp [mOfA, ha0, m, k]
          simp only [f, hm_eq, show m ≠ 0 by omega, ↓reduceIte, R_k]
        refine Finset.mem_filter.mpr ⟨ha_Ak, hmod, ?_⟩
        have hCi0 : C_inf ≠ 0 := hC_inf.ne'
        calc repCountWeighted a (nuStar R_k) (X_k : ℝ) ≤ (T_a.card : ℝ) * C_inf :=
              repCountWeighted_le_card_box_mul hR2 (Nat.ceil_pos.mpr (by positivity)) hInf
          _ ≤ (Nat.card _ : ℝ) * C_inf := by gcongr
          _ < f a * C_inf := mul_lt_mul_of_pos_right hcard_lt hC_inf
          _ = (c_lb / 2) * (Real.log R_k) ^ ((3 : ℝ) / 4) := by rw [hf_eq]; field_simp
    have hshell_bd : ∀ k ∈ Finset.Icc (K₀ M_ε) K_top,
        ((E_shell k).card : ℝ) ≤ (ε / 8) * (2 ^ (k + 1) : ℝ) := fun k hk ↦ by
      have hk_ge := (Finset.mem_Icc.mp hk).1
      set m := mOfK k; have hm1 : 1 ≤ m := hM_ε1.trans (hmOfK_ge hk_ge)
      have hdens_k := hK_dens m ((hmOfK_thr hm1).trans
        ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))))
      have h1 : ((E_shell k).card : ℝ) ≤
          (C_u * (Real.log ((m : ℝ) + 2)) ^ (-(1 : ℝ) / 2)) * (2 ^ (k + 1) : ℝ) := by
        simpa only [E_shell, Nat.cast_pow, Nat.cast_ofNat] using
          (div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ (k + 1) : ℕ))).mp hdens_k
      have hlog_mono : (Real.log ((m : ℝ) + 2)) ^ (-(1 : ℝ) / 2) ≤
          (Real.log ((M_ε : ℝ) + 2)) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
          (Real.log_le_log (by positivity) (by gcongr; exact_mod_cast hmOfK_ge hk_ge)) (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hlog_mono hC_u.le).trans hlogM_bd) (by positivity))
    have hgeom : ∑ k ∈ Finset.Icc (K₀ M_ε) K_top, (2 ^ (k + 1) : ℝ) ≤ 4 * (A : ℝ) := by
      have hsum_range : ∑ k ∈ Finset.range (K_top + 1), (2 ^ (k + 1) : ℝ) =
          2 * (2 ^ (K_top + 1) - 1 : ℝ) := by
        simp only [pow_succ', ← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      have h2K : (2 ^ K_top : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : A ≠ 0)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun _ _ _ ↦ by positivity).trans
        (by rw [hsum_range, pow_succ']; linarith)
    have hE_card : (E.card : ℝ) ≤ (N_small : ℝ) + (ε / 2) * (A : ℝ) := by
      have h1 : (E.card : ℝ) ≤ (E_small.card : ℝ) +
          ∑ k ∈ Finset.Icc (K₀ M_ε) K_top, ((E_shell k).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hE_sc : (E_small.card : ℝ) ≤ (N_small : ℝ) := by
        exact_mod_cast
          (show E_small.card = N_small by rw [Int.card_Icc]; dsimp only [N_small, B_s]; omega).le
      have h2 : ∑ k ∈ Finset.Icc (K₀ M_ε) K_top, ((E_shell k).card : ℝ) ≤ (ε / 2) * (A : ℝ) := by
        refine (Finset.sum_le_sum hshell_bd).trans ?_
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have h2 : ((ε / 2) * (A : ℝ)) / (2 * (A : ℝ) + 1) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (A : ℝ) + 1)]; linarith
    have h3 : (E.card : ℝ) / (2 * (A : ℝ) + 1) ≤
        (N_small : ℝ) / (2 * (A : ℝ) + 1) + ((ε / 2) * (A : ℝ)) / (2 * (A : ℝ) + 1) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hE_card (by positivity)
    linarith

/-! ### 4. Quantitative Power Saving (Theorem 1.1, Part 2) and Remark 1.3 (H2) -/

private lemma exists_quant_small_repCount_density_le (j : ℕ) (hj : 1 ≤ j) {δ : ℝ}
    (hδ0 : 0 < δ) (hδj : δ ≤ 1 / (12 * (j : ℝ))) {k : ℕ} (hk : 5000 ≤ k)
    (hHLH : SixCubesQuantitativeHLHConjecture 0 δ k) :
    ∃ c_lb : ℝ, 0 < c_lb ∧ ∃ C_typ : ℝ, 0 < C_typ ∧ ∃ C_qvar : ℝ, 0 < C_qvar ∧
      ∃ A₀ : ℕ, 2 ≤ A₀ ∧ ∀ {A : ℕ}, A₀ ≤ A →
        let X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
        let K := Nat.floor ((A : ℝ) ^ (2 * δ))
        let R := (X : ℝ) ^ (δ / (100 * (k : ℝ)))
        2 ≤ K ∧ 2 ≤ R ∧ 1 ≤ Real.log R ∧ R ≤ (A : ℝ) ∧ (A : ℝ) ^ (δ / (300 * (k : ℝ))) ≤ R ∧
          ∀ {η : ℝ}, 0 < η →
            (((Finset.Icc (-(A : ℤ)) A).filter fun a ↦
                ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
                  repCountWeighted a (nuStar R) (X : ℝ) < (c_lb / 2) * η * Real.log R).card :
                ℝ) / (A : ℝ) ≤
              C_typ * (η ^ ((1.8 : ℝ) * j) + (A : ℝ) ^ δ * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
                η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) +
                (K : ℝ) ^ (-(1 : ℝ) / 24)) +
              C_qvar / (η ^ 2 * Real.log R) := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hδ_le_12 : δ ≤ 1 / 12 :=
    hδj.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨c_lb, C_l2, _, C_B, hc_lb, hC_l2, _, _, hfib, hl2, _, hB_bd⟩ := exists_nuStar_constants
  obtain ⟨C_k, hC_k, hSob_bd⟩ := exists_sobolevSupNorm_cuspidalWeight_le contDiff_stdCuspidalW0
    hasCompactSupport_stdCuspidalW0 contDiff_stdCuspidalW2 hasCompactSupport_stdCuspidalW2
    tsupport_stdCuspidalW2_subset_Ioi k
  obtain ⟨C_typ, hC_typ, hTyp⟩ := exists_pos_card_smallSingularSeriesSet_le j hj (ε := δ) hδ0
  obtain ⟨C_v, hC_v, hVar⟩ := exists_pos_sum_coprime_sq_le (ξ := 0) (Or.inl rfl) hδ0
    (by linarith) hk hHLH (hbar := 9 * δ / 20) (by positivity) le_rfl
  set C_sob : ℝ := C_k ^ 2 * (2 * (C_B : ℝ)) ^ k
  set c_K : ℝ := ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (2 * δ)) ^ ((2 : ℝ) / 3)
  have hc_K : 0 < c_K := by positivity
  set C_qvar : ℝ := (32 * C_v * (C_l2 + 1)) / c_lb ^ 2
  have hX_tend : Tendsto (fun A : ℕ ↦ (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_ceil_cbrt_nat_atTop
  have hsob_tend : Tendsto (fun A : ℕ ↦
      C_sob * (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ (-(9 : ℝ) * δ / 220)) atTop (nhds 0) := by
    simpa only [Function.comp_apply, neg_mul, neg_div] using tendsto_const_mul_zero C_sob
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 9 * δ / 220)).comp hX_tend)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp <| (eventually_ge_atTop 8).and
    (((tendsto_rpow_natCast_atTop (by positivity : 0 < 2 * δ)).eventually
        (eventually_ge_atTop 2)).and
      (((tendsto_rpow_natCast_atTop (by positivity : 0 < δ / (300 * (k : ℝ)))).eventually
          (eventually_ge_atTop (max (Real.exp 1) 2))).and
        ((((tendsto_rpow_atTop (by positivity : 0 < 10 / 11 * δ)).comp hX_tend).eventually
            (eventually_ge_atTop c_K⁻¹)).and
          (hsob_tend.eventually (Iic_mem_nhds zero_lt_one)))))
  refine ⟨c_lb, hc_lb, C_typ, hC_typ, C_qvar, by positivity, max A₀ 8, by omega, fun {A} hA ↦ ?_⟩
  obtain ⟨hA8, hA2δ, hA_exp, hX_cK, hX_err⟩ := hA₀ A ((le_max_left A₀ 8).trans hA)
  have hA1 : 1 ≤ A := by omega
  set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  set K := Nat.floor ((A : ℝ) ^ (2 * δ))
  set R : ℝ := (X : ℝ) ^ (δ / (100 * (k : ℝ)))
  obtain ⟨hX1, hX_lb, hX_ub, hX_le2⟩ := ceil_cbrt_bounds hA1
  have hA_cbrt : (2 : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (2 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hA8) (by norm_num)
  have hX2 : 2 ≤ X := (Nat.le_floor hA_cbrt).trans (Nat.floor_le_ceil _)
  obtain ⟨hK2, hK_le, hK_lb, _⟩ := floor_rpow_bounds hA2δ
  have hR_lb : (A : ℝ) ^ (δ / (300 * (k : ℝ))) ≤ R := by
    rw [show (A : ℝ) ^ (δ / (300 * (k : ℝ))) = ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (δ / (100 * (k : ℝ))) by
      rw [← Real.rpow_mul (Nat.cast_nonneg A)]; congr 1; ring]
    exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
  have hR2 : 2 ≤ R := (le_max_right (Real.exp 1) 2).trans (hA_exp.trans hR_lb)
  have hlogR1 : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_max_left _ 2).trans (hA_exp.trans hR_lb))
  have hR_le_A : R ≤ (A : ℝ) := by
    have hX_le_A : (X : ℝ) ≤ (A : ℝ) := by
      calc (X : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) := hX_le2
        _ ≤ (A : ℝ) ^ ((2 : ℝ) / 3) * (A : ℝ) ^ ((1 : ℝ) / 3) := by
            gcongr; exact hA_cbrt.trans
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA1) (by norm_num))
        _ = (A : ℝ) := by rw [← Real.rpow_add (by exact_mod_cast hA1)]; norm_num
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hexp1 : δ / (100 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) hexp1).trans_eq
      (Real.rpow_one _)).trans hX_le_A
  refine ⟨hK2, hR2, hlogR1, hR_le_A, hR_lb, fun {η} hη ↦ ?_⟩
  have hK6j : K ^ (6 * j) ≤ A := by
    have h12 : 12 * (j : ℝ) * δ ≤ 1 := by
      have : (j : ℝ) ≠ 0 := by positivity
      exact (mul_le_mul_of_nonneg_left hδj (by positivity)).trans_eq (by field_simp)
    have h1 : (K : ℝ) ^ (6 * j) ≤ (A : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le (6 * j)).trans <|
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg A)]; congr 1
            push_cast; ring : ((A : ℝ) ^ (2 * δ)) ^ (6 * j) = (A : ℝ) ^ (12 * (j : ℝ) * δ)).le.trans
          ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA1) h12).trans_eq
            (Real.rpow_one _))
    exact_mod_cast h1
  have hKX : (K : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 10 - δ) := by
    calc (K : ℝ) ≤ ((X : ℝ) ^ (3 : ℕ)) ^ (2 * δ) :=
          hK_le.trans (Real.rpow_le_rpow (Nat.cast_nonneg A) hX_lb (by positivity))
      _ = (X : ℝ) ^ (6 * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]; congr 1; ring
      _ ≤ (X : ℝ) ^ ((9 : ℝ) / 10 - δ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by linarith)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hmin_eq : (X : ℝ) ^ (δ / 11) ≤ (K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ) := by
    have hK_X : ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (2 * δ)) * (X : ℝ) ^ (6 * δ) ≤ (K : ℝ) := by
      have hA_X : (X : ℝ) ^ 3 * (1 / 8 : ℝ) ≤ (A : ℝ) := by linarith
      calc _ = ((X : ℝ) ^ 3 * (1 / 8 : ℝ)) ^ (2 * δ) / 2 := by
            rw [Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
              ← Real.rpow_mul hXpos.le]; ring_nf
        _ ≤ (A : ℝ) ^ (2 * δ) / 2 := by gcongr
        _ ≤ (K : ℝ) := hK_lb
    have hK_23 : c_K * (X : ℝ) ^ (4 * δ) ≤ (K : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [show c_K * (X : ℝ) ^ (4 * δ) =
          (((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (2 * δ)) * (X : ℝ) ^ (6 * δ)) ^ ((2 : ℝ) / 3) by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hXpos.le]
        dsimp only [c_K]; congr 2; ring]
      exact Real.rpow_le_rpow (by positivity) hK_X (by norm_num)
    have hcKX : 1 ≤ c_K * (X : ℝ) ^ ((10 : ℝ) / 11 * δ) := by
      have h := mul_le_mul_of_nonneg_left hX_cK hc_K.le
      rwa [mul_inv_cancel₀ hc_K.ne'] at h
    calc (X : ℝ) ^ (δ / 11) ≤ (c_K * (X : ℝ) ^ ((10 : ℝ) / 11 * δ)) * (X : ℝ) ^ (δ / 11) :=
          le_mul_of_one_le_left (by positivity) hcKX
      _ = (c_K * (X : ℝ) ^ (4 * δ)) * (X : ℝ) ^ (-3 * δ) := by
          rw [mul_assoc, ← Real.rpow_add hXpos, mul_assoc, ← Real.rpow_add hXpos]; congr 2; ring
      _ ≤ (K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ) := by gcongr
  have hvar_main : ((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1 ≤
      C_v * (C_l2 + 1) * Real.log R := by
    have hreg := nuStar_regularity R
    have hV := hVar (nuStar R) hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hX2 hK2 hKX
    have hP1 : (∏ p ∈ (Finset.range (Nat.ceil ((X : ℝ) ^ (((0 : ℕ) : ℝ) * (9 * δ / 20))))).filter
        Nat.Prime, p) = 1 := by
      rw [show Nat.ceil ((X : ℝ) ^ (((0 : ℕ) : ℝ) * (9 * δ / 20))) = 1 by simp,
        show (Finset.range 1).filter Nat.Prime = ∅ by decide, Finset.prod_empty]
    dsimp only at hV
    rw [hP1, show (∑' a : ℤ, if Nat.Coprime a.natAbs 1 then (repCountWeighted a (nuStar R) (X : ℝ) -
        truncatedSingularSeries a K * fiberRealDensity (a : ℝ) (nuStar R) (X : ℝ)) ^ 2 else 0) =
      approxVariance (nuStar R) X K 1 by rw [approxVariance_one]; simp] at hV
    simp only [pow_zero, div_one] at hV
    have hB_le : (annularSupportBound (nuStar R) : ℝ) ≤ 2 * (C_B : ℝ) * R := by
      have hceil : (Nat.ceil R : ℝ) ≤ 2 * R := by
        linarith [Nat.ceil_lt_add_one (a := R) (by linarith)]
      have h1 : (annularSupportBound (nuStar R) : ℝ) ≤ (C_B : ℝ) * (Nat.ceil R : ℝ) := by
        exact_mod_cast hB_bd hR2
      nlinarith
    have hsob_div : sobolevSupNorm k (nuStar R) ^ 2 * (annularSupportBound (nuStar R) : ℝ) ^ k /
        min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)) ≤ 1 := by
      have hR5k : R ^ (5 * k) = (X : ℝ) ^ (δ / 20) := by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        congr 1; push_cast; field_simp; ring
      have hsob_num : sobolevSupNorm k (nuStar R) ^ 2 * (annularSupportBound (nuStar R) : ℝ) ^ k ≤
          C_sob * (X : ℝ) ^ (δ / 20) := by
        calc _ ≤ (C_k * R ^ (2 * k)) ^ 2 * (2 * (C_B : ℝ) * R) ^ k :=
              mul_le_mul (pow_le_pow_left₀ (sobolevSupNorm_nonneg _ _) (hSob_bd hR2) 2)
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le k) (by positivity) (by positivity)
          _ = C_sob * R ^ (5 * k) := by
              dsimp only [C_sob]; rw [mul_pow, mul_pow, ← pow_mul, show 2 * k * 2 = 4 * k by omega,
                mul_mul_mul_comm, ← pow_add, show 4 * k + k = 5 * k by omega]
          _ = C_sob * (X : ℝ) ^ (δ / 20) := by rw [hR5k]
      rw [min_eq_left hmin_eq]
      exact (div_le_div_of_nonneg_right hsob_num (by positivity)).trans
        ((by rw [mul_div_assoc, ← Real.rpow_sub hXpos]; congr 2; ring :
          C_sob * (X : ℝ) ^ (δ / 20) / (X : ℝ) ^ (δ / 11) =
            C_sob * (X : ℝ) ^ (-(9 : ℝ) * δ / 220)).le.trans hX_err)
    have hV' : ((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1 ≤
        C_v * (l2NormSq (nuStar R) + sobolevSupNorm k (nuStar R) ^ 2 *
          (annularSupportBound (nuStar R) : ℝ) ^ k /
          min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) := by
      have hX3 : ((X : ℝ) ^ 3)⁻¹ * (X : ℝ) ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hXpos.ne')
      calc ((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1
          ≤ ((X : ℝ) ^ 3)⁻¹ * (C_v * ((X : ℝ) ^ 3 * l2NormSq (nuStar R) +
              (X : ℝ) ^ 3 * sobolevSupNorm k (nuStar R) ^ 2 *
                (annularSupportBound (nuStar R) : ℝ) ^ k /
                min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ)))) :=
            mul_le_mul_of_nonneg_left hV (by positivity)
        _ = C_v * (l2NormSq (nuStar R) + sobolevSupNorm k (nuStar R) ^ 2 *
              (annularSupportBound (nuStar R) : ℝ) ^ k /
              min ((X : ℝ) ^ (δ / 11)) ((K : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ (-3 * δ))) := by
            rw [mul_left_comm, mul_add, ← mul_assoc, hX3, one_mul, mul_div_assoc', ← mul_assoc,
              ← mul_assoc, hX3, one_mul]
    calc _ ≤ C_v * (C_l2 * Real.log R + 1) :=
          hV'.trans (mul_le_mul_of_nonneg_left (add_le_add (hl2 hR2) hsob_div) hC_v.le)
      _ ≤ C_v * (C_l2 * Real.log R + Real.log R) := by gcongr
      _ = C_v * (C_l2 + 1) * Real.log R := by ring
  have hbridge := card_small_repCount_div_le (K := K) hA1 hR2 hη hc_lb (hfib hR2 (by positivity))
  have hqvar_bd : (32 / (c_lb ^ 2 * η ^ 2 * Real.log R ^ 2)) *
      (((X : ℝ) ^ 3)⁻¹ * approxVariance (nuStar R) X K 1) ≤ C_qvar / (η ^ 2 * Real.log R) := by
    have : Real.log R ≠ 0 := (by linarith : 0 < Real.log R).ne'
    exact (mul_le_mul_of_nonneg_left hvar_main (by positivity)).trans_eq
      (by dsimp only [C_qvar]; field_simp)
  exact hbridge.trans (add_le_add (hTyp hA1 (by omega : 1 ≤ K) hK6j hη) hqvar_bd)

/-- Under `SixCubesQuantitativeHLHConjecture 0 δ k`, for every $\varepsilon > 0$ there exists
$C > 0$ such that $|\mathcal{E} \cap [-A, A]| \le C A / (\log A)^{1 - \varepsilon}$ for all
integers $A \ge 2$. -/
theorem exists_pos_card_hasseExceptionalSet_le {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (hHLH : SixCubesQuantitativeHLHConjecture 0 δ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℕ}, 2 ≤ A →
      (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) ≤
        C * (A : ℝ) / (Real.log (A : ℝ)) ^ (1 - ε) := by
  set j : ℕ := Nat.ceil (20 / min ε 1) + 1
  have hj1 : 1 ≤ j := by omega
  have h20j_min : 20 / (j : ℝ) < min ε 1 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (j : ℝ))]
    have hm : 0 < min ε 1 := lt_min hε zero_lt_one
    have hj_gt : (20 : ℝ) / min ε 1 < (j : ℝ) := by
      have := Nat.le_ceil (20 / min ε 1); push_cast [j]; linarith
    nlinarith [(div_lt_iff₀ hm).mp hj_gt]
  set k' : ℕ := max k 5000
  have hk'1 : 1 ≤ k' := hk.trans (le_max_left k 5000)
  set δ' : ℝ := min δ (1 / (12 * (j : ℝ)))
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨c_lb, _, C_typ, hC_typ, C_qvar, hC_qvar, A₀, _, hquant⟩ :=
    exists_quant_small_repCount_density_le j hj1 hδ'0 (min_le_right _ _) (le_max_right _ _)
      (hHLH.mono (min_le_left _ _) (le_max_left _ _))
  set α : ℝ := δ' / (300 * (k' : ℝ))
  have hα : 0 < α := by positivity
  set e_j : ℝ := -(1 : ℝ) + 20 / (j : ℝ)
  have he_j_neg : e_j < 0 := by dsimp only [e_j]; linarith [h20j_min.trans_le (min_le_right _ _)]
  have he_j_le : e_j ≤ -(1 - ε) := by
    dsimp only [e_j]; linarith [h20j_min.trans_le (min_le_left _ _)]
  have hc2 : 0 < (3 * (j : ℝ) - 1) * δ' := by
    have : (21 : ℝ) ≤ (j : ℝ) := by
      have := Nat.le_ceil (20 / min ε 1)
      have := le_div_self (by norm_num : (0 : ℝ) ≤ 20) (by positivity) (min_le_right ε 1)
      push_cast [j]; linarith
    nlinarith
  have hT2 : Tendsto
      (fun A : ℕ ↦ 2 ^ ((1.5 : ℝ) * j) * Real.log (A : ℝ) * (A : ℝ) ^ (-((3 * (j : ℝ) - 1) * δ')))
      atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_const_mul_log_pow_rpow_neg (2 ^ ((1.5 : ℝ) * j)) 1 hc2
  have hT3 : Tendsto
      (fun A : ℕ ↦ 2 ^ ((0.8 : ℝ) * j) * (Real.log (A : ℝ)) ^ 3 *
        (A : ℝ) ^ (-(1.6 : ℝ) * j * δ'))
      atTop (nhds 0) := by
    simpa only [neg_mul] using tendsto_const_mul_log_pow_rpow_neg (2 ^ ((0.8 : ℝ) * j)) 3
      (by positivity : 0 < (1.6 : ℝ) * (j : ℝ) * δ')
  have hT4 : Tendsto
      (fun A : ℕ ↦ 2 ^ ((1 : ℝ) / 24) * Real.log (A : ℝ) * (A : ℝ) ^ (-(δ' / 12)))
      atTop (nhds 0) := by
    simpa only [pow_one] using
      tendsto_const_mul_log_pow_rpow_neg (2 ^ ((1 : ℝ) / 24)) 1 (by positivity : 0 < δ' / 12)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp <| (hT2.eventually (Iic_mem_nhds zero_lt_one)).and
    ((hT3.eventually (Iic_mem_nhds zero_lt_one)).and (hT4.eventually (Iic_mem_nhds zero_lt_one)))
  set A_thr : ℕ := max (max A₀ A₁) 4
  set C_big : ℝ := (C_typ + C_qvar) * α ^ e_j + 3 * C_typ
  set C_small : ℝ := 3 * max ((Real.log 2) ^ (1 - ε)) ((Real.log (A_thr : ℝ)) ^ (1 - ε))
  refine ⟨max C_big C_small, by positivity, fun {A} hA2 ↦ ?_⟩
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast hA2)
  have hrpow_pos : 0 < (Real.log (A : ℝ)) ^ (1 - ε) := Real.rpow_pos_of_pos hlogA_pos _
  by_cases hA_thr : A_thr ≤ A
  · obtain ⟨hK2, hR2, hlogR1, hR_le_A, hR_lb, hdens_A⟩ :=
      hquant ((le_max_left A₀ A₁ |>.trans (le_max_left _ 4)).trans hA_thr)
    obtain ⟨hbd2, hbd3, hbd4⟩ :=
      hA₁ A ((le_max_right A₀ A₁ |>.trans (le_max_left _ 4)).trans hA_thr)
    have hlog4 : 1 ≤ Real.log 4 := by
      have h1 : Real.log (2⁻¹ : ℝ) ≤ (2⁻¹ : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      rw [Real.log_inv] at h1
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hlogA1 : 1 ≤ Real.log (A : ℝ) := hlog4.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (le_max_right _ 4).trans hA_thr))
    set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
    set K := Nat.floor ((A : ℝ) ^ (2 * δ'))
    set R : ℝ := (X : ℝ) ^ (δ' / (100 * (k' : ℝ)))
    set η : ℝ := (Real.log R) ^ (-(10 : ℝ) / (j : ℝ))
    have hlogR_pos : 0 < Real.log R := by linarith
    have hlogR_ej : (Real.log R) ^ e_j ≤ α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by
      have hlogR_ge : α * Real.log (A : ℝ) ≤ Real.log R :=
        (Real.log_rpow hApos α).symm ▸ Real.log_le_log (by positivity) hR_lb
      calc (Real.log R) ^ e_j ≤ (α * Real.log (A : ℝ)) ^ e_j :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlogR_ge he_j_neg.le
        _ = α ^ e_j * (Real.log (A : ℝ)) ^ e_j := Real.mul_rpow hα.le hlogA_pos.le
        _ ≤ α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by gcongr
    have hK_neg_bd : ∀ {c : ℝ}, 0 ≤ c → (K : ℝ) ^ (-c) ≤ 2 ^ c * (A : ℝ) ^ (-(2 * δ' * c)) :=
      fun hc ↦ (floor_rpow_bounds (by
        have hA2K : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
        linarith [Nat.floor_le (by positivity : 0 ≤ (A : ℝ) ^ (2 * δ'))])).2.2.2 hc
    have ht1 : η ^ ((1.8 : ℝ) * j) ≤ α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by
      have h1 : η ^ ((1.8 : ℝ) * j) = (Real.log R) ^ (-(18 : ℝ)) := by
        dsimp only [η]; rw [← Real.rpow_mul hlogR_pos.le]; congr 1
        have hj0 : (j : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have : (0 : ℝ) < 20 / (j : ℝ) := by positivity
      rw [h1]; exact (Real.rpow_le_rpow_of_exponent_le hlogR1 (by dsimp only [e_j]; linarith)).trans
        hlogR_ej
    have ht2 : (A : ℝ) ^ δ' * (K : ℝ) ^ (-(1.5 : ℝ) * j) ≤ (Real.log (A : ℝ)) ^ (-(1 - ε)) :=
      le_log_rpow_neg_of_mul_log_le hlogA1 hε <| by
        have hK_neg : (K : ℝ) ^ (-(1.5 : ℝ) * j) ≤
            2 ^ ((1.5 : ℝ) * j) * (A : ℝ) ^ (-3 * (j : ℝ) * δ') := by
          simpa only [show -(1.5 : ℝ) * (j : ℝ) = -((1.5 : ℝ) * (j : ℝ)) by ring,
            show -(2 * δ' * ((1.5 : ℝ) * j)) = -3 * (j : ℝ) * δ' by ring] using
            hK_neg_bd (c := (1.5 : ℝ) * j) (by positivity)
        calc _ ≤ ((A : ℝ) ^ δ' * (2 ^ ((1.5 : ℝ) * j) * (A : ℝ) ^ (-3 * (j : ℝ) * δ'))) *
                Real.log (A : ℝ) := by gcongr
          _ = 2 ^ ((1.5 : ℝ) * j) * Real.log (A : ℝ) * (A : ℝ) ^ (-((3 * (j : ℝ) - 1) * δ')) := by
              rw [show (A : ℝ) ^ δ' * (2 ^ ((1.5 : ℝ) * j) * (A : ℝ) ^ (-3 * (j : ℝ) * δ')) *
                  Real.log (A : ℝ) = 2 ^ ((1.5 : ℝ) * j) * Real.log (A : ℝ) *
                  ((A : ℝ) ^ δ' * (A : ℝ) ^ (-3 * (j : ℝ) * δ')) by ring,
                ← Real.rpow_add hApos]; congr 2; ring
          _ ≤ 1 := hbd2
    have ht3 : η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) ≤
        (Real.log (A : ℝ)) ^ (-(1 - ε)) := le_log_rpow_neg_of_mul_log_le hlogA1 hε <| by
      have hη_eq : η ^ (-(0.2 : ℝ) * j) = (Real.log R) ^ 2 := by
        dsimp only [η]; rw [← Real.rpow_mul hlogR_pos.le, ← Real.rpow_natCast (Real.log R) 2]
        congr 1; have hj0 : (j : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have hlogR_A : Real.log R ≤ Real.log (A : ℝ) := Real.log_le_log (by linarith) hR_le_A
      have hK_neg : (K : ℝ) ^ (-(0.8 : ℝ) * j) ≤
          2 ^ ((0.8 : ℝ) * j) * (A : ℝ) ^ (-(1.6 : ℝ) * j * δ') := by
        simpa only [show -(0.8 : ℝ) * (j : ℝ) = -((0.8 : ℝ) * (j : ℝ)) by ring,
          show -(2 * δ' * ((0.8 : ℝ) * j)) = -(1.6 : ℝ) * j * δ' by ring] using
          hK_neg_bd (c := (0.8 : ℝ) * j) (by positivity)
      calc _ ≤ ((Real.log (A : ℝ)) ^ 2 * (2 ^ ((0.8 : ℝ) * j) *
              (A : ℝ) ^ (-(1.6 : ℝ) * j * δ'))) * Real.log (A : ℝ) := by rw [hη_eq]; gcongr
        _ = 2 ^ ((0.8 : ℝ) * j) * (Real.log (A : ℝ)) ^ 3 * (A : ℝ) ^ (-(1.6 : ℝ) * j * δ') := by
            ring
        _ ≤ 1 := hbd3
    have ht4 : (K : ℝ) ^ (-(1 : ℝ) / 24) ≤ (Real.log (A : ℝ)) ^ (-(1 - ε)) :=
      le_log_rpow_neg_of_mul_log_le hlogA1 hε <| by
        have hK_neg : (K : ℝ) ^ (-(1 : ℝ) / 24) ≤
            2 ^ ((1 : ℝ) / 24) * (A : ℝ) ^ (-(δ' / 12)) := by
          simpa only [show -(1 : ℝ) / 24 = -((1 : ℝ) / 24) by ring,
            show -(2 * δ' * ((1 : ℝ) / 24)) = -(δ' / 12) by ring] using
            hK_neg_bd (c := (1 : ℝ) / 24) (by norm_num)
        exact (mul_le_mul_of_nonneg_right hK_neg hlogA_pos.le).trans_eq (by ring) |>.trans hbd4
    have hqvar : C_qvar / (η ^ 2 * Real.log R) ≤
        C_qvar * α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by
      have h1 : (η ^ 2 * Real.log R)⁻¹ = (Real.log R) ^ e_j := by
        dsimp only [η, e_j]
        rw [← Real.rpow_natCast ((Real.log R) ^ (-(10 : ℝ) / (j : ℝ))) 2,
          ← Real.rpow_mul hlogR_pos.le]
        conv_lhs => arg 1; rhs; rw [← Real.rpow_one (Real.log R)]
        rw [← Real.rpow_add hlogR_pos, ← Real.rpow_neg hlogR_pos.le]; congr 1; ring
      rw [div_eq_mul_inv, h1]
      exact (mul_le_mul_of_nonneg_left hlogR_ej hC_qvar.le).trans_eq (by ring)
    have hsub := filter_hasseExceptionalSet_subset A (R := R) (X := (X : ℝ))
      (t := (c_lb / 2) * η * Real.log R) (by positivity)
    have hratio : (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) /
        (A : ℝ) ≤ C_big / (Real.log (A : ℝ)) ^ (1 - ε) := by
      have h1 := (div_le_div_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)) hApos.le).trans
        (hdens_A (by positivity : 0 < η))
      have hsum := mul_le_mul_of_nonneg_left (show η ^ ((1.8 : ℝ) * j) +
          (A : ℝ) ^ δ' * (K : ℝ) ^ (-(1.5 : ℝ) * j) +
          η ^ (-(0.2 : ℝ) * j) * (K : ℝ) ^ (-(0.8 : ℝ) * j) + (K : ℝ) ^ (-(1 : ℝ) / 24) ≤
          α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) +
            3 * (Real.log (A : ℝ)) ^ (-(1 - ε)) by linarith) hC_typ.le
      conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hlogA_pos.le]
      have : C_big * (Real.log (A : ℝ)) ^ (-(1 - ε)) =
          C_typ * (α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) +
            3 * (Real.log (A : ℝ)) ^ (-(1 - ε))) +
          C_qvar * α ^ e_j * (Real.log (A : ℝ)) ^ (-(1 - ε)) := by dsimp only [C_big]; ring
      linarith
    exact ((div_le_iff₀ hApos).mp hratio).trans (by
      rw [div_mul_eq_mul_div]; gcongr; exact le_max_left _ _)
  · push Not at hA_thr
    have hlog_le : (Real.log (A : ℝ)) ^ (1 - ε) ≤
        max ((Real.log 2) ^ (1 - ε)) ((Real.log (A_thr : ℝ)) ^ (1 - ε)) := by
      by_cases h1ε : 0 ≤ 1 - ε
      · exact (Real.rpow_le_rpow hlogA_pos.le
          (Real.log_le_log hApos (by exact_mod_cast hA_thr.le)) h1ε).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num))
          (Real.log_le_log (by norm_num) (by exact_mod_cast hA2)) (le_of_not_ge h1ε)).trans
          (le_max_left _ _)
    have hcard_le : (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) ≤
        3 * (A : ℝ) := by
      have h1 : (((Finset.Icc (-(A : ℤ)) A).filter (· ∈ hasseExceptionalSet)).card : ℝ) ≤
          ((Finset.Icc (-(A : ℤ)) A).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have h2 : ((Finset.Icc (-(A : ℤ)) A).card : ℝ) = 2 * (A : ℝ) + 1 := by
        rw [Int.card_Icc, show (A : ℤ) + 1 - -(A : ℤ) = ((2 * A + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]; push_cast; ring
      linarith [show (1 : ℝ) ≤ (A : ℝ) by exact_mod_cast (by omega : 1 ≤ A)]
    exact (le_div_iff₀ hrpow_pos).mpr <|
      (mul_le_mul hcard_le hlog_le hrpow_pos.le (by positivity)).trans <|
        (show 3 * (A : ℝ) * max ((Real.log 2) ^ (1 - ε)) ((Real.log (A_thr : ℝ)) ^ (1 - ε)) =
          C_small * (A : ℝ) by dsimp only [C_small]; ring).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hApos.le)

/-- Under `SixCubesQuantitativeHLHConjecture 0 δ k`, for any $g : \mathbb{Z} \to \mathbb{R}$ with
$g(a) \to 0$ as $|a| \to \infty$, almost all locally admissible integers
$a \not\equiv \pm 4 \pmod 9$ admit a finite set $S \subset \mathbb{Z}^3$ of solutions to
$y_0^3 + y_1^3 + y_2^3 = a$ with $|S| \ge g(a) \log(1 + |a|)$. -/
theorem card_solutions_ge_mul_log_almost_every_int {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (hHLH : SixCubesQuantitativeHLHConjecture 0 δ k) (g : ℤ → ℝ)
    (hg : Filter.Tendsto g Filter.cofinite (nhds 0)) :
    Filter.Tendsto
      (fun A : ℕ ↦
        (((Finset.Icc (-(A : ℤ)) A).filter fun a ↦
          ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
            ¬ ∃ S : Finset (Fin 3 → ℤ),
              (∀ y ∈ S, sumThreeCubes y = a) ∧
                g a * Real.log (1 + (|a| : ℝ)) ≤ (S.card : ℝ)).card : ℝ) /
          (2 * (A : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  set k' : ℕ := max k 5000
  have hk'1 : 1 ≤ k' := hk.trans (le_max_left k 5000)
  set δ' : ℝ := min δ (1 / 480)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨c_lb, hc_lb, C_typ, hC_typ, C_qvar, _, A₀, hA₀2, hquant⟩ :=
    exists_quant_small_repCount_density_le 40 (by decide) hδ'0
      ((min_le_right δ (1 / 480)).trans_eq (by norm_num)) (le_max_right _ _)
      (hHLH.mono (min_le_left _ _) (le_max_left _ _))
  obtain ⟨_, _, C_inf, _, _, _, hC_inf, _, _, _, hInf, _⟩ := exists_nuStar_constants
  set c₂ : ℝ := (c_lb * δ') / (1200 * C_inf * (k' : ℝ))
  have hc₂ : 0 < c₂ := by positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  set η : ℝ := min (1 / 2) ((ε / (8 * C_typ)) ^ ((1 : ℝ) / 72))
  have hη : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hη72 : C_typ * η ^ (72 : ℝ) ≤ ε / 8 := by
    have hpow : η ^ (72 : ℝ) ≤ ε / (8 * C_typ) :=
      (Real.rpow_le_rpow hη.le (min_le_right _ _) (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul (by positivity)]; norm_num)
    exact (mul_le_mul_of_nonneg_left hpow hC_typ.le).trans_eq (by field_simp)
  have hFg_fin : ({a : ℤ | c₂ * η < g a}).Finite := by
    have hmem : {a : ℤ | g a < c₂ * η} ∈ cofinite := hg (Iio_mem_nhds (by positivity))
    refine (mem_cofinite.mp hmem).subset fun a ha ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at ha ⊢; exact ha.le
  set F_g : Finset ℤ := hFg_fin.toFinset
  have htyp_tend := tendsto_const_mul_zero C_typ
    (tendsto_typ_err (α := δ') (γ := 2 * δ') (by positivity) (by nlinarith) η)
  have hR_tend : Tendsto
      (fun A : ℕ ↦ (Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ (δ' / (100 * (k' : ℝ))))
      atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨A₁, hA₁⟩ := tendsto_atTop_atTop.mp
      (tendsto_rpow_natCast_atTop (by positivity : 0 < δ' / (300 * (k' : ℝ)))) B
    exact ⟨max A₁ A₀, fun A hA ↦ (hA₁ A ((le_max_left A₁ A₀).trans hA)).trans
      (hquant ((le_max_right A₁ A₀).trans hA)).2.2.2.2.1⟩
  have hqvar_tend : Tendsto (fun A : ℕ ↦ C_qvar / (η ^ 2 * Real.log
      ((Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ (δ' / (100 * (k' : ℝ)))))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_log_atTop.comp hR_tend).const_mul_atTop (pow_pos hη 2))
  have hFg_tend : Tendsto (fun A : ℕ ↦ (F_g.card : ℝ) / (2 * (A : ℝ) + 1)) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (F_g.card : ℝ))
    filter_upwards [eventually_ge_atTop 1] with A hA
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop A₀).and
    ((htyp_tend.eventually (Iic_mem_nhds (by linarith : 0 < ε / 8))).and
      ((hqvar_tend.eventually (Iic_mem_nhds (by linarith : 0 < ε / 4))).and
        (hFg_tend.eventually (Iic_mem_nhds (by linarith : 0 < ε / 4)))))
  refine ⟨A₁, fun A hA ↦ ?_⟩
  obtain ⟨hA_A₀, htyp_le, hqvar_le, hFg_le⟩ := hA₁ A hA
  obtain ⟨_, hR2, _, _, hR_lb, hdens_A⟩ := hquant hA_A₀
  have hA2 : 2 ≤ A := hA₀2.trans hA_A₀
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  set X := Nat.ceil ((A : ℝ) ^ ((1 : ℝ) / 3))
  set K := Nat.floor ((A : ℝ) ^ (2 * δ'))
  set R : ℝ := (X : ℝ) ^ (δ' / (100 * (k' : ℝ)))
  set E_bad := (Finset.Icc (-(A : ℤ)) A).filter fun a ↦
    ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧ ¬ ∃ S : Finset (Fin 3 → ℤ),
      (∀ y ∈ S, sumThreeCubes y = a) ∧ g a * Real.log (1 + (|a| : ℝ)) ≤ (S.card : ℝ)
  set E_rep := (Finset.Icc (-(A : ℤ)) A).filter fun a ↦
    ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) ∧
      repCountWeighted a (nuStar R) (X : ℝ) < (c_lb / 2) * η * Real.log R
  have hcover : E_bad ⊆ F_g ∪ E_rep := fun a ha ↦ by
    obtain ⟨ha_icc, hmod, hnoS⟩ := Finset.mem_filter.mp ha
    by_cases ha_Fg : a ∈ F_g
    · exact Finset.mem_union_left _ ha_Fg
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha_icc, hmod, ?_⟩)
      by_contra! hrep_ge
      have hg_le : g a ≤ c₂ * η := by
        by_contra! hgt; exact ha_Fg (hFg_fin.mem_toFinset.mpr hgt)
      set B_R := annularSupportBound (nuStar R)
      set Box := Fintype.piFinset fun _ : Fin 3 ↦
        Finset.Icc (-((B_R * X : ℕ) : ℤ)) (B_R * X : ℕ)
      set S := Box.filter fun y ↦ sumThreeCubes y = a
      have ha_leA : (|a| : ℝ) ≤ (A : ℝ) := by
        exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp ha_icc)
      have hlog_cmp : Real.log (1 + (|a| : ℝ)) ≤ (600 * (k' : ℝ) / δ') * Real.log R := by
        have h1a : 1 + (|a| : ℝ) ≤ (A : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
          nlinarith
        have hlog1 : Real.log (1 + (|a| : ℝ)) ≤ 2 * Real.log (A : ℝ) :=
          (Real.log_le_log (by positivity) h1a).trans_eq (by rw [Real.log_pow]; norm_num)
        have hlog2 : (δ' / (300 * (k' : ℝ))) * Real.log (A : ℝ) ≤ Real.log R :=
          (Real.log_rpow hApos _).symm ▸ Real.log_le_log (by positivity) hR_lb
        have : (k' : ℝ) ≠ 0 := by positivity
        have : δ' ≠ 0 := hδ'0.ne'
        calc Real.log (1 + (|a| : ℝ)) ≤ 2 * Real.log (A : ℝ) := hlog1
          _ = (600 * (k' : ℝ) / δ') * ((δ' / (300 * (k' : ℝ))) * Real.log (A : ℝ)) := by
              field_simp; ring
          _ ≤ (600 * (k' : ℝ) / δ') * Real.log R := by gcongr
      have hS_ge : g a * Real.log (1 + (|a| : ℝ)) ≤ (S.card : ℝ) := by
        have hlog1a_nn : 0 ≤ Real.log (1 + (|a| : ℝ)) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (|a| : ℝ) by positivity])
        have : (k' : ℝ) ≠ 0 := by positivity
        have : δ' ≠ 0 := hδ'0.ne'
        have : C_inf ≠ 0 := hC_inf.ne'
        calc g a * Real.log (1 + (|a| : ℝ))
            ≤ (c₂ * η) * ((600 * (k' : ℝ) / δ') * Real.log R) :=
              (mul_le_mul_of_nonneg_right hg_le hlog1a_nn).trans (by gcongr)
          _ = ((c_lb / 2) * η * Real.log R) / C_inf := by dsimp only [c₂]; field_simp; ring
          _ ≤ repCountWeighted a (nuStar R) (X : ℝ) / C_inf := by gcongr
          _ ≤ (S.card : ℝ) := (div_le_iff₀ hC_inf).mpr
              (repCountWeighted_le_card_box_mul hR2 (Nat.ceil_pos.mpr (by positivity)) hInf)
      exact hnoS ⟨S, fun y hy ↦ (Finset.mem_filter.mp hy).2, hS_ge⟩
  have hrep_bd : (E_rep.card : ℝ) / (A : ℝ) ≤ ε / 2 := by
    have h1 := hdens_A hη
    rw [show (1.8 : ℝ) * ((40 : ℕ) : ℝ) = 72 by norm_num,
      show -(1.5 : ℝ) * ((40 : ℕ) : ℝ) = -(60 : ℝ) by norm_num,
      show -(0.2 : ℝ) * ((40 : ℕ) : ℝ) = -(8 : ℝ) by norm_num,
      show -(0.8 : ℝ) * ((40 : ℕ) : ℝ) = -(32 : ℝ) by norm_num] at h1
    have hmul : C_typ * (η ^ (72 : ℝ) + ((A : ℝ) ^ δ' * (K : ℝ) ^ (-(60 : ℝ)) +
        η ^ (-(8 : ℝ)) * (K : ℝ) ^ (-(32 : ℝ)) + (K : ℝ) ^ (-(1 : ℝ) / 24))) ≤
        ε / 8 + ε / 8 := by rw [mul_add]; exact add_le_add hη72 htyp_le
    dsimp only [X, K, R] at h1 hmul ⊢; linarith
  have h1 : (E_bad.card : ℝ) ≤ (F_g.card : ℝ) + (E_rep.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h2 : (E_rep.card : ℝ) / (2 * (A : ℝ) + 1) ≤ (E_rep.card : ℝ) / (A : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hApos (by linarith)
  have h3 : (E_bad.card : ℝ) / (2 * (A : ℝ) + 1) ≤
      (F_g.card : ℝ) / (2 * (A : ℝ) + 1) + (E_rep.card : ℝ) / (2 * (A : ℝ) + 1) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h1 (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

end Papers.arxiv_2304_08674
