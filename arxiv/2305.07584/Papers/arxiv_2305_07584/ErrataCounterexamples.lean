module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SigmoidRegularity
public import Papers.arxiv_2305_07584.AdaptiveDescent
public import Papers.arxiv_2305_07584.DynamicCaching
public import Papers.arxiv_2305_07584.Smoothness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies

This module proves compiling genuine-carrier counterexamples on `CachingJointSpace`,
`retrievalDelayRate`, `relaxedCachingCost`, `relaxedRsuConstraint`, `relaxedMbsConstraint`, and
`sasrecOutputProb` for discrepancies in `FINAL_VERSION.tex`:

- `eq5_rate_numerator_counterexample`: Section 3.2 Eq. (5) numerator vs. inverse-rate placement
  of `γMR, γMM, γCM` in `retrievalDelayRate` / `retrievalDelayPoly`.
- `eq28_omitted_sum_counterexample`: Section 6.2 Eq. (28) omitted block summations on
  `relaxedCachingCost`.
- `prop2_strict_counterexample_at_zero` and `prop2_part2_counterexample_zero_grad`: Section 6.2
  Proposition 2 closed-interval strictness at `η = 0` and misplaced `w_{x̃_r} ≠ 0` conclusion.
- `eq32a_wrong_lip_counterexample` and `eq33_wrong_lip_counterexample`: Section 6.2 Eqs. (32a)
  and (33) copy-paste `λr` typo in the MBS step-size bounds on `relaxedMbsConstraint` /
  `relaxedCachingCostGradMbs`.
- `eq35b_omitted_eta2_counterexample`: Section 6.2 Eq. (35b) omitted feasible step-size bounds
  `η_r^2, η_m^2`.
- `prop3_literal_counterexample`: Section 6.2 Proposition 3 & Appendix D non-vanishing
  `η ‖∇L‖ = Θ(1)` remainder for all `η > 0`.
- `alg1_double_sigmoid_range_strict_subinterval`: Algorithm 1 Step 11 double `Real.sigmoid`
  application compressing outputs strictly into `(1 / 2, Real.sigmoid 1)`.

## Source correspondence

- `FINAL_VERSION.tex`: Section 3.2 Eq. (5), Section 5.2 Alg. 1
  Step 11, Section 6.2 Eqs. (28), (32a), (33), (35b), Propositions 2–3, and Appendices C–D.
-/

namespace Papers.arxiv_2305_07584

open Filter Topology
open scoped RealInnerProductSpace

public section

noncomputable section

section AdditionalErrata

/-- Concrete counterexample showing that placing transmission rates `γMR, γMM, γCM` directly in
the numerator of `retrievalDelayPoly` differs from the inverse-rate six-tier delay
`retrievalDelayRate` (`11 / 100 ≠ 110` at `M = R = F = 1`, Table I rates
`γMR = 100, γMM = 50, γCM = 10` satisfying `γMR ≥ γMM > γCM`, `fileSize = ![1]`,
`x = 0`, `y = 0`). -/
theorem eq5_rate_numerator_counterexample :
    let localMbs : Fin 1 → Fin 1 := fun _ ↦ 0
    let fileSize : Fin 1 → ℝ := ![1]
    let x : Fin 1 → Fin 1 → ℝ := 0
    let y : Fin 1 → Fin 1 → ℝ := 0
    retrievalDelayRate localMbs 100 50 10 fileSize x y 0 0 = 11 / 100 ∧
    retrievalDelayPoly localMbs 100 50 10 fileSize x y 0 0 = 110 ∧
    retrievalDelayRate localMbs 100 50 10 fileSize x y 0 0 ≠
      retrievalDelayPoly localMbs 100 50 10 fileSize x y 0 0 := by
  intro localMbs fileSize x y
  have hcluster : clusterRsus localMbs (localMbs 0) = Finset.univ := by
    ext r; fin_cases r; simp [localMbs]
  have hrate : retrievalDelayRate localMbs 100 50 10 fileSize x y 0 0 = 11 / 100 := by
    rw [retrievalDelayRate_eq_retrievalDelayPoly, retrievalDelayPoly_def, hcluster]
    simp [fileSize, x, y, localMbs]; norm_num
  have hpoly : retrievalDelayPoly localMbs 100 50 10 fileSize x y 0 0 = 110 := by
    rw [retrievalDelayPoly_def, hcluster]; simp [fileSize, x, y, localMbs]; norm_num
  refine ⟨hrate, hpoly, ?_⟩
  rw [hrate, hpoly]; norm_num

private lemma sigmoid_neg_seven_halves_lt : Real.sigmoid (-7 / 2 : ℝ) < 1 / 30 := by
  rw [Real.sigmoid_def]
  have hneg : -(-7 / 2 : ℝ) = 7 / 2 := by ring
  rw [hneg]
  have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp7 : (29 : ℝ) ^ 2 < Real.exp 7 := by
    have hpow7 : (27 / 10 : ℝ) ^ 7 < Real.exp 7 := by
      calc (27 / 10 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := by gcongr
        _ = Real.exp (7 * 1) := (Real.exp_nat_mul 1 7).symm
        _ = Real.exp 7 := by ring_nf
    linarith [show (29 : ℝ) ^ 2 < (27 / 10 : ℝ) ^ 7 by norm_num]
  have hexp_half : (29 : ℝ) < Real.exp (7 / 2) := by
    have hsq : Real.exp (7 / 2) ^ 2 = Real.exp 7 := by
      rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (7 / 2), hexp7, hsq]
  have hexp4 : (30 : ℝ) < 1 + Real.exp (7 / 2) := by linarith
  have hinv := (inv_lt_inv₀ (by positivity : (0 : ℝ) < 1 + Real.exp (7 / 2))
    (by norm_num : (0 : ℝ) < 30)).mpr hexp4
  have hdiv : (1 + Real.exp (7 / 2))⁻¹ < 1 / 30 := by
    simpa [one_div] using hinv
  exact hdiv

/-- Counterexample showing on the genuine `relaxedCachingCost` objective (`CachingJointSpace 1 2 1`
with physical-order delays `τMR = 1/100, τMM = 1/50, τCM = 1/20`) that omitting `∑ r ∈ R` and
`∑ m ∈ M` in Eq. (28)'s denominator admits a positive penalty `β` satisfying Eq. (29) and a step
size `η` satisfying the unsummed `(r = 0, m = 0)` inequality that strictly increases
`relaxedCachingCost`. -/
theorem eq28_omitted_sum_counterexample :
    ∃ (localMbs : Fin 2 → Fin 1) (τMR τMM τCM : ℝ) (fileSize : Fin 1 → ℝ)
      (capRSU : Fin 2 → ℝ) (capMBS : Fin 1 → ℝ) (reqProb : Fin 1 → Fin 1 → ℝ)
      (resTime : Fin 1 → Fin 2 → ℝ) (z : CachingJointSpace 1 2 1) (β η : ℝ),
      0 < τMR ∧ τMR ≤ τMM ∧ τMM + τMR ≤ τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f ∧ reqProb v f ≤ 1) ∧ (∀ v r, 0 < resTime v r) ∧
      0 < β ∧
      IsValidBetaObj (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
        (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z) β ∧
      0 ≤ η ∧
      let Lw := costGradLipConst 1 τMR τMM τCM fileSize reqProb resTime
      let w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
      let φ := penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
      let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z
      η ≤ 2 * (‖w‖ ^ 2 + β * φ) / (Lw * (‖g.ofLp.1 0‖ ^ 2 + ‖g.ofLp.2 0‖ ^ 2)) ∧
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z <
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z g) := by
  let localMbs : Fin 2 → Fin 1 := ![0, 0]
  let fileSize : Fin 1 → ℝ := ![1]
  let capRSU : Fin 2 → ℝ := ![1 / 10, 1]
  let capMBS : Fin 1 → ℝ := ![1 / 4]
  let reqProb : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let resTime : Fin 1 → Fin 2 → ℝ := fun _ r ↦ if r = 0 then 10 else 1
  let z : CachingJointSpace 1 2 1 := 0
  let β : ℝ := 33 / 50
  let η : ℝ := 3500
  let w := relaxedCachingCostGrad localMbs (1 / 100) (1 / 50) (1 / 20) fileSize reqProb resTime z
  let g := penaltyObjectiveGrad localMbs (1 / 100) (1 / 50) (1 / 20) fileSize capRSU capMBS
    reqProb resTime β z
  let φ := penaltyCrossInner localMbs (1 / 100) (1 / 50) (1 / 20) fileSize capRSU capMBS
    reqProb resTime z
  let Lw := costGradLipConst 1 (1 / 100) (1 / 50) (1 / 20) fileSize reqProb resTime
  have hs0 : ∀ r', Real.sigmoid (z.ofLp.1 r' 0) = 1 / 2 := fun r' ↦ by
    simp [z, Real.sigmoid_zero]
  have hm0 : ∀ m', Real.sigmoid (z.ofLp.2 m' 0) = 1 / 2 := fun m' ↦ by
    simp [z, Real.sigmoid_zero]
  have hd0 : ∀ r', deriv Real.sigmoid (z.ofLp.1 r' 0) = 1 / 4 := fun r' ↦ by
    simp [z, Real.deriv_sigmoid, Real.sigmoid_zero]; norm_num
  have hdm0 : ∀ m', deriv Real.sigmoid (z.ofLp.2 m' 0) = 1 / 4 := fun m' ↦ by
    simp [z, Real.deriv_sigmoid, Real.sigmoid_zero]; norm_num
  have hclus : ∀ r, clusterRsus localMbs (localMbs r) = Finset.univ := fun r ↦ by
    ext r'; fin_cases r <;> fin_cases r' <;> simp [clusterRsus_def, localMbs]
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have herm0 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hrp00 : retrievalDelayRsuPartial localMbs (1 / 100) (1 / 50) (1 / 20) fileSize z 0 0 0 =
      -1 / 160 := by
    rw [retrievalDelayRsuPartial_def, hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her0, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hrp10 : retrievalDelayRsuPartial localMbs (1 / 100) (1 / 50) (1 / 20) fileSize z 1 0 0 =
      -1 / 400 := by
    rw [retrievalDelayRsuPartial_def, hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her0, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hrp01 : retrievalDelayRsuPartial localMbs (1 / 100) (1 / 50) (1 / 20) fileSize z 0 1 0 =
      -1 / 400 := by
    rw [retrievalDelayRsuPartial_def, hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her1, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hrp11 : retrievalDelayRsuPartial localMbs (1 / 100) (1 / 50) (1 / 20) fileSize z 1 1 0 =
      -1 / 160 := by
    rw [retrievalDelayRsuPartial_def, hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her1, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hmp0 : retrievalDelayMbsPartial localMbs (1 / 100) (1 / 50) (1 / 20) fileSize z 0 0 0 =
      -3 / 800 := by
    rw [retrievalDelayMbsPartial_def, hclus]
    simp only [hs0, hm0, hdm0, fileSize, herm0, Finset.prod_empty, Fin.prod_univ_two, localMbs,
      Matrix.cons_val_zero, ↓reduceIte]
    norm_num
  have hmp1 : retrievalDelayMbsPartial localMbs (1 / 100) (1 / 50) (1 / 20) fileSize z 1 0 0 =
      -3 / 800 := by
    rw [retrievalDelayMbsPartial_def, hclus]
    simp only [hs0, hm0, hdm0, fileSize, herm0, Finset.prod_empty, Fin.prod_univ_two, localMbs,
      Matrix.cons_val_one]
    norm_num
  have hw0_val : w.ofLp.1 0 0 = -13 / 200 := by
    dsimp only [w]
    rw [relaxedCachingCostGrad_fst, relaxedCachingCostGradRsu_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [reqProb, resTime, one_mul, hrp00, hrp10]
    norm_num
  have hw1_val : w.ofLp.1 1 0 = -1 / 32 := by
    dsimp only [w]
    rw [relaxedCachingCostGrad_fst, relaxedCachingCostGradRsu_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [reqProb, resTime, one_mul, hrp01, hrp11]
    norm_num
  have hwm_val : w.ofLp.2 0 0 = -33 / 800 := by
    dsimp only [w]
    rw [relaxedCachingCostGrad_snd, relaxedCachingCostGradMbs_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [reqProb, resTime, one_mul, hmp0, hmp1]
    norm_num
  have hP0 : relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) = 2 / 5 := by
    simp [z, relaxedRsuConstraint_apply, fileSize, capRSU, Real.sigmoid_zero]; norm_num
  have hP1 : relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1) = -1 / 2 := by
    simp [z, relaxedRsuConstraint_apply, fileSize, capRSU, Real.sigmoid_zero]; norm_num
  have hQ0 : relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) = 1 / 4 := by
    simp [z, relaxedMbsConstraint_apply, fileSize, capMBS, Real.sigmoid_zero]; norm_num
  have hp0 : relaxedRsuConstraintGrad fileSize (z.ofLp.1 0) 0 = 1 / 4 := by
    rw [relaxedRsuConstraintGrad_apply]
    simp only [fileSize, Matrix.cons_val_zero]
    rw [hd0]; norm_num
  have hq0 : relaxedMbsConstraintGrad fileSize (z.ofLp.2 0) 0 = 1 / 4 := by
    rw [relaxedMbsConstraintGrad_apply]
    simp only [fileSize, Matrix.cons_val_zero]
    rw [hdm0]; norm_num
  have hg0_val : g.ofLp.1 0 0 = 1 / 1000 := by
    dsimp only [g, β]
    rw [penaltyObjectiveGrad_fst, penaltyObjectiveGradRsu_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    have h0' : relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 20)
        fileSize reqProb resTime z 0 0 = -13 / 200 := by
      simpa [w, relaxedCachingCostGrad_fst] using hw0_val
    rw [h0', hP0, hp0, max_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num
  have hg1_val : g.ofLp.1 1 0 = -1 / 32 := by
    dsimp only [g, β]
    rw [penaltyObjectiveGrad_fst, penaltyObjectiveGradRsu_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    have h1' : relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 20)
        fileSize reqProb resTime z 1 0 = -1 / 32 := by
      simpa [w, relaxedCachingCostGrad_fst] using hw1_val
    rw [h1', hP1, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0)]; norm_num
  have hgm_val : g.ofLp.2 0 0 = 0 := by
    dsimp only [g, β]
    rw [penaltyObjectiveGrad_snd, penaltyObjectiveGradMbs_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hm' : relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 20)
        fileSize reqProb resTime z 0 0 = -33 / 800 := by
      simpa [w, relaxedCachingCostGrad_snd] using hwm_val
    rw [hm', hQ0, hq0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  have hwnorm : ‖w‖ ^ 2 = (-13 / 200) ^ 2 + (-1 / 32) ^ 2 + (-33 / 800) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [show ((WithLp.fst w).ofLp 0).ofLp 0 = w.ofLp.1 0 0 from rfl,
      show ((WithLp.fst w).ofLp 1).ofLp 0 = w.ofLp.1 1 0 from rfl,
      show ((WithLp.snd w).ofLp 0).ofLp 0 = w.ofLp.2 0 0 from rfl, hw0_val, hw1_val, hwm_val]
  have hφ_eq : φ =
      (2 / 5) * (1 / 4 * (-13 / 200)) + (1 / 4) * (1 / 4 * (-33 / 800)) := by
    dsimp only [φ]
    rw [penaltyCrossInner_def, Fin.sum_univ_two, Fin.sum_univ_one, hP0, hP1, hQ0]
    simp only [max_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 5),
      max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), zero_mul, add_zero]
    have hi0 : inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 0))
        (relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 20)
          fileSize reqProb resTime z 0) = 1 / 4 * (-13 / 200) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hp0]
      have h0' : relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 20)
          fileSize reqProb resTime z 0 0 = -13 / 200 := by
        simpa [w, relaxedCachingCostGrad_fst] using hw0_val
      rw [h0']; ring
    have him0 : inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 0))
        (relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 20)
          fileSize reqProb resTime z 0) = 1 / 4 * (-33 / 800) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hq0]
      have hm' : relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 20)
          fileSize reqProb resTime z 0 0 = -33 / 800 := by
        simpa [w, relaxedCachingCostGrad_snd] using hwm_val
      rw [hm']; ring
    rw [hi0, him0]
  have hnum_gt : (1 / 1100 : ℝ) < ‖w‖ ^ 2 + β * φ := by
    rw [hwnorm, hφ_eq]; dsimp only [β]; norm_num
  have hφ_neg : φ < 0 := by rw [hφ_eq]; norm_num
  have hvalidβ : IsValidBetaObj w φ β := by
    rw [isValidBetaObj_iff]
    refine Or.inr ⟨hφ_neg, ?_⟩
    rw [le_div_iff_of_neg hφ_neg]
    have hgt0 : (0 : ℝ) < ‖w‖ ^ 2 + β * φ := lt_trans (by norm_num) hnum_gt
    linarith [hgt0]
  have hg_sub_norm : ‖g.ofLp.1 0‖ ^ 2 + ‖g.ofLp.2 0‖ ^ 2 = (1 / 1000) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hg0_val, hgm_val]; norm_num
  have hLw_pos : 0 < Lw := by
    dsimp only [Lw]; rw [costGradLipConst_def]; refine Real.sqrt_pos.mpr ?_
    have hR : 0 < ((2 : ℕ) : ℝ) * ∑ f : Fin 1,
        ((∑ r : Fin 2, ∑ v : Fin 1, |reqProb v f * resTime v r|) *
          (retrievalDelayRsuPartialLip 1 2 (1 / 100) (1 / 50) (1 / 20) (fileSize f) : ℝ)) ^ 2 := by
      rw [Fin.sum_univ_one]
      have hl : 0 < (retrievalDelayRsuPartialLip 1 2 (1 / 100) (1 / 50) (1 / 20)
          (fileSize 0) : ℝ) := by
        rw [retrievalDelayRsuPartialLip_def]
        have hnn : 0 < ‖(1 / 100 : ℝ) * fileSize 0‖₊ := by simp [fileSize]
        exact NNReal.coe_pos.mpr (by positivity)
      have hsum_pos : 0 < ∑ r : Fin 2, ∑ v : Fin 1, |reqProb v 0 * resTime v r| := by
        rw [Fin.sum_univ_two, Fin.sum_univ_one]
        norm_num [reqProb, resTime]
      positivity
    have hM : 0 ≤ ((1 : ℕ) : ℝ) * ∑ f : Fin 1,
        ((∑ r : Fin 2, ∑ v : Fin 1, |reqProb v f * resTime v r|) *
          (retrievalDelayMbsPartialLip 1 2 (1 / 100) (1 / 50) (1 / 20) (fileSize f) : ℝ)) ^ 2 := by
      positivity
    linarith
  have hLw_le : Lw ≤ 1 / 2 := by
    dsimp only [Lw]; rw [costGradLipConst_def]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.sum_univ_one]
    have hlr : (retrievalDelayRsuPartialLip 1 2 (1 / 100) (1 / 50) (1 / 20) (fileSize 0) : ℝ) =
        (1 / 16) * ((1 / 100) * (1 + 2 + 13) + (1 / 100) * (2 + 5) +
          (1 / 50) * (1 + 2 + 4)) := by
      rw [retrievalDelayRsuPartialLip_def]
      norm_num [fileSize, Real.nnNorm_of_nonneg]
    have hlm : (retrievalDelayMbsPartialLip 1 2 (1 / 100) (1 / 50) (1 / 20) (fileSize 0) : ℝ) =
        (1 / 16) * ((1 / 100) * (1 + 2 + 9) + (1 / 100) * (2 + 4) +
          (1 / 50) * (1 + 2 + 4)) := by
      rw [retrievalDelayMbsPartialLip_def]
      norm_num [fileSize, Real.nnNorm_of_nonneg]
    simp only [reqProb, resTime, one_mul]
    rw [hlr, hlm]; norm_num
  refine ⟨localMbs, 1 / 100, 1 / 50, 1 / 20, fileSize, capRSU, capMBS, reqProb, resTime, z,
    β, η, by norm_num, by norm_num, by norm_num,
    fun f ↦ by fin_cases f; norm_num [fileSize],
    fun r ↦ by fin_cases r <;> norm_num [capRSU],
    fun m ↦ by fin_cases m; norm_num [capMBS],
    fun _ _ ↦ by norm_num [reqProb],
    fun _ r ↦ by fin_cases r <;> norm_num [resTime],
    by norm_num [β], hvalidβ, by norm_num [η], ?_, ?_⟩
  · dsimp only
    change η ≤ 2 * (‖w‖ ^ 2 + β * φ) / (Lw * (‖g.ofLp.1 0‖ ^ 2 + ‖g.ofLp.2 0‖ ^ 2))
    rw [hg_sub_norm, le_div_iff₀ (mul_pos hLw_pos (by norm_num))]
    have h1 : η * (Lw * (1 / 1000) ^ 2) ≤ (3500 : ℝ) * ((1 / 2) * (1 / 1000) ^ 2) := by
      dsimp only [η]; nlinarith [hLw_le]
    have h2 : (3500 : ℝ) * ((1 / 2) * (1 / 1000) ^ 2) = 7 / 4000 := by norm_num
    have h3 : (7 / 4000 : ℝ) ≤ 2 * (1 / 1100) := by norm_num
    have h4 : 2 * (1 / 1100 : ℝ) < 2 * (‖w‖ ^ 2 + β * φ) := by linarith [hnum_gt]
    change η * (Lw * (1 / 1000) ^ 2) ≤ 2 * (‖w‖ ^ 2 + β * φ)
    linarith [h1, h2, h3, h4]
  · have hWz : relaxedCachingCost localMbs (1 / 100) (1 / 50) (1 / 20)
        fileSize reqProb resTime z = 11 / 80 := by
      rw [relaxedCachingCost_def, expectedCachingCost_def, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.sum_univ_one]
      rw [retrievalDelayPoly_def, retrievalDelayPoly_def, hclus 0, hclus 1]
      simp only [sigmoidRsuVec_apply, sigmoidMbsVec_apply, hs0, hm0,
        Fin.prod_univ_two, Fin.prod_univ_one, reqProb, resTime, fileSize, one_mul,
        Matrix.cons_val_zero, ↓reduceIte, Fin.isValue, one_ne_zero]
      norm_num
    let z' := gdStep η z g
    let x0' : ℝ := z'.ofLp.1 0 0
    have hx0' : x0' = -7 / 2 := by
      dsimp only [x0', z']
      rw [gdStep_ofLp_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hg0_val]
      change z.ofLp.1 0 0 - 3500 * (1 / 1000) = -7 / 2
      have hz0 : z.ofLp.1 0 0 = 0 := rfl
      rw [hz0]; norm_num
    have hy0' : z'.ofLp.2 0 0 = 0 := by
      dsimp only [z']; rw [gdStep_ofLp_snd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgm_val]
      simp [z]
    have hsig_x0' : Real.sigmoid x0' < 1 / 30 := by
      rw [hx0']; exact sigmoid_neg_seven_halves_lt
    have h1mx0' : (29 / 30 : ℝ) < 1 - Real.sigmoid (z'.ofLp.1 0 0) := by
      change (29 / 30 : ℝ) < 1 - Real.sigmoid x0'
      linarith [hsig_x0']
    have h1mx1'_nonneg : 0 ≤ 1 - Real.sigmoid (z'.ofLp.1 1 0) :=
      sub_nonneg.mpr (Real.sigmoid_le_one _)
    let c0 : ℝ := 1 - Real.sigmoid (z'.ofLp.1 0 0)
    let c1 : ℝ := 1 - Real.sigmoid (z'.ofLp.1 1 0)
    have hc0 : (29 / 30 : ℝ) < c0 := h1mx0'
    have hc1 : 0 ≤ c1 := h1mx1'_nonneg
    have hprod_nn : 0 ≤ c0 * c1 := mul_nonneg (by linarith) hc1
    have hterm0 : (29 / 200 : ℝ) < (1 / 100 * (c0 + c0 * (1 / 2) + c0 * c1 * (1 / 2)) +
        (1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2) +
        (1 / 20 - 1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2)) * 10 := by
      have hl : (1 / 100 * (c0 + c0 * (1 / 2) + c0 * c1 * (1 / 2)) +
          (1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2) +
          (1 / 20 - 1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2)) * 10 =
          3 / 20 * c0 + 1 / 5 * (c0 * c1) := by ring
      rw [hl]; linarith
    have hterm1 : 0 ≤ (1 / 100 * (c1 + c1 * (1 / 2) + c0 * c1 * (1 / 2)) +
        (1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2) +
        (1 / 20 - 1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2)) * 1 := by
      have hl : (1 / 100 * (c1 + c1 * (1 / 2) + c0 * c1 * (1 / 2)) +
          (1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2) +
          (1 / 20 - 1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2)) * 1 =
          3 / 200 * c1 + 1 / 50 * (c0 * c1) := by ring
      rw [hl]; linarith
    have hsum_eq : relaxedCachingCost localMbs (1 / 100) (1 / 50) (1 / 20)
        fileSize reqProb resTime z' =
        (1 / 100 * (c0 + c0 * (1 / 2) + c0 * c1 * (1 / 2)) +
          (1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2) +
          (1 / 20 - 1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2)) * 10 +
        (1 / 100 * (c1 + c1 * (1 / 2) + c0 * c1 * (1 / 2)) +
          (1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2) +
          (1 / 20 - 1 / 50 - 1 / 100) * (c0 * c1) * (1 / 2)) * 1 := by
      rw [relaxedCachingCost_def, expectedCachingCost_def, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.sum_univ_one]
      rw [retrievalDelayPoly_def, retrievalDelayPoly_def, hclus 0, hclus 1]
      have hs0' : Real.sigmoid (z'.ofLp.1 0 0) = 1 - c0 := by dsimp only [c0]; ring
      have hs1' : Real.sigmoid (z'.ofLp.1 1 0) = 1 - c1 := by dsimp only [c1]; ring
      have hy0'' : Real.sigmoid (z'.ofLp.2 0 0) = 1 / 2 := by
        rw [hy0']; norm_num [Real.sigmoid_zero]
      have hlm1 : localMbs 1 = 0 := rfl
      simp only [sigmoidRsuVec_apply, sigmoidMbsVec_apply, Fin.prod_univ_one, Fin.prod_univ_two,
        Fin.sum_univ_one, hlm1, hy0'', reqProb, resTime, fileSize, one_mul, Matrix.cons_val_zero,
        ↓reduceIte, Fin.isValue, one_ne_zero, localMbs, hs0', hs1']
      ring
    have hWz' : (29 / 200 : ℝ) < relaxedCachingCost localMbs (1 / 100) (1 / 50) (1 / 20)
        fileSize reqProb resTime z' := by
      rw [hsum_eq]; linarith [hterm0, hterm1]
    linarith [hWz, hWz']

private lemma neg_ten_neighborhood_lipschitz (fileSize : Fin 2 → ℝ)
    (hsum : Real.sqrt (fileSize 0 ^ 2 + fileSize 1 ^ 2) ≤ 4) :
    ∀ u ∈ Metric.closedBall (WithLp.toLp 2 (-10 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) 2,
      ∀ v ∈ Metric.closedBall (WithLp.toLp 2 (-10 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) 2,
        ‖relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v‖ ≤
          (1 / 100 : ℝ) * ‖u - v‖ := by
  intro u hu v hv
  have hcoord_le : ∀ w ∈ Metric.closedBall
      (WithLp.toLp 2 (-10 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) 2,
      ∀ f : Fin 2, w f ≤ -8 := fun w hw f ↦ by
    have hdist : |w f - (-10)| ≤ 2 := by
      have h1 := PiLp.norm_apply_le (w - WithLp.toLp 2 (-10 : Fin 2 → ℝ)) f
      have h2 : ‖w - WithLp.toLp 2 (-10 : Fin 2 → ℝ)‖ ≤ 2 := by simpa [dist_eq_norm] using hw
      simpa [Real.norm_eq_abs] using h1.trans h2
    linarith [(abs_le.mp hdist).2]
  have h2deriv : ∀ t : ℝ, t ≤ -8 → |deriv (deriv Real.sigmoid) t| ≤ 1 / 1000 := fun t ht ↦ by
    have hs_pos : 0 < Real.sigmoid t := Real.sigmoid_pos t
    have hs_lt : Real.sigmoid t < 1 := Real.sigmoid_lt_one t
    have hs_ub : Real.sigmoid t < 1 / 1000 := by
      rw [Real.sigmoid_def]
      have hexp8 : (1000 : ℝ) < 1 + Real.exp (-t) := by
        have h25 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (5 / 2 : ℝ) ^ 8 ≤ Real.exp (-t) := by
          calc (5 / 2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := by gcongr
            _ = Real.exp (8 * 1) := (Real.exp_nat_mul 1 8).symm
            _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
        linarith [show (1000 : ℝ) < (5 / 2 : ℝ) ^ 8 by norm_num]
      simpa [one_div] using (inv_lt_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 1000)).mpr hexp8
    rw [Real.deriv_deriv_sigmoid]
    have h12 : |1 - 2 * Real.sigmoid t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h1s : |1 - Real.sigmoid t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos hs_pos]
    calc Real.sigmoid t * |1 - Real.sigmoid t| * |1 - 2 * Real.sigmoid t|
        ≤ Real.sigmoid t * 1 * 1 := by gcongr
      _ ≤ 1 / 1000 := by linarith
  have hseg : ∀ f : Fin 2, ∀ t ∈ Set.uIcc (u f) (v f),
      |deriv (deriv Real.sigmoid) t| ≤ 1 / 1000 := fun f t ht ↦ by
    have hu8 : u f ≤ -8 := hcoord_le u hu f
    have hv8 : v f ≤ -8 := hcoord_le v hv f
    rcases Set.mem_uIcc.mp ht with ⟨_, htu⟩ | ⟨_, htv⟩ <;>
      exact h2deriv t (by linarith)
  have hdiff : ∀ f : Fin 2,
      |deriv Real.sigmoid (u f) - deriv Real.sigmoid (v f)| ≤ (1 / 1000) * |u f - v f| := by
    intro f
    have hd : ∀ t ∈ Set.uIcc (v f) (u f),
        HasDerivAt (deriv Real.sigmoid) (deriv (deriv Real.sigmoid) t) t := fun t _ ↦ by
      rw [Real.deriv_deriv_sigmoid]; exact Real.hasDerivAt_deriv_sigmoid t
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℝ) (f := deriv Real.sigmoid) (f' := deriv (deriv Real.sigmoid))
      (fun t ht ↦ (hd t ht).hasDerivWithinAt)
      (fun t ht ↦ hseg f t (by rwa [Set.uIcc_comm]))
      (convex_uIcc (v f) (u f)) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmv
  have hsq :
      ‖relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v‖ ^ 2 ≤
        ((1 / 100 : ℝ) * ‖u - v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hterm : ∀ f : Fin 2,
        ‖(relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v) f‖ ^ 2 ≤
          fileSize f ^ 2 * ((1 / 1000 : ℝ) ^ 2 * ‖u - v‖ ^ 2) := fun f ↦ by
      have hd : (relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v) f =
          fileSize f * (deriv Real.sigmoid (u f) - deriv Real.sigmoid (v f)) := by
        change relaxedRsuConstraintGrad fileSize u f - relaxedRsuConstraintGrad fileSize v f = _
        simp only [relaxedRsuConstraintGrad_apply]; ring
      have hcoord : |u f - v f| ≤ ‖u - v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) f
      have hb : |deriv Real.sigmoid (u f) - deriv Real.sigmoid (v f)| ≤ (1 / 1000) * ‖u - v‖ :=
        (hdiff f).trans (mul_le_mul_of_nonneg_left hcoord (by norm_num))
      have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hb2
      rw [Real.norm_eq_abs, sq_abs, hd, mul_pow]
      nlinarith [sq_nonneg (fileSize f)]
    have hsum_sq : fileSize 0 ^ 2 + fileSize 1 ^ 2 ≤ 16 := by
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
      have hsq4 : Real.sqrt (fileSize 0 ^ 2 + fileSize 1 ^ 2) ^ 2 =
          fileSize 0 ^ 2 + fileSize 1 ^ 2 := Real.sq_sqrt (by positivity)
      linarith [hsq4, h4, show (4 : ℝ) ^ 2 = 16 by norm_num]
    calc ‖(relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v) 0‖ ^ 2 +
          ‖(relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v) 1‖ ^ 2
        ≤ fileSize 0 ^ 2 * ((1 / 1000 : ℝ) ^ 2 * ‖u - v‖ ^ 2) +
            fileSize 1 ^ 2 * ((1 / 1000 : ℝ) ^ 2 * ‖u - v‖ ^ 2) := add_le_add (hterm 0) (hterm 1)
      _ = (fileSize 0 ^ 2 + fileSize 1 ^ 2) * ((1 / 1000 : ℝ) ^ 2 * ‖u - v‖ ^ 2) := by ring
      _ ≤ 16 * ((1 / 1000 : ℝ) ^ 2 * ‖u - v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_sq (by positivity)
      _ ≤ ((1 / 100 : ℝ) * ‖u - v‖) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg ‖u - v‖]
  calc ‖relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v‖
      = Real.sqrt (‖relaxedRsuConstraintGrad fileSize u -
          relaxedRsuConstraintGrad fileSize v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((1 / 100 : ℝ) * ‖u - v‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (1 / 100 : ℝ) * ‖u - v‖ := Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))

/-- Genuine-carrier counterexample showing that using the local RSU Lipschitz constant `λr` in
Eq. (32a)'s denominator for `η_m^1` (instead of `λm`) admits a step size `η` satisfying Eq. (32a)
that strictly INCREASES the violated MBS constraint `Q_0` on a genuine caching network
(`M = R = V = 1`, `F = 2`, Table I latency ratios). -/
theorem eq32a_wrong_lip_counterexample :
    ∃ (localMbs : Fin 1 → Fin 1) (τMR τMM τCM : ℝ) (fileSize : Fin 2 → ℝ)
      (capRSU capMBS : Fin 1 → ℝ) (reqProb : Fin 1 → Fin 2 → ℝ) (resTime : Fin 1 → Fin 1 → ℝ)
      (Lr Lm β η : ℝ) (z : CachingJointSpace 1 1 2),
      0 < τMR ∧ τMR ≤ τMM ∧ τMM + τMR ≤ τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f ∧ reqProb v f ≤ 1) ∧ (∀ v r, 0 < resTime v r) ∧
      0 < Lr ∧
      (∀ u ∈ Metric.closedBall (z.ofLp.1 0) 2, ∀ v ∈ Metric.closedBall (z.ofLp.1 0) 2,
        ‖relaxedRsuConstraintGrad fileSize u - relaxedRsuConstraintGrad fileSize v‖ ≤
          Lr * ‖u - v‖) ∧
      TauCeti.HasLipschitzGrad Lm
        (relaxedMbsConstraint fileSize (capMBS 0)) (relaxedMbsConstraintGrad fileSize) ∧
      0 < relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) ∧
      betaMbs (relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 0))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z 0) ≤ β ∧
      0 ≤ η ∧
      let Qm := relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0)
      let qm := relaxedMbsConstraintGrad fileSize (z.ofLp.2 0)
      let wm := relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z 0
      let gm := penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z 0
      η ≤ 2 * (inner ℝ wm qm + β * max Qm 0 * ‖qm‖ ^ 2) / (Lr * ‖gm‖ ^ 2) ∧
      relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) <
        relaxedMbsConstraint fileSize (capMBS 0) (mbsGdStep η (z.ofLp.2 0) gm) := by
  let localMbs : Fin 1 → Fin 1 := ![0]
  let fileSize : Fin 2 → ℝ := ![2, 3]
  let capRSU : Fin 1 → ℝ := ![1]
  let capMBS : Fin 1 → ℝ := ![2]
  let reqProb : Fin 1 → Fin 2 → ℝ := fun _ f ↦ if f = 0 then 1 / 10 else 1
  let resTime : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 10
  let xr0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (-10 : Fin 2 → ℝ)
  let z : CachingJointSpace 1 1 2 :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ xr0), WithLp.toLp 2 (fun _ ↦ 0))
  let Lr : ℝ := 1 / 100
  let Lm : ℝ := constraintGradLipConst fileSize
  let β : ℝ := 8 / 5
  let η : ℝ := 20
  have hQ0 : relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) = 1 / 2 := by
    rw [relaxedMbsConstraint_apply, Fin.sum_univ_two]
    have h0 : z.ofLp.2 0 0 = 0 := rfl
    have h1 : z.ofLp.2 0 1 = 0 := rfl
    rw [h0, h1, Real.sigmoid_zero]; simp [fileSize, capMBS]; norm_num
  have hsig10 : Real.sigmoid (-10) < 1 / 1000 := by
    rw [Real.sigmoid_def, neg_neg]
    have hexp : (1000 : ℝ) < 1 + Real.exp 10 := by
      have hpow : (5 / 2 : ℝ) ^ 10 ≤ Real.exp 10 := by
        calc (5 / 2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := by gcongr; linarith [Real.exp_one_gt_d9]
          _ = Real.exp (10 * 1) := (Real.exp_nat_mul 1 10).symm
          _ = Real.exp 10 := by ring_nf
      linarith [show (1000 : ℝ) < (5 / 2 : ℝ) ^ 10 by norm_num]
    simpa [one_div] using (inv_lt_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 1000)).mpr hexp
  have hsig10_pos : 0 < Real.sigmoid (-10) := Real.sigmoid_pos _
  have hclus : clusterRsus localMbs (localMbs 0) = Finset.univ := by
    ext r; fin_cases r; simp [clusterRsus_def]
  have herm : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  let c : Fin 2 → ℝ := fun f ↦ 1 - Real.sigmoid (z.ofLp.1 0 f)
  have hc_bounds : ∀ f : Fin 2, 999 / 1000 < c f ∧ c f < 1 := fun f ↦ by
    have hxf : z.ofLp.1 0 f = -10 := by fin_cases f <;> rfl
    dsimp only [c]; rw [hxf]; constructor <;> linarith
  have hmp : ∀ f : Fin 2,
      retrievalDelayMbsPartial localMbs (1 / 100) (1 / 50) (1 / 10) fileSize z 0 0 f =
        -(1 / 40) * fileSize f * c f := fun f ↦ by
    rw [retrievalDelayMbsPartial_def, hclus, herm, Finset.prod_empty, Fin.prod_univ_one]
    have hy : z.ofLp.2 0 f = 0 := by fin_cases f <;> rfl
    have hdy : deriv Real.sigmoid (z.ofLp.2 0 f) = 1 / 4 := by
      rw [hy, Real.deriv_sigmoid]; norm_num [Real.sigmoid_zero]
    rw [hdy]
    have hlm : localMbs 0 = 0 := rfl
    have hcf : 1 - Real.sigmoid (z.ofLp.1 0 f) = c f := rfl
    simp only [hlm, ↓reduceIte, hcf]
    ring
  let wm := relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
    fileSize reqProb resTime z 0
  let qm := relaxedMbsConstraintGrad fileSize (z.ofLp.2 0)
  let gm := penaltyObjectiveGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
    fileSize capMBS reqProb resTime β z 0
  have hwm0 : wm 0 = -(1 / 20) * c 0 := by
    dsimp only [wm]; rw [relaxedCachingCostGradMbs_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      hmp 0]
    simp only [reqProb, resTime, fileSize, ↓reduceIte, Matrix.cons_val_zero]; ring
  have hwm1 : wm 1 = -(3 / 4) * c 1 := by
    dsimp only [wm]; rw [relaxedCachingCostGradMbs_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      hmp 1]
    have hf1 : fileSize 1 = 3 := rfl
    simp only [reqProb, resTime, hf1, one_ne_zero, ↓reduceIte]; ring
  have hqm0 : qm 0 = 1 / 2 := by
    dsimp only [qm]; rw [relaxedMbsConstraintGrad_apply]
    have hy : z.ofLp.2 0 0 = 0 := rfl
    rw [hy, Real.deriv_sigmoid]; norm_num [fileSize, Real.sigmoid_zero]
  have hqm1 : qm 1 = 3 / 4 := by
    dsimp only [qm]; rw [relaxedMbsConstraintGrad_apply]
    have hy : z.ofLp.2 0 1 = 0 := rfl
    rw [hy, Real.deriv_sigmoid]; norm_num [fileSize, Real.sigmoid_zero]
  have hinner : inner ℝ wm qm = wm 0 * (1 / 2) + wm 1 * (3 / 4) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hqm0, hqm1]; ring
  have hqnorm : ‖qm‖ ^ 2 = 13 / 16 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hqm0, hqm1]; norm_num
  have hgm0 : gm 0 = (2 / 5 : ℝ) - (1 / 20) * c 0 := by
    dsimp only [gm]; rw [penaltyObjectiveGradMbs_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hQ0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), hqm0]
    change wm 0 + β * (1 / 2) * (1 / 2) = _
    rw [hwm0]; dsimp only [β]; ring
  have hgm1 : gm 1 = (3 / 5 : ℝ) - (3 / 4) * c 1 := by
    dsimp only [gm]; rw [penaltyObjectiveGradMbs_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hQ0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), hqm1]
    change wm 1 + β * (1 / 2) * (3 / 4) = _
    rw [hwm1]; dsimp only [β]; ring
  have hgm0_bounds : 7 / 20 < gm 0 ∧ gm 0 < 8 / 20 := by
    have ⟨h0a, h0b⟩ := hc_bounds 0; rw [hgm0]; constructor <;> linarith
  have hgm1_bounds : -3 / 20 < gm 1 ∧ gm 1 < -14 / 100 := by
    have ⟨h1a, h1b⟩ := hc_bounds 1; rw [hgm1]; constructor <;> linarith
  have hgm_sq : ‖gm‖ ^ 2 < 1 / 5 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0sq : gm 0 ^ 2 ≤ (8 / 20 : ℝ) ^ 2 := by nlinarith [hgm0_bounds]
    have h1sq : gm 1 ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by nlinarith [hgm1_bounds]
    linarith
  have hinner_val : inner ℝ wm qm + β * max (1 / 2 : ℝ) 0 * ‖qm‖ ^ 2 > 1 / 20 := by
    rw [hinner, hwm0, hwm1, hqnorm, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have ⟨h0a, h0b⟩ := hc_bounds 0
    have ⟨h1a, h1b⟩ := hc_bounds 1
    dsimp only [β]; linarith
  have hfile_norm : Real.sqrt (fileSize 0 ^ 2 + fileSize 1 ^ 2) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num [fileSize]
  refine ⟨localMbs, 1 / 100, 1 / 50, 1 / 10, fileSize, capRSU, capMBS, reqProb, resTime,
    Lr, Lm, β, η, z, by norm_num, by norm_num, by norm_num,
    fun f ↦ by fin_cases f <;> norm_num [fileSize],
    fun r ↦ by fin_cases r; norm_num [capRSU],
    fun m ↦ by fin_cases m; norm_num [capMBS],
    fun _ f ↦ by fin_cases f <;> norm_num [reqProb],
    fun _ r ↦ by fin_cases r; norm_num [resTime],
    by norm_num [Lr], fun u hu v hv ↦ neg_ten_neighborhood_lipschitz fileSize
      hfile_norm u hu v hv,
    hasLipschitzGrad_relaxedMbsConstraint fileSize (capMBS 0), by rw [hQ0]; norm_num, ?_,
    by norm_num [η], ?_, ?_⟩
  · rw [betaMbs_def, hQ0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), hinner, hwm0, hwm1,
      hqnorm]
    have ⟨_, h0b⟩ := hc_bounds 0; have ⟨_, h1b⟩ := hc_bounds 1
    rw [div_le_iff₀ (by norm_num)]; dsimp only [β]; linarith
  · dsimp only
    rw [hQ0, show relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
        fileSize reqProb resTime z 0 = wm from rfl,
      show relaxedMbsConstraintGrad fileSize (z.ofLp.2 0) = qm from rfl,
      show penaltyObjectiveGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
        fileSize capMBS reqProb resTime β z 0 = gm from rfl]
    have hden_pos : 0 < Lr * ‖gm‖ ^ 2 := by
      have hgm0_ne : gm ≠ 0 := fun h ↦ by
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
        simp only [PiLp.zero_apply] at this; linarith [hgm0_bounds.1]
      exact mul_pos (by norm_num [Lr]) (sq_pos_of_pos (norm_pos_iff.mpr hgm0_ne))
    rw [le_div_iff₀ hden_pos]
    have hden_le : Lr * ‖gm‖ ^ 2 ≤ (1 / 100) * (1 / 5) :=
      mul_le_mul_of_nonneg_left hgm_sq.le (by norm_num [Lr])
    dsimp only [η]; nlinarith [hinner_val, hden_le]
  · have hy0' : mbsGdStep η (z.ofLp.2 0) gm 0 ≤ -7 := by
      rw [mbsGdStep_apply]; change z.ofLp.2 0 0 - 20 * gm 0 ≤ -7
      have : z.ofLp.2 0 0 = 0 := rfl
      rw [this]; linarith [hgm0_bounds.1]
    have hy1' : 14 / 5 ≤ mbsGdStep η (z.ofLp.2 0) gm 1 := by
      rw [mbsGdStep_apply]; change 14 / 5 ≤ z.ofLp.2 0 1 - 20 * gm 1
      have : z.ofLp.2 0 1 = 0 := rfl
      rw [this]; linarith [hgm1_bounds.2]
    have hsig1 : (14 / 15 : ℝ) < Real.sigmoid (14 / 5) := by
      rw [Real.sigmoid_def]
      have hpow : (27 / 10 : ℝ) ^ 3 ≤ Real.exp 3 := by
        calc (27 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr; linarith [Real.exp_one_gt_d9]
          _ = Real.exp (3 * 1) := (Real.exp_nat_mul 1 3).symm
          _ = Real.exp 3 := by ring_nf
      have hexp_neg : Real.exp (-14 / 5) < 1 / 14 := by
        rw [show (-14 / 5 : ℝ) = -(14 / 5) by ring, Real.exp_neg]
        have hpos : (14 : ℝ) < Real.exp (14 / 5) := by
          have h1 : (27 / 10 : ℝ) ^ 3 * Real.exp (-1 / 5) ≤ Real.exp (14 / 5) := by
            calc (27 / 10 : ℝ) ^ 3 * Real.exp (-1 / 5) ≤ Real.exp 3 * Real.exp (-1 / 5) :=
                  mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
              _ = Real.exp (3 + -1 / 5) := (Real.exp_add _ _).symm
              _ = Real.exp (14 / 5) := by ring_nf
          have h2 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
            linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
          have h14 : (14 : ℝ) < (27 / 10 : ℝ) ^ 3 * (4 / 5) := by norm_num
          nlinarith [h14]
        simpa [one_div] using (inv_lt_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 14)).mpr hpos
      have hposA : (0 : ℝ) < 1 + Real.exp (-14 / 5) := by positivity
      have hposB : (0 : ℝ) < 15 / 14 := by norm_num
      have hinv := (inv_lt_inv₀ hposB hposA).mpr (by linarith)
      norm_num [one_div] at hinv ⊢
      exact hinv
    have hsig_y1' : (14 / 15 : ℝ) < Real.sigmoid (mbsGdStep η (z.ofLp.2 0) gm 1) :=
      hsig1.trans_le (Real.sigmoid_strictMono.monotone hy1')
    have hsig_y0' : 0 ≤ Real.sigmoid (mbsGdStep η (z.ofLp.2 0) gm 0) := Real.sigmoid_nonneg _
    rw [hQ0, relaxedMbsConstraint_apply, Fin.sum_univ_two]
    simp only [fileSize, capMBS, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsig_y0', hsig_y1']

/-- Genuine-carrier counterexample showing that replacing `λm` by `λr` in the discriminant of
Eq. (33) (`etaMbs2`) allows `η` within the wrong bound to violate `relaxedMbsConstraint ≤ 0` on
a genuine `(1, 1, 1)` caching network with `wm = relaxedCachingCostGradMbs ...` and valid
`TauCeti.HasLipschitzGrad Lr` on `relaxedRsuConstraint`. -/
theorem eq33_wrong_lip_counterexample :
    ∃ (localMbs : Fin 1 → Fin 1) (τMR τMM τCM : ℝ) (fileSize : Fin 1 → ℝ)
      (capRSU capMBS : Fin 1 → ℝ) (reqProb : Fin 1 → Fin 1 → ℝ) (resTime : Fin 1 → Fin 1 → ℝ)
      (Lr Lm η : ℝ) (z : CachingJointSpace 1 1 1),
      0 < τMR ∧ τMR ≤ τMM ∧ τMM + τMR ≤ τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f ∧ reqProb v f ≤ 1) ∧ (∀ v r, 0 < resTime v r) ∧
      0 < Lr ∧ 0 < Lm ∧
      TauCeti.HasLipschitzGrad Lr
        (relaxedRsuConstraint fileSize (capRSU 0)) (relaxedRsuConstraintGrad fileSize) ∧
      TauCeti.HasLipschitzGrad Lm
        (relaxedMbsConstraint fileSize (capMBS 0)) (relaxedMbsConstraintGrad fileSize) ∧
      relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) ≤ 0 ∧
      0 ≤ η ∧
      let Qm := relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0)
      let qm := relaxedMbsConstraintGrad fileSize (z.ofLp.2 0)
      let wm := relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z 0
      η ≤ (inner ℝ wm qm + Real.sqrt ((inner ℝ wm qm) ^ 2 - 2 * Lr * ‖wm‖ ^ 2 * Qm)) /
        (Lm * ‖wm‖ ^ 2) ∧
      0 < relaxedMbsConstraint fileSize (capMBS 0) (mbsGdStep η (z.ofLp.2 0) wm) := by
  let localMbs : Fin 1 → Fin 1 := ![0]
  let fileSize : Fin 1 → ℝ := ![1]
  let capRSU : Fin 1 → ℝ := ![1]
  let capMBS : Fin 1 → ℝ := ![11 / 20]
  let reqProb : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let resTime : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 80
  let z : CachingJointSpace 1 1 1 := 0
  let wm := relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
    fileSize reqProb resTime z 0
  let qm := relaxedMbsConstraintGrad fileSize (z.ofLp.2 0)
  have hclus : clusterRsus localMbs (localMbs 0) = Finset.univ := by
    ext r; fin_cases r; simp [clusterRsus_def]
  have herm : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hmp : retrievalDelayMbsPartial localMbs (1 / 100) (1 / 50) (1 / 10) fileSize z 0 0 0 =
      -1 / 80 := by
    rw [retrievalDelayMbsPartial_def, hclus, herm, Finset.prod_empty, Fin.prod_univ_one]
    have hx : z.ofLp.1 0 0 = 0 := rfl
    have hy : z.ofLp.2 0 0 = 0 := rfl
    have hdy : deriv Real.sigmoid (z.ofLp.2 0 0) = 1 / 4 := by
      rw [hy, Real.deriv_sigmoid]; norm_num [Real.sigmoid_zero]
    rw [hx, Real.sigmoid_zero, hdy]
    simp only [localMbs, fileSize, Matrix.cons_val_zero, ↓reduceIte]; norm_num
  have hwm_val : wm 0 = -1 := by
    dsimp only [wm]; rw [relaxedCachingCostGradMbs_apply, Fin.sum_univ_one, Fin.sum_univ_one, hmp]
    simp only [reqProb, resTime]; norm_num
  have hqm_val : qm 0 = 1 / 4 := by
    dsimp only [qm]; rw [relaxedMbsConstraintGrad_apply]
    have hy : z.ofLp.2 0 0 = 0 := rfl
    rw [hy, Real.deriv_sigmoid]; simp only [fileSize, Matrix.cons_val_zero]
    norm_num [Real.sigmoid_zero]
  have hLm : constraintGradLipConst fileSize = 1 / 4 := by
    rw [constraintGradLipConst_def, Fin.sum_univ_one]
    have hsum : fileSize 0 ^ 2 = 1 ^ 2 := by norm_num [fileSize]
    rw [hsum, Real.sqrt_sq (by norm_num)]; norm_num
  have hLipM : TauCeti.HasLipschitzGrad (1 / 4)
      (relaxedMbsConstraint fileSize (capMBS 0)) (relaxedMbsConstraintGrad fileSize) := by
    simpa [hLm] using hasLipschitzGrad_relaxedMbsConstraint fileSize (capMBS 0)
  have hLipR : TauCeti.HasLipschitzGrad 100
      (relaxedRsuConstraint fileSize (capRSU 0)) (relaxedRsuConstraintGrad fileSize) := by
    have hbase := hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU 0)
    rw [hLm] at hbase
    exact TauCeti.HasLipschitzGrad.mono hbase (by norm_num)
  have hQ0 : relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) = -1 / 20 := by
    simp [z, relaxedMbsConstraint_apply, fileSize, capMBS, Real.sigmoid_zero]; norm_num
  have hinner : inner ℝ wm qm = -1 / 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, hwm_val, hqm_val]
    norm_num
  have hwnorm : ‖wm‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [hwm_val]
  refine ⟨localMbs, 1 / 100, 1 / 50, 1 / 10, fileSize, capRSU, capMBS, reqProb, resTime,
    100, 1 / 4, 1, z, by norm_num, by norm_num, by norm_num,
    fun f ↦ by fin_cases f; norm_num [fileSize],
    fun r ↦ by fin_cases r; norm_num [capRSU],
    fun m ↦ by fin_cases m; norm_num [capMBS],
    fun _ _ ↦ by norm_num [reqProb], fun _ _ ↦ by norm_num [resTime],
    by norm_num, by norm_num, hLipR, hLipM, by linarith, by norm_num, ?_, ?_⟩
  · dsimp only
    rw [show relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) = -1 / 20 from hQ0,
      show relaxedMbsConstraintGrad fileSize (z.ofLp.2 0) = qm from rfl,
      show relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
        fileSize reqProb resTime z 0 = wm from rfl, hinner, hwnorm]
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((-1 / 4 : ℝ) ^ 2 - 2 * 100 * 1 * (-1 / 20)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hnum : (1 / 4 : ℝ) ≤ -1 / 4 + Real.sqrt ((-1 / 4 : ℝ) ^ 2 - 2 * 100 * 1 * (-1 / 20)) := by
      linarith [hsq]
    rw [le_div_iff₀ (by norm_num)]
    linarith [hnum]
  · have hsig1 : (5 / 7 : ℝ) < Real.sigmoid 1 := by
      rw [Real.sigmoid_def]
      have hexp : Real.exp (-1) < 2 / 5 := by
        rw [Real.exp_neg]
        have h25 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        simpa [one_div] using
          (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 5 / 2)).mpr h25
      have hposA : (0 : ℝ) < 1 + Real.exp (-1) := by positivity
      have hposB : (0 : ℝ) < 7 / 5 := by norm_num
      have hlt_exp : 1 + Real.exp (-1) < 7 / 5 := by linarith [hexp]
      have hinv := (inv_lt_inv₀ hposB hposA).mpr hlt_exp
      norm_num [one_div] at hinv ⊢
      exact hinv
    have hmbs1 : mbsGdStep 1 (z.ofLp.2 0) wm 0 = 1 := by
      rw [mbsGdStep_apply]; change z.ofLp.2 0 0 - 1 * wm 0 = 1
      have hy : z.ofLp.2 0 0 = 0 := rfl
      rw [hy, hwm_val]; norm_num
    rw [relaxedMbsConstraint_apply, Fin.sum_univ_one]
    change Real.sigmoid (mbsGdStep 1 (z.ofLp.2 0) wm 0) * fileSize 0 - capMBS 0 > 0
    rw [hmbs1]; simp only [fileSize, capMBS, Matrix.cons_val_zero]; linarith

/-- Counterexample showing Eq. (35b) fails on a genuine caching network when `η_r^2` is omitted:
with RSU `0` violated and RSU `1` at the boundary `P_1 = 0`, under full Eq. (35a) penalty
hypotheses (`0 < β`, `IsValidBetaObj`, `betaRsu ≤ β`, `betaMbs ≤ β`) and standing assumptions
(`0 < τMR ≤ τMM`, `τMM + τMR ≤ τCM`, `0 < reqProb ≤ 1`), positive stepsizes satisfying
`0 < η ≤ min(η_w, η_0^1)` exist and immediately violate `P_1` after one step. -/
theorem eq35b_omitted_eta2_counterexample :
    ∃ (localMbs : Fin 2 → Fin 1) (τMR τMM τCM : ℝ) (fileSize : Fin 1 → ℝ)
      (capRSU : Fin 2 → ℝ) (capMBS : Fin 1 → ℝ) (reqProb : Fin 1 → Fin 1 → ℝ)
      (resTime : Fin 1 → Fin 2 → ℝ) (z : CachingJointSpace 1 2 1) (β η : ℝ),
      0 < τMR ∧ τMR ≤ τMM ∧ τMM + τMR ≤ τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f ∧ reqProb v f ≤ 1) ∧ (∀ v r, 0 < resTime v r) ∧
      0 < relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ∧
      relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1) ≤ 0 ∧
      relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) ≤ 0 ∧
      0 < β ∧
      IsValidBetaObj (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
        (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z) β ∧
      (∀ r : Fin 2, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
        betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
          (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
          (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r) ≤ β) ∧
      (∀ m : Fin 1, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
        betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
          (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
          (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m) ≤ β) ∧
      0 < η ∧
      η ≤ etaW (costGradLipConst 1 τMR τMM τCM fileSize reqProb resTime) β
        (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
        (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
        (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z) ∧
      η ≤ etaRsu1 (constraintGradLipConst fileSize) β
        (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 0))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z 0) ∧
      0 < relaxedRsuConstraint fileSize (capRSU 1) ((gdStep η z
        (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS
          reqProb resTime β z)).ofLp.1 1) := by
  let localMbs : Fin 2 → Fin 1 := ![0, 0]
  let fileSize : Fin 1 → ℝ := ![1]
  let capRSU : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  let capMBS : Fin 1 → ℝ := ![1]
  let reqProb : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let resTime : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let z : CachingJointSpace 1 2 1 := 0
  let w := relaxedCachingCostGrad localMbs 1 1 10 fileSize reqProb resTime z
  let w0 := relaxedCachingCostGradRsu localMbs 1 1 10 fileSize reqProb resTime z 0
  let w1 := relaxedCachingCostGradRsu localMbs 1 1 10 fileSize reqProb resTime z 1
  let p0 := relaxedRsuConstraintGrad fileSize (z.ofLp.1 0)
  have hP0 : relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) = 1 / 4 := by
    simp [z, relaxedRsuConstraint_apply, fileSize, capRSU, Real.sigmoid_zero]; norm_num
  have hP1 : relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1) = 0 := by
    simp [z, relaxedRsuConstraint_apply, fileSize, capRSU, Real.sigmoid_zero]
  have hQ0 : relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) = -1 / 2 := by
    simp [z, relaxedMbsConstraint_apply, fileSize, capMBS, Real.sigmoid_zero]; norm_num
  have hp0 : p0 0 = 1 / 4 := by
    dsimp only [p0]; rw [relaxedRsuConstraintGrad_apply]
    simp [z, Real.deriv_sigmoid, Real.sigmoid_zero, fileSize]; norm_num
  have hs0 : ∀ r', Real.sigmoid (z.ofLp.1 r' 0) = 1 / 2 := fun r' ↦ by
    simp [z, Real.sigmoid_zero]
  have hm0 : ∀ m', Real.sigmoid (z.ofLp.2 m' 0) = 1 / 2 := fun m' ↦ by
    simp [z, Real.sigmoid_zero]
  have hd0 : ∀ r₀, deriv Real.sigmoid (z.ofLp.1 r₀ 0) = 1 / 4 := fun r₀ ↦ by
    simp [z, Real.deriv_sigmoid, Real.sigmoid_zero]; norm_num
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hpart00 : retrievalDelayRsuPartial localMbs 1 1 10 fileSize z 0 0 0 = -15 / 16 := by
    rw [retrievalDelayRsuPartial_def]
    have hclus : clusterRsus localMbs (localMbs 0) = Finset.univ := by
      ext r; fin_cases r <;> simp [localMbs]
    rw [hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her0, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hpart10 : retrievalDelayRsuPartial localMbs 1 1 10 fileSize z 1 0 0 = -9 / 16 := by
    rw [retrievalDelayRsuPartial_def]
    have hclus : clusterRsus localMbs (localMbs 1) = Finset.univ := by
      ext r; fin_cases r <;> simp [localMbs]
    rw [hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her0, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hpart01 : retrievalDelayRsuPartial localMbs 1 1 10 fileSize z 0 1 0 = -9 / 16 := by
    rw [retrievalDelayRsuPartial_def]
    have hclus : clusterRsus localMbs (localMbs 0) = Finset.univ := by
      ext r; fin_cases r <;> simp [localMbs]
    rw [hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her1, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hpart11 : retrievalDelayRsuPartial localMbs 1 1 10 fileSize z 1 1 0 = -15 / 16 := by
    rw [retrievalDelayRsuPartial_def]
    have hclus : clusterRsus localMbs (localMbs 1) = Finset.univ := by
      ext r; fin_cases r <;> simp [localMbs]
    rw [hclus]
    simp only [hs0, hm0, hd0, fileSize, Finset.mem_univ, ite_true, her1, Finset.prod_singleton,
      Fin.prod_univ_one]
    norm_num
  have hw0_val : w0 0 = -3 / 4 := by
    dsimp only [w0]; rw [relaxedCachingCostGradRsu_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [reqProb, resTime, mul_one]
    rw [hpart00, hpart10]; norm_num
  have hw1_val : w1 0 = -3 / 4 := by
    dsimp only [w1]; rw [relaxedCachingCostGradRsu_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [reqProb, resTime, mul_one]
    rw [hpart01, hpart11]; norm_num
  have hw0sq : ‖w0‖ ^ 2 = 9 / 16 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, hw0_val]; norm_num
  have hw1sq : ‖w1‖ ^ 2 = 9 / 16 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, hw1_val]; norm_num
  have hwnorm_ge : 9 / 8 ≤ ‖w‖ ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ‖w0‖ ^ 2 + ‖w1‖ ^ 2 + ‖w.ofLp.2 0‖ ^ 2 := by
      dsimp only [w, w0, w1]
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp
    linarith [hw0sq, hw1sq, sq_nonneg ‖w.ofLp.2 0‖]
  let φ := penaltyCrossInner localMbs 1 1 10 fileSize capRSU capMBS reqProb resTime z
  have hinner0 : inner ℝ w0 p0 = -3 / 16 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [hw0_val, hp0]; norm_num
  have hφ_eq : φ = -3 / 64 := by
    dsimp only [φ]
    rw [penaltyCrossInner_def, Fin.sum_univ_two, Fin.sum_univ_one, hP0, hP1, hQ0]
    simp only [max_eq_right le_rfl, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0), zero_mul,
      add_zero]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    change (1 / 4 : ℝ) * inner ℝ p0 w0 = -3 / 64
    rw [real_inner_comm, hinner0]; norm_num
  let β : ℝ := 20
  have hφ_neg : φ < 0 := by rw [hφ_eq]; norm_num
  have hnum_w_pos : 0 < ‖w‖ ^ 2 + β * φ := by
    rw [hφ_eq]; dsimp only [β]; linarith
  have hvalidβ_obj : IsValidBetaObj w φ β := by
    rw [isValidBetaObj_iff]
    refine Or.inr ⟨hφ_neg, ?_⟩
    rw [le_div_iff_of_neg hφ_neg]
    linarith
  have hβ_r : ∀ r : Fin 2, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs 1 1 10 fileSize reqProb resTime z r) ≤ β := by
    intro r hr
    fin_cases r
    · change betaRsu (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) p0 w0 ≤ β
      rw [betaRsu_def, hP0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hp0sq : ‖p0‖ ^ 2 = 1 / 16 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, hp0]; norm_num
      rw [hinner0, hp0sq]; dsimp only [β]; norm_num
    · change 0 < relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1) at hr
      rw [hP1] at hr; exact absurd hr (lt_irrefl 0)
  have hβ_m : ∀ m : Fin 1, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs 1 1 10 fileSize reqProb resTime z m) ≤ β := by
    intro m hm; fin_cases m
    change 0 < relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0) at hm
    rw [hQ0] at hm; exact absurd hm (by norm_num)
  have hnum_r_pos : 0 < inner ℝ w0 p0 + β *
      max (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) 0 * ‖p0‖ ^ 2 := by
    have hp0sq : ‖p0‖ ^ 2 = 1 / 16 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, hp0]; norm_num
    rw [hinner0, hP0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), hp0sq]; dsimp only [β]
    norm_num
  let Lw := costGradLipConst 1 1 1 10 fileSize reqProb resTime
  let Lc := constraintGradLipConst fileSize
  let g := penaltyObjectiveGrad localMbs 1 1 10 fileSize capRSU capMBS reqProb resTime β z
  let η₁ := etaW Lw β φ w g
  let η₂ := etaRsu1 Lc β (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) p0 w0
  have hLw_pos : 0 < Lw := by
    dsimp only [Lw]; rw [costGradLipConst_def]
    refine Real.sqrt_pos.mpr ?_
    have hR : 0 < ((2 : ℕ) : ℝ) * ∑ f : Fin 1,
        ((∑ r : Fin 2, ∑ v : Fin 1, |reqProb v f * resTime v r|) *
          (retrievalDelayRsuPartialLip 1 2 1 1 10 (fileSize f) : ℝ)) ^ 2 := by
      rw [Fin.sum_univ_one]; simp only [reqProb, resTime, mul_one]
      have hl : 0 < (retrievalDelayRsuPartialLip 1 2 1 1 10 (fileSize 0) : ℝ) := by
        rw [retrievalDelayRsuPartialLip_def]
        have hnn : 0 < ‖(1 : ℝ) * fileSize 0‖₊ := by simp [fileSize]
        exact NNReal.coe_pos.mpr (by positivity)
      have hsum_pos : 0 < ∑ r : Fin 2, ∑ v : Fin 1, |(1 / 2 : ℝ)| := by norm_num
      positivity
    have hM : 0 ≤ ((1 : ℕ) : ℝ) * ∑ f : Fin 1,
        ((∑ r : Fin 2, ∑ v : Fin 1, |reqProb v f * resTime v r|) *
          (retrievalDelayMbsPartialLip 1 2 1 1 10 (fileSize f) : ℝ)) ^ 2 := by positivity
    linarith
  have hLc_pos : 0 < Lc := by
    dsimp only [Lc]; rw [constraintGradLipConst_def, Fin.sum_univ_one]
    simp [fileSize]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h0 := congrArg (fun u : CachingJointSpace 1 2 1 ↦ u.ofLp.1 1 0) hg0
    dsimp only [g] at h0
    rw [penaltyObjectiveGrad_fst, penaltyObjectiveGradRsu_apply, hP1,
      max_eq_right le_rfl, mul_zero, zero_smul, add_zero] at h0
    change w1 0 = 0 at h0
    rw [hw1_val] at h0; norm_num at h0
  have hg0_ne : w0 + (β * max (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) 0) •
      p0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hc
    rw [hw0_val, hP0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), hp0] at hc
    dsimp only [β] at hc; norm_num at hc
  have hη₁_pos : 0 < η₁ := etaW_pos hLw_pos hg_ne hnum_w_pos
  have hη₂_pos : 0 < η₂ := by
    dsimp only [η₂]; rw [etaRsu1_def]
    exact div_pos (by linarith) (mul_pos hLc_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0_ne)))
  let η : ℝ := min η₁ η₂ / 2
  have hη_pos : 0 < η := half_pos (lt_min hη₁_pos hη₂_pos)
  refine ⟨localMbs, 1, 1, 10, fileSize, capRSU, capMBS, reqProb, resTime, z, β, η,
    by norm_num, by norm_num, by norm_num,
    fun f ↦ by fin_cases f; norm_num [fileSize],
    fun r ↦ by fin_cases r <;> norm_num [capRSU],
    fun m ↦ by fin_cases m; norm_num [capMBS],
    fun _ _ ↦ by norm_num [reqProb], fun _ _ ↦ by norm_num [resTime],
    by rw [hP0]; norm_num, by rw [hP1], by rw [hQ0]; norm_num,
    by norm_num [β], hvalidβ_obj, hβ_r, hβ_m, hη_pos, ?_, ?_, ?_⟩
  · exact (half_lt_self (lt_min hη₁_pos hη₂_pos)).le.trans (min_le_left η₁ η₂)
  · exact (half_lt_self (lt_min hη₁_pos hη₂_pos)).le.trans (min_le_right η₁ η₂)
  · have hcoord : (gdStep η z g).ofLp.1 1 0 = 3 / 4 * η := by
      rw [gdStep_ofLp_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [g]
      rw [penaltyObjectiveGrad_fst, penaltyObjectiveGradRsu_apply, hP1,
        max_eq_right le_rfl, mul_zero, zero_smul, add_zero]
      change z.ofLp.1 1 0 - η * w1 0 = 3 / 4 * η
      have hz0 : z.ofLp.1 1 0 = 0 := rfl
      rw [hz0, hw1_val]; ring
    rw [relaxedRsuConstraint_apply, Fin.sum_univ_one, hcoord]
    simp only [fileSize, capRSU, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hlt : (1 / 2 : ℝ) < Real.sigmoid (3 / 4 * η) := by
      simpa only [Real.sigmoid_zero, inv_eq_one_div] using
        Real.sigmoid_lt (by positivity : (0 : ℝ) < 3 / 4 * η)
    linarith

/-- Genuine counterexample showing the literal strict `<` in Prop. 2 fails at `η = 0`. -/
theorem prop2_strict_counterexample_at_zero :
    ∃ (localMbs : Fin 1 → Fin 1) (τMR τMM τCM : ℝ) (fileSize : Fin 1 → ℝ)
      (capRSU : Fin 1 → ℝ) (reqProb : Fin 1 → Fin 1 → ℝ) (resTime : Fin 1 → Fin 1 → ℝ)
      (Lr β η : ℝ) (z : CachingJointSpace 1 1 1),
      0 < τMR ∧ τMR ≤ τMM ∧ τMM + τMR ≤ τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ v f, 0 < reqProb v f ∧ reqProb v f ≤ 1) ∧
      (∀ v r, 0 < resTime v r) ∧
      TauCeti.HasLipschitzGrad Lr
        (relaxedRsuConstraint fileSize (capRSU 0)) (relaxedRsuConstraintGrad fileSize) ∧
      0 < relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ∧
      0 < β ∧
      betaRsu (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 0))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z 0) ≤ β ∧
      0 ≤ η ∧ η ≤ etaRsu1 Lr β (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 0))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z 0) ∧
      ¬ (relaxedRsuConstraint fileSize (capRSU 0) (rsuGdStep η (z.ofLp.1 0)
          (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z 0)) <
        relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) := by
  let localMbs : Fin 1 → Fin 1 := ![0]; let fileSize : Fin 1 → ℝ := ![1]
  let capRSU : Fin 1 → ℝ := ![1 / 4]; let reqProb : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let resTime : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1; let z : CachingJointSpace 1 1 1 := 0
  let β : ℝ := 12 / 5
  have hPr : relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) = 1 / 4 := by
    rw [relaxedRsuConstraint_apply, Fin.sum_univ_one]
    have h0 : z.ofLp.1 0 0 = 0 := rfl
    rw [h0, Real.sigmoid_zero]; simp [fileSize, capRSU]; norm_num
  have hclus : clusterRsus localMbs (localMbs 0) = Finset.univ := by
    ext r; fin_cases r; simp [clusterRsus_def]
  have hw0 : relaxedCachingCostGradRsu localMbs (1 / 10) (1 / 5) 1 fileSize reqProb resTime z 0 0 =
      -3 / 20 := by
    rw [relaxedCachingCostGradRsu_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      retrievalDelayRsuPartial_def, hclus]
    have hx : z.ofLp.1 0 0 = 0 := rfl
    have hy : z.ofLp.2 (localMbs 0) 0 = 0 := rfl
    have hy0 : z.ofLp.2 0 0 = 0 := rfl
    have hdx : deriv Real.sigmoid 0 = 1 / 4 := by
      rw [Real.deriv_sigmoid]; norm_num [Real.sigmoid_zero]
    simp only [reqProb, resTime, fileSize, Fin.prod_univ_one, Finset.mem_univ, ↓reduceIte,
      Matrix.cons_val_zero]
    change 1 * 1 * (-deriv Real.sigmoid (z.ofLp.1 0 0) * _) = -3 / 20
    rw [hx, hy, hy0, hdx, Real.sigmoid_zero]
    norm_num
  have hp0 : relaxedRsuConstraintGrad fileSize (z.ofLp.1 0) 0 = 1 / 4 := by
    rw [relaxedRsuConstraintGrad_apply]
    have hx : z.ofLp.1 0 0 = 0 := rfl
    rw [hx, Real.deriv_sigmoid]; norm_num [fileSize, Real.sigmoid_zero]
  have hβ_le : betaRsu (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 0))
      (relaxedCachingCostGradRsu localMbs (1 / 10) (1 / 5) 1 fileSize
        reqProb resTime z 0) ≤ β := by
    rw [betaRsu_def, hPr, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, hw0, hp0, Real.norm_eq_abs, sq_abs]
    dsimp only [β]; norm_num
  have hLr : TauCeti.HasLipschitzGrad (1 / 4)
      (relaxedRsuConstraint fileSize (capRSU 0)) (relaxedRsuConstraintGrad fileSize) := by
    have hbase := hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU 0)
    have hLc : constraintGradLipConst fileSize = 1 / 4 := by
      rw [constraintGradLipConst_def, Fin.sum_univ_one]
      have hsum : fileSize 0 ^ 2 = 1 ^ 2 := by norm_num [fileSize]
      rw [hsum, Real.sqrt_sq (by norm_num)]; norm_num
    rwa [hLc] at hbase
  refine ⟨localMbs, 1 / 10, 1 / 5, 1, fileSize, capRSU, reqProb, resTime, 1 / 4, β, 0, z,
    by norm_num, by norm_num, by norm_num, fun f ↦ by fin_cases f; norm_num [fileSize],
    fun r ↦ by fin_cases r; norm_num [capRSU], fun _ _ ↦ by norm_num [reqProb],
    fun _ _ ↦ by norm_num [resTime], hLr,
    by rw [hPr]; norm_num, by norm_num [β], hβ_le, le_rfl,
    etaRsu1_nonneg (by norm_num) (by rw [hPr]; norm_num) hβ_le,
    by simp [rsuGdStep_def]⟩

/-- Genuine counterexample showing the misplaced `w_{x̃_r} ≠ 0` conjunct in Prop. 2 Part 2's
conclusion fails when `w_{x̃_r} = 0`. -/
theorem prop2_part2_counterexample_zero_grad :
    ∃ (localMbs : Fin 1 → Fin 1) (τMR τMM τCM : ℝ) (fileSize : Fin 1 → ℝ)
      (capRSU : Fin 1 → ℝ) (reqProb : Fin 1 → Fin 1 → ℝ) (resTime : Fin 1 → Fin 1 → ℝ)
      (Lr η : ℝ) (z : CachingJointSpace 1 1 1),
      0 < τMR ∧ τMR ≤ τMM ∧ τMM + τMR ≤ τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ v f, 0 ≤ reqProb v f ∧ reqProb v f ≤ 1) ∧
      (∀ v r, 0 < resTime v r) ∧
      TauCeti.HasLipschitzGrad Lr
        (relaxedRsuConstraint fileSize (capRSU 0)) (relaxedRsuConstraintGrad fileSize) ∧
      relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ≤ 0 ∧
      0 ≤ η ∧ η ≤ etaRsu2 Lr (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 0))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z 0) ∧
      relaxedRsuConstraint fileSize (capRSU 0) (rsuGdStep η (z.ofLp.1 0)
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z 0)) ≤ 0 ∧
      ¬ (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z 0 ≠ 0) := by
  let localMbs : Fin 1 → Fin 1 := ![0]; let fileSize : Fin 1 → ℝ := ![1]
  let capRSU : Fin 1 → ℝ := ![1]; let reqProb : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let resTime : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1; let z : CachingJointSpace 1 1 1 := 0
  have hP : relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ≤ 0 := by
    simp [z, relaxedRsuConstraint_apply, fileSize, capRSU, Real.sigmoid_zero]; norm_num
  have hLr : TauCeti.HasLipschitzGrad (1 / 4)
      (relaxedRsuConstraint fileSize (capRSU 0)) (relaxedRsuConstraintGrad fileSize) := by
    have hbase := hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU 0)
    have hLc : constraintGradLipConst fileSize = 1 / 4 := by
      rw [constraintGradLipConst_def, Fin.sum_univ_one]
      have hsum : fileSize 0 ^ 2 = 1 ^ 2 := by norm_num [fileSize]
      rw [hsum, Real.sqrt_sq (by norm_num)]; norm_num
    rwa [hLc] at hbase
  refine ⟨localMbs, 1 / 10, 1 / 5, 1, fileSize, capRSU, reqProb, resTime, 1 / 4, 0, z,
    by norm_num, by norm_num, by norm_num, fun f ↦ by fin_cases f; norm_num [fileSize],
    fun r ↦ by fin_cases r; norm_num [capRSU], fun _ _ ↦ by norm_num [reqProb],
    fun _ _ ↦ by norm_num [resTime], hLr, hP, le_rfl,
    etaRsu2_nonneg (by norm_num) hP, by simpa [rsuGdStep_def] using hP,
    fun h ↦ h (by ext f; simp [reqProb])⟩

/-- **Proposition 3 Counterexample**: on `M = R = V = F = 1` with `fileSize = ![1]`,
`capRSU = ![1 / 5]`, and `x̃ = -1`, for **every** `η > 0`, `β = betaRsu + epsilonRsu η p_r`
yields an `η`-independent Newton step and strictly violates `0 < P_r(x̃ - η (∇L)_{x̃})`. -/
theorem prop3_literal_counterexample :
    ∃ (localMbs : Fin 1 → Fin 1) (τMR τMM τCM : ℝ) (fileSize : Fin 1 → ℝ)
      (capRSU capMBS : Fin 1 → ℝ) (reqProb : Fin 1 → Fin 1 → ℝ) (resTime : Fin 1 → Fin 1 → ℝ)
      (z : CachingJointSpace 1 1 1),
      0 < τMR ∧ τMR ≤ τMM ∧ τMM + τMR ≤ τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f ∧ reqProb v f ≤ 1) ∧ (∀ v r, 0 < resTime v r) ∧
      0 < relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ∧
      relaxedRsuConstraintGrad fileSize (z.ofLp.1 0) ≠ 0 ∧
      ∀ η : ℝ, 0 < η →
        let Pr := relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)
        let pr := relaxedRsuConstraintGrad fileSize (z.ofLp.1 0)
        let wr := relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z 0
        let β := betaRsu Pr pr wr + epsilonRsu η pr
        0 < relaxedRsuConstraint fileSize (capRSU 0) (rsuGdStep η (z.ofLp.1 0)
          (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z
            0)) := by
  let localMbs : Fin 1 → Fin 1 := ![0]; let fileSize : Fin 1 → ℝ := ![1]
  let capRSU : Fin 1 → ℝ := ![1 / 5]; let capMBS : Fin 1 → ℝ := ![1]
  let reqProb : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1; let resTime : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : CachingJointSpace 1 1 1 := WithLp.toLp 2
    (WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ -1)),
     WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 0)))
  have hsig_gt : (1 / 5 : ℝ) < Real.sigmoid (-1) := by
    rw [Real.sigmoid_def, neg_neg]
    have hexp : 1 + Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
    simpa [one_div] using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 5) (by positivity)).mpr hexp
  have hx0 : z.ofLp.1 0 0 = -1 := rfl
  have hPr_pos : 0 < relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) := by
    rw [relaxedRsuConstraint_apply, Fin.sum_univ_one, hx0]; simp [fileSize, capRSU]; linarith
  have hd_pos : 0 < deriv Real.sigmoid (-1) := by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
  have hpr_ne : relaxedRsuConstraintGrad fileSize (z.ofLp.1 0) ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    rw [relaxedRsuConstraintGrad_apply, hx0] at this; simp [fileSize] at this; linarith
  refine ⟨localMbs, 1 / 10, 1 / 5, 1, fileSize, capRSU, capMBS, reqProb, resTime, z,
    by norm_num, by norm_num, by norm_num, fun f ↦ by fin_cases f; norm_num [fileSize],
    fun r ↦ by fin_cases r; norm_num [capRSU], fun m ↦ by fin_cases m; norm_num [capMBS],
    fun _ _ ↦ by norm_num [reqProb], fun _ _ ↦ by norm_num [resTime], hPr_pos, hpr_ne, ?_⟩
  intro η hη; dsimp only
  let Pr := relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)
  let pr := relaxedRsuConstraintGrad fileSize (z.ofLp.1 0)
  let wr := relaxedCachingCostGradRsu localMbs (1 / 10) (1 / 5) 1 fileSize reqProb resTime z 0
  let β := betaRsu Pr pr wr + epsilonRsu η pr
  have hpr0 : pr 0 = deriv Real.sigmoid (-1) := by
    dsimp only [pr]; rw [relaxedRsuConstraintGrad_apply, hx0]; simp [fileSize]
  have hpr_norm : ‖pr‖ ^ 2 = (deriv Real.sigmoid (-1)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [hpr0]
  have hinner : inner ℝ wr pr = wr 0 * deriv Real.sigmoid (-1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [hpr0, mul_comm]
  have hnew_coord : rsuGdStep η (z.ofLp.1 0)
      (penaltyObjectiveGradRsu localMbs (1 / 10) (1 / 5) 1 fileSize capRSU reqProb resTime
        β z 0) 0 = -1 - Pr / deriv Real.sigmoid (-1) := by
    rw [rsuGdStep_apply, penaltyObjectiveGradRsu_apply]
    change z.ofLp.1 0 0 - η * (wr 0 + β * max Pr 0 * pr 0) = -1 - Pr / deriv Real.sigmoid (-1)
    rw [hx0, max_eq_left hPr_pos.le]; dsimp only [β]
    rw [betaRsu_def, epsilonRsu_def, max_eq_left hPr_pos.le, hpr_norm, hinner, hpr0]
    have hPr_ne := hPr_pos.ne'; have hd_ne := hd_pos.ne'; have hη_ne := hη.ne'
    field_simp; ring
  have hratio : 0 < Pr / deriv Real.sigmoid (-1) := div_pos hPr_pos hd_pos
  have htang := Real.sigmoid_tangent_lt_of_nonpos (x := (-1 : ℝ))
    (y := -1 - Pr / deriv Real.sigmoid (-1)) (by norm_num) (by linarith) (by linarith)
  have hlhs : Real.sigmoid (-1) +
      deriv Real.sigmoid (-1) * (-1 - Pr / deriv Real.sigmoid (-1) - (-1)) = 1 / 5 := by
    have hd_ne := hd_pos.ne'
    have hPr_eq : Pr = Real.sigmoid (-1) - 1 / 5 := by
      dsimp only [Pr]; rw [relaxedRsuConstraint_apply, Fin.sum_univ_one, hx0]
      simp [fileSize, capRSU]
    rw [hPr_eq]; field_simp; ring
  rw [hlhs] at htang; rw [relaxedRsuConstraint_apply, Fin.sum_univ_one, hnew_coord]
  simpa [fileSize, capRSU] using sub_pos.mpr htang

/-- Algorithm 1 Step 11 applies `Real.sigmoid` a second time to `r̂_{I,f}^v` even though Eq. (18)
already applies `Real.sigmoid`, compressing outputs strictly into `(1 / 2, Real.sigmoid 1)`. -/
theorem alg1_double_sigmoid_range_strict_subinterval {F d : ℕ}
    (itemEmbed : Fin (F + 1) → Fin d → ℝ) (feat : Fin d → ℝ) (f : Fin F) :
    Real.sigmoid (sasrecOutputProb itemEmbed feat f) ∈ Set.Ioo (1 / 2 : ℝ) (Real.sigmoid 1) := by
  have hmem := sasrecOutputProb_mem_Ioo itemEmbed feat f
  exact ⟨by simpa only [Real.sigmoid_zero, inv_eq_one_div] using Real.sigmoid_lt hmem.1,
    Real.sigmoid_lt hmem.2⟩

end AdditionalErrata

end

end

end Papers.arxiv_2305_07584
