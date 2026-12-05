module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.RademacherWishart

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Positive Definiteness of `projTangentPerp u₀ Y` for Fixed Unit Directions

Three-part decomposition `Y = Y^{(0)} - Y^{(1)} + Y^{(2)}` on `T_{u₀}^\perp` for a fixed unit
direction `u₀ : Fin n → ℝ`:

1. `perp_part1_Y0`: clean Gaussian covariance concentration for `dualCertY0`.
2. `perp_part2_Y1`: truncated clean component `projTangentPerp u₀ (dualCertY1 p.1 S u₀)` proved via
   the isotropic truncated Gaussian completion `isoTruncVec` and sub-Gaussian covariance
   concentration (`lemma10_subgaussian_isotropic_covariance`).
3. `perp_part3_Y2`: Rademacher-Gaussian Wishart bound for `dualCertY2` via
   `lemma5_rademacher_wishart_finset`.
4. `perp_Y0_Y2_combine_all`, `perp_Y0_Y1_Y2_combine`, and `dualCert_perp_posDef_fixed_unit`:
   exposed component bounds for both `x₀ = 0` and general nonzero `x₀`.

## Main declarations

* `Papers.arxiv_2311_13219.perpPosDefSampleConst`,
  `Papers.arxiv_2311_13219.perpPosDefRateConst`,
  `Papers.arxiv_2311_13219.perp_part1_Y0`,
  `Papers.arxiv_2311_13219.perp_part2_Y1`,
  `Papers.arxiv_2311_13219.perp_part3_Y2`,
  `Papers.arxiv_2311_13219.perp_Y0_Y2_combine_all`,
  `Papers.arxiv_2311_13219.perp_Y0_Y1_Y2_combine`,
  `Papers.arxiv_2311_13219.dualCert_perp_posDef_fixed_unit`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 4.1 and Appendix A.4 of `arXiv:2311.13219v1`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### 1. Constants and Isotropic Truncated Gaussian Completion -/

/-- Sample-complexity constant `3 * 10 ^ 10` for fixed-direction positive definiteness on
`T^\perp`. -/
def perpPosDefSampleConst : ℝ := 3 * 10 ^ 10

theorem perpPosDefSampleConst_def : perpPosDefSampleConst = 3 * 10 ^ 10 := by rfl

@[simp] theorem perpPosDefSampleConst_pos : 0 < perpPosDefSampleConst := by
  rw [perpPosDefSampleConst_def]; norm_num

/-- Exponential tail-rate constant `1 / 10 ^ 10` for fixed-direction positive definiteness on
`T^\perp`. -/
def perpPosDefRateConst : ℝ := 1 / 10 ^ 10

theorem perpPosDefRateConst_def : perpPosDefRateConst = 1 / 10 ^ 10 := by rfl

@[simp] theorem perpPosDefRateConst_pos : 0 < perpPosDefRateConst := by
  rw [perpPosDefRateConst_def]; norm_num

private def isoTruncVec {n : ℕ} (u₀ v : Fin n → ℝ) : Fin n → ℝ :=
  ((Real.sqrt alpha0)⁻¹ *
    (dotProduct v u₀ * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct v u₀))) •
      ((1 - rankOneLift u₀).mulVec v) +
    (dotProduct v u₀) • u₀

private lemma measurable_isoTruncVec {n : ℕ} (u₀ : Fin n → ℝ) :
    Measurable (isoTruncVec u₀) := by
  have hX : Measurable (fun v : Fin n → ℝ ↦ dotProduct v u₀) := measurable_dotProduct_const u₀
  have hsc : Measurable (fun v : Fin n → ℝ ↦ (Real.sqrt alpha0)⁻¹ *
      (dotProduct v u₀ * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct v u₀))) :=
    measurable_const.mul (hX.mul ((measurable_const.indicator measurableSet_Icc).comp hX))
  refine measurable_pi_iff.mpr fun j ↦ ?_
  simp only [isoTruncVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact (hsc.mul (Finset.measurable_sum Finset.univ fun l _ ↦
    measurable_const.mul (measurable_pi_apply l))).add (hX.mul measurable_const)

private lemma projTangentPerp_rankOneLift_vec {n : ℕ} (u₀ w : Fin n → ℝ) :
    projTangentPerp u₀ (rankOneLift w) = rankOneLift ((1 - rankOneLift u₀).mulVec w) := by
  rw [projTangentPerp_def, rankOneLift_def w, mul_vecOuter, vecOuter_mul,
    one_sub_rankOneLift_symm, ← rankOneLift_def ((1 - rankOneLift u₀).mulVec w)]

private lemma projTangentPerp_rankOneLift_isoTruncVec {n : ℕ} {u₀ : Fin n → ℝ}
    (hu₀ : dotProduct u₀ u₀ = 1) (v : Fin n → ℝ) :
    alpha0 • projTangentPerp u₀ (rankOneLift (isoTruncVec u₀ v)) =
      ((dotProduct v u₀) ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct v u₀)) •
        projTangentPerp u₀ (rankOneLift v) := by
  obtain ⟨hα_lo, _⟩ := alpha0_bounds
  have hα_pos : 0 < alpha0 := by linarith
  have hmul_iso : (1 - rankOneLift u₀).mulVec (isoTruncVec u₀ v) =
      ((Real.sqrt alpha0)⁻¹ *
        (dotProduct v u₀ * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct v u₀))) •
          ((1 - rankOneLift u₀).mulVec v) := by
    dsimp [isoTruncVec]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      one_sub_rankOneLift_mul_self hu₀, one_sub_rankOneLift_mulVec_self hu₀, smul_zero, add_zero]
  rw [projTangentPerp_rankOneLift_vec, hmul_iso, rankOneLift_def, vecOuter_smul_left,
    vecOuter_smul_right, ← rankOneLift_def, ← projTangentPerp_rankOneLift_vec, smul_smul,
    smul_smul]
  congr 1
  have hsq_sqrt : (Real.sqrt alpha0)⁻¹ * (Real.sqrt alpha0)⁻¹ = alpha0⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hα_pos.le]
  by_cases hx : dotProduct v u₀ ∈ Set.Icc (-3 : ℝ) 3
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    calc alpha0 * ((Real.sqrt alpha0)⁻¹ * dotProduct v u₀) *
          ((Real.sqrt alpha0)⁻¹ * dotProduct v u₀)
        = alpha0 * ((Real.sqrt alpha0)⁻¹ * (Real.sqrt alpha0)⁻¹) * (dotProduct v u₀) ^ 2 := by ring
      _ = (dotProduct v u₀) ^ 2 := by rw [hsq_sqrt, mul_inv_cancel₀ hα_pos.ne', one_mul]
  · simp [hx]

private lemma isoTruncVec_isotropic_and_subG {n : ℕ} {u₀ : Fin n → ℝ}
    (hu₀ : dotProduct u₀ u₀ = 1) :
    (∀ u : Fin n → ℝ, ∫ v, (dotProduct (isoTruncVec u₀ v) u) ^ 2
      ∂(stdGaussianVecMeasure n) = dotProduct u u) ∧
    (∀ u : Fin n → ℝ, dotProduct u u = 1 →
      MemOrliczPsi 2 (fun v ↦ dotProduct (isoTruncVec u₀ v) u) (stdGaussianVecMeasure n) ∧
        psiOrliczNorm 2
          (fun v ↦ dotProduct (isoTruncVec u₀ v) u) (stdGaussianVecMeasure n) ≤ 10) := by
  let μ := stdGaussianVecMeasure n
  obtain ⟨hα_lo, _⟩ := alpha0_bounds
  have hα_pos : 0 < alpha0 := by linarith
  have hsqrt_α : 3 / 4 < Real.sqrt alpha0 := by rw [Real.lt_sqrt (by norm_num)]; linarith
  let X : (Fin n → ℝ) → ℝ := fun v ↦ dotProduct v u₀
  let W : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ (1 - rankOneLift u₀).mulVec v
  have hXm : Measurable X := measurable_dotProduct_const u₀
  have hmapX : μ.map X = gaussianReal 0 1 := map_dotProduct_stdGaussianVecMeasure_of_unit hu₀
  have hindUW : IndepFun X W μ := indepFun_dotProduct_one_sub_rankOneLift_mulVec hu₀
  let aFn : ℝ → ℝ := fun x ↦ (Real.sqrt alpha0)⁻¹ * (x * (Set.Icc (-3 : ℝ) 3).indicator 1 x)
  have haFn_meas : Measurable aFn :=
    measurable_const.mul (measurable_id.mul (measurable_const.indicator measurableSet_Icc))
  have haFn_bdd : ∀ x : ℝ, |aFn x| ≤ 4 := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3
    · simp only [aFn, Set.indicator_of_mem hx, Pi.one_apply, mul_one, abs_mul, abs_inv,
        abs_of_pos (by positivity : 0 < Real.sqrt alpha0)]
      have hx3 : |x| ≤ 3 := abs_le.mpr hx
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    · simp [aFn, hx]
  have hdot_iso : ∀ (u v : Fin n → ℝ),
      dotProduct (isoTruncVec u₀ v) u =
        aFn (X v) * dotProduct (W v) u + (dotProduct u₀ u) * X v := fun u v ↦ by
    dsimp [isoTruncVec, aFn, X, W]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      mul_comm (dotProduct v u₀)]; ring
  have hWu_eq : ∀ (u v : Fin n → ℝ),
      dotProduct (W v) u = dotProduct v ((1 - rankOneLift u₀).mulVec u) := fun u v ↦ by
    dsimp [W]; rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      one_sub_rankOneLift_symm, dotProduct_comm]
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · let u_perp : Fin n → ℝ := (1 - rankOneLift u₀).mulVec u
    let c : ℝ := dotProduct u₀ u
    have hu_pyth : dotProduct u_perp u_perp + c ^ 2 = dotProduct u u := by
      have hexp : u_perp = u - c • u₀ := by
        dsimp [u_perp, c]; rw [sub_mulVec, one_mulVec, rankOneLift_def, vecOuter_mulVec]
      rw [hexp]; simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu₀, dotProduct_comm u u₀]; dsimp [c]; ring
    let f1 : (Fin n → ℝ) → ℝ := fun v ↦ (aFn (X v)) ^ 2 * (dotProduct (W v) u) ^ 2
    let f2 : (Fin n → ℝ) → ℝ := fun v ↦ (2 * c * aFn (X v) * X v) * dotProduct (W v) u
    let f3 : (Fin n → ℝ) → ℝ := fun v ↦ c ^ 2 * (X v) ^ 2
    have hsq_eq : (fun v : Fin n → ℝ ↦ (dotProduct (isoTruncVec u₀ v) u) ^ 2) =
        fun v ↦ (f1 v + f2 v) + f3 v := by
      ext v; rw [hdot_iso u v]; dsimp [f1, f2, f3, c]; ring
    have hind1 : IndepFun ((fun x ↦ (aFn x) ^ 2) ∘ X) ((fun w ↦ (dotProduct w u) ^ 2) ∘ W) μ :=
      hindUW.comp (haFn_meas.pow_const 2) ((measurable_dotProduct_const u).pow_const 2)
    have ha2_int : Integrable ((fun x ↦ (aFn x) ^ 2) ∘ X) μ :=
      (integrable_const (16 : ℝ)).mono ((haFn_meas.pow_const 2).comp hXm).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (haFn_bdd (X v)) 2).trans_eq (by norm_num))
    have hb2_int : Integrable ((fun w ↦ (dotProduct w u) ^ 2) ∘ W) μ := by
      change Integrable (fun v ↦ (dotProduct (W v) u) ^ 2) μ
      simp_rw [hWu_eq]; exact integrable_dotProduct_sq_stdGaussianVecMeasure u_perp
    have hf1_int : Integrable f1 μ := hind1.integrable_mul ha2_int hb2_int
    have hf1_mean : ∫ v, f1 v ∂μ = dotProduct u_perp u_perp := by
      change ∫ v, ((fun x ↦ (aFn x) ^ 2) ∘ X) v * ((fun w ↦ (dotProduct w u) ^ 2) ∘ W) v ∂μ = _
      rw [hind1.integral_fun_mul_eq_mul_integral ha2_int.aestronglyMeasurable
        hb2_int.aestronglyMeasurable]
      have hm_a2 : ∫ v, ((fun x ↦ (aFn x) ^ 2) ∘ X) v ∂μ = 1 := by
        have him := integral_map (μ := μ) hXm.aemeasurable
          (haFn_meas.pow_const 2).aestronglyMeasurable (f := fun x ↦ (aFn x) ^ 2)
        rw [hmapX] at him
        dsimp only [Function.comp_apply]
        rw [← him]
        have hpt : (fun x : ℝ ↦ (aFn x) ^ 2) =
            fun x ↦ alpha0⁻¹ * (x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) := by
          ext x; by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3
          · simp only [aFn, Set.indicator_of_mem hx, Pi.one_apply, mul_one, mul_pow, inv_pow,
              Real.sq_sqrt hα_pos.le]
          · simp [aFn, hx]
        rw [hpt, integral_const_mul, ← alpha0_def, inv_mul_cancel₀ hα_pos.ne']
      have hm_b2 : ∫ v, ((fun w ↦ (dotProduct w u) ^ 2) ∘ W) v ∂μ = dotProduct u_perp u_perp := by
        change ∫ v, (dotProduct (W v) u) ^ 2 ∂μ = _
        simp_rw [hWu_eq]; exact integral_dotProduct_sq_stdGaussianVecMeasure u_perp
      rw [hm_a2, hm_b2, one_mul]
    have hind2 : IndepFun ((fun x ↦ 2 * c * aFn x * x) ∘ X) ((fun w ↦ dotProduct w u) ∘ W) μ :=
      hindUW.comp ((measurable_const.mul haFn_meas).mul measurable_id)
        (measurable_dotProduct_const u)
    have hg2_int : Integrable ((fun x ↦ 2 * c * aFn x * x) ∘ X) μ :=
      (integrable_const (24 * |c|)).mono
        (((measurable_const.mul haFn_meas).mul measurable_id).comp hXm).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          rw [Function.comp_apply, Real.norm_of_nonneg (by positivity : 0 ≤ 24 * |c|),
            Real.norm_eq_abs]
          by_cases hx : X v ∈ Set.Icc (-3 : ℝ) 3
          · have hx3 : |X v| ≤ 3 := abs_le.mpr hx
            have ha4 := haFn_bdd (X v)
            have hprod : |aFn (X v)| * |X v| ≤ 12 :=
              (mul_le_mul ha4 hx3 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
            calc 2 * |c| * |aFn (X v)| * |X v|
                = (2 * |c|) * (|aFn (X v)| * |X v|) := by ring
              _ ≤ (2 * |c|) * 12 := mul_le_mul_of_nonneg_left hprod (by positivity)
              _ = 24 * |c| := by ring
          · simp [aFn, hx, abs_nonneg c])
    have hb1_int : Integrable ((fun w ↦ dotProduct w u) ∘ W) μ := by
      change Integrable (fun v ↦ dotProduct (W v) u) μ
      simp_rw [hWu_eq]; exact integrable_dotProduct_stdGaussianVecMeasure u_perp
    have hf2_int : Integrable f2 μ := hind2.integrable_mul hg2_int hb1_int
    have hf2_mean : ∫ v, f2 v ∂μ = 0 := by
      change ∫ v, ((fun x ↦ 2 * c * aFn x * x) ∘ X) v * ((fun w ↦ dotProduct w u) ∘ W) v ∂μ = 0
      rw [hind2.integral_fun_mul_eq_mul_integral hg2_int.aestronglyMeasurable
        hb1_int.aestronglyMeasurable]
      have hm_b1 : ∫ v, ((fun w ↦ dotProduct w u) ∘ W) v ∂μ = 0 := by
        change ∫ v, dotProduct (W v) u ∂μ = 0
        simp_rw [hWu_eq]; exact integral_dotProduct_stdGaussianVecMeasure u_perp
      rw [hm_b1, mul_zero]
    have hf3_int : Integrable f3 μ :=
      (integrable_dotProduct_sq_stdGaussianVecMeasure u₀).const_mul (c ^ 2)
    have hf3_mean : ∫ v, f3 v ∂μ = c ^ 2 := by
      dsimp [f3, X]
      rw [integral_const_mul, integral_dotProduct_sq_stdGaussianVecMeasure u₀, hu₀, mul_one]
    rw [hsq_eq]
    change ∫ v, ((f1 + f2) v + f3 v) ∂μ = _
    rw [integral_add (hf1_int.add hf2_int) hf3_int]
    change (∫ v, (f1 v + f2 v) ∂μ) + ∫ v, f3 v ∂μ = _
    rw [integral_add hf1_int hf2_int, hf1_mean, hf2_mean, hf3_mean, add_zero, hu_pyth]
  · have hunit_orlicz : ∀ {w : Fin n → ℝ}, dotProduct w w = 1 →
        eOrliczPsiNorm 2 (fun v ↦ dotProduct v w) μ ≤ ENNReal.ofReal (√(8 / 3)) := fun {w} hw ↦ by
      have hm := measurable_dotProduct_const w
      have hmap := map_dotProduct_stdGaussianVecMeasure_of_unit hw
      have he_eq : eOrliczPsiNorm 2 (fun v ↦ dotProduct v w) μ =
          eOrliczPsiNorm 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
        simp only [eOrliczPsiNorm_def]; congr 1; ext r_c; congr 1; ext _
        rw [← hmap, lintegral_map _ hm]; simp only [psiOrlicz_def]; fun_prop
      rw [he_eq, ← ENNReal.ofReal_toReal memOrliczPsi_two_id_gaussianReal]
      exact ENNReal.ofReal_le_ofReal psiOrliczNorm_two_id_gaussianReal_le
    let u_perp : Fin n → ℝ := (1 - rankOneLift u₀).mulVec u
    let c : ℝ := dotProduct u₀ u
    have hc_le1 : |c| ≤ 1 := abs_le.mpr (dotProduct_mem_Icc_of_unit hu₀ hu)
    let w_dir : Fin n → ℝ := if u_perp = 0 then u₀ else unitDir u_perp
    have hw_unit : dotProduct w_dir w_dir = 1 := by
      by_cases hz : u_perp = 0
      · simp [w_dir, hz, hu₀]
      · simp [w_dir, hz, dotProduct_unitDir_self hz]
    have hu_perp_le1 : vecNorm u_perp ≤ 1 := by
      have hexp : u_perp = u - c • u₀ := by
        dsimp [u_perp, c]; rw [sub_mulVec, one_mulVec, rankOneLift_def, vecOuter_mulVec]
      have hsq : (vecNorm u_perp) ^ 2 ≤ 1 ^ 2 := by
        rw [vecNorm_sq, hexp]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hu₀, hu, dotProduct_comm u u₀]
        nlinarith [sq_nonneg c]
      exact (sq_le_sq₀ (by rw [vecNorm_def]; positivity) zero_le_one).mp hsq
    have hWu_le : ∀ v : Fin n → ℝ, |dotProduct (W v) u| ≤ |dotProduct v w_dir| := fun v ↦ by
      rw [hWu_eq]
      by_cases hz : u_perp = 0
      · simp [u_perp] at hz; simp [hz, abs_nonneg]
      · have hdir : u_perp = vecNorm u_perp • w_dir := by
          simp only [w_dir, hz, ↓reduceIte, unitDir_of_ne_zero hz, smul_smul]
          have hpos : 0 < vecNorm u_perp := by
            by_contra hle; push Not at hle
            have h0 : vecNorm u_perp = 0 := le_antisymm hle (by rw [vecNorm_def]; positivity)
            have hsq0 : dotProduct u_perp u_perp = 0 := by rw [← vecNorm_sq, h0, sq, mul_zero]
            rw [dotProduct_self_eq_sum_sq,
              Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq0
            exact hz (funext fun i ↦ sq_eq_zero_iff.mp (hsq0 i (Finset.mem_univ i)))
          rw [mul_inv_cancel₀ hpos.ne', one_smul]
        rw [show (1 - rankOneLift u₀).mulVec u = u_perp from rfl, hdir, dotProduct_smul,
          smul_eq_mul, abs_mul, abs_of_nonneg (by rw [vecNorm_def]; positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) hu_perp_le1
    let g1 : (Fin n → ℝ) → ℝ := fun v ↦ aFn (X v) * dotProduct (W v) u
    let g2 : (Fin n → ℝ) → ℝ := fun v ↦ c * X v
    have he_g1 : eOrliczPsiNorm 2 g1 μ ≤ ENNReal.ofReal (4 * √(8 / 3)) := by
      have hdom1 : ∀ᵐ v ∂μ, |g1 v| ≤ |4 * dotProduct v w_dir| :=
        Eventually.of_forall fun v ↦ by
          dsimp [g1]; rw [abs_mul, abs_mul (4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          exact mul_le_mul (haFn_bdd (X v)) (hWu_le v) (abs_nonneg _) (by norm_num)
      refine (eOrliczPsiNorm_mono_ae two_pos hdom1).trans ?_
      rw [eOrliczPsiNorm_const_mul two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact (mul_le_mul' le_rfl (hunit_orlicz hw_unit)).trans_eq
        (ENNReal.ofReal_mul (by norm_num)).symm
    have he_g2 : eOrliczPsiNorm 2 g2 μ ≤ ENNReal.ofReal (√(8 / 3)) := by
      have hdom2 : ∀ᵐ v ∂μ, |g2 v| ≤ |dotProduct v u₀| :=
        Eventually.of_forall fun v ↦ by
          dsimp [g2, X]; rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hc_le1
      exact (eOrliczPsiNorm_mono_ae two_pos hdom2).trans (hunit_orlicz hu₀)
    have hlux_eq : ∀ f : (Fin n → ℝ) → ℝ,
        eLuxemburgNorm (expPowerYoung 2) f μ = eOrliczPsiNorm 2 f μ := fun f ↦ by
      simp only [eLuxemburgNorm_def, eOrliczPsiNorm_def, expPowerYoung_apply, psiOrlicz_def,
        NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]
    have hg1_meas : AEStronglyMeasurable g1 μ := by
      have hW_meas : Measurable (fun v ↦ dotProduct (W v) u) := by
        simp_rw [hWu_eq]; exact measurable_dotProduct_const _
      exact ((haFn_meas.comp hXm).mul hW_meas).aestronglyMeasurable
    have hg2_meas : AEStronglyMeasurable g2 μ := (measurable_const.mul hXm).aestronglyMeasurable
    have he_sum : eOrliczPsiNorm 2 (fun v ↦ dotProduct (isoTruncVec u₀ v) u) μ ≤
        ENNReal.ofReal 10 := by
      rw [show (fun v ↦ dotProduct (isoTruncVec u₀ v) u) = g1 + g2 by
        ext v; exact hdot_iso u v, ← hlux_eq]
      refine (eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung (by norm_num : (1 : ℝ) ≤ 2))
        hg1_meas hg2_meas).trans ?_
      rw [hlux_eq, hlux_eq]
      refine (add_le_add he_g1 he_g2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsqrt_lt2 : √(8 / 3 : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨zero_le_two, by norm_num⟩
      linarith
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top he_sum,
      ENNReal.toReal_le_of_le_ofReal (by norm_num) he_sum⟩

/-! ### 2. Three-Component Spectral Bounds and Fixed-Direction Positive Definiteness -/

/-- Sample-size lower bound `20 ≤ m` and `0 < (m : ℝ)` from `perpPosDefSampleConst * n / lam² ≤ m`.
-/
theorem m_ge20_of_perp {m n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hm_ge : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ)) :
    (20 : ℝ) ≤ m ∧ 0 < (m : ℝ) := by
  have h1 : perpPosDefSampleConst ≤ perpPosDefSampleConst * (n : ℝ) / lam ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlam.1)]
    have hsq1 : lam ^ 2 ≤ 1 := pow_le_one₀ hlam.1.le hlam.2
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [perpPosDefSampleConst_def]
    calc (3 * 10 ^ 10 : ℝ) * lam ^ 2 ≤ (3 * 10 ^ 10 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hsq1 (by norm_num)
      _ ≤ (3 * 10 ^ 10 : ℝ) * (n : ℝ) := by
          rw [mul_one]; exact le_mul_of_one_le_right (by norm_num) hn1
  rw [perpPosDefSampleConst_def] at h1 hm_ge
  have hm20 : (20 : ℝ) ≤ m := by linarith
  exact ⟨hm20, by linarith⟩

/-- First component `Y^{(0)}` spectral concentration:
`ℙ(lam / 6 < ‖dualCertY0 a S - (|Sᶜ| / m * β₀) I‖) ≤ 2 exp(-perpPosDefRateConst m lam²)`. -/
theorem perp_part1_Y0 {m n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs_lt : s < criticalOutlierRatio)
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hm_ge : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ)) :
    (phaseLiftJointMeasure m n).real
      {p | lam / 6 < spectralNorm (dualCertY0 p.1 S -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ))} ≤
      2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := by
  have hlam_pos : 0 < lam := hlam.1
  obtain ⟨hm_ge20, hm_pos⟩ := m_ge20_of_perp hn hlam hm_ge
  obtain ⟨hNc_ge, hNc_one⟩ := Sc_card_lower hs_lt hS hm_ge20
  have hNc_pos : (0 : ℝ) < Sᶜ.card := Nat.cast_pos.mpr hNc_one
  let K₀ : ℝ := √(8 / 3)
  have hC₀_eq : covSubgaussianConstC K₀ = 448 := by
    rw [covSubgaussianConstC_def]; dsimp [K₀]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hc₀_eq : covSubgaussianConstc K₀ = 1 / 224 ^ 2 := by
    rw [covSubgaussianConstc_def]; dsimp [K₀]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  let t₀ : ℝ := √(Sᶜ.card : ℝ) * (lam / 36)
  have hcov :=
    lemma10_stdGaussian_covariance (N := Sᶜ.card) (n := n) hNc_one (by positivity : 0 ≤ t₀)
  dsimp only at hcov
  let δ₀ : ℝ := covSubgaussianConstC K₀ * √((n : ℝ) / (Sᶜ.card : ℝ)) + t₀ / √(Sᶜ.card : ℝ)
  have hratio : (n : ℝ) / (Sᶜ.card : ℝ) ≤ (lam / (36 * 448)) ^ 2 := by
    rw [div_le_iff₀ hNc_pos, div_pow, perpPosDefSampleConst_def] at *
    have hm1 := (div_le_iff₀ (sq_pos_of_pos hlam_pos)).mp hm_ge
    have hmul := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 17 / 20)
    have hNc_lam : (17 / 20 : ℝ) * (3 * 10 ^ 10 * (n : ℝ)) ≤ (Sᶜ.card : ℝ) * lam ^ 2 :=
      hmul.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hNc_ge (sq_nonneg lam))
    have hbig : (n : ℝ) * (36 * 448 : ℝ) ^ 2 ≤ (17 / 20 : ℝ) * (3 * 10 ^ 10 * (n : ℝ)) := by
      nlinarith
    have h2 := hbig.trans hNc_lam
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < (36 * 448) ^ 2)]; linarith
  have hδ₀_le : max δ₀ (δ₀ ^ 2) ≤ lam / 18 := by
    have hp1 : covSubgaussianConstC K₀ * √((n : ℝ) / (Sᶜ.card : ℝ)) ≤ lam / 36 := by
      rw [hC₀_eq]; exact (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hratio).trans_eq (Real.sqrt_sq (by positivity)))
        (by norm_num)).trans_eq (by ring)
    have hp2 : t₀ / √(Sᶜ.card : ℝ) = lam / 36 := by
      dsimp [t₀]; rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hNc_pos).ne']
    have h1 : δ₀ ≤ lam / 18 := by dsimp [δ₀]; linarith
    have hnn : 0 ≤ δ₀ := by dsimp [δ₀]; positivity
    have hle1 : δ₀ ≤ 1 := by linarith [hlam.2]
    exact max_le h1 ((by nlinarith : δ₀ ^ 2 ≤ δ₀).trans h1)
  let Φ (A : Fin Sᶜ.card → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    (1 / (Sᶜ.card : ℝ)) • ∑ k : Fin Sᶜ.card, rankOneLift (A k) - 1
  have hΦ_meas : Measurable Φ := Measurable.of_eval_matrix _ fun j l ↦ by
    simp only [Φ, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      rankOneLift_apply]
    let row : Fin Sᶜ.card → (Fin Sᶜ.card → Fin n → ℝ) → Fin n → ℝ := fun k A ↦ A k
    have hrow : ∀ k, Measurable (row k) := fun k ↦ measurable_pi_apply k
    exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply j).comp (hrow k)).mul
        ((measurable_pi_apply l).comp (hrow k)))).sub measurable_const
  let G_sub : Set (Fin Sᶜ.card → Fin n → ℝ) := {A | spectralNorm (Φ A) ≤ max δ₀ (δ₀ ^ 2)}
  let B_sub : Set (Fin Sᶜ.card → Fin n → ℝ) := {A | lam / 18 < spectralNorm (Φ A)}
  have hGm : MeasurableSet G_sub :=
    measurableSet_le (continuous_spectralNorm_matrix.measurable.comp hΦ_meas) measurable_const
  have hBm : MeasurableSet B_sub :=
    measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp hΦ_meas)
  have hB_tail : (stdGaussianMatrixMeasure Sᶜ.card n).real B_sub ≤
      2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := by
    have hcomp : (stdGaussianMatrixMeasure Sᶜ.card n).real B_sub ≤
        2 * rexp (-covSubgaussianConstc K₀ * t₀ ^ 2) :=
      perp_bad_of_good_compl hGm hcov fun A hA hle ↦
        not_lt_of_ge ((mem_ofPred_eq.mp hle).trans hδ₀_le) hA
    have hexp_le : -covSubgaussianConstc K₀ * t₀ ^ 2 ≤
        -perpPosDefRateConst * (m : ℝ) * lam ^ 2 := by
      rw [hc₀_eq, perpPosDefRateConst_def]
      have ht0_sq : t₀ ^ 2 = (Sᶜ.card : ℝ) * (lam ^ 2 / 36 ^ 2) := by
        dsimp [t₀]; rw [mul_pow, Real.sq_sqrt hNc_pos.le]; ring
      rw [ht0_sq]
      have h1 : (17 / 20 : ℝ) * ((1 / 224 ^ 2 : ℝ) / 36 ^ 2) * (m : ℝ) * lam ^ 2 ≤
          (1 / 224 ^ 2 : ℝ) * ((Sᶜ.card : ℝ) * (lam ^ 2 / 36 ^ 2)) := by
        nlinarith [hNc_ge, sq_nonneg lam]
      nlinarith [mul_nonneg hm_pos.le (sq_nonneg lam)]
    exact hcomp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two)
  have hmp_fst := measurePreserving_restrictJointToFinset_fst (n := n) Sᶜ
  have hsub_pre : {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
      lam / 6 < spectralNorm (dualCertY0 p.1 S -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ))} ⊆
      (fun p ↦ (restrictJointToFinset Sᶜ p).1) ⁻¹' B_sub := fun p hp ↦ by
    simp only [Set.mem_preimage, B_sub, mem_ofPred_eq, Φ]
    have hY0_eq :
        dualCertY0 p.1 S - (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) •
          ((1 / (Sᶜ.card : ℝ)) •
            ∑ k : Fin Sᶜ.card, rankOneLift ((restrictJointToFinset Sᶜ p).1 k) - 1) := by
      rw [dualCertY0_def, restrictJointToFinset_def, smul_sub, smul_smul,
        sum_fin_card_eq_sum_finset Sᶜ (fun i ↦ rankOneLift (p.1 i)), smul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; field_simp [hNc_pos.ne', hm_pos.ne']
    rw [mem_ofPred_eq, hY0_eq, spectralNorm_smul] at hp
    obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
    have hcoef_le : |((Sᶜ.card : ℝ) / (m : ℝ)) * beta0| ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      have hdiv_le : (Sᶜ.card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Sc_card_le_m S)
      nlinarith
    by_contra hnot
    have h1 := mul_le_mul hcoef_le (le_of_not_gt hnot) (spectralNorm_nonneg _) (by norm_num)
    linarith
  calc (phaseLiftJointMeasure m n).real {p | lam / 6 < spectralNorm (dualCertY0 p.1 S -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ))}
      ≤ (phaseLiftJointMeasure m n).real ((fun p ↦ (restrictJointToFinset Sᶜ p).1) ⁻¹' B_sub) :=
          measureReal_mono hsub_pre
    _ = (stdGaussianMatrixMeasure Sᶜ.card n).real B_sub := by
          rw [Measure.real, hmp_fst.measure_preimage hBm.nullMeasurableSet, ← Measure.real]
    _ ≤ 2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := hB_tail

/-- Second component `Y^{(1)}` spectral concentration on `T_{u₀}^\perp` for fixed unit `u₀`:
`ℙ(lam / 6 < ‖projTangentPerp u₀ (dualCertY1 a S u₀) - (|Sᶜ| / m * α₀) (I - u₀ u₀ᵀ)‖) ≤
  2 exp(-perpPosDefRateConst m lam²)`. -/
theorem perp_part2_Y1 {m n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs_lt : s < criticalOutlierRatio)
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hm_ge : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ))
    {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1) :
    (phaseLiftJointMeasure m n).real
      {p | lam / 6 < spectralNorm (projTangentPerp u₀ (dualCertY1 p.1 S u₀) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀))} ≤
      2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := by
  have hlam_pos : 0 < lam := hlam.1
  obtain ⟨hm_ge20, hm_pos⟩ := m_ge20_of_perp hn hlam hm_ge
  obtain ⟨hNc_ge, hNc_one⟩ := Sc_card_lower hs_lt hS hm_ge20
  have hNc_pos : (0 : ℝ) < Sᶜ.card := Nat.cast_pos.mpr hNc_one
  have hC10 : covSubgaussianConstC 10 = 9792 := by rw [covSubgaussianConstC_def]; norm_num
  have hc10 : covSubgaussianConstc 10 = 1 / 4896 ^ 2 := by rw [covSubgaussianConstc_def]; norm_num
  let t₀ : ℝ := √(Sᶜ.card : ℝ) * (lam / 12)
  let A_iso : Fin Sᶜ.card → (Fin Sᶜ.card → Fin n → ℝ) → Fin n → ℝ :=
    fun k A ↦ isoTruncVec u₀ (A k)
  have hA_meas : ∀ k, Measurable (A_iso k) := fun k ↦
    (measurable_isoTruncVec u₀).comp (measurable_pi_apply k)
  have hA_indep : iIndepFun A_iso (stdGaussianMatrixMeasure Sᶜ.card n) :=
    (iIndepFun_rows_stdGaussianMatrixMeasure Sᶜ.card n).comp (fun _ ↦ isoTruncVec u₀)
      (fun _ ↦ measurable_isoTruncVec u₀)
  obtain ⟨hiso_vec, hsubG_vec⟩ := isoTruncVec_isotropic_and_subG hu₀
  have hA_iso : ∀ k u,
      ∫ A, (dotProduct (A_iso k A) u) ^ 2 ∂(stdGaussianMatrixMeasure Sᶜ.card n) =
        dotProduct u u := fun k u ↦ by
    have hm : Measurable (fun v : Fin n → ℝ ↦ (dotProduct (isoTruncVec u₀ v) u) ^ 2) :=
      ((measurable_dotProduct_const u).comp (measurable_isoTruncVec u₀)).pow_const 2
    have hrow : Measurable (fun A : Fin Sᶜ.card → Fin n → ℝ ↦ A k) := measurable_pi_apply k
    have him := integral_map (μ := stdGaussianMatrixMeasure Sᶜ.card n) hrow.aemeasurable
      hm.aestronglyMeasurable (f := fun v : Fin n → ℝ ↦ (dotProduct (isoTruncVec u₀ v) u) ^ 2)
    rw [map_row_stdGaussianMatrixMeasure, hiso_vec u] at him
    exact him.symm
  have hA_subG : ∀ k u, dotProduct u u = 1 →
      MemOrliczPsi 2 (fun A ↦ dotProduct (A_iso k A) u) (stdGaussianMatrixMeasure Sᶜ.card n) ∧
      psiOrliczNorm 2 (fun A ↦ dotProduct (A_iso k A) u) (stdGaussianMatrixMeasure Sᶜ.card n) ≤
        10 := fun k u hu ↦ by
    have hm_row : Measurable (fun A : Fin Sᶜ.card → Fin n → ℝ ↦ A k) := measurable_pi_apply k
    have he_eq : eOrliczPsiNorm 2 (fun A ↦ dotProduct (A_iso k A) u)
        (stdGaussianMatrixMeasure Sᶜ.card n) =
        eOrliczPsiNorm 2 (fun v ↦ dotProduct (isoTruncVec u₀ v) u) (stdGaussianVecMeasure n) := by
      have hint : ∀ r_c : ℝ≥0,
          ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|dotProduct (A_iso k ω) u| / (r_c : ℝ)))
            ∂(stdGaussianMatrixMeasure Sᶜ.card n) =
          ∫⁻ v, ENNReal.ofReal (psiOrlicz 2 (|dotProduct (isoTruncVec u₀ v) u| / (r_c : ℝ)))
            ∂(stdGaussianVecMeasure n) := fun r_c ↦ by
        have hm_v : Measurable fun v : Fin n → ℝ ↦
            ENNReal.ofReal (psiOrlicz 2 (|dotProduct (isoTruncVec u₀ v) u| / (r_c : ℝ))) := by
          simp only [psiOrlicz_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
            (((continuous_abs.measurable.comp
              ((measurable_dotProduct_const u).comp (measurable_isoTruncVec u₀))).div_const
                _).pow_const 2)).sub measurable_const)
        rw [← map_row_stdGaussianMatrixMeasure Sᶜ.card n k, lintegral_map hm_v hm_row]
      simp only [eOrliczPsiNorm_def]; congr 1; ext r_c; simp only [hint r_c]
    obtain ⟨hm2, hle2⟩ := hsubG_vec u hu
    exact ⟨by rw [memOrliczPsi_iff, he_eq]; exact memOrliczPsi_iff.mp hm2,
      by rw [psiOrliczNorm_def, he_eq, ← psiOrliczNorm_def]; exact hle2⟩
  have hcov := lemma10_subgaussian_isotropic_covariance (by norm_num : (0 : ℝ) < 10) hNc_one
    hA_meas hA_indep hA_iso hA_subG (by positivity : 0 ≤ t₀)
  dsimp only at hcov
  let δ₁ : ℝ := covSubgaussianConstC 10 * √((n : ℝ) / (Sᶜ.card : ℝ)) + t₀ / √(Sᶜ.card : ℝ)
  have hratio : (n : ℝ) / (Sᶜ.card : ℝ) ≤ (lam / (12 * 9792)) ^ 2 := by
    rw [div_le_iff₀ hNc_pos, div_pow, perpPosDefSampleConst_def] at *
    have hm1 := (div_le_iff₀ (sq_pos_of_pos hlam_pos)).mp hm_ge
    have hmul := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 17 / 20)
    have hNc_lam : (17 / 20 : ℝ) * (3 * 10 ^ 10 * (n : ℝ)) ≤ (Sᶜ.card : ℝ) * lam ^ 2 :=
      hmul.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hNc_ge (sq_nonneg lam))
    have hbig : (n : ℝ) * (12 * 9792 : ℝ) ^ 2 ≤ (17 / 20 : ℝ) * (3 * 10 ^ 10 * (n : ℝ)) := by
      nlinarith
    have h2 := hbig.trans hNc_lam
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < (12 * 9792) ^ 2)]; linarith
  have hδ₁_le : max δ₁ (δ₁ ^ 2) ≤ lam / 6 := by
    have hp1 : covSubgaussianConstC 10 * √((n : ℝ) / (Sᶜ.card : ℝ)) ≤ lam / 12 := by
      rw [hC10]; exact (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt hratio).trans_eq (Real.sqrt_sq (by positivity)))
        (by norm_num)).trans_eq (by ring)
    have hp2 : t₀ / √(Sᶜ.card : ℝ) = lam / 12 := by
      dsimp [t₀]; rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hNc_pos).ne']
    have h1 : δ₁ ≤ lam / 6 := by dsimp [δ₁]; linarith
    have hnn : 0 ≤ δ₁ := by dsimp [δ₁]; positivity
    have hle1 : δ₁ ≤ 1 := by linarith [hlam.2]
    exact max_le h1 ((by nlinarith : δ₁ ^ 2 ≤ δ₁).trans h1)
  let Φ (A : Fin Sᶜ.card → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    (1 / (Sᶜ.card : ℝ)) • ∑ k : Fin Sᶜ.card, rankOneLift (A_iso k A) - 1
  have hΦ_meas : Measurable Φ := Measurable.of_eval_matrix _ fun j l ↦ by
    simp only [Φ, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      rankOneLift_apply]
    exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply j).comp (hA_meas k)).mul
        ((measurable_pi_apply l).comp (hA_meas k)))).sub measurable_const
  let G_sub : Set (Fin Sᶜ.card → Fin n → ℝ) := {A | spectralNorm (Φ A) ≤ max δ₁ (δ₁ ^ 2)}
  let B_sub : Set (Fin Sᶜ.card → Fin n → ℝ) := {A | lam / 6 < spectralNorm (Φ A)}
  have hGm : MeasurableSet G_sub :=
    measurableSet_le (continuous_spectralNorm_matrix.measurable.comp hΦ_meas) measurable_const
  have hBm : MeasurableSet B_sub :=
    measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp hΦ_meas)
  have hB_tail : (stdGaussianMatrixMeasure Sᶜ.card n).real B_sub ≤
      2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := by
    have hcomp : (stdGaussianMatrixMeasure Sᶜ.card n).real B_sub ≤
        2 * rexp (-covSubgaussianConstc 10 * t₀ ^ 2) :=
      perp_bad_of_good_compl hGm hcov fun A hA hle ↦
        not_lt_of_ge ((mem_ofPred_eq.mp hle).trans hδ₁_le) hA
    have hexp_le : -covSubgaussianConstc 10 * t₀ ^ 2 ≤
        -perpPosDefRateConst * (m : ℝ) * lam ^ 2 := by
      rw [hc10, perpPosDefRateConst_def]
      have ht0_sq : t₀ ^ 2 = (Sᶜ.card : ℝ) * (lam ^ 2 / 12 ^ 2) := by
        dsimp [t₀]; rw [mul_pow, Real.sq_sqrt hNc_pos.le]; ring
      rw [ht0_sq]
      have h1 : (17 / 20 : ℝ) * ((1 / 4896 ^ 2 : ℝ) / 12 ^ 2) * (m : ℝ) * lam ^ 2 ≤
          (1 / 4896 ^ 2 : ℝ) * ((Sᶜ.card : ℝ) * (lam ^ 2 / 12 ^ 2)) := by
        nlinarith [hNc_ge, sq_nonneg lam]
      nlinarith [mul_nonneg hm_pos.le (sq_nonneg lam)]
    exact hcomp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two)
  have hmp_fst := measurePreserving_restrictJointToFinset_fst (n := n) Sᶜ
  have hsub_pre : {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
      lam / 6 < spectralNorm (projTangentPerp u₀ (dualCertY1 p.1 S u₀) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀))} ⊆
      (fun p ↦ (restrictJointToFinset Sᶜ p).1) ⁻¹' B_sub := fun p hp ↦ by
    simp only [Set.mem_preimage, B_sub, mem_ofPred_eq, Φ]
    let A : Fin Sᶜ.card → Fin n → ℝ := (restrictJointToFinset Sᶜ p).1
    have hsum_perp : projTangentPerp u₀ (dualCertY1 p.1 S u₀) =
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • projTangentPerp u₀
          ((1 / (Sᶜ.card : ℝ)) • ∑ k : Fin Sᶜ.card, rankOneLift (A_iso k A)) := by
      rw [projTangentPerp_smul, projTangentPerp_sum, Finset.smul_sum, Finset.smul_sum]
      have hterm : ∀ k : Fin Sᶜ.card,
          (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • ((1 / (Sᶜ.card : ℝ)) •
            projTangentPerp u₀ (rankOneLift (A_iso k A))) =
          ((1 / (m : ℝ)) * ((dotProduct (A k) u₀) ^ 2 *
            (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct (A k) u₀))) •
              projTangentPerp u₀ (rankOneLift (A k)) := fun k ↦ by
        have hid := projTangentPerp_rankOneLift_isoTruncVec hu₀ (A k)
        change alpha0 • projTangentPerp u₀ (rankOneLift (A_iso k A)) = _ at hid
        rw [smul_smul, show (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) * (1 / (Sᶜ.card : ℝ)) =
          (1 / (m : ℝ)) * alpha0 by field_simp [hNc_pos.ne', hm_pos.ne'],
          ← smul_smul, hid, smul_smul]
      simp_rw [hterm, dualCertY1_def, projTangentPerp_sum,
        ← sum_fin_card_eq_sum_finset Sᶜ (fun i ↦ projTangentPerp u₀ (((1 / (m : ℝ)) *
          ((dotProduct (p.1 i) u₀) ^ 2 *
            (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct (p.1 i) u₀))) • rankOneLift (p.1 i)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [A, restrictJointToFinset_fst, projTangentPerp_smul]
    have hlin : projTangentPerp u₀ (dualCertY1 p.1 S u₀) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀) =
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • projTangentPerp u₀ (Φ A) := by
      rw [hsum_perp, ← smul_sub, ← projTangentPerp_one hu₀, ← projTangentPerp_sub]
    rw [mem_ofPred_eq, hlin, spectralNorm_smul] at hp
    obtain ⟨hα_lo, hα_hi⟩ := alpha0_bounds
    have hcoef_le : |((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      have hdiv_le : (Sᶜ.card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Sc_card_le_m S)
      nlinarith
    have hpinch := spectralNorm_projTangentPerp_le hu₀ (Φ A)
    by_contra hnot
    have h1 :=
      mul_le_mul hcoef_le (hpinch.trans (le_of_not_gt hnot)) (spectralNorm_nonneg _) zero_le_one
    linarith
  calc (phaseLiftJointMeasure m n).real {p | lam / 6 < spectralNorm
        (projTangentPerp u₀ (dualCertY1 p.1 S u₀) -
          (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀))}
      ≤ (phaseLiftJointMeasure m n).real ((fun p ↦ (restrictJointToFinset Sᶜ p).1) ⁻¹' B_sub) :=
          measureReal_mono hsub_pre
    _ = (stdGaussianMatrixMeasure Sᶜ.card n).real B_sub := by
          rw [Measure.real, hmp_fst.measure_preimage hBm.nullMeasurableSet, ← Measure.real]
    _ ≤ 2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := hB_tail

/-- Third component `Y^{(2)}` Rademacher-Wishart spectral concentration:
`ℙ(lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)) ≤ 2 exp(-perpPosDefRateConst m lam²)`. -/
theorem perp_part3_Y2 {m n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs_lt : s < criticalOutlierRatio)
    {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ)) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hm_ge : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ)) :
    (phaseLiftJointMeasure m n).real
      {p | lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)} ≤
      2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := by
  by_cases hS_empty : S = ∅
  · subst hS_empty
    rw [show {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
        lam / 6 < spectralNorm (dualCertY2 p.1 ∅ p.2)} = ∅ by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, dualCertY2_def,
        Finset.sum_empty]
      rw [show spectralNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 by
        simpa using spectralNorm_smul 0 (0 : Matrix (Fin n) (Fin n) ℝ)]
      linarith [hlam.1], measureReal_empty]
    positivity
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
    have hlam_pos : 0 < lam := hlam.1
    have hlam_le1 : lam ≤ 1 := hlam.2
    obtain ⟨_, hm_pos⟩ := m_ge20_of_perp hn hlam hm_ge
    obtain ⟨hβ_lo, _⟩ := beta0_bounds
    have h9β_pos : 0 < 9 - beta0 := by linarith
    have h9β_le7 : 9 - beta0 ≤ 7 := by linarith
    let t : ℝ := (lam / 6) * (m : ℝ) / ((9 - beta0) * (S.card : ℝ))
    have ht_pos : 0 < t := by dsimp [t]; positivity
    let K₀ : ℝ := (8 / 3 : ℝ)
    let r : ℝ := min (t ^ 2 / (4 * K₀ ^ 2)) (t / (2 * K₀))
    have hs_lt320 : s < 3 / 20 := hs_lt.trans criticalOutlierRatio_lt_three_twentieths
    have hS_le_320m : (S.card : ℝ) ≤ (3 / 20 : ℝ) * (m : ℝ) :=
      hS.trans (mul_le_mul_of_nonneg_right hs_lt320.le hm_pos.le)
    have ht_ge : lam * (m : ℝ) / (42 * (S.card : ℝ)) ≤ t := by
      dsimp [t]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 6 * (9 - beta0) ≤ 42 := by linarith
      calc lam * (m : ℝ) * ((9 - beta0) * (S.card : ℝ))
          = (lam * (m : ℝ) * (S.card : ℝ) / 6) * (6 * (9 - beta0)) := by ring
        _ ≤ (lam * (m : ℝ) * (S.card : ℝ) / 6) * 42 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (lam / 6) * (m : ℝ) * (42 * (S.card : ℝ)) := by ring
    have hm_ge' : 3 * 10 ^ 10 * (n : ℝ) ≤ (m : ℝ) * lam ^ 2 := by
      rw [perpPosDefSampleConst_def] at hm_ge
      exact (div_le_iff₀ (sq_pos_of_pos hlam_pos)).mp hm_ge
    have hS_ge : lemma5SampleConst * r⁻¹ * (n : ℝ) ≤ (S.card : ℝ) := by
      rw [lemma5SampleConst_def]
      have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
      rcases le_or_gt t (2 * K₀) with ht_le | ht_gt
      · have hr_eq : r = t ^ 2 / (4 * K₀ ^ 2) := min_eq_left <| by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : t * (2 * K₀) ≤ 4 * K₀ ^ 2 := by nlinarith [ht_le, hK₀_pos]
          nlinarith [h1, ht_pos]
        rw [hr_eq, inv_div]
        have hstep1 : 384 * ((4 * K₀ ^ 2) / t ^ 2) * (n : ℝ) ≤
            384 * ((4 * K₀ ^ 2) / (lam * (m : ℝ) / (42 * (S.card : ℝ))) ^ 2) * (n : ℝ) := by
          gcongr
        have hstep2 : 384 * ((4 * K₀ ^ 2) / (lam * (m : ℝ) / (42 * (S.card : ℝ))) ^ 2) * (n : ℝ) =
            (384 * 4 * (8 / 3 : ℝ) ^ 2 * 42 ^ 2) *
              ((n : ℝ) * (S.card : ℝ) / (lam ^ 2 * (m : ℝ) ^ 2)) * (S.card : ℝ) := by
          dsimp [K₀]; field_simp [hS_pos.ne', hlam_pos.ne', hm_pos.ne']
        have hden : (n : ℝ) * (S.card : ℝ) / (lam ^ 2 * (m : ℝ) ^ 2) ≤
            (3 / 20 : ℝ) / (3 * 10 ^ 10 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (n : ℝ) * (S.card : ℝ) * (3 * 10 ^ 10 : ℝ)
              ≤ (n : ℝ) * ((3 / 20 : ℝ) * (m : ℝ)) * (3 * 10 ^ 10 : ℝ) := by gcongr
            _ = (3 / 20 : ℝ) * ((3 * 10 ^ 10 * (n : ℝ)) * (m : ℝ)) := by ring
            _ ≤ (3 / 20 : ℝ) * (((m : ℝ) * lam ^ 2) * (m : ℝ)) := by gcongr
            _ = (3 / 20 : ℝ) * (lam ^ 2 * (m : ℝ) ^ 2) := by ring
        have hnum :
            (384 * 4 * (8 / 3 : ℝ) ^ 2 * 42 ^ 2) * ((3 / 20 : ℝ) / (3 * 10 ^ 10 : ℝ)) ≤ 1 := by
          norm_num
        have hstep3 : (384 * 4 * (8 / 3 : ℝ) ^ 2 * 42 ^ 2) *
            ((n : ℝ) * (S.card : ℝ) / (lam ^ 2 * (m : ℝ) ^ 2)) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hden (by norm_num)).trans hnum
        exact hstep1.trans (hstep2.trans_le (mul_le_of_le_one_left hS_pos.le hstep3))
      · have hr_eq : r = t / (2 * K₀) := min_eq_right <| by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 4 * K₀ ^ 2 ≤ t * (2 * K₀) := by nlinarith [ht_gt, hK₀_pos]
          nlinarith [h1, ht_pos]
        rw [hr_eq, inv_div]
        have hstep1 : 384 * ((2 * K₀) / t) * (n : ℝ) ≤
            384 * ((2 * K₀) / (lam * (m : ℝ) / (42 * (S.card : ℝ)))) * (n : ℝ) := by
          gcongr
        have hstep2 : 384 * ((2 * K₀) / (lam * (m : ℝ) / (42 * (S.card : ℝ)))) * (n : ℝ) =
            (384 * 2 * (8 / 3 : ℝ) * 42) * ((n : ℝ) / (lam * (m : ℝ))) * (S.card : ℝ) := by
          dsimp [K₀]; field_simp [hS_pos.ne', hlam_pos.ne', hm_pos.ne']
        have hden : (n : ℝ) / (lam * (m : ℝ)) ≤ 1 / (3 * 10 ^ 10 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hlam_sq : lam ^ 2 ≤ lam := by nlinarith
          calc (n : ℝ) * (3 * 10 ^ 10 : ℝ) = 3 * 10 ^ 10 * (n : ℝ) := by ring
            _ ≤ (m : ℝ) * lam ^ 2 := hm_ge'
            _ ≤ (m : ℝ) * lam := mul_le_mul_of_nonneg_left hlam_sq hm_pos.le
            _ = 1 * (lam * (m : ℝ)) := by ring
        have hnum : (384 * 2 * (8 / 3 : ℝ) * 42) * (1 / (3 * 10 ^ 10 : ℝ)) ≤ 1 := by norm_num
        have hstep3 : (384 * 2 * (8 / 3 : ℝ) * 42) * ((n : ℝ) / (lam * (m : ℝ))) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hden (by norm_num)).trans hnum
        exact hstep1.trans (hstep2.trans_le (mul_le_of_le_one_left hS_pos.le hstep3))
    have hlem5 := lemma5_rademacher_wishart_finset (n := n) hS_ne ht_pos.le hS_ge
    have hSr_ge : perpPosDefRateConst * (m : ℝ) * lam ^ 2 ≤ lemma5RateConst * (S.card : ℝ) * r := by
      rw [perpPosDefRateConst_def, lemma5RateConst_def]
      have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
      rcases le_or_gt t (2 * K₀) with ht_le | ht_gt
      · have hr_eq : r = t ^ 2 / (4 * K₀ ^ 2) := min_eq_left <| by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : t * (2 * K₀) ≤ 4 * K₀ ^ 2 := by nlinarith [ht_le, hK₀_pos]
          nlinarith [h1, ht_pos]
        have hlow : (lam ^ 2 * (m : ℝ) ^ 2) / (4 * K₀ ^ 2 * 42 ^ 2 * (S.card : ℝ) ^ 2) ≤ r := by
          rw [hr_eq]
          have hsq := pow_le_pow_left₀ (by positivity) ht_ge 2
          calc (lam ^ 2 * (m : ℝ) ^ 2) / (4 * K₀ ^ 2 * 42 ^ 2 * (S.card : ℝ) ^ 2)
              = (lam * (m : ℝ) / (42 * (S.card : ℝ))) ^ 2 / (4 * K₀ ^ 2) := by ring
            _ ≤ t ^ 2 / (4 * K₀ ^ 2) := div_le_div_of_nonneg_right hsq (by positivity)
        have hm_div_S : 20 / 3 ≤ (m : ℝ) / (S.card : ℝ) := by rw [le_div_iff₀ hS_pos]; linarith
        have hconst : (1 / 10 ^ 10 : ℝ) ≤
            ((1 / 96 : ℝ) / (4 * (8 / 3 : ℝ) ^ 2 * 42 ^ 2)) * (20 / 3 : ℝ) := by norm_num
        have hcoef : (1 / 10 ^ 10 : ℝ) ≤
            ((1 / 96 : ℝ) / (4 * (8 / 3 : ℝ) ^ 2 * 42 ^ 2)) * ((m : ℝ) / (S.card : ℝ)) :=
          hconst.trans (mul_le_mul_of_nonneg_left hm_div_S (by norm_num))
        calc (1 / 10 ^ 10 : ℝ) * (m : ℝ) * lam ^ 2
            ≤ (((1 / 96 : ℝ) / (4 * (8 / 3 : ℝ) ^ 2 * 42 ^ 2)) * ((m : ℝ) / (S.card : ℝ))) *
                (m : ℝ) * lam ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoef hm_pos.le) (sq_nonneg lam)
          _ = (1 / 96 : ℝ) * (S.card : ℝ) *
                ((lam ^ 2 * (m : ℝ) ^ 2) / (4 * K₀ ^ 2 * 42 ^ 2 * (S.card : ℝ) ^ 2)) := by
              dsimp [K₀]; field_simp [hS_pos.ne']
          _ ≤ (1 / 96 : ℝ) * (S.card : ℝ) * r := mul_le_mul_of_nonneg_left hlow (by positivity)
      · have hr_eq : r = t / (2 * K₀) := min_eq_right <| by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 4 * K₀ ^ 2 ≤ t * (2 * K₀) := by nlinarith [ht_gt, hK₀_pos]
          nlinarith [h1, ht_pos]
        have hlam_sq : lam ^ 2 ≤ lam := by nlinarith
        have hconst : (1 / 10 ^ 10 : ℝ) ≤ (1 / 96 : ℝ) / (42 * 2 * (8 / 3 : ℝ)) := by norm_num
        calc (1 / 10 ^ 10 : ℝ) * (m : ℝ) * lam ^ 2
            ≤ ((1 / 96 : ℝ) / (42 * 2 * (8 / 3 : ℝ))) * (m : ℝ) * lam := by gcongr
          _ = (1 / 96 : ℝ) * (S.card : ℝ) *
                ((lam * (m : ℝ) / (42 * (S.card : ℝ))) / (2 * K₀)) := by
              dsimp [K₀]; field_simp [hS_pos.ne']
          _ ≤ (1 / 96 : ℝ) * (S.card : ℝ) * r := by rw [hr_eq]; gcongr
    have hsub_set : {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
        lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)} ⊆
        {p | t ≤ spectralNorm ((1 / (S.card : ℝ)) • ∑ i ∈ S, (p.2 i) • rankOneLift (p.1 i))} :=
      fun p hp ↦ by
        rw [mem_ofPred_eq] at hp ⊢
        have hc_nn : 0 ≤ (9 - beta0) * (S.card : ℝ) / (m : ℝ) :=
          div_nonneg (mul_nonneg h9β_pos.le hS_pos.le) hm_pos.le
        have hY2_eq : dualCertY2 p.1 S p.2 =
            (-((9 - beta0) * (S.card : ℝ) / (m : ℝ))) •
              ((1 / (S.card : ℝ)) • ∑ i ∈ S, (p.2 i) • rankOneLift (p.1 i)) := by
          rw [dualCertY2_def, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, smul_smul]
          congr 1; field_simp [hS_pos.ne', hm_pos.ne']
        rw [hY2_eq, spectralNorm_smul, abs_neg, abs_of_nonneg hc_nn] at hp
        have hid_t : lam / 6 = ((9 - beta0) * (S.card : ℝ) / (m : ℝ)) * t := by
          dsimp [t]; field_simp [hS_pos.ne', hm_pos.ne']
        rw [hid_t] at hp
        exact (lt_of_mul_lt_mul_left hp hc_nn).le
    calc (phaseLiftJointMeasure m n).real {p | lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)}
        ≤ (phaseLiftJointMeasure m n).real
            {p | t ≤ spectralNorm ((1 / (S.card : ℝ)) • ∑ i ∈ S, (p.2 i) • rankOneLift (p.1 i))} :=
            measureReal_mono hsub_set
      _ ≤ 2 * rexp (-lemma5RateConst * (S.card : ℝ) * r) := hlem5
      _ ≤ 2 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two

/-- Deterministic combination of `Y^{(0)}` and `Y^{(2)}` bounds yielding positive definiteness on
all of `ℝⁿ` for `x₀ = 0` (`dualCertMatrix a S ε 0 = dualCertY0 a S + dualCertY2 a S ε`). -/
theorem perp_Y0_Y2_combine_all {m n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hm_ge : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ))
    {a : Fin m → Fin n → ℝ} {ε : Fin m → ℝ}
    (hY0 : spectralNorm (dualCertY0 a S -
      (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ lam / 6)
    (hY2 : spectralNorm (dualCertY2 a S ε) ≤ lam / 6) :
    let Y := dualCertY0 a S + dualCertY2 a S ε
    (∀ w : Fin n → ℝ, ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2) * dotProduct w w ≤
      dotProduct w (Y.mulVec w)) := by
  intro Y w
  obtain ⟨_, hm_pos⟩ := m_ge20_of_perp hn hlam hm_ge
  have hadd : (S.card : ℝ) + (Sᶜ.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin m)
  have hSc_ratio : 1 - criticalOutlierRatio ≤ (Sᶜ.card : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; nlinarith [hs_lt, hm_pos]
  obtain ⟨hα_lo, _⟩ := alpha0_bounds
  obtain ⟨hβ_lo, _⟩ := beta0_bounds
  have hspec : spectralNorm (Y - (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) •
      (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ lam / 3 := by
    rw [show Y - (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (dualCertY0 a S - (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • 1) + dualCertY2 a S ε by
        dsimp [Y]; abel]
    exact (spectralNorm_add_le _ _).trans (by linarith)
  have hdiff := abs_dotProduct_mulVec_sub_le_spectralNorm Y
    ((((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ)) w
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hdiff
  have hlow : (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0 - lam / 3) * dotProduct w w ≤
      dotProduct w (Y.mulVec w) := by
    linarith [(neg_le_abs _).trans (hdiff.trans (mul_le_mul_of_nonneg_right hspec
      (dotProduct_self_nonneg w)))]
  have hcoef : (1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2 ≤
      ((Sᶜ.card : ℝ) / (m : ℝ)) * beta0 - lam / 3 := by
    have h1 : (1 - criticalOutlierRatio) * (beta0 - alpha0) ≤ ((Sᶜ.card : ℝ) / (m : ℝ)) * beta0 :=
      mul_le_mul hSc_ratio (by linarith) (by linarith) (by positivity)
    linarith [hlam.1]
  exact (mul_le_mul_of_nonneg_right hcoef (dotProduct_self_nonneg w)).trans hlow

/-- Deterministic combination of `Y^{(0)}`, `Y^{(1)}`, and `Y^{(2)}` bounds at unit `u₀` yielding
the spectral-closeness, quadratic lower-bound, and spectral-norm-4 inequalities on `T_{u₀}^\perp`.
-/
theorem perp_Y0_Y1_Y2_combine {m n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hm_ge : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ))
    {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1) {a : Fin m → Fin n → ℝ} {ε : Fin m → ℝ}
    (hY0 : spectralNorm (dualCertY0 a S -
      (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ lam / 6)
    (hY1 : spectralNorm (projTangentPerp u₀ (dualCertY1 a S u₀) -
      (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀)) ≤ lam / 6)
    (hY2 : spectralNorm (dualCertY2 a S ε) ≤ lam / 6) :
    let Y := dualCertMatrix a S ε u₀
    spectralNorm (projTangentPerp u₀ Y -
      (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) • (1 - rankOneLift u₀)) ≤ lam / 2 ∧
    (∀ w : Fin n → ℝ, dotProduct w u₀ = 0 →
      ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2) * dotProduct w w ≤
        dotProduct w (Y.mulVec w)) ∧
    spectralNorm (projTangentPerp u₀ Y) ≤ 4 := by
  intro Y
  obtain ⟨_, hm_pos⟩ := m_ge20_of_perp hn hlam hm_ge
  have hY0_perp : spectralNorm (projTangentPerp u₀ (dualCertY0 a S) -
      (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 - rankOneLift u₀)) ≤ lam / 6 := by
    rw [show projTangentPerp u₀ (dualCertY0 a S) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 - rankOneLift u₀) =
        projTangentPerp u₀ (dualCertY0 a S -
          (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ)) by
      rw [projTangentPerp_sub, projTangentPerp_smul, projTangentPerp_one hu₀]]
    exact (spectralNorm_projTangentPerp_le hu₀ _).trans hY0
  have hY2_perp : spectralNorm (projTangentPerp u₀ (dualCertY2 a S ε)) ≤ lam / 6 :=
    (spectralNorm_projTangentPerp_le hu₀ _).trans hY2
  have hproj_add : ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      projTangentPerp u₀ (A + B) = projTangentPerp u₀ A + projTangentPerp u₀ B := fun A B ↦ by
    simp only [projTangentPerp_def, Matrix.add_mul, Matrix.mul_add]
  have hdecomp : projTangentPerp u₀ Y -
      (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) • (1 - rankOneLift u₀) =
      (projTangentPerp u₀ (dualCertY0 a S) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 - rankOneLift u₀)) -
      (projTangentPerp u₀ (dualCertY1 a S u₀) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀)) +
      projTangentPerp u₀ (dualCertY2 a S ε) := by
    dsimp [Y]
    rw [dualCertMatrix_eq, hproj_add, projTangentPerp_sub, mul_sub, sub_smul]; abel
  have hspec : spectralNorm (projTangentPerp u₀ Y -
      (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) • (1 - rankOneLift u₀)) ≤ lam / 2 := by
    rw [hdecomp]
    exact ((spectralNorm_add_le _ _).trans (add_le_add (spectralNorm_sub_le _ _) le_rfl)).trans
      (by linarith)
  have hadd : (S.card : ℝ) + (Sᶜ.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin m)
  have hSc_ratio : 1 - criticalOutlierRatio ≤ (Sᶜ.card : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; nlinarith [hs_lt, hm_pos]
  obtain ⟨hα_lo, hα_hi⟩ := alpha0_bounds
  obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
  have hquad : ∀ w : Fin n → ℝ, dotProduct w u₀ = 0 →
      ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2) * dotProduct w w ≤
        dotProduct w (Y.mulVec w) := fun w hw ↦ by
    have hq := quadForm_ge_of_spectralNorm_projTangentPerp_sub_le Y hspec w hw
    have hcoef : (1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2 ≤
        ((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0) - lam / 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right hSc_ratio (by linarith)) _
    exact (mul_le_mul_of_nonneg_right hcoef (dotProduct_self_nonneg w)).trans hq
  have hup : spectralNorm (projTangentPerp u₀ Y) ≤ 4 := by
    have hcoef_nn : 0 ≤ ((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0) :=
      mul_nonneg (by positivity) (by linarith)
    have htri := spectralNorm_add_le
      (projTangentPerp u₀ Y - (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) • (1 - rankOneLift u₀))
      ((((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) • (1 - rankOneLift u₀))
    rw [sub_add_cancel] at htri
    rw [spectralNorm_smul, abs_of_nonneg hcoef_nn] at htri
    have hSc_le1 : (Sᶜ.card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Sc_card_le_m S)
    have hproj1 :
        spectralNorm (1 - rankOneLift u₀) ≤ 1 := spectralNorm_one_sub_rankOneLift_le_one hu₀
    have hprod : ((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0) *
        spectralNorm (1 - rankOneLift u₀) ≤ 2 := by
      calc ((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0) * spectralNorm (1 - rankOneLift u₀)
          ≤ 1 * 2 * 1 := mul_le_mul (mul_le_mul hSc_le1 (by linarith) (by linarith) zero_le_one)
            hproj1 (spectralNorm_nonneg _) (by positivity)
        _ = 2 := by ring
    linarith [hlam.2]
  exact ⟨hspec, hquad, hup⟩

/-- **Fixed-direction positive definiteness and spectral upper bound on `T^\perp`**:
for `s < criticalOutlierRatio`, `|S| ≤ s m`, `lam ∈ (0, 1]`, unit `u₀`, and
`m ≥ perpPosDefSampleConst * n / lam²`, with `phaseLiftJointMeasure m n`-probability at least
`1 - 6 * exp (-perpPosDefRateConst * m * lam²)`:
1. `spectralNorm (projTangentPerp u₀ Y - (|Sᶜ|/m * (beta0 - alpha0)) • (1 - u₀ u₀ᵀ)) ≤ lam / 2`,
2. `((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2) ‖w‖₂² ≤ wᵀ Y w` for `w ⊥ u₀`,
3. `spectralNorm (projTangentPerp u₀ Y) ≤ 4`. -/
theorem dualCert_perp_posDef_fixed_unit {m n : ℕ} {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1)
    (hm_ge : perpPosDefSampleConst * (n : ℝ) / lam ^ 2 ≤ (m : ℝ)) :
    1 - 6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) ≤
      (phaseLiftJointMeasure m n).real {p |
        let Y := dualCertMatrix p.1 S p.2 u₀
        spectralNorm (projTangentPerp u₀ Y -
          (((Sᶜ.card : ℝ) / (m : ℝ)) * (beta0 - alpha0)) • (1 - rankOneLift u₀)) ≤ lam / 2 ∧
        (∀ w : Fin n → ℝ, dotProduct w u₀ = 0 →
          ((1 - criticalOutlierRatio) * (beta0 - alpha0) - lam / 2) * dotProduct w w ≤
            dotProduct w (Y.mulVec w)) ∧
        spectralNorm (projTangentPerp u₀ Y) ≤ 4} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : u₀ = 0 := Subsingleton.elim u₀ 0
    have h1 : dotProduct (0 : Fin 0 → ℝ) 0 = 0 := rfl
    rw [hzero, h1] at hu₀; norm_num at hu₀
  · let E0 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | lam / 6 < spectralNorm (dualCertY0 p.1 S -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ))}
    let E1 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | lam / 6 < spectralNorm (projTangentPerp u₀ (dualCertY1 p.1 S u₀) -
        (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀))}
    let E2 : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | lam / 6 < spectralNorm (dualCertY2 p.1 S p.2)}
    have hE0_meas : MeasurableSet E0 := by
      have hm : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
          dualCertY0 p.1 S -
            (((Sᶜ.card : ℝ) / (m : ℝ)) * beta0) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
        Measurable.of_eval_matrix _ fun j l ↦ by
          simp only [Matrix.sub_apply]
          exact ((Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp
            (measurable_dualCertY0 S)).sub measurable_const
      exact measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp hm)
    have hE1_meas : MeasurableSet E1 := by
      have hm : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
          projTangentPerp u₀ (dualCertY1 p.1 S u₀) -
            (((Sᶜ.card : ℝ) / (m : ℝ)) * alpha0) • (1 - rankOneLift u₀)) :=
        Measurable.of_eval_matrix _ fun j l ↦ by
          simp only [Matrix.sub_apply]
          exact ((Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp
            ((measurable_projTangentPerp_const u₀).comp
              (measurable_dualCertY1 S u₀))).sub measurable_const
      exact measurableSet_lt measurable_const (continuous_spectralNorm_matrix.measurable.comp hm)
    have hE2_meas : MeasurableSet E2 := measurableSet_lt measurable_const
      (continuous_spectralNorm_matrix.measurable.comp (measurable_dualCertY2 S))
    have hBm : MeasurableSet ((E0 ∪ E1) ∪ E2) := (hE0_meas.union hE1_meas).union hE2_meas
    have hbad : (phaseLiftJointMeasure m n).real ((E0 ∪ E1) ∪ E2) ≤
        6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) := by
      have hu : (phaseLiftJointMeasure m n).real ((E0 ∪ E1) ∪ E2) ≤
          (phaseLiftJointMeasure m n).real E0 + (phaseLiftJointMeasure m n).real E1 +
            (phaseLiftJointMeasure m n).real E2 :=
        (measureReal_union_le (μ := phaseLiftJointMeasure m n) (E0 ∪ E1) E2).trans
          (add_le_add (measureReal_union_le (μ := phaseLiftJointMeasure m n) E0 E1) le_rfl)
      linarith [perp_part1_Y0 hn hs_lt hS hlam hm_ge,
        perp_part2_Y1 hn hs_lt hS hlam hm_ge hu₀,
        perp_part3_Y2 hn hs_lt hS hlam hm_ge]
    refine (by rw [measureReal_compl hBm, probReal_univ]; linarith :
      1 - 6 * rexp (-perpPosDefRateConst * (m : ℝ) * lam ^ 2) ≤
        (phaseLiftJointMeasure m n).real ((E0 ∪ E1) ∪ E2)ᶜ).trans (measureReal_mono fun p hp ↦ ?_)
    rw [Set.mem_compl_iff, Set.mem_union, Set.mem_union, not_or, not_or] at hp
    exact perp_Y0_Y1_Y2_combine hn hs_lt hS hlam hm_ge hu₀
      (le_of_not_gt hp.1.1) (le_of_not_gt hp.1.2) (le_of_not_gt hp.2)

end Papers.arxiv_2311_13219
end
