module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08431.ParameterRecovery

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Design-Matrix Sample-Complexity Counterexamples

This file formalizes genuine-carrier counterexamples refuting two errata in the sample-complexity
threshold of Proposition 4.6 from `arXiv:2303.08431v1`:
1. `prop_inv_design_minus_sign_counterexample` refutes the published minus-sign threshold
   `N₀ = (d₁ √(n + p + d) - √((1 / d₂) log(2 / ν)))^2` (even at `N = 1` for `(n = 1, d = 1)`
   with any candidate constants `d₁, d₂ > 0` or with `(prop41D1, prop41D2)`).
2. `prop_inv_design_nu_indep_counterexample` refutes any `ν`-independent threshold `N ≥ N₀(n, p, d)`
   under the Gaussian-Dirac exploration law (`alg2SampleMeasure`), since all `N` controls equal `0`
   with probability at least `(1 / 2)^N`.

## Main declarations

* `Papers.arxiv_2303_08431.prop_inv_design_minus_sign_counterexample`
* `Papers.arxiv_2303_08431.prop_inv_design_nu_indep_counterexample`

## Source correspondence

* `arxiv.tex`, Section 4.1.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2303_08431

/-! ### 5b. Genuine-Carrier Counterexamples to Stated Proposition 4.6 Bounds -/

private def witnessPhi (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (1 - Real.cos (x 0)) • EuclideanSpace.single 0 1

private def witnessMu0 : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (EuclideanSpace.single 0 1) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-EuclideanSpace.single 0 1)

private def witnessSigmaX : ℝ := min 1 ((1 - Real.cos 1) ^ 2)

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  refine (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg _)).mp ?_
  simp [EuclideanSpace.norm_sq_eq]

private lemma witnessPhi_assump :
    FeatureAssump witnessPhi 1 1 ∧ InitDistrAssump witnessMu0 witnessPhi 1 witnessSigmaX := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he0_apply : e₀ 0 = 1 := by simp [e₀]
  have hneg_e0_apply : (-e₀) 0 = -1 := by simp [e₀]
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt witnessPhi ((Real.sin (x 0) • proj₀).smulRight e₀) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0)) (proj₀ x) := by
      simpa [proj₀] using (Real.hasDerivAt_cos (x 0)).const_sub 1
    exact (h1.comp_hasFDerivAt x proj₀.hasFDerivAt).smul_const e₀
  have hfeat : FeatureAssump witnessPhi 1 1 := by
    rw [featureAssump_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun x ↦ (hfderiv x).differentiableAt, ?_, ?_, ?_⟩
    · ext i; simp [witnessPhi]
    · intro x y
      have hsub : witnessPhi x - witnessPhi y = (Real.cos (y 0) - Real.cos (x 0)) • e₀ := by
        rw [witnessPhi, witnessPhi, ← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, one_mul, norm_fin1_eq_abs,
        PiLp.sub_apply, abs_sub_comm (x 0) (y 0)]
      exact Real.abs_cos_sub_cos_le (y 0) (x 0)
    · intro x y
      rw [(hfderiv x).fderiv, (hfderiv y).fderiv, one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (x - y)) fun v ↦ ?_
      have hv_eq : (((Real.sin (x 0) • proj₀).smulRight e₀ -
          (Real.sin (y 0) • proj₀).smulRight e₀) v) =
          ((Real.sin (x 0) - Real.sin (y 0)) * v 0) • e₀ := by
        simp [proj₀, sub_mul, sub_smul]
      rw [hv_eq, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_mul,
        norm_fin1_eq_abs (x - y), norm_fin1_eq_abs v, PiLp.sub_apply]
      exact mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le (x 0) (y 0)) (abs_nonneg _)
  have hprob : IsProbabilityMeasure witnessMu0 :=
    { measure_univ := by
        rw [witnessMu0, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
          smul_eq_mul, mul_one, ← two_mul,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] }
  have hcos_lt : Real.cos 1 < 1 := by
    have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    nlinarith [Real.sin_sq_add_cos_sq 1, sq_pos_of_pos hsin_pos]
  have hσ_pos : 0 < witnessSigmaX := lt_min zero_lt_one (sq_pos_of_pos (by linarith))
  have hae_bd : ∀ᵐ x ∂witnessMu0, ‖x‖ ≤ 1 := by
    let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < ‖x‖}
    have hB_meas : MeasurableSet B := measurableSet_lt measurable_const continuous_norm.measurable
    have he1 : e₀ ∉ B := by simp [B, he₀_norm]
    have he2 : -e₀ ∉ B := by simp [B, he₀_norm]
    have h0 : witnessMu0 B = 0 := by
      rw [witnessMu0, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hB_meas,
        Measure.dirac_apply' _ hB_meas, Set.indicator_of_notMem he1, Set.indicator_of_notMem he2]
      simp
    rw [ae_iff]; convert h0 using 2; ext x; simp [B]
  have hpsd : (popPsiSecondMoment witnessMu0 witnessPhi -
      witnessSigmaX • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).PosSemidef := by
    have hdir_int : ∀ (a : EuclideanSpace ℝ (Fin 1)) (r s : Fin 1 ⊕ Fin 1),
        Integrable (fun x ↦ Matrix.vecMulVec (psi witnessPhi x).ofLp
          (psi witnessPhi x).ofLp r s) (Measure.dirac a) := fun a r s ↦
      integrable_dirac (by simp)
    have hInt_entry : ∀ r s : Fin 1 ⊕ Fin 1,
        Integrable (fun x ↦ Matrix.vecMulVec (psi witnessPhi x).ofLp
          (psi witnessPhi x).ofLp r s) witnessMu0 := by
      intro r s
      have hc_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
      rw [witnessMu0]
      exact ((hdir_int e₀ r s).smul_measure hc_ne).add_measure
        ((hdir_int (-e₀) r s).smul_measure hc_ne)
    have hM_entry : ∀ r s : Fin 1 ⊕ Fin 1,
        popPsiSecondMoment witnessMu0 witnessPhi r s = (1 / 2 : ℝ) *
          (Matrix.vecMulVec (psi witnessPhi e₀).ofLp (psi witnessPhi e₀).ofLp r s +
            Matrix.vecMulVec (psi witnessPhi (-e₀)).ofLp (psi witnessPhi (-e₀)).ofLp r s) := by
      intro r s
      let f := fun x : EuclideanSpace ℝ (Fin 1) ↦
        Matrix.vecMulVec (psi witnessPhi x).ofLp (psi witnessPhi x).ofLp r s
      have hf_meas : Measurable f :=
        (((PiLp.continuous_apply 2 _ r).comp (continuous_psi hfeat.continuous)).mul
          ((PiLp.continuous_apply 2 _ s).comp (continuous_psi hfeat.continuous))).measurable
      have hc_ne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
      rw [popPsiSecondMoment_def, matrix_integral_apply hInt_entry r s]
      change ∫ x, f x ∂witnessMu0 = (1 / 2 : ℝ) * (f e₀ + f (-e₀))
      rw [witnessMu0, integral_add_measure
          ((hdir_int e₀ r s).smul_measure hc_ne) ((hdir_int (-e₀) r s).smul_measure hc_ne),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' f e₀ hf_meas.stronglyMeasurable,
        integral_dirac' f (-e₀) hf_meas.stronglyMeasurable, ENNReal.toReal_inv]
      simp only [smul_eq_mul]; norm_num; ring
    have hHerm : (popPsiSecondMoment witnessMu0 witnessPhi - witnessSigmaX • 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext r s
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        hM_entry, Matrix.vecMulVec_apply, eq_comm]
      ring
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v ↦ ?_⟩
    have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, reduceCtorEq, ite_false,
      ite_true, mul_one, mul_zero, sub_zero, hM_entry, Matrix.vecMulVec_apply, psi_inl, psi_inr,
      witnessPhi, he0_apply, hneg_e0_apply, PiLp.smul_apply, hsingle, Real.cos_neg]
    have h1 : witnessSigmaX ≤ 1 := min_le_left _ _
    have h2 : witnessSigmaX ≤ (1 - Real.cos 1) ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
  exact ⟨hfeat, initDistrAssump_iff.mpr ⟨hprob, zero_lt_one, hσ_pos, hae_bd, hpsd⟩⟩

private lemma not_isUnit_gram_fin1 {k : ℕ} (hk : 2 ≤ k) (Φ : Matrix (Fin 1) (Fin k) ℝ) :
    ¬ IsUnit (Φᵀ * Φ) := by
  intro hU
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  have hj_ne : j₀ ≠ j₁ := fun h ↦ by simpa [j₀, j₁] using congrArg Fin.val h
  obtain ⟨v, hv_ne, hΦv⟩ : ∃ v : Fin k → ℝ, v ≠ 0 ∧ Φ *ᵥ v = 0 := by
    by_cases h0 : Φ 0 j₀ = 0
    · refine ⟨Pi.single j₀ (1 : ℝ),
        fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h j₀), ?_⟩
      ext i; rw [Subsingleton.elim i 0]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, h0]
    · let v : Fin k → ℝ := Pi.single j₀ (Φ 0 j₁) - Pi.single j₁ (Φ 0 j₀)
      have hv1 : v j₁ = -Φ 0 j₀ := by simp [v, Pi.single_eq_of_ne hj_ne.symm]
      refine ⟨v, fun h ↦ h0 (neg_eq_zero.mp (hv1.symm.trans (congrFun h j₁))), ?_⟩
      ext i; rw [Subsingleton.elim i 0]
      simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, mul_sub,
        Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
  have hgram0 : (Φᵀ * Φ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hΦv, Matrix.mulVec_zero]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hgram0⟩)

private lemma minus_sign_at_one {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (p : ℕ)
    (hexp_gt : Real.log 2 < d₂ * (d₁ * Real.sqrt (1 + p + 1 : ℕ)) ^ 2) :
    ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
      (d₁ * Real.sqrt (1 + p + 1 : ℕ) - Real.sqrt ((1 / d₂) * Real.log (2 / ν))) ^ 2 = 0 ∧
      (alg2SampleMeasure witnessMu0 p 1).real
        {ω | IsUnit ((designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
          designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} = 0 ∧
      (alg2SampleMeasure witnessMu0 p 1).real
        {ω | IsUnit ((designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
          designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} < 1 - ν := by
  let E : ℝ := d₂ * (d₁ * Real.sqrt (1 + p + 1 : ℕ)) ^ 2
  let ν : ℝ := 2 * Real.exp (-E)
  have hν_pos : 0 < ν := by positivity
  have hν_lt : ν < 1 := by
    have h1 : Real.exp (-E) < 2⁻¹ := by
      calc Real.exp (-E) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        _ = 2⁻¹ := by rw [Real.exp_neg, Real.exp_log zero_lt_two]
    calc ν = 2 * Real.exp (-E) := rfl
      _ < 2 * 2⁻¹ := mul_lt_mul_of_pos_left h1 zero_lt_two
      _ = 1 := by norm_num
  have hlog : (1 / d₂) * Real.log (2 / ν) = (d₁ * Real.sqrt (1 + p + 1 : ℕ)) ^ 2 := by
    have hdiv : 2 / ν = Real.exp E := by
      simp only [ν]; rw [Real.exp_neg]; field_simp
    rw [hdiv, Real.log_exp, one_div, inv_mul_cancel_left₀ hd₂.ne']
  have hthresh : (d₁ * Real.sqrt (1 + p + 1 : ℕ) -
      Real.sqrt ((1 / d₂) * Real.log (2 / ν))) ^ 2 = 0 := by
    rw [hlog, Real.sqrt_sq (by positivity), sub_self, zero_pow two_ne_zero]
  have hemp : {ω : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin p) |
      IsUnit ((designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
        designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
      not_isUnit_gram_fin1 (by omega : 2 ≤ 1 + p + 1) _ hω
  have hprob0 : (alg2SampleMeasure witnessMu0 p 1).real
      {ω | IsUnit ((designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
        designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} = 0 := by
    rw [hemp, measureReal_empty]
  exact ⟨ν, ⟨hν_pos, hν_lt⟩, hthresh, hprob0, by linarith⟩

/-- Genuine-carrier counterexample refuting the minus-sign sample-complexity threshold
`N₀ = (d₁ √(n + p + d) - √((1 / d₂) log(2 / ν)))^2`: on a nonlinear system `(n = 1, d = 1)`
satisfying `FeatureAssump` and `InitDistrAssump` under `alg2SampleMeasure`, both for any candidate
constants `d₁, d₂ > 0` (choosing `p ≥ 1`) and for fixed `p = 1` with `(prop41D1, prop41D2)`, taking
`N = 1` gives `N ≥ N₀ = 0` for a valid `ν ∈ (0, 1)` while `Φ_Nᵀ Φ_N` is deterministically singular
with probability `0 < 1 - ν`. -/
theorem prop_inv_design_minus_sign_counterexample :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (ℓ ℓ' : ℝ)
      (μ₀ : Measure (EuclideanSpace ℝ (Fin 1))) (D₀ σ_x : ℝ),
      FeatureAssump φ ℓ ℓ' ∧ InitDistrAssump μ₀ φ D₀ σ_x ∧
      (∀ {d₁ d₂ : ℝ}, 0 < d₁ → 0 < d₂ →
        ∃ (p : ℕ) (ν : ℝ), 1 ≤ p ∧ ν ∈ Set.Ioo (0 : ℝ) 1 ∧
          (d₁ * Real.sqrt (1 + p + 1 : ℕ) - Real.sqrt ((1 / d₂) * Real.log (2 / ν))) ^ 2 ≤
            (1 : ℕ) ∧
          (alg2SampleMeasure μ₀ p 1).real
            {ω | IsUnit ((designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
              designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} = 0 ∧
          (alg2SampleMeasure μ₀ p 1).real
            {ω | IsUnit ((designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
              designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} < 1 - ν) ∧
      (∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        (prop41D1 ℓ D₀ σ_x * Real.sqrt (1 + 1 + 1 : ℕ) -
          Real.sqrt ((1 / prop41D2 ℓ D₀ σ_x) * Real.log (2 / ν))) ^ 2 = 0 ∧
        (alg2SampleMeasure μ₀ 1 1).real
          {ω | IsUnit ((designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
            designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} = 0 ∧
        (alg2SampleMeasure μ₀ 1 1).real
          {ω | IsUnit ((designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
            designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} < 1 - ν) := by
  obtain ⟨hfeat, hinit⟩ := witnessPhi_assump
  refine ⟨witnessPhi, 1, 1, witnessMu0, 1, witnessSigmaX, hfeat, hinit, ?_, ?_⟩
  · intro d₁ d₂ hd₁ hd₂
    have hpos_prod : 0 < d₂ * d₁ ^ 2 := mul_pos hd₂ (sq_pos_of_pos hd₁)
    obtain ⟨p, hp_gt⟩ := exists_nat_gt (Real.log 2 / (d₂ * d₁ ^ 2) + 1)
    have hp1 : 1 ≤ p := by
      have hnn : 0 ≤ Real.log 2 / (d₂ * d₁ ^ 2) :=
        div_nonneg (Real.log_nonneg one_le_two) hpos_prod.le
      have hgt1 : (1 : ℝ) < p := by linarith
      exact_mod_cast hgt1.le
    have hexp_gt : Real.log 2 < d₂ * (d₁ * Real.sqrt (1 + p + 1 : ℕ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hdiv_lt : Real.log 2 / (d₂ * d₁ ^ 2) < (p : ℝ) := by linarith
      have hlt : Real.log 2 < (p : ℝ) * (d₂ * d₁ ^ 2) := (div_lt_iff₀ hpos_prod).mp hdiv_lt
      have hp_le : (p : ℝ) ≤ (1 + p + 1 : ℕ) := by exact_mod_cast (by omega : p ≤ 1 + p + 1)
      nlinarith
    obtain ⟨ν, hν, hth, hp0, hplt⟩ := minus_sign_at_one hd₁ hd₂ p hexp_gt
    exact ⟨p, ν, hp1, hν, by rw [hth]; norm_num, hp0, hplt⟩
  · have hd₁ : 0 < prop41D1 1 1 witnessSigmaX := prop41D1_pos _ _ _
    have hd₂ : 0 < prop41D2 1 1 witnessSigmaX := prop41D2_pos _ _ _
    have hd₂_d₁ : prop41D2 1 1 witnessSigmaX * prop41D1 1 1 witnessSigmaX ^ 2 = 1 := by
      rw [prop41D2_def, prop41D1_def, vershyninD2_def, inv_pow]
      exact inv_mul_cancel₀ (sq_pos_of_pos (vershyninD1_pos _)).ne'
    have hlog2_le : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp 1])
    have hexp_gt : Real.log 2 <
        prop41D2 1 1 witnessSigmaX *
          (prop41D1 1 1 witnessSigmaX * Real.sqrt (1 + 1 + 1 : ℕ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc, hd₂_d₁, one_mul]
      norm_num at hlog2_le ⊢
      linarith
    exact minus_sign_at_one hd₁ hd₂ 1 hexp_gt

/-- Genuine-carrier counterexample refuting any `ν`-independent sample-complexity threshold
`N ≥ N₀(n, p, d)`: on `(n = 1, p = 1, d = 1)` under `alg2SampleMeasure`, for every `N : ℕ`, all `N`
exploration controls equal `0` with probability at least `(1 / 2)^N`, forcing `Φ_Nᵀ Φ_N` to be
singular with probability at least `(1 / 2)^N` and violating `1 - ν` at `ν = (1 / 2)^(N + 1)`. -/
theorem prop_inv_design_nu_indep_counterexample :
    ∃ (φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (ℓ ℓ' : ℝ)
      (μ₀ : Measure (EuclideanSpace ℝ (Fin 1))) (D₀ σ_x : ℝ),
      FeatureAssump φ ℓ ℓ' ∧ InitDistrAssump μ₀ φ D₀ σ_x ∧
      ∀ N : ℕ, ∃ ν ∈ Set.Ioo (0 : ℝ) 1,
        (alg2SampleMeasure μ₀ 1 N).real
          {ω | IsUnit ((designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
            designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} ≤ 1 - (1 / 2 : ℝ) ^ N ∧
        (alg2SampleMeasure μ₀ 1 N).real
          {ω | IsUnit ((designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
            designMat φ (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} < 1 - ν := by
  obtain ⟨hfeat, hinit⟩ := witnessPhi_assump
  have _ : IsProbabilityMeasure witnessMu0 := (initDistrAssump_iff.mp hinit).1
  refine ⟨witnessPhi, 1, 1, witnessMu0, 1, witnessSigmaX, hfeat, hinit, fun N ↦ ?_⟩
  let P := alg2SampleMeasure witnessMu0 1 N
  have _ : IsProbabilityMeasure P := by
    rw [show P = _ from alg2SampleMeasure_def _ _ _]; infer_instance
  let Z : Set (Fin N → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    Set.pi Set.univ fun _ : Fin N ↦ Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 1)))
  have hZ_meas : MeasurableSet Z :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ.prod (measurableSet_singleton 0)
  have hctrl0 : ((2 : ℝ≥0∞)⁻¹) ≤ alg2ControlLaw 1 {0} := by
    rw [alg2ControlLaw_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' 0 (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
    simp only [smul_eq_mul, mul_one]
    exact le_add_self
  have hPZ_ge : ((2 : ℝ≥0∞)⁻¹) ^ N ≤ P Z := by
    rw [show P = _ from alg2SampleMeasure_def _ _ _, Measure.pi_pi]
    simp only [Measure.prod_prod, measure_univ, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pow_le_pow_left' hctrl0 N
  have hPreal_Z : (1 / 2 : ℝ) ^ N ≤ P.real Z := by
    have hle := ENNReal.toReal_mono (measure_ne_top P Z) hPZ_ge
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv] at hle
    norm_num at hle
    exact hle
  have hdisj : {ω | IsUnit ((designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))ᵀ *
      designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} ⊆ Zᶜ := by
    intro ω hU hZ
    let Φ := designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
    let k₁ := regIdxEquiv 1 1 1 (Sum.inl (Sum.inr 0))
    let v : Fin (1 + 1 + 1) → ℝ := Pi.single k₁ (1 : ℝ)
    have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h k₁)
    have hΦv : Φ *ᵥ v = 0 := by
      ext i
      have hu0 : (ω i).2 = 0 := (hZ i (Set.mem_univ i)).2
      simp only [Φ, v, Matrix.mulVec, dotProduct, designMat_apply, hu0, Pi.single_apply, k₁,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [regFeature_control, PiLp.zero_apply, Pi.zero_apply]
    have hgram0 : (Φᵀ * Φ) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hΦv, Matrix.mulVec_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hgram0⟩)
  have hprob_le : P.real {ω | IsUnit ((designMat witnessPhi (fun i ↦ (ω i).1)
      (fun i ↦ (ω i).2))ᵀ * designMat witnessPhi (fun i ↦ (ω i).1) (fun i ↦ (ω i).2))} ≤
      1 - (1 / 2 : ℝ) ^ N := by
    have h1 := measureReal_mono (μ := P) hdisj
    rw [measureReal_compl hZ_meas, probReal_univ] at h1
    linarith
  let ν : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have hν_pos : 0 < ν := by positivity
  have hν_lt : ν < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
  have hν_strict : ν < (1 / 2 : ℝ) ^ N := by
    simp only [ν, pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) N]
  exact ⟨ν, ⟨hν_pos, hν_lt⟩, hprob_le, by linarith⟩

end Papers.arxiv_2303_08431

end
end
