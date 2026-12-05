module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09207.AsymptoticNormalityHelpers

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Integration

/-!
# Cross-Fitted Average Partial Effect Estimator and Uniform Asymptotic Normality

Formalization of Theorem 2 for the cross-fitted doubly-robust average
partial effect estimator (`crossFittedApe`, `\eqref{eqn:est}`) and plug-in covariance estimator
(`crossFittedCov`, `\eqref{eq:Sigma_est}`) from Harvey Klyne and Rajen D. Shah, *Average partial
effect estimation using double machine learning* (`main_aos.tex`,
Section 2.1 and Appendix A).

## Main declarations

- `ape_clt_uniform`: Theorem 2, proving uniform orthant standard-normal
  convergence with `(Sigma_P)⁻¹/²`, `hatSigma - Sigma_P = o_𝒫(1)`, high-probability positive
  definiteness of `hatSigma`, and Studentized uniform orthant convergence with `(hatSigma)⁻¹/²`.
- `ape_clt_uniform_of_crossFit`: specialization to canonical out-of-fold datasets
  `D^{(n,k)} = {(Y_i, X_i, Z_i) : i ∈ {0,...,n-1} \ I^{(n,k)}}`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MatrixOrder MeasureTheory NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology

/-! ### 1. Theorem 2: Uniform Asymptotic Normality -/

section UniformCLTTheorem

private lemma ape_clt_oracle_cov {Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒵] {μ : Measure Ω} {obs₀ : Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs₀ : Measurable obs₀)
    {ψ ψ_m : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι}
    (hψm_meas : Measurable ψ_m) (hψm_ae : ψ =ᵐ[μ.map obs₀] ψ_m)
    (hψ_coord_lp : ∀ j : ι, MemLp (fun yxz ↦ ψ yxz j) 2 (μ.map obs₀))
    (hSigma_posDef : (apeEfficiencyCov (μ.map obs₀) ψ).PosDef) (a b : ι) :
    ∫ ω, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov (μ.map obs₀) ψ))⁻¹ (ψ_m (obs₀ ω))) a *
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov (μ.map obs₀) ψ))⁻¹ (ψ_m (obs₀ ω))) b ∂μ =
      (1 : Matrix ι ι ℝ) a b := by
  let P_obs := μ.map obs₀
  let Sigma_P := apeEfficiencyCov P_obs ψ
  let A := (CFC.sqrt Sigma_P)⁻¹
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A
  let e_a : EuclideanSpace ℝ ι := EuclideanSpace.single a 1
  let e_b : EuclideanSpace ℝ ι := EuclideanSpace.single b 1
  let u_a : EuclideanSpace ℝ ι := T e_a
  let u_b : EuclideanSpace ℝ ι := T e_b
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp (inv_cfc_sqrt_isHermitian _)
  have hT_coord (v : EuclideanSpace ℝ ι) (c : ι) :
      T v c = ∑ l : ι, (T (EuclideanSpace.single c 1)) l * v l := by
    have hc : T v c = ⟪EuclideanSpace.single c (1 : ℝ), T v⟫ := by
      simp [EuclideanSpace.inner_single_left]
    have hadj : ⟪EuclideanSpace.single c (1 : ℝ), T v⟫ =
        ⟪T (EuclideanSpace.single c (1 : ℝ)), v⟫ := by
      rw [show T = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A from rfl,
        ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
        Matrix.conjTranspose_eq_transpose_of_trivial, hA_symm.eq]
    rw [hc, hadj, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]
  have heq_map : ∫ ω, (T (ψ_m (obs₀ ω)) a) * (T (ψ_m (obs₀ ω)) b) ∂μ =
      ∫ yxz, (T (ψ yxz) a) * (T (ψ yxz) b) ∂P_obs := by
    have hm_ab : Measurable (fun yxz ↦ (T (ψ_m yxz) a) * (T (ψ_m yxz) b)) :=
      ((((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp T.continuous).mul
        (((continuous_apply b).comp (PiLp.continuous_ofLp 2 _)).comp T.continuous)).measurable.comp
        hψm_meas
    rw [← integral_map hobs₀.aemeasurable hm_ab.aestronglyMeasurable]
    exact integral_congr_ae (hψm_ae.mono fun _ hyxz ↦ by simp [hyxz])
  change ∫ ω, (T (ψ_m (obs₀ ω)) a) * (T (ψ_m (obs₀ ω)) b) ∂μ = _
  rw [heq_map]
  have hint_lm (l m : ι) :
      Integrable (fun yxz ↦ u_a l * (u_b m * (ψ yxz l * ψ yxz m))) P_obs :=
    ((((hψ_coord_lp l).integrable_mul (hψ_coord_lp m)).const_mul (u_b m)).const_mul (u_a l))
  have hrew : ∫ yxz, (T (ψ yxz) a) * (T (ψ yxz) b) ∂P_obs =
      ∫ yxz, ∑ l : ι, ∑ m : ι, u_a l * (u_b m * (ψ yxz l * ψ yxz m)) ∂P_obs := by
    refine integral_congr_ae (.of_forall fun yxz ↦ ?_)
    dsimp only
    rw [hT_coord (ψ yxz) a, hT_coord (ψ yxz) b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change u_a l * ψ yxz l * (u_b m * ψ yxz m) = _
    ring
  rw [hrew, integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ hint_lm l m]
  have hsum_lm :
      ∑ l : ι, ∫ yxz, (∑ m : ι, u_a l * (u_b m * (ψ yxz l * ψ yxz m))) ∂P_obs =
        ∑ l : ι, ∑ m : ι, u_a l * u_b m * Sigma_P l m := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_lm l m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, ← apeEfficiencyCov_apply P_obs ψ l m]
    change u_a l * (u_b m * Sigma_P l m) = _
    ring
  rw [hsum_lm]
  have hinner_Sigma : ∑ l : ι, ∑ m : ι, u_a l * u_b m * Sigma_P l m =
      ⟪u_a, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P u_b⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change ∑ m : ι, u_a l * u_b m * Sigma_P l m = (∑ m : ι, Sigma_P l m * u_b m) * u_a l
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hinner_Sigma]
  have hadj_a : ⟪T e_a, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P (T e_b)⟫ =
      ⟪e_a, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A * Sigma_P * A) e_b⟫ := by
    have hSA : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P (T e_b) =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Sigma_P * A) e_b := by
      dsimp only [T]
      change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P *
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) e_b = _
      rw [← map_mul]
    rw [hSA]
    dsimp only [T]
    change ⟪A.toEuclideanLin e_a, (Sigma_P * A).toEuclideanLin e_b⟫ =
      ⟪e_a, (A * Sigma_P * A).toEuclideanLin e_b⟫
    have h1 : ⟪A.toEuclideanLin e_a, (Sigma_P * A).toEuclideanLin e_b⟫ =
        (A.toEuclideanLin e_a).ofLp ⬝ᵥ ((Sigma_P * A).toEuclideanLin e_b).ofLp := by
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have h2 : ⟪e_a, (A * Sigma_P * A).toEuclideanLin e_b⟫ =
        e_a.ofLp ⬝ᵥ ((A * Sigma_P * A).toEuclideanLin e_b).ofLp := by
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [h1, h2]
    simp only [Matrix.toLpLin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      Matrix.mul_assoc]
    rw [hA_symm.eq]
  rw [hadj_a, inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt hSigma_posDef, map_one, one_apply_eq_self]
  dsimp only [e_a, e_b]
  rw [EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply, star_one, one_mul, EuclideanSpace.single]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Matrix.one_apply_ne]

private lemma ape_clt_sqrt_op_bound {ι 𝒵 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒵]
    {μ : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} [IsProbabilityMeasure μ]
    {ψ : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι}
    {c₂ η : ℝ} (hc₂ : 0 < c₂) (hη : 0 < η)
    (hψ_coord_lp : ∀ j : ι, MemLp (fun yxz ↦ ψ yxz j) 2 μ)
    (hmom_int : Integrable (fun yxz ↦ ‖ψ yxz‖ ^ (2 + η)) μ)
    (hmom_le : ∫ yxz, ‖ψ yxz‖ ^ (2 + η) ∂μ ≤ c₂)
    (hSigma_posDef : (apeEfficiencyCov μ ψ).PosDef) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (apeEfficiencyCov μ ψ))‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (1 + c₂)) := by
  let Sigma_P := apeEfficiencyCov μ ψ
  have hSigma_entry_le (l m : ι) : |Sigma_P l m| ≤ 1 + c₂ := by
    have hint_lm : Integrable (fun yxz ↦ ψ yxz l * ψ yxz m) μ :=
      (hψ_coord_lp l).integrable_mul (hψ_coord_lp m)
    have hsq_le (yxz : ℝ × EuclideanSpace ℝ ι × 𝒵) :
        |ψ yxz l * ψ yxz m| ≤ 1 + ‖ψ yxz‖ ^ (2 + η) := by
      have hl : |ψ yxz l| ≤ ‖ψ yxz‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ yxz) l
      have hm : |ψ yxz m| ≤ ‖ψ yxz‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ yxz) m
      have hsq : |ψ yxz l * ψ yxz m| ≤ ‖ψ yxz‖ ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hl hm (abs_nonneg _) (norm_nonneg _)
      rcases le_or_gt ‖ψ yxz‖ 1 with hle1 | hgt1
      · have : ‖ψ yxz‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ yxz)]
        linarith [Real.rpow_nonneg (norm_nonneg (ψ yxz)) (2 + η)]
      · have : ‖ψ yxz‖ ^ 2 ≤ ‖ψ yxz‖ ^ (2 + η) := by
          rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
        linarith
    calc |Sigma_P l m|
        = |∫ yxz, ψ yxz l * ψ yxz m ∂μ| := by
            dsimp only [Sigma_P]; rw [apeEfficiencyCov_apply]
      _ ≤ ∫ yxz, |ψ yxz l * ψ yxz m| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ yxz, (1 + ‖ψ yxz‖ ^ (2 + η)) ∂μ :=
          integral_mono hint_lm.abs ((integrable_const 1).add hmom_int) hsq_le
      _ = 1 + ∫ yxz, ‖ψ yxz‖ ^ (2 + η) ∂μ := by
          rw [integral_add (integrable_const 1) hmom_int, integral_const, probReal_univ,
            smul_eq_mul, mul_one]
      _ ≤ 1 + c₂ := add_le_add le_rfl hmom_le
  have hSigma_op_le := opNorm_toEuclideanCLM_le_of_entry_le (by positivity) hSigma_entry_le
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt Sigma_P) x‖ ^ 2 ≤
      ((Fintype.card ι : ℝ) * (1 + c₂)) * ‖x‖ ^ 2 := by
    have hinner : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt Sigma_P) x‖ ^ 2 =
        ⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P x⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt Sigma_P) x,
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt Sigma_P) x⟫ =
          ⟪x, (CFC.sqrt Sigma_P * CFC.sqrt Sigma_P).toEuclideanLin x⟫ := by
        have hmul := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin Sigma_P (1 : Matrix ι ι ℝ) x
        simp only [Matrix.mul_one] at hmul
        simpa using hmul
      rw [h1, CFC.sqrt_mul_sqrt_self Sigma_P hSigma_posDef.posSemidef.nonneg]; rfl
    have hcs : ⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P x⟫ ≤
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P‖ * ‖x‖ ^ 2 :=
      (real_inner_le_norm _ _).trans <| by
        have hle := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) Sigma_P).le_opNorm x
        nlinarith [norm_nonneg x]
    rw [hinner]
    exact hcs.trans (mul_le_mul_of_nonneg_right hSigma_op_le (sq_nonneg _))
  rw [show (Fintype.card ι : ℝ) * (1 + c₂) * ‖x‖ ^ 2 =
      (Real.sqrt ((Fintype.card ι : ℝ) * (1 + c₂)) * ‖x‖) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by positivity)]] at hsq
  exact le_of_sq_le_sq hsq (by positivity)

private lemma ape_clt_oracle_clt_of_influence {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace 𝒵]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    (ψ_P : κ → ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι)
    {c₁ c₂ η : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hψ_aem : ∀ p, AEMeasurable (ψ_P p) ((P p).map (obs p 0)))
    (hψ_mean : ∀ p, ∫ yxz, ψ_P p yxz ∂((P p).map (obs p 0)) = 0)
    (hSigma_lo : ∀ p (x : EuclideanSpace ℝ ι), c₁ * ‖x‖ ^ 2 ≤
      ⟪x, (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)).toEuclideanLin x⟫)
    (hmom_int : ∀ p, Integrable (fun yxz ↦ ‖ψ_P p yxz‖ ^ (2 + η)) ((P p).map (obs p 0)))
    (hmom_le : ∀ p, ∫ yxz, ‖ψ_P p yxz‖ ^ (2 + η) ∂((P p).map (obs p 0)) ≤ c₂) :
    (∀ p, (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)).PosDef) ∧
    (∀ p, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)))⁻¹‖ ≤ (Real.sqrt c₁)⁻¹) ∧
    (∀ p, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)))‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (1 + c₂))) ∧
    TendstoUniformStdNormalCdf P (fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)))⁻¹
        ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω))) ∧
    IsBigOUniform P (fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)))⁻¹
        ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω))) := by
  classical
  have hPobs_prob (p : κ) : IsProbabilityMeasure ((P p).map (obs p 0)) :=
    ⟨by rw [Measure.map_apply (hobs_meas p 0) .univ, Set.preimage_univ, measure_univ]⟩
  have hψ_lp (p : κ) : MemLp (ψ_P p) 2 ((P p).map (obs p 0)) :=
    memLp_two_of_integrable_norm_rpow hη (hψ_aem p).aestronglyMeasurable (hmom_int p)
  have hψ_int (p : κ) : Integrable (ψ_P p) ((P p).map (obs p 0)) := (hψ_lp p).integrable one_le_two
  have hψ_coord_lp (p : κ) (j : ι) : MemLp (fun yxz ↦ ψ_P p yxz j) 2 ((P p).map (obs p 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hψ_lp p)).ae_eq (.of_forall fun _ ↦ rfl)
  have hSigma_posDef (p : κ) : (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_apeEfficiencyCov _ _)) fun v hv ↦ ?_
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hx0 : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hpos : 0 < ⟪x, (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)).toEuclideanLin x⟫ :=
      (mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr hx0))).trans_le (hSigma_lo p x)
    have hdot : v ⬝ᵥ apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p) *ᵥ v =
        ⟪x, (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)).toEuclideanLin x⟫ := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [x, Matrix.toLpLin_apply, mul_comm]
    simpa only [star_trivial, hdot] using hpos
  have hinv_norm (p : κ) :
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)))⁻¹‖ ≤ (Real.sqrt c₁)⁻¹ :=
    opNorm_inv_cfc_sqrt_le (hSigma_posDef p) hc₁ (hSigma_lo p)
  have hsqrt_op_le (p : κ) :
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)))‖ ≤
        Real.sqrt ((Fintype.card ι : ℝ) * (1 + c₂)) :=
    ape_clt_sqrt_op_bound hc₂ hη (hψ_coord_lp p) (hmom_int p) (hmom_le p) (hSigma_posDef p)
  let T (p : κ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0)) (ψ_P p)))⁻¹
  let ψ_m (p : κ) : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι := (hψ_aem p).mk (ψ_P p)
  have hψm_meas (p : κ) : Measurable (ψ_m p) := (hψ_aem p).measurable_mk
  have hψm_ae (p : κ) : ψ_P p =ᵐ[(P p).map (obs p 0)] ψ_m p := (hψ_aem p).ae_eq_mk
  let ζ_m (p : κ) (i : ℕ) (ω : Ω) : EuclideanSpace ℝ ι := T p (ψ_m p (obs p i ω))
  have hζm_indep (p : κ) : iIndepFun (ζ_m p) (P p) :=
    (hobs_indep p).comp (fun _ ↦ (T p) ∘ (ψ_m p))
      (fun _ ↦ (T p).continuous.measurable.comp (hψm_meas p))
  have hζm_ident (p : κ) (i : ℕ) : IdentDistrib (ζ_m p i) (ζ_m p 0) (P p) (P p) :=
    (hobs_ident p i).comp ((T p).continuous.measurable.comp (hψm_meas p))
  have hζm_ae0 (p : κ) : ζ_m p 0 =ᵐ[P p] fun ω ↦ T p (ψ_P p (obs p 0 ω)) :=
    (ae_of_ae_map (hobs_meas p 0).aemeasurable (hψm_ae p)).mono fun _ hω ↦ congrArg (T p) hω.symm
  have hζm_mean (p : κ) : ∫ ω, ζ_m p 0 ω ∂P p = 0 := by
    have heq_int : ∫ ω, ζ_m p 0 ω ∂P p = ∫ yxz, T p (ψ_P p yxz) ∂((P p).map (obs p 0)) := by
      have hmap_eq : ∫ yxz, T p (ψ_m p yxz) ∂((P p).map (obs p 0)) =
          ∫ ω, T p (ψ_m p (obs p 0 ω)) ∂P p :=
        integral_map (hobs_meas p 0).aemeasurable
          (f := fun yxz ↦ T p (ψ_m p yxz))
          ((T p).continuous.measurable.comp (hψm_meas p)).aestronglyMeasurable
      rw [show ∫ ω, ζ_m p 0 ω ∂P p = ∫ ω, T p (ψ_m p (obs p 0 ω)) ∂P p from rfl, ← hmap_eq]
      exact integral_congr_ae ((hψm_ae p).mono fun _ hyxz ↦ congrArg (T p) hyxz.symm)
    rw [heq_int, ContinuousLinearMap.integral_comp_comm (T p) (hψ_int p), hψ_mean p, map_zero]
  have hζm_cov (p : κ) (a b : ι) :
      ∫ ω, ζ_m p 0 ω a * ζ_m p 0 ω b ∂P p = (1 : Matrix ι ι ℝ) a b :=
    ape_clt_oracle_cov (hobs_meas p 0) (hψm_meas p) (hψm_ae p) (hψ_coord_lp p) (hSigma_posDef p) a b
  let c_ζ : ℝ := ((Real.sqrt c₁)⁻¹) ^ (2 + η) * c₂ + 1
  have hcζ_pos : 0 < c_ζ := by positivity
  have hmom_obs (p : κ) : Integrable (fun ω ↦ ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η)) (P p) :=
    (integrable_map_measure
      ((continuous_norm.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable.comp_aemeasurable
        (hψ_aem p)).aestronglyMeasurable (hobs_meas p 0).aemeasurable).mp (hmom_int p)
  have hζ_pt (p : κ) (ω : Ω) :
      ‖T p (ψ_P p (obs p 0 ω))‖ ^ (2 + η) ≤
        ((Real.sqrt c₁)⁻¹) ^ (2 + η) * ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) := by
    have h1 : ‖T p (ψ_P p (obs p 0 ω))‖ ≤ (Real.sqrt c₁)⁻¹ * ‖ψ_P p (obs p 0 ω)‖ :=
      ((T p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hinv_norm p) (norm_nonneg _))
    calc ‖T p (ψ_P p (obs p 0 ω))‖ ^ (2 + η)
        ≤ ((Real.sqrt c₁)⁻¹ * ‖ψ_P p (obs p 0 ω)‖) ^ (2 + η) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
      _ = ((Real.sqrt c₁)⁻¹) ^ (2 + η) * ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) :=
          Real.mul_rpow (by positivity) (norm_nonneg _)
  have hζm_mom_int (p : κ) : Integrable (fun ω ↦ ‖ζ_m p 0 ω‖ ^ (2 + η)) (P p) := by
    refine ((hmom_obs p).const_mul (((Real.sqrt c₁)⁻¹) ^ (2 + η))).mono' ?_ ?_
    · exact ((continuous_norm.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable.comp
        ((T p).continuous.measurable.comp ((hψm_meas p).comp (hobs_meas p 0)))).aestronglyMeasurable
    · filter_upwards [hζm_ae0 p] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hω]
      exact hζ_pt p ω
  have hζm_mom_le (p : κ) : ∫ ω, ‖ζ_m p 0 ω‖ ^ (2 + η) ∂P p ≤ c_ζ := by
    calc ∫ ω, ‖ζ_m p 0 ω‖ ^ (2 + η) ∂P p
        ≤ ∫ ω, ((Real.sqrt c₁)⁻¹) ^ (2 + η) * ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) ∂P p := by
          refine integral_mono_ae (hζm_mom_int p) ((hmom_obs p).const_mul _) ?_
          filter_upwards [hζm_ae0 p] with ω hω
          rw [hω]; exact hζ_pt p ω
      _ = ((Real.sqrt c₁)⁻¹) ^ (2 + η) * ∫ yxz, ‖ψ_P p yxz‖ ^ (2 + η) ∂((P p).map (obs p 0)) := by
          rw [integral_const_mul]
          congr 1
          exact (integral_map (hobs_meas p 0).aemeasurable
            ((continuous_norm.rpow_const
              (fun _ ↦ Or.inr (by positivity))).measurable.comp_aemeasurable
              (hψ_aem p)).aestronglyMeasurable).symm
      _ ≤ ((Real.sqrt c₁)⁻¹) ^ (2 + η) * c₂ := mul_le_mul_of_nonneg_left (hmom_le p) (by positivity)
      _ ≤ c_ζ := le_add_of_nonneg_right zero_le_one
  let V_m : κ → ℕ → Ω → EuclideanSpace ℝ ι :=
    fun p n ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ζ_m p i ω
  have hVm_clt : TendstoUniformStdNormalCdf P V_m :=
    tendstoUniformStdNormalCdf_inv_sqrt_smul_sum hcζ_pos hη hζm_indep hζm_ident
      hζm_mean hζm_cov hζm_mom_int hζm_mom_le
  have hVm_meas (p : κ) (n : ℕ) : Measurable (V_m p n) := by
    have hsum : Measurable (fun ω ↦ ∑ i ∈ Finset.range n, ζ_m p i ω) :=
      Finset.measurable_sum (Finset.range n) fun i _ ↦
        (T p).continuous.measurable.comp ((hψm_meas p).comp (hobs_meas p i))
    exact hsum.const_smul (Real.sqrt (n : ℝ))⁻¹
  have hVm_ae_eq (p : κ) (n : ℕ) :
      V_m p n =ᵐ[P p] fun ω ↦
        T p ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω)) := by
    have h_i (i : ℕ) : ζ_m p i =ᵐ[P p] fun ω ↦ T p (ψ_P p (obs p i ω)) := by
      have hid := ae_of_ae_map (hobs_meas p i).aemeasurable
        (show ψ_P p =ᵐ[(P p).map (obs p i)] ψ_m p from by
          rw [(hobs_ident p i).map_eq]; exact hψm_ae p)
      exact hid.mono fun _ hω ↦ congrArg (T p) hω.symm
    have hfin : ∀ᵐ ω ∂P p, ∀ i ∈ Finset.range n, ζ_m p i ω = T p (ψ_P p (obs p i ω)) :=
      (ae_all_iff.mpr h_i).mono fun _ hω i _ ↦ hω i
    filter_upwards [hfin] with ω hω
    dsimp only [V_m]
    rw [Finset.sum_congr rfl hω, ← map_sum, ← map_smul]
  have hV_clt : TendstoUniformStdNormalCdf P (fun p n ω ↦
      T p ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω))) := by
    rw [tendstoUniformStdNormalCdf_iff]
    have hVm_clt' := (tendstoUniformStdNormalCdf_iff P V_m).mp hVm_clt
    intro ε hε
    obtain ⟨N, hN⟩ := hVm_clt' ε hε
    refine ⟨N, fun n hn p t ↦ ?_⟩
    have hcongr : (P p).real {ω | ∀ j,
          T p ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω)) j ≤ t j} =
        (P p).real {ω | ∀ j, V_m p n ω j ≤ t j} :=
      measureReal_congr ((hVm_ae_eq p n).mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
    rw [hcongr]
    exact hN n hn p t
  have hV_O : IsBigOUniform P (fun p n ω ↦
      T p ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω))) := by
    have hVm_O := (isBigOUniform_iff P V_m).mp
      (hVm_clt.isBigOUniform fun p n ↦ (hVm_meas p n).aemeasurable)
    rw [isBigOUniform_iff]
    intro ε hε
    obtain ⟨M, hM, N, hN⟩ := hVm_O ε hε
    refine ⟨M, hM, N, fun n hn p ↦ ?_⟩
    have hcongr : (P p).real {ω | M <
          ‖T p ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω))‖} =
        (P p).real {ω | M < ‖V_m p n ω‖} :=
      measureReal_congr ((hVm_ae_eq p n).mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
    rw [hcongr]
    exact hN n hn p
  exact ⟨hSigma_posDef, hinv_norm, hsqrt_op_le, hV_clt, hV_O⟩

private lemma ape_clt_oracle_part {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒵]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hY_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1)
      ((P p).map (obs p 0)))
    (hfP_ce : ∀ p, ((P p).map (obs p 0))[fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[(P p).map (obs p 0)]
      fun yxz ↦ f_P p yxz.2.1 yxz.2.2)
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    (hfP_diff : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_P p (coordUpdate x j t) z))
    (hgrad_int : ∀ p (j : ι), Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      condGrad (f_P p) yxz.2.1 yxz.2.2 j) ((P p).map (obs p 0)))
    {c₁ c₂ η : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hSigma_lo : ∀ p (x : EuclideanSpace ℝ ι), c₁ * ‖x‖ ^ 2 ≤
      ⟪x, (apeEfficiencyCov ((P p).map (obs p 0))
        (apeInfluence (f_P p) (condScore (p_P p))
          (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))).toEuclideanLin x⟫)
    (hmom_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η))
      ((P p).map (obs p 0)))
    (hmom_le : ∀ p, ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵,
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η)
      ∂((P p).map (obs p 0)) ≤ c₂) :
    (∀ p, (apeEfficiencyCov ((P p).map (obs p 0))
      (apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))).PosDef) ∧
    (∀ p, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0))
        (apeInfluence (f_P p) (condScore (p_P p))
          (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))))⁻¹‖ ≤ (Real.sqrt c₁)⁻¹) ∧
    (∀ p, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0))
        (apeInfluence (f_P p) (condScore (p_P p))
          (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))))‖ ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (1 + c₂))) ∧
    TendstoUniformStdNormalCdf P (fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0))
          (apeInfluence (f_P p) (condScore (p_P p))
            (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))))⁻¹
        ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
          apeInfluence (f_P p) (condScore (p_P p))
            (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) (obs p i ω))) ∧
    IsBigOUniform P (fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (CFC.sqrt (apeEfficiencyCov ((P p).map (obs p 0))
          (apeInfluence (f_P p) (condScore (p_P p))
            (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))))⁻¹
        ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n,
          apeInfluence (f_P p) (condScore (p_P p))
            (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) (obs p i ω))) := by
  have hPobs_prob (p : κ) : IsProbabilityMeasure ((P p).map (obs p 0)) :=
    ⟨by rw [Measure.map_apply (hobs_meas p 0) .univ, Set.preimage_univ, measure_univ]⟩
  have hψ_aem (p : κ) : AEMeasurable
      (apeInfluence (f_P p) (condScore (p_P p)) (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))
      ((P p).map (obs p 0)) :=
    aemeasurable_apeInfluence (hXZ p) (hp_aem p) (hfP_aem p) (hp_cond p) (hfP_diff p) _
  have hψ_int (p : κ) : Integrable
      (apeInfluence (f_P p) (condScore (p_P p)) (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))
      ((P p).map (obs p 0)) :=
    (memLp_two_of_integrable_norm_rpow hη (hψ_aem p).aestronglyMeasurable
      (hmom_int p)).integrable one_le_two
  have hψ_mean (p : κ) :
      ∫ yxz, apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz ∂((P p).map (obs p 0)) = 0 :=
    integral_apeInfluence_eq_zero (hY_int p) (hfP_ce p) (hXZ p) (hp_aem p) (hfP_aem p)
      (hp_cond p) (hgrad_int p) (hψ_int p)
  exact ape_clt_oracle_clt_of_influence hobs_meas hobs_indep hobs_ident
    (fun p ↦ apeInfluence (f_P p) (condScore (p_P p))
      (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))
    hc₁ hc₂ hη hψ_aem hψ_mean hSigma_lo hmom_int hmom_le

private lemma ape_clt_theta_decomp {Ω ι 𝒵 : Type*}
    {K : ℕ} {I : ℕ → Fin K → Finset ℕ}
    (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    (hI_disj : ∀ n, Pairwise fun k₁ k₂ ↦ Disjoint (I n k₁) (I n k₂))
    (obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵)
    (p_P f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ) (θ_P : EuclideanSpace ℝ ι)
    (fHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    Real.sqrt (n : ℝ) • (crossFittedApe K I obs fHat rhoHat n ω - θ_P) =
      (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, apeInfluence f_P (condScore p_P) θ_P (obs i ω) +
        ∑ k : Fin K, WithLp.toLp 2 fun j : ι ↦
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
            (condScore p_P (obs i ω).2.1 (obs i ω).2.2 j -
              rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j) *
            (f_P (obs i ω).2.1 (obs i ω).2.2 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2)) -
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
            (condGrad f_P (obs i ω).2.1 (obs i ω).2.2 j -
              condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 j +
              condScore p_P (obs i ω).2.1 (obs i ω).2.2 j *
                (f_P (obs i ω).2.1 (obs i ω).2.2 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2))) +
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
            (condScore p_P (obs i ω).2.1 (obs i ω).2.2 j -
              rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j) *
            ((obs i ω).1 - f_P (obs i ω).2.1 (obs i ω).2.2)) := by
  let ψ := apeInfluence f_P (condScore p_P) θ_P
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hcoef : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹
        = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = (Real.sqrt (n : ℝ))⁻¹ := by field_simp [hsqrt_ne]
  ext j
  have hsum_ψ : ∑ k : Fin K, ∑ i ∈ I n k, ψ (obs i ω) j = ∑ i ∈ Finset.range n, ψ (obs i ω) j := by
    rw [← Finset.sum_biUnion fun k₁ _ k₂ _ hk ↦ hI_disj n hk, hI_cover n]
  have hcard_sum : (∑ k : Fin K, ∑ _ ∈ I n k, (1 : ℝ)) = n := by
    rw [← Finset.sum_biUnion fun k₁ _ k₂ _ hk ↦ hI_disj n hk, hI_cover n, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  have hθ_card : θ_P j = (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ _ ∈ I n k, θ_P j := by
    calc θ_P j = (n : ℝ)⁻¹ * ((n : ℝ) * θ_P j) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ = (n : ℝ)⁻¹ * ((∑ k : Fin K, ∑ _ ∈ I n k, (1 : ℝ)) * θ_P j) := by rw [hcard_sum]
      _ = (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ _ ∈ I n k, θ_P j := by
          congr 1; simp_rw [Finset.sum_mul, one_mul]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [crossFittedApe_def, PiLp.smul_apply, smul_eq_mul]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hdiff_fold (k : Fin K) (i : ℕ) :
      (condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 j -
          ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) *
            rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j - θ_P j) - ψ (obs i ω) j =
      (condScore p_P (obs i ω).2.1 (obs i ω).2.2 j -
          rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j) *
        (f_P (obs i ω).2.1 (obs i ω).2.2 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) -
      (condGrad f_P (obs i ω).2.1 (obs i ω).2.2 j -
          condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 j +
          condScore p_P (obs i ω).2.1 (obs i ω).2.2 j *
            (f_P (obs i ω).2.1 (obs i ω).2.2 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2)) +
      (condScore p_P (obs i ω).2.1 (obs i ω).2.2 j -
          rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j) *
        ((obs i ω).1 - f_P (obs i ω).2.1 (obs i ω).2.2) := by
    simp only [ψ, apeInfluence_apply_coord]; ring
  have hsplit : (n : ℝ)⁻¹ * (∑ k : Fin K, ∑ i ∈ I n k,
        (condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 j -
          ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) *
            rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j)) - θ_P j =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (obs i ω) j +
        (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k,
          ((condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 j -
            ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) *
              rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j - θ_P j) - ψ (obs i ω) j) := by
    conv_lhs => rhs; rw [hθ_card]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsub_sum : ∑ k : Fin K, (∑ i ∈ I n k,
        (condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 j -
          ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) *
            rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j) -
        ∑ _ ∈ I n k, θ_P j) =
        ∑ k : Fin K, ∑ i ∈ I n k, (ψ (obs i ω) j +
          ((condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 j -
            ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) *
              rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 j - θ_P j) - ψ (obs i ω) j)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub_sum]
    simp_rw [Finset.sum_add_distrib]
    rw [hsum_ψ, mul_add]
  rw [hsplit, mul_add, ← mul_assoc, hcoef, ← mul_assoc, hcoef]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [hdiff_fold k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]

private lemma ape_clt_studentize {κ Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    {Sigma_P : κ → Matrix ι ι ℝ} {SigmaHat : κ → ℕ → Ω → Matrix ι ι ℝ}
    {Z : κ → ℕ → Ω → EuclideanSpace ℝ ι}
    (hSigma_posDef : ∀ p, (Sigma_P p).PosDef)
    (hSigma_lo : ∀ p (x : EuclideanSpace ℝ ι), c₁ * ‖x‖ ^ 2 ≤
      ⟪x, (Sigma_P p).toEuclideanLin x⟫)
    (hinv_norm : ∀ p,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹‖ ≤ (Real.sqrt c₁)⁻¹)
    (hSH_psd : ∀ p n ω, (SigmaHat p n ω).PosSemidef)
    (hSH_symm : ∀ p n ω, (SigmaHat p n ω).IsSymm)
    (hZ_aem : ∀ p n, AEMeasurable
      (fun ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹ (Z p n ω)) (P p))
    (hpart1 : TendstoUniformStdNormalCdf P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹ (Z p n ω)))
    (hpart2 : IsLittleOUniform P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (SigmaHat p n ω - Sigma_P p))) :
    (∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real {ω | ¬ (SigmaHat p n ω).PosDef} < δ) ∧
    TendstoUniformStdNormalCdf P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹
        (Z p n ω)) := by
  have hpart3 : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ,
      (P p).real {ω | ¬ (SigmaHat p n ω).PosDef} < δ := by
    intro δ hδ
    have hpart2' := (isLittleOUniform_iff P _).mp hpart2
    obtain ⟨N, hN⟩ := hpart2' (c₁ / 4) (by positivity) δ hδ
    refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
    intro ω hω
    change c₁ / 4 < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (SigmaHat p n ω - Sigma_P p)‖
    by_contra! hle
    exact hω (posDef_of_opNorm_sub_lt (hSH_symm p n ω) hc₁ (hSigma_lo p)
      (hle.trans_lt (by linarith)))
  have hpart4 : TendstoUniformStdNormalCdf P (fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹ (Z p n ω)) := by
    let V_clt (p : κ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹ (Z p n ω)
    let M (p : κ) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
      (CFC.sqrt (Sigma_P p))⁻¹ * CFC.sqrt (SigmaHat p n ω)
    have hM_o : IsLittleOUniform P (fun p n ω ↦
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω - 1)) := by
      have hdiff_sqrt : IsLittleOUniform P (fun p n ω ↦
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
            (CFC.sqrt (SigmaHat p n ω) - CFC.sqrt (Sigma_P p))) := by
        refine (((isLittleOUniform_norm_iff _).mpr hpart2).const_mul (Real.sqrt c₁)⁻¹).mono_norm
          fun p n ω ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))]
        exact opNorm_cfc_sqrt_sub_le (hSH_psd p n ω) (hSigma_posDef p) hc₁ (hSigma_lo p)
      refine (((isLittleOUniform_norm_iff _).mpr hdiff_sqrt).const_mul (Real.sqrt c₁)⁻¹).mono_norm
        fun p n ω ↦ ?_
      have hsub_eq : M p n ω - 1 =
          (CFC.sqrt (Sigma_P p))⁻¹ * (CFC.sqrt (SigmaHat p n ω) - CFC.sqrt (Sigma_P p)) := by
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
          ((hSigma_posDef p).isStrictlyPositive.isUnit_cfcSqrt (Sigma_P p))
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet]
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)),
        hsub_eq, map_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hinv_norm p) (norm_nonneg _))
    have hSlutsky := hpart1.inv_matrix_mul_of_isLittleOUniform hZ_aem hM_o
    have hW_diff : IsLittleOUniform P (fun p n ω ↦
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹ (Z p n ω) -
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ (V_clt p n ω)) := by
      refine isLittleOUniform_of_event_bound (E_set := fun p n ↦ {ω | (SigmaHat p n ω).PosDef})
        (Z := fun _ _ _ ↦ (0 : ℝ)) ?_ ⟨0, fun n _ p ω hω ↦ ?_⟩ (isLittleOUniform_zero P)
      · intro δ hδ
        obtain ⟨N, hN⟩ := hpart3 δ hδ
        exact ⟨N, fun n hn p ↦ by simpa only [Set.compl_def, Set.mem_ofPred_eq] using hN n hn p⟩
      · have hpos : (SigmaHat p n ω).PosDef := hω
        have hdetA : IsUnit (CFC.sqrt (Sigma_P p)).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp
            ((hSigma_posDef p).isStrictlyPositive.isUnit_cfcSqrt (Sigma_P p))
        have hdetB : IsUnit (CFC.sqrt (SigmaHat p n ω)).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp
            (hpos.isStrictlyPositive.isUnit_cfcSqrt (SigmaHat p n ω))
        have hM_rinv : M p n ω * ((CFC.sqrt (SigmaHat p n ω))⁻¹ * CFC.sqrt (Sigma_P p)) = 1 := by
          calc M p n ω * ((CFC.sqrt (SigmaHat p n ω))⁻¹ * CFC.sqrt (Sigma_P p))
              = (CFC.sqrt (Sigma_P p))⁻¹ *
                  (CFC.sqrt (SigmaHat p n ω) * (CFC.sqrt (SigmaHat p n ω))⁻¹) *
                  CFC.sqrt (Sigma_P p) := by
                dsimp only [M]; simp only [Matrix.mul_assoc]
            _ = (CFC.sqrt (Sigma_P p))⁻¹ * CFC.sqrt (Sigma_P p) := by
                rw [Matrix.mul_nonsing_inv _ hdetB, Matrix.mul_one]
            _ = 1 := Matrix.nonsing_inv_mul _ hdetA
        have hprod_eq : (M p n ω)⁻¹ * (CFC.sqrt (Sigma_P p))⁻¹ = (CFC.sqrt (SigmaHat p n ω))⁻¹ := by
          rw [Matrix.inv_eq_right_inv hM_rinv, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetA,
            Matrix.mul_one]
        have heq_vec : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ (V_clt p n ω) =
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹ (Z p n ω) := by
          dsimp only [V_clt]
          change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ *
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹) (Z p n ω) = _
          rw [← map_mul, hprod_eq]
        rw [heq_vec, sub_self, norm_zero, norm_zero]
    have hsum_eq : (fun p n ω ↦
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹ (Z p n ω)) =
        fun p n ω ↦
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ (V_clt p n ω) +
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹ (Z p n ω) -
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (M p n ω)⁻¹ (V_clt p n ω)) := by
      ext p n ω j; simp
    rw [hsum_eq]
    exact hSlutsky.add_isLittleOUniform hW_diff
  exact ⟨hpart3, hpart4⟩

/-- **Theorem 2 (`\label{thm:clt}`, Uniform Asymptotic Normality of Cross-Fitted APE)**:
under the uniform minimum eigenvalue bound `c₁ ≤ λ_min(Sigma_P)`, uniform `(2 + η)`-moment bound on
`ψ_P`, and foldwise cross-fitting nuisance rates `A_f = O_𝒫(1)`, `n A_f A_ρ = o_𝒫(1)`,
`E_f = o_𝒫(1)`, `E_ρ = o_𝒫(1)`:
1. `√n (Sigma_P)⁻¹/² (θHat - θ_P)` converges uniformly over `p ∈ κ` in orthant CDF to `Φ`;
2. `hatSigma - Sigma_P = o_𝒫(1)`;
3. `hatSigma` is positive definite with probability tending uniformly to `1`;
4. `√n (hatSigma)⁻¹/² (θHat - θ_P)` converges uniformly over `p ∈ κ` in orthant CDF to `Φ`. -/
theorem ape_clt_uniform {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ}
    (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    (hI_disj : ∀ n, Pairwise fun k₁ k₂ ↦ Disjoint (I n k₁) (I n k₂))
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hY_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1)
      ((P p).map (obs p 0)))
    (hξ_sq : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ((P p).map (obs p 0)))
    (hfP_ce : ∀ p, ((P p).map (obs p 0))[fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[(P p).map (obs p 0)]
      fun yxz ↦ f_P p yxz.2.1 yxz.2.2)
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    (hfP_diff : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_P p (coordUpdate x j t) z))
    (hgrad_int : ∀ p (j : ι), Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      condGrad (f_P p) yxz.2.1 yxz.2.2 j) ((P p).map (obs p 0)))
    {c₁ c₂ η : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hSigma_lo : ∀ p (x : EuclideanSpace ℝ ι), c₁ * ‖x‖ ^ 2 ≤
      ⟪x, (apeEfficiencyCov ((P p).map (obs p 0))
        (apeInfluence (f_P p) (condScore (p_P p))
          (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))).toEuclideanLin x⟫)
    (hmom_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η))
      ((P p).map (obs p 0)))
    (hmom_le : ∀ p, ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵,
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η)
      ∂((P p).map (obs p 0)) ≤ c₂)
    {Δ : κ → ℕ → Fin K → Type*} [∀ p n k, MeasurableSpace (Δ p n k)]
    {D : ∀ p n k, Ω → Δ p n k} (hD_meas : ∀ p n k, Measurable (D p n k))
    (hD_indep : ∀ p n k, IndepFun (D p n k) (fun ω (i : ↥(I n k)) ↦ obs p i.1 ω) (P p))
    (fHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (hfHat_aem : ∀ p n k, AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ fHatModel p n k p'.1 p'.2.1 p'.2.2)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hgrad_fHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condGrad (fHatModel p n k p'.1) p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hrhoHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hfHat_diff : ∀ p n k (j : ι), ∀ᵐ d ∂((P p).map (D p n k)), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι,
        Differentiable ℝ (fun t : ℝ ↦ fHatModel p n k d (coordUpdate x j t) z))
    (hA_f : ∀ k : Fin K, IsBigOUniformENNReal P
      (fun p n ω ↦ apeErrorA_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))))
    (hA_prod : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ (n : ℝ≥0∞) *
        apeErrorA_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω)) *
        apeErrorA_rho ((P p).map (obs p 0)) (condScore (p_P p))
          (rhoHatModel p n k (D p n k ω))))
    (hE_f : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))
        (condScore (p_P p))))
    (hE_ρ : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_rho ((P p).map (obs p 0)) (f_P p) (condScore (p_P p))
        (rhoHatModel p n k (D p n k ω)))) :
    let P_obs : κ → Measure (ℝ × EuclideanSpace ℝ ι × 𝒵) := fun p ↦ (P p).map (obs p 0)
    let θ_P : κ → EuclideanSpace ℝ ι := fun p ↦ avgPartialEffect (P_obs p) (f_P p)
    let ψ_P : κ → ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι :=
      fun p ↦ apeInfluence (f_P p) (condScore (p_P p)) (θ_P p)
    let Sigma_P : κ → Matrix ι ι ℝ := fun p ↦ apeEfficiencyCov (P_obs p) (ψ_P p)
    let θHat : κ → ℕ → Ω → EuclideanSpace ℝ ι := fun p ↦
      crossFittedApe K I (obs p) (fun n k ω ↦ fHatModel p n k (D p n k ω))
        (fun n k ω ↦ rhoHatModel p n k (D p n k ω))
    let SigmaHat : κ → ℕ → Ω → Matrix ι ι ℝ := fun p ↦
      crossFittedCov K I (obs p) (fun n k ω ↦ fHatModel p n k (D p n k ω))
        (fun n k ω ↦ rhoHatModel p n k (D p n k ω))
    TendstoUniformStdNormalCdf P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) ∧
    IsLittleOUniform P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (SigmaHat p n ω - Sigma_P p)) ∧
    (∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real {ω | ¬ (SigmaHat p n ω).PosDef} < δ) ∧
    TendstoUniformStdNormalCdf P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹
        (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) := by
  classical
  intro P_obs θ_P ψ_P Sigma_P θHat SigmaHat
  obtain ⟨hSigma_posDef, hinv_norm, hsqrt_op_le, hV_clt, hV_O⟩ :=
    ape_clt_oracle_part hobs_meas hobs_indep hobs_ident hY_int hfP_ce hXZ hp_aem hfP_aem hp_cond
      hfP_diff hgrad_int hc₁ hc₂ hη hSigma_lo hmom_int hmom_le
  let fHat (p : κ) (n : ℕ) (k : Fin K) (ω : Ω) := fHatModel p n k (D p n k ω)
  let rhoHat (p : κ) (n : ℕ) (k : Fin K) (ω : Ω) := rhoHatModel p n k (D p n k ω)
  let R_fold (p : κ) (n : ℕ) (k : Fin K) (ω : Ω) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun j : ι ↦
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
        (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
          rhoHat p n k ω (obs p i ω).2.1 (obs p i ω).2.2 j) *
        (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
          fHat p n k ω (obs p i ω).2.1 (obs p i ω).2.2)) -
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
        (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
          condGrad (fHat p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 j +
          condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j *
            (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
              fHat p n k ω (obs p i ω).2.1 (obs p i ω).2.2))) +
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ I n k,
        (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 j -
          rhoHat p n k ω (obs p i ω).2.1 (obs p i ω).2.2 j) *
        ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2))
  have hR_fold_o (k : Fin K) : IsLittleOUniform P (fun p n ω ↦ R_fold p n k ω) := by
    refine (isLittleOUniform_euclideanSpace_iff_coord _).mpr fun j ↦ ?_
    obtain ⟨ha, hbf, hbr⟩ := ape_clt_fold_remainder_isLittleO hI_cover hobs_meas hobs_indep
      hobs_ident hY_int hξ_sq hfP_ce hXZ hp_aem hfP_aem hp_cond hfP_diff hD_meas hD_indep
      fHatModel rhoHatModel hfHat_aem hgrad_fHat_aem hrhoHat_aem hfHat_diff k
      (hA_f k) (hA_prod k) (hE_f k) (hE_ρ k) j
    exact (ha.sub hbf).add hbr
  have hR_sum_o : IsLittleOUniform P (fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        (∑ k : Fin K, R_fold p n k ω)) := by
    have hsum : IsLittleOUniform P (fun p n ω ↦ ∑ k : Fin K, R_fold p n k ω) :=
      isLittleOUniform_sum Finset.univ fun k _ ↦ hR_fold_o k
    refine (((isLittleOUniform_norm_iff _).mpr hsum).const_mul (Real.sqrt c₁)⁻¹).mono_norm
      fun p n ω ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))]
    exact ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hinv_norm p) (norm_nonneg _))
  have hθ_decomp (p : κ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
      Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p) =
        (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω) +
          ∑ k : Fin K, R_fold p n k ω :=
    ape_clt_theta_decomp hI_cover hI_disj (obs p) (p_P p) (f_P p) (θ_P p) (fHat p) (rhoHat p) hn ω
  have hpart1 : TendstoUniformStdNormalCdf P (fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) := by
    let T : κ → ℕ → Ω → EuclideanSpace ℝ ι := fun p n ω ↦
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω)) +
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        (∑ k : Fin K, R_fold p n k ω)
    have hT_clt : TendstoUniformStdNormalCdf P T := hV_clt.add_isLittleOUniform hR_sum_o
    rw [tendstoUniformStdNormalCdf_iff] at hT_clt ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hT_clt ε hε
    refine ⟨max N 1, fun n hn p t ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have heq (ω : Ω) : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p)) = T p n ω := by
      rw [hθ_decomp p hn1 ω, map_add]
    simp only [heq]
    exact hN n (le_trans (le_max_left _ _) hn) p t
  have hθ_o : IsLittleOUniform P (fun p n ω ↦ θHat p n ω - θ_P p) := by
    have hT_O : IsBigOUniform P (fun p n ω ↦
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
          ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω)) +
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
          (∑ k : Fin K, R_fold p n k ω)) :=
      hV_O.add hR_sum_o.isBigOUniform
    let c_op : ℝ := (Fintype.card ι : ℝ) * (1 + c₂)
    have hsqrt_T_O : IsBigOUniform P (fun p n ω ↦
        Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p)) := by
      rw [isBigOUniform_iff] at hT_O ⊢
      intro ε hε
      obtain ⟨M, hM, N, hN⟩ := hT_O ε hε
      let M' : ℝ := (Real.sqrt c_op + 1) * M
      refine ⟨M', by positivity, max N 1, fun n hn p ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      refine (measureReal_mono ?_).trans_lt (hN n (le_trans (le_max_left _ _) hn) p)
      intro ω hω
      change M < ‖_‖
      by_contra hnot
      have hle : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
            ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω)) +
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
            (∑ k : Fin K, R_fold p n k ω)‖ ≤ M := not_lt.mp hnot
      have hid : Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p) =
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
              ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ_P p (obs p i ω)) +
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
              (∑ k : Fin K, R_fold p n k ω)) := by
        rw [← map_add, ← hθ_decomp p hn1 ω]
        change _ = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p)) *
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹) _
        rw [← map_mul, (hSigma_posDef p).cfc_sqrt_mul_inv_cfc_sqrt, map_one, one_apply_eq_self]
      have hnorm_le : ‖Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p)‖ ≤ M' := by
        rw [hid]
        calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p)) _‖
            ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))‖ * M :=
              ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
          _ ≤ (Real.sqrt c_op + 1) * M :=
              mul_le_mul_of_nonneg_right
                ((hsqrt_op_le p).trans (le_add_of_nonneg_right zero_le_one)) hM.le
      exact not_lt_of_ge hnorm_le hω
    let c_inv : κ → ℕ → Ω → ℝ := fun _ n _ ↦ (Real.sqrt (n : ℝ))⁻¹
    have hc_inv_o : IsLittleOUniform P c_inv := by
      refine isLittleOUniform_of_tendsto_zero P fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹ ^ 2)
      refine ⟨max N 1, fun n hn _ ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      have hlt : ε⁻¹ < Real.sqrt (n : ℝ) := by
        have h1 : ε⁻¹ ^ 2 < (n : ℝ) :=
          hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
        have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      exact (inv_lt_comm₀ hε hsqrt_pos).mp hlt
    have hprod_o := hc_inv_o.smul_isBigOUniform hsqrt_T_O
    rw [isLittleOUniform_iff] at hprod_o ⊢
    intro ε hε δ hδ
    obtain ⟨N, hN⟩ := hprod_o ε hε δ hδ
    refine ⟨max N 1, fun n hn p ↦ ?_⟩
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast le_trans (le_max_right _ _) hn)).ne'
    have hcongr : {ω | ε < ‖θHat p n ω - θ_P p‖} =
        {ω | ε < ‖c_inv p n ω • (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))‖} := by
      ext ω
      simp only [Set.mem_ofPred_eq, c_inv]
      rw [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
    rw [hcongr]
    exact hN n (le_trans (le_max_left _ _) hn) p
  have hpart2 : IsLittleOUniform P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (SigmaHat p n ω - Sigma_P p)) :=
    ape_cov_isLittleOUniform hI_cover hI_disj hobs_meas hobs_indep hobs_ident hξ_sq hXZ hp_aem
      hfP_aem hp_cond hfP_diff hc₂ hη hmom_int hmom_le hD_meas hD_indep fHatModel rhoHatModel
      hfHat_aem hgrad_fHat_aem hrhoHat_aem hA_prod hE_f hE_ρ hθ_o
  have hVclt_aem (p : κ) (n : ℕ) : AEMeasurable
      (fun ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) (P p) := by
    have hae_θ := aemeasurable_crossFittedApe (hobs_meas p) (hobs_ident p) (hD_meas p)
      (hD_indep p) (fHatModel p) (rhoHatModel p) (hfHat_aem p) (hgrad_fHat_aem p)
      (hrhoHat_aem p) n
    exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (CFC.sqrt (Sigma_P p))⁻¹).continuous.measurable.comp_aemeasurable
      ((hae_θ.sub aemeasurable_const).const_smul (Real.sqrt (n : ℝ)))
  obtain ⟨hpart3, hpart4⟩ := ape_clt_studentize hc₁ hSigma_posDef hSigma_lo hinv_norm
    (fun p n ω ↦ posSemidef_crossFittedCov _ _ _ _ _ _ _)
    (fun p n ω ↦ isSymm_crossFittedCov _ _ _ _ _ _ _)
    hVclt_aem hpart1 hpart2
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- **Canonical Cross-Fitting Specialization of Theorem 2**:
specializes `ape_clt_uniform` to the canonical out-of-fold datasets
`D_canon p n k ω := (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω)`, deriving
measurability and fold independence from `iIndepFun.indepFun_finset`. -/
theorem ape_clt_uniform_of_crossFit {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace 𝒵] {K : ℕ}
    {I : ℕ → Fin K → Finset ℕ}
    (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    (hI_disj : ∀ n, Pairwise fun k₁ k₂ ↦ Disjoint (I n k₁) (I n k₂))
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hY_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1)
      ((P p).map (obs p 0)))
    (hξ_sq : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ((P p).map (obs p 0)))
    (hfP_ce : ∀ p, ((P p).map (obs p 0))[fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[(P p).map (obs p 0)]
      fun yxz ↦ f_P p yxz.2.1 yxz.2.2)
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    (hfP_diff : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_P p (coordUpdate x j t) z))
    (hgrad_int : ∀ p (j : ι), Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      condGrad (f_P p) yxz.2.1 yxz.2.2 j) ((P p).map (obs p 0)))
    {c₁ c₂ η : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hSigma_lo : ∀ p (x : EuclideanSpace ℝ ι), c₁ * ‖x‖ ^ 2 ≤
      ⟪x, (apeEfficiencyCov ((P p).map (obs p 0))
        (apeInfluence (f_P p) (condScore (p_P p))
          (avgPartialEffect ((P p).map (obs p 0)) (f_P p)))).toEuclideanLin x⟫)
    (hmom_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η))
      ((P p).map (obs p 0)))
    (hmom_le : ∀ p, ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵,
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η)
      ∂((P p).map (obs p 0)) ≤ c₂)
    (fHatModel : κ → ∀ n k,
      (↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHatModel : κ → ∀ n k,
      (↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) →
        EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (hfHat_aem : ∀ p n k, AEMeasurable
      (fun p' : (↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ×
          (EuclideanSpace ℝ ι × 𝒵) ↦ fHatModel p n k p'.1 p'.2.1 p'.2.2)
      (((P p).map (fun ω ↦ (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω))).prod
        (((P p).map (obs p 0)).map Prod.snd)))
    (hgrad_fHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : (↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ×
          (EuclideanSpace ℝ ι × 𝒵) ↦ condGrad (fHatModel p n k p'.1) p'.2.1 p'.2.2 j)
      (((P p).map (fun ω ↦ (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω))).prod
        (((P p).map (obs p 0)).map Prod.snd)))
    (hrhoHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : (↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵) ×
          (EuclideanSpace ℝ ι × 𝒵) ↦ rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j)
      (((P p).map (fun ω ↦ (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω))).prod
        (((P p).map (obs p 0)).map Prod.snd)))
    (hfHat_diff : ∀ p n k (j : ι),
      ∀ᵐ d ∂((P p).map (fun ω ↦ (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω))),
        ∀ᵐ z ∂(P_Z p), ∀ x : EuclideanSpace ℝ ι,
          Differentiable ℝ (fun t : ℝ ↦ fHatModel p n k d (coordUpdate x j t) z))
    (hA_f : ∀ k : Fin K, IsBigOUniformENNReal P
      (fun p n ω ↦ apeErrorA_f ((P p).map (obs p 0)) (f_P p)
        (fHatModel p n k ((Finset.range n \ I n k).restrict (fun i ↦ obs p i ω)))))
    (hA_prod : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ (n : ℝ≥0∞) *
        apeErrorA_f ((P p).map (obs p 0)) (f_P p)
          (fHatModel p n k ((Finset.range n \ I n k).restrict (fun i ↦ obs p i ω))) *
        apeErrorA_rho ((P p).map (obs p 0)) (condScore (p_P p))
          (rhoHatModel p n k ((Finset.range n \ I n k).restrict (fun i ↦ obs p i ω)))))
    (hE_f : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_f ((P p).map (obs p 0)) (f_P p)
        (fHatModel p n k ((Finset.range n \ I n k).restrict (fun i ↦ obs p i ω)))
        (condScore (p_P p))))
    (hE_ρ : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_rho ((P p).map (obs p 0)) (f_P p) (condScore (p_P p))
        (rhoHatModel p n k ((Finset.range n \ I n k).restrict (fun i ↦ obs p i ω))))) :
    let P_obs : κ → Measure (ℝ × EuclideanSpace ℝ ι × 𝒵) := fun p ↦ (P p).map (obs p 0)
    let θ_P : κ → EuclideanSpace ℝ ι := fun p ↦ avgPartialEffect (P_obs p) (f_P p)
    let ψ_P : κ → ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι :=
      fun p ↦ apeInfluence (f_P p) (condScore (p_P p)) (θ_P p)
    let Sigma_P : κ → Matrix ι ι ℝ := fun p ↦ apeEfficiencyCov (P_obs p) (ψ_P p)
    let D_canon : κ → ∀ n k, Ω → ↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 :=
      fun p n k ω ↦ (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω)
    let θHat : κ → ℕ → Ω → EuclideanSpace ℝ ι := fun p ↦
      crossFittedApe K I (obs p) (fun n k ω ↦ fHatModel p n k (D_canon p n k ω))
        (fun n k ω ↦ rhoHatModel p n k (D_canon p n k ω))
    let SigmaHat : κ → ℕ → Ω → Matrix ι ι ℝ := fun p ↦
      crossFittedCov K I (obs p) (fun n k ω ↦ fHatModel p n k (D_canon p n k ω))
        (fun n k ω ↦ rhoHatModel p n k (D_canon p n k ω))
    TendstoUniformStdNormalCdf P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
        (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) ∧
    IsLittleOUniform P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (SigmaHat p n ω - Sigma_P p)) ∧
    (∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : κ, (P p).real {ω | ¬ (SigmaHat p n ω).PosDef} < δ) ∧
    TendstoUniformStdNormalCdf P
      (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹
        (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) := by
  let D_canon : κ → ∀ n k, Ω → ↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ ι × 𝒵 :=
    fun p n k ω ↦ (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω)
  have hD_meas (p : κ) (n : ℕ) (k : Fin K) : Measurable (D_canon p n k) :=
    Measurable.of_eval fun i ↦ hobs_meas p i.1
  have hD_indep (p : κ) (n : ℕ) (k : Fin K) :
      IndepFun (D_canon p n k) (fun ω (i : ↥(I n k)) ↦ obs p i.1 ω) (P p) :=
    (hobs_indep p).indepFun_finset (Finset.range n \ I n k) (I n k) disjoint_sdiff_self_left
      (hobs_meas p)
  exact ape_clt_uniform hI_cover hI_disj hobs_meas hobs_indep hobs_ident hY_int hξ_sq hfP_ce
    hXZ hp_aem hfP_aem hp_cond hfP_diff hgrad_int hc₁ hc₂ hη hSigma_lo hmom_int hmom_le
    hD_meas hD_indep fHatModel rhoHatModel hfHat_aem hgrad_fHat_aem hrhoHat_aem hfHat_diff
    hA_f hA_prod hE_f hE_ρ

end UniformCLTTheorem

end Papers.arxiv_2308_09207
