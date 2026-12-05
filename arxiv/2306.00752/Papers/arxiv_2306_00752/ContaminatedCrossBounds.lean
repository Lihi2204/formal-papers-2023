module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v1), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.MatrixBernstein.Unbounded
public import Papers.arxiv_2306_00752.TechnicalLemmas

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Contaminated Cross-Covariance Decomposition, Variance, and Matrix Bernstein Bounds

Formalizes the empirical covariance decomposition, Lemma 5 (`\label{lem:VarZi}`), Lemma 6
(`\label{lem:maxZi}`), and the cross-term Matrix Bernstein concentration inequality
(`\eqref{eq:proof_contaminated_proofbis}`) from Appendix F.3 of Lounici and Pacreau
(`arXiv:2306.00752v1`) under standard Lean axioms.

## Main declarations

* **Decomposition** (Appendix F.3, `main.tex:936-950`): `contaminatedCrossMat`,
  `contaminatedCrossMat_def`, `contaminatedCrossMat_apply`, `isSymm_contaminatedCrossMat`,
  `contaminatedCrossMat_apply_diag`, `mcarDebias_contaminatedCrossMat`,
  `integral_contaminatedCrossMat_eq_zero`, `sampleCov_contaminatedObs_eq`,
  `l2_opNorm_mcarCovEst_contaminatedObs_decomp`.
* **Lemma 5 (`\label{lem:VarZi}`, `main.tex:1001-1077`)**: `integral_contaminatedCrossMat_sq_eq`,
  `l2_opNorm_integral_contaminatedCrossMat_sq_le`, `trace_integral_contaminatedCrossMat_sq_le`.
* **Lemma 6 (`\label{lem:maxZi}`, `main.tex:1079-1129`) & `\eqref{eq:proof_contaminated_proofbis}`
  (`main.tex:1131-1146`)**: `psiOrliczNorm_max_contaminatedCrossMat_le`,
  `contaminated_cross_sampleCov_upper_bound`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Cross-covariance matrix and empirical decomposition -/

section CrossDecomposition

variable {p n : ℕ}

/-- Cross-covariance summand
`Z = (d ⊙ X) ⊗ ((1 - d) ⊙ e ⊙ ξ) + ((1 - d) ⊙ e ⊙ ξ) ⊗ (d ⊙ X)`. -/
def contaminatedCrossMat (d e X ξ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  outerProd (hadamardVec d X) (hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d j) * e j) ξ) +
    outerProd (hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d j) * e j) ξ) (hadamardVec d X)

/-- Definitional unfolding of `contaminatedCrossMat`. -/
lemma contaminatedCrossMat_def (d e X ξ : EuclideanSpace ℝ (Fin p)) :
    contaminatedCrossMat d e X ξ =
      outerProd (hadamardVec d X) (hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d j) * e j) ξ) +
        outerProd (hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d j) * e j) ξ) (hadamardVec d X) := by
  rfl

/-- Entrywise formula for `contaminatedCrossMat`. -/
@[simp, grind =] lemma contaminatedCrossMat_apply (d e X ξ : EuclideanSpace ℝ (Fin p))
    (j k : Fin p) :
    contaminatedCrossMat d e X ξ j k =
      d j * X j * ((1 - d k) * e k * ξ k) + (1 - d j) * e j * ξ j * (d k * X k) := by
  simp [contaminatedCrossMat_def, outerProd_apply, hadamardVec_apply]

/-- `contaminatedCrossMat d e X ξ` is symmetric. -/
theorem isSymm_contaminatedCrossMat (d e X ξ : EuclideanSpace ℝ (Fin p)) :
    (contaminatedCrossMat d e X ξ).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, contaminatedCrossMat_apply]; ring

/-- When `d j ∈ {0, 1}`, the diagonal entry `contaminatedCrossMat d e X ξ j j` vanishes. -/
theorem contaminatedCrossMat_apply_diag {d e X ξ : EuclideanSpace ℝ (Fin p)} {j : Fin p}
    (hd : d j = 0 ∨ d j = 1) : contaminatedCrossMat d e X ξ j j = 0 := by
  rw [contaminatedCrossMat_apply]; rcases hd with h | h <;> simp [h]

/-- For `{0, 1}`-valued mask `d`, `mcarDebias δ` acts by scalar multiplication by `δ⁻¹ ^ 2` on
`contaminatedCrossMat d e X ξ` because its diagonal vanishes. -/
theorem mcarDebias_contaminatedCrossMat (δ : ℝ) {d e X ξ : EuclideanSpace ℝ (Fin p)}
    (hd : ∀ j, d j = 0 ∨ d j = 1) :
    mcarDebias δ (contaminatedCrossMat d e X ξ) = δ⁻¹ ^ 2 • contaminatedCrossMat d e X ξ := by
  ext j k; by_cases hjk : j = k
  · subst hjk
    simp only [mcarDebias_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      contaminatedCrossMat_apply_diag (hd j), mul_zero]
  · simp [mcarDebias_apply, hjk]

private lemma proj_meas (j : Fin p) :
    Measurable (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin p) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma memLp_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ) (j : Fin p) :
    MemLp (fun ω ↦ X ω j) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX

private lemma integral_coord_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (j : Fin p) : ∫ ω, X ω j ∂μ = 0 := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, hmean, map_zero] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hX.integrable one_le_two)

private lemma memLp_bounded_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b f : Ω → ℝ} {C : ℝ} (hb_m : AEStronglyMeasurable b μ) (hb_le : ∀ᵐ ω ∂μ, |b ω| ≤ C)
    (hf : MemLp f 2 μ) : MemLp (fun ω ↦ b ω * f ω) 2 μ := by
  refine (hf.const_mul (max C 0)).mono (hb_m.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hb_le] with ω hω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right C 0)]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left _ _)) (abs_nonneg _)

private lemma integrable_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Matrix (Fin p) (Fin p) ℝ} (hM : ∀ j k, Integrable (fun ω ↦ M ω j k) μ) :
    Integrable M μ := by
  have hcont : Continuous (fun f : Fin p × Fin p → ℝ ↦ Matrix.of fun a b ↦ f (a, b)) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_apply (a, b)
  have hmeas : AEStronglyMeasurable M μ :=
    (hcont.measurable.comp_aemeasurable <| AEMeasurable.of_eval fun q : Fin p × Fin p ↦
      (hM q.1 q.2).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hM a b).norm).mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have h1 (a : Fin p) : ‖(M ω).toEuclideanLin x a‖ ≤ ∑ b : Fin p, ‖M ω a b‖ * ‖x‖ := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x b) (norm_nonneg _)
  have hsq : ‖(M ω).toEuclideanLin x‖ ^ 2 ≤ (∑ a, ∑ b, ‖M ω a b‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h1 a) 2).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm

private lemma integral_matrix_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Matrix (Fin p) (Fin p) ℝ} (hM : ∀ j k, Integrable (fun ω ↦ M ω j k) μ)
    (j k : Fin p) : (∫ ω, M ω ∂μ) j k = ∫ ω, M ω j k ∂μ := by
  let eval_jk : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (eval_jk.integral_comp_comm (integrable_matrix_of_entries hM)).symm

/-- When `(X, ξ, d, e)` are mutually independent, `X, ξ ∈ L²(μ)` with `∫ X = 0`, and `d, e` are
a.e. bounded, the cross-covariance matrix `contaminatedCrossMat d e X ξ` has mean zero. -/
theorem integral_contaminatedCrossMat_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0) (hξ : MemLp ξ 2 μ)
    (hd_meas : Measurable d) (he_meas : Measurable e)
    (hd_bdd : ∀ j, ∀ᵐ ω ∂μ, |d ω j| ≤ B) (he_bdd : ∀ j, ∀ᵐ ω ∂μ, |e ω j| ≤ B)
    (h_mutual : iIndepFun ![X, ξ, d, e] μ) :
    ∫ ω, contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω) ∂μ = 0 := by
  have h_aem : ∀ i : Fin 4, AEMeasurable (![X, ξ, d, e] i) μ := fun i ↦ by
    fin_cases i; exacts [hX.aestronglyMeasurable.aemeasurable, hξ.aestronglyMeasurable.aemeasurable,
      hd_meas.aemeasurable, he_meas.aemeasurable]
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas r).comp hd_meas
  have he_m (r : Fin p) : Measurable (fun ω ↦ e ω r) := (proj_meas r).comp he_meas
  have hA_lp (r : Fin p) : MemLp (fun ω ↦ d ω r * X ω r) 2 μ :=
    memLp_bounded_mul (hd_m r).aestronglyMeasurable (hd_bdd r) (memLp_coord hX r)
  have hB_lp (r : Fin p) : MemLp (fun ω ↦ (1 - d ω r) * e ω r * ξ ω r) 2 μ :=
    memLp_bounded_mul (C := (1 + max B 0) * max B 0)
      ((measurable_const.sub (hd_m r)).mul (he_m r)).aestronglyMeasurable
      (by filter_upwards [hd_bdd r, he_bdd r] with ω hd he
          rw [abs_mul]
          refine mul_le_mul ((abs_sub _ _).trans ?_) (he.trans (le_max_left _ _)) (abs_nonneg _)
            (by positivity)
          rw [abs_one]; linarith [le_max_left B 0]) (memLp_coord hξ r)
  have hZ_int (j k : Fin p) :
      Integrable (fun ω ↦ contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω) j k) μ := by
    simp_rw [contaminatedCrossMat_apply]
    exact ((hA_lp j).integrable_mul (hB_lp k)).add ((hB_lp j).integrable_mul (hA_lp k))
  have hind_X_ξde : IndepFun X (fun ω ↦ ((ξ ω, d ω), e ω)) μ :=
    (h_mutual.indepFun_finset₀ (S := ({0} : Finset (Fin 4)))
      (T := ({1, 2, 3} : Finset (Fin 4))) (by decide) h_aem).comp
      (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Finset (Fin 4))))
      (((measurable_pi_apply (⟨1, by simp⟩ : ({1, 2, 3} : Finset (Fin 4)))).prodMk
        (measurable_pi_apply (⟨2, by simp⟩ : ({1, 2, 3} : Finset (Fin 4))))).prodMk
        (measurable_pi_apply (⟨3, by simp⟩ : ({1, 2, 3} : Finset (Fin 4)))))
  have hcross (r s : Fin p) : ∫ ω, d ω r * X ω r * ((1 - d ω s) * e ω s * ξ ω s) ∂μ = 0 := by
    have hind : IndepFun (fun ω ↦ X ω r) (fun ω ↦ d ω r * (1 - d ω s) * e ω s * ξ ω s) μ :=
      hind_X_ξde.comp (proj_meas r)
        (((((proj_meas r).comp (measurable_snd.comp measurable_fst)).mul
          (measurable_const.sub ((proj_meas s).comp (measurable_snd.comp measurable_fst)))).mul
          ((proj_meas s).comp measurable_snd)).mul
          ((proj_meas s).comp (measurable_fst.comp measurable_fst)))
    rw [show (fun ω ↦ d ω r * X ω r * ((1 - d ω s) * e ω s * ξ ω s)) =
          fun ω ↦ X ω r * (d ω r * (1 - d ω s) * e ω s * ξ ω s) by ext ω; ring,
      hind.integral_fun_mul_eq_mul_integral (memLp_coord hX r).aestronglyMeasurable
        ((((hd_m r).mul (measurable_const.sub (hd_m s))).mul (he_m s)).aestronglyMeasurable.mul
          (memLp_coord hξ s).aestronglyMeasurable),
      integral_coord_zero hX hXmean r, zero_mul]
  ext j k
  rw [integral_matrix_apply hZ_int j k, Matrix.zero_apply]
  simp_rw [contaminatedCrossMat_apply]
  have h1 : Integrable (fun ω ↦ d ω j * X ω j * ((1 - d ω k) * e ω k * ξ ω k)) μ :=
    (hA_lp j).integrable_mul (hB_lp k)
  have h2 : Integrable (fun ω ↦ (1 - d ω j) * e ω j * ξ ω j * (d ω k * X ω k)) μ :=
    (hB_lp j).integrable_mul (hA_lp k)
  rw [integral_add h1 h2, hcross j k, show ∫ ω, (1 - d ω j) * e ω j * ξ ω j * (d ω k * X ω k) ∂μ =
      ∫ ω, d ω k * X ω k * ((1 - d ω j) * e ω j * ξ ω j) ∂μ from
      integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _), hcross k j, add_zero]

/-- Exact empirical covariance decomposition for contaminated observations (`main.tex:942-949`). -/
theorem sampleCov_contaminatedObs_eq (d e X ξ : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCov (fun i ↦ contaminatedObs (d i) (e i) (X i) (ξ i)) =
      sampleCov (fun i ↦ mcarObs (d i) (X i)) +
        sampleCov (fun i ↦ hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d i j) * e i j) (ξ i)) +
        (n : ℝ)⁻¹ • ∑ i : Fin n, contaminatedCrossMat (d i) (e i) (X i) (ξ i) := by
  ext j k
  simp only [sampleCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    outerProd_apply, contaminatedObs_apply, mcarObs_apply, hadamardVec_apply,
    contaminatedCrossMat_apply]
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Operator-norm decomposition of `mcarCovEst δ Y - S` preserving the sharp MCAR estimator term
`‖mcarCovEst δ (mcarObs d X) - S‖`, plus the masked-noise, cross-term, and bias terms. -/
theorem l2_opNorm_mcarCovEst_contaminatedObs_decomp {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε0 : 0 ≤ ε) (d e X ξ : Fin n → EuclideanSpace ℝ (Fin p))
    (S L : Matrix (Fin p) (Fin p) ℝ) (hL_diag : ∀ j k : Fin p, j ≠ k → L j k = 0) :
    ‖mcarCovEst δ (fun i ↦ contaminatedObs (d i) (e i) (X i) (ξ i)) - S‖ ≤
      ‖mcarCovEst δ (fun i ↦ mcarObs (d i) (X i)) - S‖ +
        2 * δ⁻¹ ^ 2 *
          ‖sampleCov (fun i ↦ hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d i j) * e i j) (ξ i)) -
            (ε * (1 - δ)) • L‖ +
        2 * δ⁻¹ ^ 2 *
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, contaminatedCrossMat (d i) (e i) (X i) (ξ i)‖ +
        (ε * (1 - δ) / δ) * ‖L‖ := by
  set W : Fin n → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d i j) * e i j) (ξ i)
  set C : Matrix (Fin p) (Fin p) ℝ :=
    (n : ℝ)⁻¹ • ∑ i : Fin n, contaminatedCrossMat (d i) (e i) (X i) (ξ i)
  have hmcar_add (A B : Matrix (Fin p) (Fin p) ℝ) :
      mcarDebias δ (A + B) = mcarDebias δ A + mcarDebias δ B := by
    ext j k; by_cases hjk : j = k <;> simp [mcarDebias_apply, hjk, mul_add]
  have hmcar_zero : mcarDebias δ (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
    ext j k; by_cases hjk : j = k <;> simp [mcarDebias_apply, hjk]
  have hmcar_L : mcarDebias δ ((ε * (1 - δ)) • L) = (ε * (1 - δ) / δ) • L := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp only [mcarDebias_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      field_simp [hδ0.ne']
    · simp [mcarDebias_apply, hjk, hL_diag j k hjk]
  have hsplit : mcarCovEst δ (fun i ↦ contaminatedObs (d i) (e i) (X i) (ξ i)) - S =
      (mcarCovEst δ (fun i ↦ mcarObs (d i) (X i)) - S) +
        (mcarDebias δ (sampleCov W) - mcarDebias δ ((ε * (1 - δ)) • L)) +
        (mcarDebias δ C - mcarDebias δ 0) + (ε * (1 - δ) / δ) • L := by
    rw [mcarCovEst_def, sampleCov_contaminatedObs_eq, hmcar_add, hmcar_add, hmcar_zero, hmcar_L,
      mcarCovEst_def]; abel
  rw [hsplit]
  have h1 := norm_add_le ((mcarCovEst δ (fun i ↦ mcarObs (d i) (X i)) - S) +
    (mcarDebias δ (sampleCov W) - mcarDebias δ ((ε * (1 - δ)) • L)) +
    (mcarDebias δ C - mcarDebias δ 0)) ((ε * (1 - δ) / δ) • L)
  have h2 := norm_add_le ((mcarCovEst δ (fun i ↦ mcarObs (d i) (X i)) - S) +
    (mcarDebias δ (sampleCov W) - mcarDebias δ ((ε * (1 - δ)) • L)))
    (mcarDebias δ C - mcarDebias δ 0)
  have h3 := norm_add_le (mcarCovEst δ (fun i ↦ mcarObs (d i) (X i)) - S)
    (mcarDebias δ (sampleCov W) - mcarDebias δ ((ε * (1 - δ)) • L))
  have hW := l2_opNorm_mcarDebias_sub_le hδ0 hδ1 (sampleCov W) ((ε * (1 - δ)) • L)
  have hC := l2_opNorm_mcarDebias_sub_le hδ0 hδ1 C 0; rw [sub_zero] at hC
  have hL : ‖(ε * (1 - δ) / δ) • L‖ = (ε * (1 - δ) / δ) * ‖L‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg hε0 (sub_nonneg.mpr hδ1)) hδ0.le)]
  linarith

end CrossDecomposition

/-! ### Section 2: Lemma 5 (`\label{lem:VarZi}`): exact variance, norm, and trace bounds -/

section CrossVariance

variable {p : ℕ}

private lemma bool_mean_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ}
    (hf_bool : ∀ᵐ ω ∂μ, f ω = 0 ∨ f ω = 1) (hf_mean : ∫ ω, f ω ∂μ = c) :
    0 ≤ c ∧ c ≤ 1 := by
  refine ⟨hf_mean ▸ integral_nonneg_of_ae (hf_bool.mono fun ω h ↦ by
      change (0 : ℝ) ≤ f ω; rcases h with h | h <;> linarith), ?_⟩
  rw [← hf_mean]
  have hle : ∫ ω, f ω ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
    by_cases hint : Integrable f μ
    · exact integral_mono_ae hint (integrable_const 1)
        (hf_bool.mono fun ω h ↦ by change f ω ≤ 1; rcases h with h | h <;> linarith)
    · rw [integral_undef hint]; exact integral_nonneg fun _ ↦ zero_le_one
  simpa only [integral_const, probReal_univ, one_smul] using hle

private lemma integral_one_sub_bool {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (hf_m : Measurable f)
    (hf_bool : ∀ᵐ ω ∂μ, f ω = 0 ∨ f ω = 1) (hf_mean : ∫ ω, f ω ∂μ = c) :
    ∫ ω, (1 - f ω) ∂μ = 1 - c := by
  have hint : Integrable f μ := Integrable.of_bound hf_m.aestronglyMeasurable 1
    (hf_bool.mono fun ω h ↦ by rw [Real.norm_eq_abs]; rcases h with h | h <;> simp [h])
  rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const, probReal_univ, one_smul,
    hf_mean]

private lemma integrable_bounded_mul_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m f g : Ω → ℝ} (hm : Measurable m) (hm_le : ∀ᵐ ω ∂μ, |m ω| ≤ 1)
    (hf : Integrable f μ) (hg : Integrable g μ) (hind : IndepFun f g μ) :
    Integrable (fun ω ↦ f ω * g ω * m ω) μ := by
  refine (hind.integrable_mul hf hg).norm.mono'
    ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul hm.aestronglyMeasurable) ?_
  filter_upwards [hm_le] with ω hω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hω

private lemma contaminatedCrossMat_term_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (hξ : MemLp ξ 2 μ) (hd_meas : Measurable d) (he_meas : Measurable e)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1)
    (h_mutual : iIndepFun ![X, ξ, d, e] μ) (j k l : Fin p) :
    Integrable (fun ω ↦
        (X ω k * X ω l) * (ξ ω j * ξ ω j) * (d ω k * d ω l * (1 - d ω j)) * e ω j) μ ∧
      Integrable (fun ω ↦
        (X ω j * X ω j) * (ξ ω k * ξ ω l) *
          ((1 - d ω k) * (1 - d ω l) * d ω j) * (e ω k * e ω l)) μ ∧
      (fun ω ↦ contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω) k j *
        contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω) j l) =ᵐ[μ]
      fun ω ↦ (X ω k * X ω l) * (ξ ω j * ξ ω j) * (d ω k * d ω l * (1 - d ω j)) * e ω j +
        (X ω j * X ω j) * (ξ ω k * ξ ω l) *
          ((1 - d ω k) * (1 - d ω l) * d ω j) * (e ω k * e ω l) := by
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas r).comp hd_meas
  have he_m (r : Fin p) : Measurable (fun ω ↦ e ω r) := (proj_meas r).comp he_meas
  have hind_Xξ : IndepFun X ξ μ :=
    h_mutual.indepFun (i := (0 : Fin 4)) (j := (1 : Fin 4)) (by decide)
  have h1 : Integrable (fun ω ↦
      (X ω k * X ω l) * (ξ ω j * ξ ω j) * (d ω k * d ω l * (1 - d ω j) * e ω j)) μ :=
    integrable_bounded_mul_indep
      ((((hd_m k).mul (hd_m l)).mul (measurable_const.sub (hd_m j))).mul (he_m j))
      (by filter_upwards [hd_bool k, hd_bool l, hd_bool j, he_bool j] with ω hk hl hj hej
          rcases hk with hk | hk <;> rcases hl with hl | hl <;> rcases hj with hj | hj <;>
            rcases hej with hej | hej <;> simp [hk, hl, hj, hej])
      ((memLp_coord hX k).integrable_mul (memLp_coord hX l))
      ((memLp_coord hξ j).integrable_mul (memLp_coord hξ j))
      (hind_Xξ.comp ((proj_meas k).mul (proj_meas l)) ((proj_meas j).mul (proj_meas j)))
  have h2 : Integrable (fun ω ↦
      (X ω j * X ω j) * (ξ ω k * ξ ω l) *
        ((1 - d ω k) * (1 - d ω l) * d ω j * (e ω k * e ω l))) μ :=
    integrable_bounded_mul_indep
      ((((measurable_const.sub (hd_m k)).mul (measurable_const.sub (hd_m l))).mul (hd_m j)).mul
        ((he_m k).mul (he_m l)))
      (by filter_upwards [hd_bool k, hd_bool l, hd_bool j, he_bool k, he_bool l]
            with ω hk hl hj hek hel
          rcases hk with hk | hk <;> rcases hl with hl | hl <;> rcases hj with hj | hj <;>
            rcases hek with hek | hek <;> rcases hel with hel | hel <;>
            simp [hk, hl, hj, hek, hel])
      ((memLp_coord hX j).integrable_mul (memLp_coord hX j))
      ((memLp_coord hξ k).integrable_mul (memLp_coord hξ l))
      (hind_Xξ.comp ((proj_meas j).mul (proj_meas j)) ((proj_meas k).mul (proj_meas l)))
  refine ⟨h1.congr (.of_forall fun ω ↦ by ring), h2.congr (.of_forall fun ω ↦ by ring), ?_⟩
  filter_upwards [hd_bool j, he_bool j] with ω hj hej
  simp only [contaminatedCrossMat_apply]
  rcases hj with hj | hj <;> rcases hej with hej | hej <;> simp [hj, hej] <;> ring

private lemma integrable_contaminatedCrossMat_sq_entry {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (hξ : MemLp ξ 2 μ) (hd_meas : Measurable d) (he_meas : Measurable e)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1)
    (h_mutual : iIndepFun ![X, ξ, d, e] μ) (k l : Fin p) :
    Integrable (fun ω ↦ ((contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)) ^ 2) k l) μ := by
  simp_rw [sq, Matrix.mul_apply]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  obtain ⟨h1, h2, hae⟩ :=
    contaminatedCrossMat_term_decomp hX hξ hd_meas he_meas hd_bool he_bool h_mutual j k l
  exact (h1.add h2).congr hae.symm

/-- **Exact expected square matrix `E[Zᵀ Z] = E[Z²]` for Lemma 5 (`\label{lem:VarZi}`)**:
under independent `(X, ξ, d, e)` with centered `L²` vectors `X, ξ`, isotropic noise covariance
`TauCeti.covMatrix (μ.map ξ) = σ_ξ ^ 2 • 1`, independent `{0, 1}` coordinates in `d` of mean `δ`,
and `{0, 1}` coordinates in `e` of mean `ε`,
`∫ ω, Z ω ^ 2 ∂μ = (δ ^ 2 * (1 - δ) * ε * (p - 2) * σ_ξ ^ 2) • offDiag S +
  (δ * (1 - δ) * ε * σ_ξ ^ 2) • (S.trace • 1 + (p - 2) • diagPart S)`. -/
theorem integral_contaminatedCrossMat_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)} {δ ε σ_ξ : ℝ}
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0)
    (hξ : MemLp ξ 2 μ) (hξmean : ∫ ω, ξ ω ∂μ = 0)
    (hξ_cov : TauCeti.covMatrix (μ.map ξ) = σ_ξ ^ 2 • 1)
    (hd_meas : Measurable d) (he_meas : Measurable e)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) (he_mean : ∀ j, ∫ ω, e ω j ∂μ = ε)
    (h_mutual : iIndepFun ![X, ξ, d, e] μ) :
    let S := TauCeti.covMatrix (μ.map X)
    ∫ ω, (contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)) ^ 2 ∂μ =
      (δ ^ 2 * (1 - δ) * ε * ((p : ℝ) - 2) * σ_ξ ^ 2) • offDiag S +
        (δ * (1 - δ) * ε * σ_ξ ^ 2) • (S.trace • 1 + ((p : ℝ) - 2) • diagPart S) := by
  intro S
  have h_aem : ∀ i : Fin 4, AEMeasurable (![X, ξ, d, e] i) μ := fun i ↦ by
    fin_cases i; exacts [hX.aestronglyMeasurable.aemeasurable, hξ.aestronglyMeasurable.aemeasurable,
      hd_meas.aemeasurable, he_meas.aemeasurable]
  have hprod4 {f₀ f₁ f₂ f₃ : EuclideanSpace ℝ (Fin p) → ℝ}
      (hc0 : Continuous f₀) (hc1 : Continuous f₁) (hc2 : Continuous f₂) (hc3 : Continuous f₃) :
      ∫ ω, f₀ (X ω) * f₁ (ξ ω) * f₂ (d ω) * f₃ (e ω) ∂μ =
        (∫ ω, f₀ (X ω) ∂μ) * (∫ ω, f₁ (ξ ω) ∂μ) * (∫ ω, f₂ (d ω) ∂μ) * (∫ ω, f₃ (e ω) ∂μ) := by
    let F : Fin 4 → EuclideanSpace ℝ (Fin p) → ℝ := ![f₀, f₁, f₂, f₃]
    have hF : ∀ i : Fin 4, AEStronglyMeasurable (F i) (μ.map (![X, ξ, d, e] i)) := fun i ↦ by
      fin_cases i; exacts [hc0.aestronglyMeasurable, hc1.aestronglyMeasurable,
        hc2.aestronglyMeasurable, hc3.aestronglyMeasurable]
    have h := h_mutual.integral_fun_prod_comp h_aem hF
    simpa only [Fin.prod_univ_four, F, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using h
  have hd_m (r : Fin p) : Measurable (fun ω ↦ d ω r) := (proj_meas r).comp hd_meas
  have hproj (r : Fin p) : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ x r) :=
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous
  have hZsq_int := integrable_contaminatedCrossMat_sq_entry hX hξ hd_meas he_meas hd_bool he_bool
    h_mutual
  have hξ_int (r s : Fin p) : ∫ ω, ξ ω r * ξ ω s ∂μ = if r = s then σ_ξ ^ 2 else 0 := by
    rw [← covMatrix_map_apply_eq_integral_mul hξ hξmean r s, hξ_cov, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]; split_ifs <;> ring
  have h_ab_eval (j k l : Fin p) :
      ∫ ω, (X ω k * X ω l) * (ξ ω j * ξ ω j) * (d ω k * d ω l * (1 - d ω j)) * e ω j ∂μ =
        if j = k ∨ j = l then 0 else if k = l then δ * (1 - δ) * ε * σ_ξ ^ 2 * S k k
        else δ ^ 2 * (1 - δ) * ε * σ_ξ ^ 2 * S k l := by
    rw [hprod4 (f₀ := fun x ↦ x k * x l) (f₁ := fun x ↦ x j * x j)
        (f₂ := fun x ↦ x k * x l * (1 - x j)) (f₃ := fun x ↦ x j)
        ((hproj k).mul (hproj l)) ((hproj j).mul (hproj j))
        (((hproj k).mul (hproj l)).mul (continuous_const.sub (hproj j))) (hproj j),
      ← covMatrix_map_apply_eq_integral_mul hX hXmean k l, hξ_int j j, ite_eq_left rfl, he_mean j]
    by_cases hjk : j = k ∨ j = l
    · rw [ite_eq_left hjk]
      have hd0 : (fun ω ↦ d ω k * d ω l * (1 - d ω j)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        rcases hjk with rfl | rfl <;>
          exact (hd_bool j).mono fun ω h ↦ by rcases h with h | h <;> simp [h]
      rw [integral_congr_ae hd0, integral_zero]; ring
    · rw [ite_eq_right hjk]; push Not at hjk
      by_cases hkl : k = l
      · subst hkl; rw [ite_eq_left rfl]
        have hsq : (fun ω ↦ d ω k * d ω k * (1 - d ω j)) =ᵐ[μ] fun ω ↦ d ω k * (1 - d ω j) :=
          (hd_bool k).mono fun ω h ↦ by rcases h with h | h <;> simp [h]
        have hind : IndepFun (fun ω ↦ d ω k) (fun ω ↦ 1 - d ω j) μ :=
          (hd_iIndep.indepFun hjk.1.symm).comp measurable_id (measurable_const.sub measurable_id)
        rw [integral_congr_ae hsq, hind.integral_fun_mul_eq_mul_integral
            (hd_m k).aestronglyMeasurable (measurable_const.sub (hd_m j)).aestronglyMeasurable,
          hd_mean k, integral_one_sub_bool (hd_m j) (hd_bool j) (hd_mean j)]; ring
      · rw [ite_eq_right hkl]
        have hind : IndepFun (fun ω ↦ d ω k * d ω l) (fun ω ↦ 1 - d ω j) μ :=
          (hd_iIndep.indepFun_prodMk hd_m k l j hjk.1.symm hjk.2.symm).comp
            (measurable_fst.mul measurable_snd) (measurable_const.sub measurable_id)
        rw [hind.integral_fun_mul_eq_mul_integral ((hd_m k).mul (hd_m l)).aestronglyMeasurable
            (measurable_const.sub (hd_m j)).aestronglyMeasurable,
          (hd_iIndep.indepFun hkl).integral_fun_mul_eq_mul_integral
            (hd_m k).aestronglyMeasurable (hd_m l).aestronglyMeasurable,
          hd_mean k, hd_mean l, integral_one_sub_bool (hd_m j) (hd_bool j) (hd_mean j)]; ring
  have h_ba_eval (j k l : Fin p) :
      ∫ ω, (X ω j * X ω j) * (ξ ω k * ξ ω l) *
          ((1 - d ω k) * (1 - d ω l) * d ω j) * (e ω k * e ω l) ∂μ =
        if k = l ∧ j ≠ k then δ * (1 - δ) * ε * σ_ξ ^ 2 * S j j else 0 := by
    rw [hprod4 (f₀ := fun x ↦ x j * x j) (f₁ := fun x ↦ x k * x l)
        (f₂ := fun x ↦ (1 - x k) * (1 - x l) * x j) (f₃ := fun x ↦ x k * x l)
        ((hproj j).mul (hproj j)) ((hproj k).mul (hproj l))
        (((continuous_const.sub (hproj k)).mul (continuous_const.sub (hproj l))).mul (hproj j))
        ((hproj k).mul (hproj l)),
      ← covMatrix_map_apply_eq_integral_mul hX hXmean j j, hξ_int k l]
    by_cases hkl : k = l
    · subst hkl; rw [ite_eq_left rfl]
      by_cases hjk : j = k
      · subst hjk; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
        have hd0 : (fun ω ↦ (1 - d ω j) * (1 - d ω j) * d ω j) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
          (hd_bool j).mono fun ω h ↦ by rcases h with h | h <;> simp [h]
        rw [integral_congr_ae hd0, integral_zero]; ring
      · rw [ite_eq_left ⟨rfl, hjk⟩]
        have hd_sq : (fun ω ↦ (1 - d ω k) * (1 - d ω k) * d ω j) =ᵐ[μ]
            fun ω ↦ (1 - d ω k) * d ω j :=
          (hd_bool k).mono fun ω h ↦ by rcases h with h | h <;> simp [h]
        have he_sq : (fun ω ↦ e ω k * e ω k) =ᵐ[μ] fun ω ↦ e ω k :=
          (he_bool k).mono fun ω h ↦ by rcases h with h | h <;> simp [h]
        have hind : IndepFun (fun ω ↦ 1 - d ω k) (fun ω ↦ d ω j) μ :=
          (hd_iIndep.indepFun (Ne.symm hjk)).comp (measurable_const.sub measurable_id) measurable_id
        rw [integral_congr_ae hd_sq, integral_congr_ae he_sq,
          hind.integral_fun_mul_eq_mul_integral
            (measurable_const.sub (hd_m k)).aestronglyMeasurable (hd_m j).aestronglyMeasurable,
          integral_one_sub_bool (hd_m k) (hd_bool k) (hd_mean k), hd_mean j, he_mean k]; ring
    · simp [hkl]
  ext k l
  rw [integral_matrix_apply hZsq_int k l]
  have hterm_parts (j : Fin p) :=
    contaminatedCrossMat_term_decomp hX hξ hd_meas he_meas hd_bool he_bool h_mutual j k l
  simp_rw [sq, Matrix.mul_apply]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    ((hterm_parts j).1.add (hterm_parts j).2.1).congr (hterm_parts j).2.2.symm]
  simp_rw [show ∀ j : Fin p, ∫ ω, contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω) k j *
        contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω) j l ∂μ =
      (if j = k ∨ j = l then 0 else if k = l then δ * (1 - δ) * ε * σ_ξ ^ 2 * S k k
        else δ ^ 2 * (1 - δ) * ε * σ_ξ ^ 2 * S k l) +
      (if k = l ∧ j ≠ k then δ * (1 - δ) * ε * σ_ξ ^ 2 * S j j else 0) from fun j ↦ by
    rw [integral_congr_ae (hterm_parts j).2.2,
      integral_add (hterm_parts j).1 (hterm_parts j).2.1, h_ab_eval j k l, h_ba_eval j k l],
    Finset.sum_add_distrib]
  by_cases hkl : k = l
  · subst hkl
    have hcard : ((Finset.univ.erase k).card : ℝ) = (p : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by have := k.isLt; omega), Nat.cast_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left (Or.inl rfl),
      zero_add, Finset.sum_congr rfl fun j hj ↦ (by simp [Finset.ne_of_mem_erase hj] :
        (if j = k ∨ j = k then (0 : ℝ) else if k = k then δ * (1 - δ) * ε * σ_ξ ^ 2 * S k k
          else δ ^ 2 * (1 - δ) * ε * σ_ξ ^ 2 * S k k) = δ * (1 - δ) * ε * σ_ξ ^ 2 * S k k),
      Finset.sum_const, nsmul_eq_mul, hcard,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), ite_eq_right (by simp), zero_add,
      Finset.sum_congr rfl fun j hj ↦ (by simp [Finset.ne_of_mem_erase hj] :
        (if k = k ∧ j ≠ k then δ * (1 - δ) * ε * σ_ξ ^ 2 * S j j else 0) =
          δ * (1 - δ) * ε * σ_ξ ^ 2 * S j j), ← Finset.mul_sum,
      show ∑ j ∈ Finset.univ.erase k, S j j = S.trace - S k k by
        have htr : S.trace = S k k + ∑ j ∈ Finset.univ.erase k, S j j := by
          simpa only [Matrix.trace, Matrix.diag_apply] using
            (Finset.add_sum_erase Finset.univ (fun j : Fin p ↦ S j j) (Finset.mem_univ k)).symm
        linarith]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, offDiag_apply_diag, mul_zero,
      zero_add, Matrix.one_apply_eq, diagPart_apply_diag]; ring
  · have hl_mem : l ∈ (Finset.univ : Finset (Fin p)).erase k :=
      Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩
    have hp2 : 2 ≤ p := by
      have h1 : 1 ≤ ((Finset.univ : Finset (Fin p)).erase k).card := Finset.card_pos.mpr ⟨l, hl_mem⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hcard : (((Finset.univ.erase k).erase l).card : ℝ) = (p : ℝ) - 2 := by
      rw [Finset.card_erase_of_mem hl_mem, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, Nat.sub_sub, Nat.cast_sub hp2, Nat.cast_ofNat]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), ite_eq_left (Or.inl rfl),
      zero_add, ← Finset.add_sum_erase _ _ hl_mem, ite_eq_left (Or.inr rfl), zero_add,
      Finset.sum_congr rfl fun j hj ↦ (by
        simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj), Finset.ne_of_mem_erase hj, hkl] :
        (if j = k ∨ j = l then (0 : ℝ) else if k = l then δ * (1 - δ) * ε * σ_ξ ^ 2 * S k k
          else δ ^ 2 * (1 - δ) * ε * σ_ξ ^ 2 * S k l) = δ ^ 2 * (1 - δ) * ε * σ_ξ ^ 2 * S k l),
      Finset.sum_const, nsmul_eq_mul, hcard]
    simp only [hkl, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, offDiag_apply_ne _ hkl, Matrix.one_apply_ne hkl,
      diagPart_apply_ne _ hkl, mul_zero]; ring

/-- **Repaired Lemma 5 (`\label{lem:VarZi}`) operator-norm bound**: for `2 ≤ p`, under the
hypotheses of `integral_contaminatedCrossMat_sq_eq`,
`‖∫ ω, Z ω ^ 2 ∂μ‖ ≤ δ * (1 - δ) * ε * σ_ξ ^ 2 * (S.trace + (p - 2) * ‖S‖)`. -/
theorem l2_opNorm_integral_contaminatedCrossMat_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)}
    {δ ε σ_ξ : ℝ} (hp : 2 ≤ p)
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0)
    (hξ : MemLp ξ 2 μ) (hξmean : ∫ ω, ξ ω ∂μ = 0)
    (hξ_cov : TauCeti.covMatrix (μ.map ξ) = σ_ξ ^ 2 • 1)
    (hd_meas : Measurable d) (he_meas : Measurable e)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) (he_mean : ∀ j, ∫ ω, e ω j ∂μ = ε)
    (h_mutual : iIndepFun ![X, ξ, d, e] μ) :
    let S := TauCeti.covMatrix (μ.map X)
    ‖∫ ω, (contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)) ^ 2 ∂μ‖ ≤
      δ * (1 - δ) * ε * σ_ξ ^ 2 * (S.trace + ((p : ℝ) - 2) * ‖S‖) := by
  intro S
  have hδ := bool_mean_mem_Icc (hd_bool ⟨0, by omega⟩) (hd_mean ⟨0, by omega⟩)
  have hε := bool_mean_mem_Icc (he_bool ⟨0, by omega⟩) (he_mean ⟨0, by omega⟩)
  have hδ0 : 0 ≤ δ := hδ.1; have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2; have hε0 : 0 ≤ ε := hε.1
  have hp2 : (0 : ℝ) ≤ (p : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hp)
  have htr : 0 ≤ S.trace := by
    rw [← integral_norm_sq_eq_trace_covMatrix hX hXmean]; exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [show ∫ ω, (contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)) ^ 2 ∂μ =
      (δ ^ 2 * (1 - δ) * ε * ((p : ℝ) - 2) * σ_ξ ^ 2) • S +
        (δ * (1 - δ) * ε * σ_ξ ^ 2) • (S.trace • (1 : Matrix (Fin p) (Fin p) ℝ) +
          ((1 - δ) * ((p : ℝ) - 2)) • diagPart S) by
    rw [integral_contaminatedCrossMat_sq_eq hX hXmean hξ hξmean hξ_cov hd_meas he_meas hd_iIndep
      hd_bool he_bool hd_mean he_mean h_mutual]
    ext j k; by_cases hjk : j = k
    · subst hjk; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, offDiag_apply_diag,
        mul_zero, zero_add, Matrix.one_apply_eq, diagPart_apply_diag]; ring
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, offDiag_apply_ne _ hjk,
        Matrix.one_apply_ne hjk, diagPart_apply_ne _ hjk, mul_zero, add_zero]; rfl]
  have hc1 : 0 ≤ δ ^ 2 * (1 - δ) * ε * ((p : ℝ) - 2) * σ_ξ ^ 2 := by positivity
  have hc2 : 0 ≤ δ * (1 - δ) * ε * σ_ξ ^ 2 := by positivity
  have hc3 : 0 ≤ (1 - δ) * ((p : ℝ) - 2) := mul_nonneg h1δ hp2
  have htri1 := norm_add_le ((δ ^ 2 * (1 - δ) * ε * ((p : ℝ) - 2) * σ_ξ ^ 2) • S)
    ((δ * (1 - δ) * ε * σ_ξ ^ 2) •
      (S.trace • (1 : Matrix (Fin p) (Fin p) ℝ) + ((1 - δ) * ((p : ℝ) - 2)) • diagPart S))
  have htri2 := norm_add_le (S.trace • (1 : Matrix (Fin p) (Fin p) ℝ))
    (((1 - δ) * ((p : ℝ) - 2)) • diagPart S)
  rw [norm_smul, Real.norm_of_nonneg hc1, norm_smul, Real.norm_of_nonneg hc2] at htri1
  rw [norm_smul, Real.norm_of_nonneg htr, norm_smul, Real.norm_of_nonneg hc3] at htri2
  have hone := (mul_le_mul_of_nonneg_left
    (Matrix.l2_opNorm_one_le (n := Fin p) (𝕜 := ℝ)) htr).trans_eq (mul_one _)
  have hdiag := mul_le_mul_of_nonneg_left (l2_opNorm_diagPart_le S) hc3
  have hmul := mul_le_mul_of_nonneg_left (show ‖S.trace • (1 : Matrix (Fin p) (Fin p) ℝ) +
    ((1 - δ) * ((p : ℝ) - 2)) • diagPart S‖ ≤ S.trace + (1 - δ) * ((p : ℝ) - 2) * ‖S‖ by linarith)
    hc2
  nlinarith

/-- **Exact trace identity for Lemma 5 (`\label{lem:VarZi}`)**:
`(∫ ω, Z ω ^ 2 ∂μ).trace = 2 * δ * (1 - δ) * ε * ((p : ℝ) - 1) * σ_ξ ^ 2 * S.trace`. -/
theorem trace_integral_contaminatedCrossMat_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)}
    {δ ε σ_ξ : ℝ}
    (hX : MemLp X 2 μ) (hXmean : ∫ ω, X ω ∂μ = 0)
    (hξ : MemLp ξ 2 μ) (hξmean : ∫ ω, ξ ω ∂μ = 0)
    (hξ_cov : TauCeti.covMatrix (μ.map ξ) = σ_ξ ^ 2 • 1)
    (hd_meas : Measurable d) (he_meas : Measurable e)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ) (he_mean : ∀ j, ∫ ω, e ω j ∂μ = ε)
    (h_mutual : iIndepFun ![X, ξ, d, e] μ) :
    let S := TauCeti.covMatrix (μ.map X)
    (∫ ω, (contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)) ^ 2 ∂μ).trace =
      2 * δ * (1 - δ) * ε * ((p : ℝ) - 1) * σ_ξ ^ 2 * S.trace := by
  intro S
  rw [integral_contaminatedCrossMat_sq_eq hX hXmean hξ hξmean hξ_cov hd_meas he_meas hd_iIndep
    hd_bool he_bool hd_mean he_mean h_mutual, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    offDiag_apply_diag, mul_zero, zero_add, Matrix.one_apply_eq, diagPart_apply_diag, mul_one]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change δ * (1 - δ) * ε * σ_ξ ^ 2 * ((p : ℝ) * S.trace + ((p : ℝ) - 2) * S.trace) = _
  ring

end CrossVariance

/-! ### Section 3: Repaired Lemma 6 (`\label{lem:maxZi}`) and cross-term concentration -/

section CrossConcentration

variable {p n : ℕ}

private lemma l2_opNorm_outerProd_le (x y : EuclideanSpace ℝ (Fin p)) :
    ‖outerProd x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun v ↦ ?_
  have heq : (outerProd x y).toEuclideanLin v = ⟪y, v⟫ • x := by
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, outerProd_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change ‖(outerProd x y).toEuclideanLin v‖ ≤ ‖x‖ * ‖y‖ * ‖v‖
  rw [heq, norm_smul, Real.norm_eq_abs, mul_comm |⟪y, v⟫|]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (norm_nonneg x)).trans_eq (by ring)

private lemma norm_hadamardVec_le_of_bool {m x : EuclideanSpace ℝ (Fin p)}
    (hm : ∀ j, |m j| ≤ 1) : ‖hadamardVec m x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [hadamardVec_apply, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (m j)) (hm j) 2)

private lemma l2_opNorm_contaminatedCrossMat_le {d e X ξ : EuclideanSpace ℝ (Fin p)}
    (hd : ∀ j, d j = 0 ∨ d j = 1) (he : ∀ j, e j = 0 ∨ e j = 1) :
    ‖contaminatedCrossMat d e X ξ‖ ≤ 2 * ‖X‖ * ‖ξ‖ := by
  rw [contaminatedCrossMat_def]
  set u := hadamardVec d X
  set v := hadamardVec (WithLp.toLp 2 fun j ↦ (1 - d j) * e j) ξ
  have hu : ‖u‖ ≤ ‖X‖ := norm_hadamardVec_le_of_bool fun j ↦ by rcases hd j with h | h <;> simp [h]
  have hv : ‖v‖ ≤ ‖ξ‖ := norm_hadamardVec_le_of_bool fun j ↦ by
    rcases hd j with h | h <;> rcases he j with h' | h' <;> simp [h, h']
  have h1 := norm_add_le (outerProd u v) (outerProd v u)
  have h2 := l2_opNorm_outerProd_le u v; have h3 := l2_opNorm_outerProd_le v u
  have h4 : ‖u‖ * ‖v‖ ≤ ‖X‖ * ‖ξ‖ := mul_le_mul hu hv (norm_nonneg v) (norm_nonneg X)
  linarith

private lemma continuous_contaminatedCrossMat (p : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      contaminatedCrossMat q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp_rw [contaminatedCrossMat_apply]
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  fun_prop

private lemma single_contaminatedCrossMat_psi_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X ξ d e : Ω → EuclideanSpace ℝ (Fin p)}
    {S L : Matrix (Fin p) (Fin p) ℝ} {K_X K_ξ : ℝ}
    (hX : IsSubgaussianCovVec X μ K_X) (hξ : IsSubgaussianCovVec ξ μ K_ξ)
    (hS : TauCeti.covMatrix (μ.map X) = S) (hL : TauCeti.covMatrix (μ.map ξ) = L)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (he_bool : ∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1) :
    MemOrliczPsi 1 (fun ω ↦ ‖contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)‖) μ ∧
      psiOrliczNorm 1 (fun ω ↦ ‖contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)‖) μ ≤
        2 * K_X * K_ξ * Real.sqrt (S.trace * L.trace) := by
  have htrS : 0 ≤ S.trace := by
    rw [← hS, ← integral_norm_sq_eq_trace_covMatrix hX.2.1 hX.2.2.1]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hprod_mem : MemOrliczPsi 1 (fun ω ↦ ‖X ω‖ * ‖ξ ω‖) μ :=
    memOrliczPsi_one_mul_of_memOrliczPsi_two hX.2.1.aestronglyMeasurable.norm
      hξ.2.1.aestronglyMeasurable.norm hX.memOrliczPsi_two_norm hξ.memOrliczPsi_two_norm
  have hae : ∀ᵐ ω ∂μ,
      |‖contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)‖| ≤ |2 * (‖X ω‖ * ‖ξ ω‖)| := by
    filter_upwards [ae_all_iff.mpr hd_bool, ae_all_iff.mpr he_bool] with ω hd he
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    exact (l2_opNorm_contaminatedCrossMat_le hd he).trans_eq (by ring)
  have h2mem : MemOrliczPsi 1 (fun ω ↦ 2 * (‖X ω‖ * ‖ξ ω‖)) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul zero_lt_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hprod_mem
  refine ⟨ne_top_of_le_ne_top h2mem (eOrliczPsiNorm_mono_ae zero_lt_one hae), ?_⟩
  have h1 := psiOrliczNorm_mono_ae zero_lt_one h2mem hae
  rw [psiOrliczNorm_const_mul zero_lt_one, abs_of_nonneg zero_le_two] at h1
  have h2 := psiOrliczNorm_one_mul_le_mul_psiOrliczNorm_two hX.2.1.aestronglyMeasurable.norm
    hξ.2.1.aestronglyMeasurable.norm hX.memOrliczPsi_two_norm hξ.memOrliczPsi_two_norm
  have h3 := hX.psiOrliczNorm_two_norm_le; rw [hS] at h3
  have h4 := hξ.psiOrliczNorm_two_norm_le; rw [hL] at h4
  have hmul : psiOrliczNorm 2 (fun ω ↦ ‖X ω‖) μ * psiOrliczNorm 2 (fun ω ↦ ‖ξ ω‖) μ ≤
      (K_X * Real.sqrt S.trace) * (K_ξ * Real.sqrt L.trace) :=
    mul_le_mul h3 h4 (psiOrliczNorm_nonneg 2 _ _) (mul_nonneg hX.1.le (Real.sqrt_nonneg _))
  calc psiOrliczNorm 1 (fun ω ↦ ‖contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)‖) μ
      ≤ 2 * psiOrliczNorm 1 (fun ω ↦ ‖X ω‖ * ‖ξ ω‖) μ := h1
    _ ≤ 2 * (psiOrliczNorm 2 (fun ω ↦ ‖X ω‖) μ * psiOrliczNorm 2 (fun ω ↦ ‖ξ ω‖) μ) :=
        mul_le_mul_of_nonneg_left h2 zero_le_two
    _ ≤ 2 * ((K_X * Real.sqrt S.trace) * (K_ξ * Real.sqrt L.trace)) :=
        mul_le_mul_of_nonneg_left hmul zero_le_two
    _ = 2 * K_X * K_ξ * Real.sqrt (S.trace * L.trace) := by
        linear_combination (2 * K_X * K_ξ) * (Real.sqrt_mul htrS L.trace).symm

/-- **Repaired Lemma 6 (`\label{lem:maxZi}`)**: there exists an absolute constant `C > 0` such that
for all `1 ≤ n`, covariance-adaptive sub-Gaussian vectors `X_i, ξ_i` with covariances `S, L`, and
measurable `{0, 1}`-valued masks `d_i, e_i`,
`‖⨆ i, ‖contaminatedCrossMat (d i) (e i) (X i) (ξ i)‖‖_{ψ_1} ≤
  C * K_X * K_ξ * √(S.trace * L.trace) * log (max 2 n)`. -/
theorem psiOrliczNorm_max_contaminatedCrossMat_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ}, 1 ≤ n →
        ∀ {X ξ d e : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
          {S L : Matrix (Fin p) (Fin p) ℝ} {K_X K_ξ : ℝ},
          (∀ i, IsSubgaussianCovVec (X i) μ K_X) →
          (∀ i, IsSubgaussianCovVec (ξ i) μ K_ξ) →
          (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) →
          (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = L) →
          (∀ i, Measurable (d i)) → (∀ i, Measurable (e i)) →
          (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) →
          (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) →
          MemOrliczPsi 1
            (fun ω ↦ ⨆ i : Fin n, ‖contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)‖) μ ∧
          psiOrliczNorm 1
            (fun ω ↦ ⨆ i : Fin n, ‖contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)‖) μ ≤
              C * K_X * K_ξ * Real.sqrt (S.trace * L.trace) * Real.log (max 2 (n : ℝ)) := by
  obtain ⟨K_pis, hK_pis, hpis⟩ := exists_pisier_max_psiOrliczNorm_le_max_two zero_lt_one
  refine ⟨2 * K_pis, mul_pos two_pos hK_pis,
    fun {Ω} _ {μ} _ {p n} hn {X ξ d e S L K_X K_ξ} hX hξ hS hL hd_m he_m hd_b he_b ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Y : Fin n → Ω → ℝ := fun i ω ↦ ‖contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)‖
  have hY_nn (i : Fin n) (ω : Ω) : 0 ≤ Y i ω := norm_nonneg _
  have hY_aesm (i : Fin n) : AEStronglyMeasurable (Y i) μ :=
    ((continuous_norm.comp (continuous_contaminatedCrossMat p)).measurable.comp_aemeasurable <|
      (hd_m i).aemeasurable.prodMk <| (he_m i).aemeasurable.prodMk <|
        (hX i).2.1.aestronglyMeasurable.aemeasurable.prodMk
          (hξ i).2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hsingle (i : Fin n) :=
    single_contaminatedCrossMat_psi_one (hX i) (hξ i) (hS i) (hL i) (hd_b i) (he_b i)
  have hsup_eq : (fun ω ↦ ⨆ i : Fin n, Y i ω) =
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y i ω|) := funext fun ω ↦
    le_antisymm
      (Real.iSup_le (f := fun i : Fin n ↦ Y i ω) (fun i ↦ by
        rw [← abs_of_nonneg (hY_nn i ω)]
        exact Finset.le_sup' (fun j ↦ |Y j ω|) (Finset.mem_univ i))
        (le_trans (abs_nonneg _)
          (Finset.le_sup' (fun j ↦ |Y j ω|) (Finset.mem_univ ⟨0, by omega⟩))))
      (Finset.sup'_le _ _ fun i _ ↦ by
        rw [abs_of_nonneg (hY_nn i ω)]
        exact le_ciSup (f := fun j : Fin n ↦ Y j ω) (Set.finite_range _).bddAbove i)
  have hsup_mem : MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, Y i ω) μ :=
    ne_top_of_le_ne_top (memOrliczPsi_one_sum Finset.univ (fun i _ ↦ hY_aesm i) fun i _ ↦
      (hsingle i).1) <| eOrliczPsiNorm_mono_ae zero_lt_one <| .of_forall fun ω ↦ by
        rw [abs_of_nonneg (Real.iSup_nonneg fun i ↦ hY_nn i ω),
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hY_nn i ω)]
        exact Real.iSup_le (f := fun i : Fin n ↦ Y i ω)
          (fun i ↦ Finset.single_le_sum (fun j _ ↦ hY_nn j ω) (Finset.mem_univ i))
          (Finset.sum_nonneg fun i _ ↦ hY_nn i ω)
  refine ⟨hsup_mem, ?_⟩
  have hbound := hpis hn Y hY_aesm (fun i ↦ (hsingle i).1)
  dsimp only at hbound
  rw [← hsup_eq, div_one, Real.rpow_one, Nat.cast_max, Nat.cast_ofNat, max_comm] at hbound
  exact hbound.trans <|
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i _ ↦ (hsingle i).2) hK_pis.le)
      (Real.log_nonneg (le_trans one_le_two (le_max_left 2 (n : ℝ))))).trans_eq (by ring)

private lemma posSemidef_integral_sq_of_isSymm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → Matrix (Fin p) (Fin p) ℝ} (hM_symm : ∀ ω, (M ω).IsSymm)
    (hM_int : ∀ j k, Integrable (fun ω ↦ ((M ω) ^ 2) j k) μ) :
    (∫ ω, (M ω) ^ 2 ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ?_)
    fun v ↦ ?_
  · ext j k
    rw [Matrix.transpose_apply, integral_matrix_apply hM_int k j, integral_matrix_apply hM_int j k]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hsym : ((M ω) ^ 2).IsSymm := by
      rw [sq, Matrix.IsSymm, Matrix.transpose_mul, (hM_symm ω).eq]
    exact congr_fun (congr_fun hsym j) k
  · let q : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
        map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    change q (∫ ω, (M ω) ^ 2 ∂μ) ≥ 0
    rw [← q.integral_comp_comm (integrable_matrix_of_entries hM_int)]
    refine integral_nonneg fun ω ↦ ?_
    have hpsd : ((M ω) ^ 2).PosSemidef := by
      have hH : (M ω)ᴴ = M ω := Matrix.isHermitian_iff_isSymm.mpr (hM_symm ω)
      rw [sq]; have h := Matrix.posSemidef_conjTranspose_mul_self (M ω); rwa [hH] at h
    exact hpsd.dotProduct_mulVec_nonneg v

/-- **Cross-term Matrix Bernstein concentration (`\eqref{eq:proof_contaminated_proofbis}`)**:
there exists an absolute constant `C > 0` such that for all `p : ℕ`, `1 ≤ n`, `δ, ε ∈ [0, 1]`,
independent contaminated samples `(X_i, ξ_i, d_i, e_i)` with covariance-adaptive sub-Gaussian
`X_i` (covariance `S`) and isotropic `ξ_i` (covariance `σ_ξ ^ 2 • 1`), and every `t > 0`,
the empirical cross-covariance average concentrates with probability at least `1 - exp (-t)`. -/
theorem contaminated_cross_sampleCov_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ}, 1 ≤ n →
        ∀ {δ ε σ_ξ K_X K_ξ : ℝ}, 0 ≤ δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
        ∀ {X ξ d e : Fin n → Ω → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ},
          iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ →
          (∀ i, IsSubgaussianCovVec (X i) μ K_X) →
          (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) →
          (∀ i, IsSubgaussianCovVec (ξ i) μ K_ξ) →
          (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = σ_ξ ^ 2 • 1) →
          (∀ i, Measurable (d i)) → (∀ i, Measurable (e i)) →
          (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
          (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) →
          (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) →
          (∀ i j, ∫ ω, d i ω j ∂μ = δ) → (∀ i j, ∫ ω, e i ω j ∂μ = ε) →
          (∀ i, iIndepFun ![X i, ξ i, d i, e i] μ) →
          ∀ t : ℝ, 0 < t →
            1 - Real.exp (-t) ≤
              μ.real {ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
                  contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)‖ ≤
                C * (Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 *
                      (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) * (t + Real.log (max 2 (p : ℝ))) /
                      (n : ℝ)) +
                    K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) *
                      Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ)))} := by
  obtain ⟨C_bern, hC_bern, hbern⟩ := Matrix.exists_unbounded_intrinsic_matrix_bernstein_of_var
  obtain ⟨C_max, hC_max, hmax⟩ := psiOrliczNorm_max_contaminatedCrossMat_le
  refine ⟨C_bern * max 1 C_max, mul_pos hC_bern (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    fun {Ω} _ {μ} _ {p n} hn {δ ε σ_ξ K_X K_ξ} hδ0 hδ1 hε0 hε1 {X ξ d e S} hsample
      hX hS hξ hξ_cov hd_m he_m hd_ind hd_b he_b hd_mean he_mean h_mut t ht ↦ ?_⟩
  set i₀ : Fin n := ⟨0, by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKX_pos : 0 < K_X := (hX i₀).1; have hKξ_pos : 0 < K_ξ := (hξ i₀).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogp : 0 < Real.log (max 2 (p : ℝ)) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log two_pos (le_max_left _ _))
  have hlogn : 0 < Real.log (max 2 (n : ℝ)) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log two_pos (le_max_left _ _))
  have htrS : 0 ≤ S.trace := by
    rw [← hS i₀, ← integral_norm_sq_eq_trace_covMatrix (hX i₀).2.1 (hX i₀).2.2.1]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hp : 2 ≤ p
  · let Z : Fin n → Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun i ω ↦ contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)
    let A : Fin n → Ω → Matrix (Fin p) (Fin p) ℝ := fun i ω ↦ (n : ℝ)⁻¹ • Z i ω
    have hA_ind : iIndepFun A μ :=
      hsample.comp (fun _ q ↦ (n : ℝ)⁻¹ • contaminatedCrossMat q.2.2.1 q.2.2.2 q.1 q.2.1) fun _ ↦
        (((continuous_contaminatedCrossMat p).comp
          ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
              (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))).const_smul
          (n : ℝ)⁻¹).measurable
    have hA_aem (i : Fin n) : AEMeasurable (A i) μ :=
      ((continuous_contaminatedCrossMat p).const_smul (n : ℝ)⁻¹).measurable.comp_aemeasurable <|
        (hd_m i).aemeasurable.prodMk <| (he_m i).aemeasurable.prodMk <|
          (hX i).2.1.aestronglyMeasurable.aemeasurable.prodMk
            (hξ i).2.1.aestronglyMeasurable.aemeasurable
    have hA_mean (i : Fin n) : ∫ ω, A i ω ∂μ = 0 := by
      dsimp only [A]; rw [integral_smul, integral_contaminatedCrossMat_eq_zero (B := 1)
        (hX i).2.1 (hX i).2.2.1 (hξ i).2.1 (hd_m i) (he_m i)
        (fun j ↦ (hd_b i j).mono fun ω h ↦ by rcases h with h | h <;> simp [h])
        (fun j ↦ (he_b i j).mono fun ω h ↦ by rcases h with h | h <;> simp [h]) (h_mut i),
        smul_zero]
    set V : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ∫ ω, (Z i₀ ω) ^ 2 ∂μ
    have hV_psd : V.PosSemidef :=
      (posSemidef_integral_sq_of_isSymm (fun ω ↦ isSymm_contaminatedCrossMat _ _ _ _)
        (integrable_contaminatedCrossMat_sq_entry (hX i₀).2.1 (hξ i₀).2.1 (hd_m i₀) (he_m i₀)
          (hd_b i₀) (he_b i₀) (h_mut i₀))).smul (inv_nonneg.mpr hn_pos.le)
    have hZsq_eq (i : Fin n) : ∫ ω, (Z i ω) ^ 2 ∂μ = ∫ ω, (Z i₀ ω) ^ 2 ∂μ := by
      rw [integral_contaminatedCrossMat_sq_eq (hX i).2.1 (hX i).2.2.1 (hξ i).2.1 (hξ i).2.2.1
          (hξ_cov i) (hd_m i) (he_m i) (hd_ind i) (hd_b i) (he_b i) (hd_mean i) (he_mean i)
          (h_mut i),
        integral_contaminatedCrossMat_sq_eq (hX i₀).2.1 (hX i₀).2.2.1 (hξ i₀).2.1 (hξ i₀).2.2.1
          (hξ_cov i₀) (hd_m i₀) (he_m i₀) (hd_ind i₀) (hd_b i₀) (he_b i₀) (hd_mean i₀)
          (he_mean i₀) (h_mut i₀), hS i, hS i₀]
    have hV_le : ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V := by
      have hAi (i : Fin n) : ∫ ω, (A i ω) ^ 2 ∂μ = ((n : ℝ)⁻¹ ^ 2) • ∫ ω, (Z i₀ ω) ^ 2 ∂μ := by
        simp_rw [A, smul_pow, integral_smul, hZsq_eq i]
      rw [show ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ = V by
        simp_rw [hAi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; field_simp [hn_pos.ne']]
    have hV_norm : ‖V‖ ≤ δ * (1 - δ) * ε * σ_ξ ^ 2 *
        (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) / (n : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div,
        max_eq_right (sub_nonneg.mpr (by exact_mod_cast hp))]
      have h1 := l2_opNorm_integral_contaminatedCrossMat_sq_le hp (hX i₀).2.1 (hX i₀).2.2.1
        (hξ i₀).2.1 (hξ i₀).2.2.1 (hξ_cov i₀) (hd_m i₀) (he_m i₀) (hd_ind i₀) (hd_b i₀) (he_b i₀)
        (hd_mean i₀) (he_mean i₀) (h_mut i₀)
      rw [hS i₀] at h1; exact div_le_div_of_nonneg_right h1 hn_pos.le
    have hV_dim : V.intrinsicDim ≤ (p : ℝ) := by
      rw [← effectiveRank_eq_intrinsicDim]
      exact (effectiveRank_le_rank_of_posSemidef hV_psd).trans
        (Nat.cast_le.mpr (Matrix.rank_le_width V))
    have hlog_dim : Real.log (max 2 V.intrinsicDim) ≤ Real.log (max 2 (p : ℝ)) :=
      Real.log_le_log (lt_of_lt_of_le two_pos (le_max_left _ _)) (max_le_max_left 2 hV_dim)
    have hmax_Z := hmax hn hX hξ hS hξ_cov hd_m he_m hd_b he_b
    have hLtr : (σ_ξ ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)).trace = (p : ℝ) * σ_ξ ^ 2 := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set M : ℝ := (n : ℝ)⁻¹ * (C_max * K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) *
      Real.log (max 2 (n : ℝ)))
    have hM_nn : 0 ≤ M := by positivity
    have hsupA_eq : (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) =
        fun ω ↦ (n : ℝ)⁻¹ * ⨆ i : Fin n, ‖Z i ω‖ := funext fun ω ↦ by
      have : Nonempty (Fin n) := ⟨i₀⟩
      simp_rw [A, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact (Real.mul_iSup_of_nonneg (inv_nonneg.mpr hn_pos.le) _).symm
    have hM_mem : MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ := by
      rw [hsupA_eq, memOrliczPsi_iff, eOrliczPsiNorm_const_mul zero_lt_one]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmax_Z.1
    have hM_le : psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ≤ M := by
      rw [hsupA_eq, psiOrliczNorm_const_mul zero_lt_one, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      have h2 := hmax_Z.2
      rwa [hLtr, show S.trace * ((p : ℝ) * σ_ξ ^ 2) = σ_ξ ^ 2 * (p : ℝ) * S.trace by ring] at h2
    refine (hbern hA_ind hA_aem
      (fun _ ↦ .of_forall fun _ ↦ (isSymm_contaminatedCrossMat _ _ _ _).smul _)
      hA_mean hV_psd hV_le hM_nn hM_mem hM_le t ht).trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [show (n : ℝ)⁻¹ • ∑ i : Fin n, Z i ω = ∑ i : Fin n, A i ω from Finset.smul_sum]
    refine hω.trans ?_
    have hterm1 : Real.sqrt (‖V‖ * (t + Real.log (max 2 V.intrinsicDim))) ≤
        max 1 C_max * Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 *
          (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) * (t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) := by
      refine (Real.sqrt_le_sqrt ?_).trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left 1 C_max))
      exact (mul_le_mul hV_norm (add_le_add le_rfl hlog_dim)
        (add_nonneg ht.le (Real.log_nonneg (le_trans one_le_two (le_max_left _ _))))
        (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hδ0 (sub_nonneg.mpr hδ1)) hε0)
          (sq_nonneg σ_ξ)) (add_nonneg htrS (mul_nonneg (le_max_left _ _) (norm_nonneg S))))
          hn_pos.le)).trans_eq (by ring)
    have hterm2 : M * (t + Real.log (max 2 V.intrinsicDim)) ≤
        max 1 C_max * (K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) *
          Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))) :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog_dim) hM_nn).trans <|
        (show M * (t + Real.log (max 2 (p : ℝ))) =
          C_max * (K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) *
            Real.log (max 2 (n : ℝ)) * ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ))) by
          dsimp only [M]; ring).le.trans
            (mul_le_mul_of_nonneg_right (le_max_right 1 C_max) (by positivity))
    have hsum_le := add_le_add hterm1 hterm2; rw [← mul_add] at hsum_le
    exact (mul_le_mul_of_nonneg_left hsum_le hC_bern.le).trans_eq (by ring)
  · set RHS : ℝ := C_bern * max 1 C_max *
      (Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 * (S.trace + max 0 ((p : ℝ) - 2) * ‖S‖) *
          (t + Real.log (max 2 (p : ℝ))) / (n : ℝ)) +
        K_X * K_ξ * Real.sqrt (σ_ξ ^ 2 * (p : ℝ) * S.trace) * Real.log (max 2 (n : ℝ)) *
          ((t + Real.log (max 2 (p : ℝ))) / (n : ℝ)))
    have hRHS_nn : 0 ≤ RHS :=
      mul_nonneg (mul_nonneg hC_bern.le (le_trans zero_le_one (le_max_left _ _)))
        (add_nonneg (Real.sqrt_nonneg _) (by positivity))
    have hae_univ : ({ω | ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
        contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω)‖ ≤ RHS}) =ᵐ[μ] (Set.univ : Set Ω) := by
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hd_b i)] with ω hd
      have hZ0 : ∀ i : Fin n, contaminatedCrossMat (d i ω) (e i ω) (X i ω) (ξ i ω) = 0 := fun i ↦ by
        ext j k; have hjk : j = k := Fin.ext (by omega); subst hjk
        exact contaminatedCrossMat_apply_diag (hd i j)
      simp only [Set.mem_univ, hZ0, Finset.sum_const_zero, smul_zero, norm_zero]
      exact iff_true_intro hRHS_nn
    rw [measureReal_congr hae_univ, probReal_univ]; linarith [Real.exp_pos (-t)]

end CrossConcentration

end Papers.arxiv_2306_00752
