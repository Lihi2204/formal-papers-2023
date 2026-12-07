module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v3), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.MatrixBernstein.Unbounded
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_00752.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Operator-Norm Upper Bounds Under Missing Values: Second-Moment Matrix Bounds (Appendix F.2)

Formalization of Lemma 3 (`main.tex:774-779`, the first lemma of Appendix F.2
`\label{proof:heterogeneous}`) in `arXiv:2306.00752v3`, bounding the operator norms and traces of
`E[(diag(Y Yᵀ))²]` and `E[(off(Y Yᵀ))²]` under heterogeneous MAR missingness for covariance-adaptive
sub-Gaussian vectors, together with a finite-support heavy-kurtosis `L²` counterexample
(`not_l2_opNorm_integral_diagPart_outerProd_sq_le_without_subgaussian`) showing that the
sub-Gaussian fourth-moment assumption invoked in the proof (`main.tex:823, 855, 860, 877`) cannot
be omitted from
the statement, proved under standard Lean axioms.

## Main declarations

* **Appendix F.2, First Lemma (Lemma 3)**: `l2_opNorm_integral_diagPart_outerProd_sq_le`,
  `trace_integral_diagPart_outerProd_sq_le`, `trace_integral_offDiag_outerProd_sq_le`,
  `l2_opNorm_integral_offDiag_outerProd_sq_le`.
* **Sharpness Counterexample without Sub-Gaussianity**:
  `not_l2_opNorm_integral_diagPart_outerProd_sq_le_without_subgaussian`.

## Source correspondence

* Appendix F.2 (`\label{proof:heterogeneous}`), Lemma 3 (`main.tex:774-779`):
  `l2_opNorm_integral_offDiag_outerProd_sq_le`, `trace_integral_offDiag_outerProd_sq_le`,
  `l2_opNorm_integral_diagPart_outerProd_sq_le`, `trace_integral_diagPart_outerProd_sq_le`,
  `not_l2_opNorm_integral_diagPart_outerProd_sq_le_without_subgaussian`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2306_00752

/-! ### Section 1: Elementary moment, Bernoulli, and matrix helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

private lemma proj_meas_u (j : Fin p) :
    Measurable (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin p) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma memLp_coord_u {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (j : Fin p) : MemLp (fun ω ↦ X ω j) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX

private lemma memLp_coord_four {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) (j : Fin p) :
    MemLp (fun ω ↦ X ω j) 4 μ := by
  have h1 : MemOrliczPsi 2 (fun ω ↦ X ω j) μ := by
    have he : ∀ ω, ⟪X ω, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = X ω j := fun ω ↦ by
      simp [EuclideanSpace.inner_single_right]
    simpa only [he] using (hX.2.2.2 (EuclideanSpace.single j (1 : ℝ))).1
  exact h1.memLp two_pos (memLp_coord_u hX.2.1 j).aestronglyMeasurable 4

private lemma integrable_coord_pow_four {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) (j : Fin p) :
    Integrable (fun ω ↦ (X ω j) ^ 4) μ := by
  have h4 := (memLp_coord_four hX j).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  simpa only [Real.norm_eq_abs, even_two.pow_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using h4

private lemma integrable_coord_sq_mul_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) (j k : Fin p) :
    Integrable (fun ω ↦ (X ω j) ^ 2 * (X ω k) ^ 2) μ := by
  have h2j : MemLp (fun ω ↦ (X ω j) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      ((continuous_pow 2).comp_aestronglyMeasurable
        (memLp_coord_u hX.2.1 j).aestronglyMeasurable)).mpr
      (by simpa only [Real.norm_eq_abs, sq_abs, ← pow_mul] using integrable_coord_pow_four hX j)
  have h2k : MemLp (fun ω ↦ (X ω k) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      ((continuous_pow 2).comp_aestronglyMeasurable
        (memLp_coord_u hX.2.1 k).aestronglyMeasurable)).mpr
      (by simpa only [Real.norm_eq_abs, sq_abs, ← pow_mul] using integrable_coord_pow_four hX k)
  exact h2j.integrable_mul h2k

private lemma integrable_coord_four_prod {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K)
    (a b c e : Fin p) : Integrable (fun ω ↦ X ω a * X ω b * X ω c * X ω e) μ := by
  have h1 : MemLp (fun ω ↦ X ω a * X ω b) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      ((memLp_coord_u hX.2.1 a).aestronglyMeasurable.mul
        (memLp_coord_u hX.2.1 b).aestronglyMeasurable)).mpr ?_
    refine (integrable_coord_sq_mul_sq hX a b).congr (.of_forall fun ω ↦ ?_)
    change (X ω a) ^ 2 * (X ω b) ^ 2 = ‖X ω a * X ω b‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
  have h2 : MemLp (fun ω ↦ X ω c * X ω e) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      ((memLp_coord_u hX.2.1 c).aestronglyMeasurable.mul
        (memLp_coord_u hX.2.1 e).aestronglyMeasurable)).mpr ?_
    refine (integrable_coord_sq_mul_sq hX c e).congr (.of_forall fun ω ↦ ?_)
    change (X ω c) ^ 2 * (X ω e) ^ 2 = ‖X ω c * X ω e‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
  refine (h1.integrable_mul h2).congr (.of_forall fun ω ↦ ?_)
  change (X ω a * X ω b) * (X ω c * X ω e) = X ω a * X ω b * X ω c * X ω e; ring

private lemma integrable_norm_pow_four {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ := by
  have h4 := (hX.memOrliczPsi_two_norm.memLp two_pos hX.2.1.aestronglyMeasurable.norm
    4).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h4

private lemma memLp_norm_sq_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K) :
    MemLp (fun ω ↦ ‖X ω‖ ^ 2) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    ((continuous_pow 2).comp_aestronglyMeasurable hX.2.1.aestronglyMeasurable.norm)).mpr
    (by simpa only [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul] using integrable_norm_pow_four hX)

private lemma memLp_inner_sq_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} (hX : IsSubgaussianCovVec X μ K)
    (v : EuclideanSpace ℝ (Fin p)) : MemLp (fun ω ↦ ⟪X ω, v⟫_ℝ ^ 2) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪X ω, v⟫_ℝ) μ := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ v).continuous.comp_aestronglyMeasurable hX.2.1.aestronglyMeasurable
  have h4 := ((hX.2.2.2 v).1.memLp two_pos hm 4).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  refine (memLp_two_iff_integrable_sq_norm ((continuous_pow 2).comp_aestronglyMeasurable hm)).mpr ?_
  refine h4.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hf_abs : MemLp (fun ω ↦ |f ω|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hf.abs
  have hg_abs : MemLp (fun ω ↦ |g ω|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact hg.abs
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun ω ↦ abs_nonneg (f ω)) (ae_of_all _ fun ω ↦ abs_nonneg (g ω))
    hf_abs hg_abs
  have hle : ∫ ω, f ω * g ω ∂μ ≤ ∫ ω, |f ω| * |g ω| ∂μ :=
    integral_mono (hf.integrable_mul hg) (hf.abs.integrable_mul hg.abs)
      fun ω ↦ by rw [← abs_mul]; exact le_abs_self _
  refine hle.trans (hcs.trans_eq ?_)
  simp only [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow, one_div]

private lemma covMatrix_diag_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (j : Fin p) :
    0 ≤ TauCeti.covMatrix (μ.map X) j j := by
  rw [covMatrix_map_apply_eq_integral_mul hX hmean j j]
  exact integral_nonneg fun ω ↦ mul_self_nonneg (X ω j)

private lemma covMatrix_diag_le_norm {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) (j : Fin p) :
    TauCeti.covMatrix (μ.map X) j j ≤ ‖TauCeti.covMatrix (μ.map X)‖ := by
  have h := Matrix.norm_apply_le_l2_opNorm (TauCeti.covMatrix (μ.map X)) j j
  rwa [Real.norm_of_nonneg (covMatrix_diag_nonneg hX hmean j)] at h

private lemma covMatrix_trace_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    0 ≤ (TauCeti.covMatrix (μ.map X)).trace :=
  Finset.sum_nonneg fun j _ ↦ covMatrix_diag_nonneg hX hmean j

private lemma covMatrix_posSemidef {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    (TauCeti.covMatrix (μ.map X)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ?_)
    fun v ↦ ?_
  · ext j k
    rw [Matrix.transpose_apply, covMatrix_map_apply_eq_integral_mul hX hmean k j,
      covMatrix_map_apply_eq_integral_mul hX hmean j k]
    exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  · let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
    have hq : star v ⬝ᵥ TauCeti.covMatrix (μ.map X) *ᵥ v =
        ⟪u, (TauCeti.covMatrix (μ.map X)).toEuclideanLin u⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct_comm]
    rw [hq, ← integral_inner_sq_eq_quadForm_covMatrix hX hmean u]
    exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma delta_nonneg_le_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ}
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j : Fin p) : 0 ≤ δ j ∧ δ j ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [← hd_mean j]
    exact integral_nonneg_of_ae ((hd_bool j).mono fun ω h ↦ by
      change (0 : ℝ) ≤ d ω j; rcases h with h | h <;> linarith)
  · rw [← hd_mean j]
    have hle : ∫ ω, d ω j ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := by
      by_cases hint : Integrable (fun ω ↦ d ω j) μ
      · exact integral_mono_ae hint (integrable_const 1)
          ((hd_bool j).mono fun ω h ↦ by change d ω j ≤ 1; rcases h with h | h <;> linarith)
      · rw [integral_undef hint]; exact integral_nonneg fun _ ↦ zero_le_one
    simpa only [integral_const, probReal_univ, one_smul] using hle

private lemma integral_bernoulli_triple {μ : Measure Ω}
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ}
    (hd_meas : Measurable d) (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j)
    {k m r : Fin p} (hmk : m ≠ k) (hrk : r ≠ k) :
    ∫ ω, d ω k * d ω m * d ω r ∂μ =
      if m = r then δ k * δ m else δ k * δ m * δ r := by
  have hdm (j : Fin p) : Measurable (fun ω ↦ d ω j) := (proj_meas_u j).comp hd_meas
  by_cases hmr : m = r
  · subst hmr; simp only [↓reduceIte]
    have hsq : (fun ω ↦ d ω k * d ω m * d ω m) =ᵐ[μ] fun ω ↦ d ω k * d ω m :=
      (hd_bool m).mono fun ω hm ↦ by rcases hm with h | h <;> simp [h]
    rw [integral_congr_ae hsq,
      (hd_iIndep.indepFun hmk.symm).integral_fun_mul_eq_mul_integral
        (hdm k).aestronglyMeasurable (hdm m).aestronglyMeasurable, hd_mean k, hd_mean m]
  · simp only [hmr, ↓reduceIte]
    have hkm_r : IndepFun (fun ω ↦ (d ω k, d ω m)) (fun ω ↦ d ω r) μ :=
      hd_iIndep.indepFun_prodMk (fun j ↦ hdm j) k m r hrk.symm hmr
    have hind : IndepFun (fun ω ↦ d ω k * d ω m) (fun ω ↦ d ω r) μ :=
      hkm_r.comp (measurable_fst.mul measurable_snd) measurable_id
    rw [hind.integral_fun_mul_eq_mul_integral ((hdm k).mul (hdm m)).aestronglyMeasurable
        (hdm r).aestronglyMeasurable,
      (hd_iIndep.indepFun hmk.symm).integral_fun_mul_eq_mul_integral
        (hdm k).aestronglyMeasurable (hdm m).aestronglyMeasurable,
      hd_mean k, hd_mean m, hd_mean r]

private lemma integrable_matrix_of_entries {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : ∀ j k : Fin p, Integrable (fun ω ↦ f ω j k) μ) : Integrable f μ := by
  have heq : f = fun ω ↦ ∑ j : Fin p, ∑ k : Fin p, (f ω j k) • Matrix.single j k (1 : ℝ) := by
    ext ω j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
      (fun h ↦ absurd (Finset.mem_univ j) h),
      Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp
  rw [heq]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ (hf j k).smul_const _

private lemma integral_matrix_apply {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : Integrable f μ) (j k : Fin p) :
    (∫ ω, f ω ∂μ) j k = ∫ ω, f ω j k ∂μ := by
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M j k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (L.integral_comp_comm hf).symm

private lemma integral_matrix_trace {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : Integrable f μ) : (∫ ω, f ω ∂μ).trace = ∫ ω, (f ω).trace ∂μ := by
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := Matrix.trace_smul }
  exact (L.integral_comp_comm hf).symm

private lemma isSymm_integral_mat {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : Integrable f μ) (hsym : ∀ᵐ ω ∂μ, (f ω).IsSymm) : (∫ ω, f ω ∂μ).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply, integral_matrix_apply hf k j, integral_matrix_apply hf j k]
  exact integral_congr_ae (hsym.mono fun ω hω ↦ by
    simpa [Matrix.IsSymm] using congr_fun (congr_fun hω j) k)

private lemma posSemidef_integral_mat {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : Integrable f μ) (hpsd : ∀ᵐ ω ∂μ, (f ω).PosSemidef) : (∫ ω, f ω ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_integral_mat hf
      (hpsd.mono fun _ h ↦ Matrix.isHermitian_iff_isSymm.mp h.1))) fun v ↦ ?_
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hcomm : star v ⬝ᵥ (∫ ω, f ω ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ f ω *ᵥ v) ∂μ :=
    (L.integral_comp_comm hf).symm
  rw [hcomm]
  exact integral_nonneg_of_ae (hpsd.mono fun _ h ↦ h.re_dotProduct_nonneg v)

private lemma l2_opNorm_le_of_posSemidef_quadForm {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) {B : ℝ} (hB : 0 ≤ B)
    (hquad : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 → ⟪u, M.toEuclideanLin u⟫_ℝ ≤ B) :
    ‖M‖ ≤ B := by
  by_cases hp : p = 0
  · subst hp; have h0 : M = 0 := Subsingleton.elim _ _; simp [h0, hB]
  · have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
    rw [← hM.lambdaMax_eq_norm]
    obtain ⟨i, hi⟩ := hM.isHermitian.exists_eigenvalues_eq_lambdaMax
    let u : EuclideanSpace ℝ (Fin p) := hM.isHermitian.eigenvectorBasis i
    have hu : ‖u‖ = 1 := hM.isHermitian.eigenvectorBasis.norm_eq_one i
    have heig : M.toEuclideanLin u = hM.isHermitian.eigenvalues i • u := by
      apply WithLp.ofLp_injective 2
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        RCLike.real_smul_eq_coe_smul, u] using hM.isHermitian.mulVec_eigenvectorBasis i
    have hval : ⟪u, M.toEuclideanLin u⟫_ℝ = M.lambdaMax := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hi]
    exact hval ▸ hquad u hu

private lemma integrable_bounded_mul_u {μ : Measure Ω} {b f : Ω → ℝ} {C : ℝ}
    (hb_m : AEStronglyMeasurable b μ) (hb_le : ∀ᵐ ω ∂μ, |b ω| ≤ C) (hf : Integrable f μ) :
    Integrable (fun ω ↦ b ω * f ω) μ := by
  refine (hf.norm.const_mul (max C 0)).mono' (hb_m.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hb_le] with ω hω
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left _ _)) (abs_nonneg _)

private lemma abs_mul_le_one_of_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma outerProd_mcarObs_sq_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) :
    Integrable (fun ω ↦
      (offDiag (outerProd (mcarObs (d ω) (X ω)) (mcarObs (d ω) (X ω)))) ^ 2) μ ∧
    Integrable (fun ω ↦
      (diagPart (outerProd (mcarObs (d ω) (X ω)) (mcarObs (d ω) (X ω)))) ^ 2) μ := by
  have hdm (j : Fin p) : Measurable (fun ω ↦ d ω j) := (proj_meas_u j).comp hd_meas
  have hd_abs (j : Fin p) : ∀ᵐ ω ∂μ, |d ω j| ≤ 1 :=
    (hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h]
  refine ⟨integrable_matrix_of_entries fun j k ↦ ?_, integrable_matrix_of_entries fun j k ↦ ?_⟩
  · have heq : (fun ω ↦ ((offDiag (outerProd (mcarObs (d ω) (X ω))
        (mcarObs (d ω) (X ω)))) ^ 2) j k) = fun ω ↦ ∑ m : Fin p,
          (if j = m ∨ m = k then (0 : ℝ) else
            (d ω j * d ω m * d ω m * d ω k) * (X ω j * X ω m * X ω m * X ω k)) := by
      ext ω; rw [sq, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hjm : j = m
      · subst hjm; simp [offDiag_apply_diag]
      · by_cases hmk : m = k
        · subst hmk; simp [hjm, offDiag_apply_diag]
        · simp only [hjm, hmk, or_self, ↓reduceIte, offDiag_apply_ne _ hjm,
            offDiag_apply_ne _ hmk, outerProd_apply, mcarObs_apply]; ring
    rw [heq]
    refine integrable_finsetSum Finset.univ fun m _ ↦ ?_
    by_cases h : j = m ∨ m = k
    · simp only [h, ↓reduceIte]; exact integrable_const 0
    · simp only [h, ↓reduceIte]
      refine integrable_bounded_mul_u (C := 1)
        ((((hdm j).mul (hdm m)).mul (hdm m)).mul (hdm k)).aestronglyMeasurable ?_
        (integrable_coord_four_prod hX j m m k)
      filter_upwards [hd_abs j, hd_abs m, hd_abs k] with ω hj hm hk
      exact abs_mul_le_one_of_le_one (abs_mul_le_one_of_le_one (abs_mul_le_one_of_le_one hj hm) hm)
        hk
  · have heq : (fun ω ↦ ((diagPart (outerProd (mcarObs (d ω) (X ω))
        (mcarObs (d ω) (X ω)))) ^ 2) j k) = fun ω ↦ if j = k then
          (d ω j * d ω j * d ω j * d ω j) * (X ω j) ^ 4 else 0 := by
      ext ω; rw [sq, Matrix.mul_apply]
      by_cases hjk : j = k
      · subst hjk
        rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [diagPart_apply_ne _ hm.symm])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp only [↓reduceIte, diagPart_apply_diag, outerProd_apply, mcarObs_apply]; ring
      · simp only [hjk, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hjm : j = m
        · subst hjm; simp [diagPart_apply_ne _ hjk]
        · simp [diagPart_apply_ne _ hjm]
    rw [heq]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      refine integrable_bounded_mul_u (C := 1)
        ((((hdm j).mul (hdm j)).mul (hdm j)).mul (hdm j)).aestronglyMeasurable ?_
        (integrable_coord_pow_four hX j)
      filter_upwards [hd_abs j] with ω hj
      exact abs_mul_le_one_of_le_one (abs_mul_le_one_of_le_one (abs_mul_le_one_of_le_one hj hj) hj)
        hj
    · simp only [hjk, ↓reduceIte]; exact integrable_const 0

end Helpers

/-! ### Section 2: Appendix F.2 First Lemma (Second-Moment Matrix Bounds) -/

section AppendixF2FirstLemma

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

/-- **Appendix F.2, First Lemma (diagonal operator-norm bound)**: for a covariance-adaptive
sub-Gaussian vector `X` with `IsSubgaussianCovVec X μ K` and independent Bernoulli mask `d` with
coordinate means `δ j ≤ δ_max`,
`‖∫ (diagPart (Y ⊗ Y)) ^ 2 ∂μ‖ ≤ 2 * K ^ 4 * δ_max * ‖Σ‖ ^ 2`. -/
theorem l2_opNorm_integral_diagPart_outerProd_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K δ_max : ℝ} {δ : Fin p → ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j)
    (hδ_le : ∀ j, δ j ≤ δ_max) (hδ_nn : 0 ≤ δ_max) :
    let Y := fun ω ↦ mcarObs (d ω) (X ω)
    let S := TauCeti.covMatrix (μ.map X)
    ‖∫ ω, (diagPart (outerProd (Y ω) (Y ω))) ^ 2 ∂μ‖ ≤ 2 * K ^ 4 * δ_max * ‖S‖ ^ 2 := by
  intro Y S
  have hdm (j : Fin p) : Measurable (fun ω ↦ d ω j) := (proj_meas_u j).comp hd_meas
  have hint := (outerProd_mcarObs_sq_integrable hX hd_meas hd_bool).2
  have hentry (j k : Fin p) :
      (∫ ω, (diagPart (outerProd (Y ω) (Y ω))) ^ 2 ∂μ) j k =
        if j = k then δ j * ∫ ω, (X ω j) ^ 4 ∂μ else 0 := by
    rw [integral_matrix_apply hint j k]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      have hsq : (fun ω ↦ ((diagPart (outerProd (Y ω) (Y ω))) ^ 2) j j) =ᵐ[μ]
          fun ω ↦ d ω j * (X ω j) ^ 4 := by
        filter_upwards [hd_bool j] with ω hdj
        rw [sq, Matrix.mul_apply,
          Finset.sum_eq_single j (fun m _ hm ↦ by simp [diagPart_apply_ne _ hm.symm])
            (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp only [diagPart_apply_diag, outerProd_apply, Y, mcarObs_apply]
        rcases hdj with h | h <;> simp [h]; ring
      have hind : IndepFun (fun ω ↦ d ω j) (fun ω ↦ (X ω j) ^ 4) μ :=
        hd_indepX.comp (proj_meas_u j) ((proj_meas_u j).pow_const 4)
      rw [integral_congr_ae hsq,
        hind.integral_fun_mul_eq_mul_integral (hdm j).aestronglyMeasurable
          ((continuous_pow 4).comp_aestronglyMeasurable
            (memLp_coord_u hX.2.1 j).aestronglyMeasurable), hd_mean j]
    · simp only [hjk, ↓reduceIte]
      have h0 : (fun ω ↦ ((diagPart (outerProd (Y ω) (Y ω))) ^ 2) j k) = fun _ ↦ (0 : ℝ) := by
        ext ω; rw [sq, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hjm : j = m
        · subst hjm; simp [diagPart_apply_ne _ hjk]
        · simp [diagPart_apply_ne _ hjm]
      rw [h0, integral_zero]
  have hdiag : ∫ ω, (diagPart (outerProd (Y ω) (Y ω))) ^ 2 ∂μ =
      Matrix.diagonal (fun j ↦ δ j * ∫ ω, (X ω j) ^ 4 ∂μ) := by
    ext j k; rw [hentry j k]; by_cases hjk : j = k <;> simp [hjk]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hδj := delta_nonneg_le_one hd_bool hd_mean j
  have h4nn : 0 ≤ ∫ ω, (X ω j) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hδj.1 h4nn)]
  have h4 := hX.integral_coord_pow_four_le j
  have hSjj_nn : 0 ≤ S j j := covMatrix_diag_nonneg hX.2.1 hX.2.2.1 j
  have hSjj_le : S j j ≤ ‖S‖ := covMatrix_diag_le_norm hX.2.1 hX.2.2.1 j
  have hsq_le : (S j j) ^ 2 ≤ ‖S‖ ^ 2 := pow_le_pow_left₀ hSjj_nn hSjj_le 2
  have hmul1 : δ j * ∫ ω, (X ω j) ^ 4 ∂μ ≤ δ_max * (2 * K ^ 4 * (S j j) ^ 2) :=
    mul_le_mul (hδ_le j) h4 h4nn hδ_nn
  have hmul2 : δ_max * (2 * K ^ 4 * (S j j) ^ 2) ≤ δ_max * (2 * K ^ 4 * ‖S‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hδ_nn
  linarith

/-- **Appendix F.2, First Lemma (diagonal trace bound)**: under the same hypotheses,
`(∫ (diagPart (Y ⊗ Y)) ^ 2 ∂μ).trace ≤ 2 * K ^ 4 * δ_max * Σ.trace * ‖Σ‖`. -/
theorem trace_integral_diagPart_outerProd_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K δ_max : ℝ} {δ : Fin p → ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j)
    (hδ_le : ∀ j, δ j ≤ δ_max) (hδ_nn : 0 ≤ δ_max) :
    let Y := fun ω ↦ mcarObs (d ω) (X ω)
    let S := TauCeti.covMatrix (μ.map X)
    (∫ ω, (diagPart (outerProd (Y ω) (Y ω))) ^ 2 ∂μ).trace ≤
      2 * K ^ 4 * δ_max * S.trace * ‖S‖ := by
  intro Y S
  have hdm (j : Fin p) : Measurable (fun ω ↦ d ω j) := (proj_meas_u j).comp hd_meas
  have hint := (outerProd_mcarObs_sq_integrable hX hd_meas hd_bool).2
  rw [Matrix.trace, show (∑ j : Fin p, (∫ ω, (diagPart (outerProd (Y ω) (Y ω))) ^ 2 ∂μ).diag j) =
      ∑ j : Fin p, δ j * ∫ ω, (X ω j) ^ 4 ∂μ from Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.diag_apply, integral_matrix_apply hint j j]
    have hsq : (fun ω ↦ ((diagPart (outerProd (Y ω) (Y ω))) ^ 2) j j) =ᵐ[μ]
        fun ω ↦ d ω j * (X ω j) ^ 4 := by
      filter_upwards [hd_bool j] with ω hdj
      rw [sq, Matrix.mul_apply,
        Finset.sum_eq_single j (fun m _ hm ↦ by simp [diagPart_apply_ne _ hm.symm])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [diagPart_apply_diag, outerProd_apply, Y, mcarObs_apply]
      rcases hdj with h | h <;> simp [h]; ring
    have hind : IndepFun (fun ω ↦ d ω j) (fun ω ↦ (X ω j) ^ 4) μ :=
      hd_indepX.comp (proj_meas_u j) ((proj_meas_u j).pow_const 4)
    rw [integral_congr_ae hsq,
      hind.integral_fun_mul_eq_mul_integral (hdm j).aestronglyMeasurable
        ((continuous_pow 4).comp_aestronglyMeasurable
          (memLp_coord_u hX.2.1 j).aestronglyMeasurable), hd_mean j]]
  have hsum : ∑ j : Fin p, δ j * ∫ ω, (X ω j) ^ 4 ∂μ ≤
      ∑ j : Fin p, (2 * K ^ 4 * δ_max * ‖S‖) * S j j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h4nn : 0 ≤ ∫ ω, (X ω j) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
    have hSjj_nn : 0 ≤ S j j := covMatrix_diag_nonneg hX.2.1 hX.2.2.1 j
    have hSjj_le : S j j ≤ ‖S‖ := covMatrix_diag_le_norm hX.2.1 hX.2.2.1 j
    have h1 := mul_le_mul (hδ_le j) (hX.integral_coord_pow_four_le j) h4nn hδ_nn
    have h2 : (S j j) ^ 2 ≤ ‖S‖ * S j j := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hSjj_le hSjj_nn
    nlinarith [mul_nonneg (show 0 ≤ 2 * K ^ 4 * δ_max by positivity) (sub_nonneg.mpr h2)]
  refine hsum.trans_eq ?_
  have htrS : S.trace = ∑ j : Fin p, S j j := rfl
  rw [← Finset.mul_sum, ← htrS]; ring

/-- **Appendix F.2, First Lemma (off-diagonal trace bound)**: under the same hypotheses (with
independent coordinates of `d`),
`(∫ (offDiag (Y ⊗ Y)) ^ 2 ∂μ).trace ≤ 2 * K ^ 4 * δ_max ^ 2 * Σ.trace ^ 2`. -/
theorem trace_integral_offDiag_outerProd_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K δ_max : ℝ} {δ : Fin p → ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j)
    (hδ_le : ∀ j, δ j ≤ δ_max) (hδ_nn : 0 ≤ δ_max) :
    let Y := fun ω ↦ mcarObs (d ω) (X ω)
    let S := TauCeti.covMatrix (μ.map X)
    (∫ ω, (offDiag (outerProd (Y ω) (Y ω))) ^ 2 ∂μ).trace ≤
      2 * K ^ 4 * δ_max ^ 2 * S.trace ^ 2 := by
  intro Y S
  have hdm (j : Fin p) : Measurable (fun ω ↦ d ω j) := (proj_meas_u j).comp hd_meas
  have hint := (outerProd_mcarObs_sq_integrable hX hd_meas hd_bool).1
  rw [integral_matrix_trace hint]
  have htr : (fun ω ↦ ((offDiag (outerProd (Y ω) (Y ω))) ^ 2).trace) =ᵐ[μ]
      fun ω ↦ ∑ j : Fin p, ∑ m : Fin p,
        if j = m then (0 : ℝ) else (d ω j * d ω m) * ((X ω j) ^ 2 * (X ω m) ^ 2) := by
    filter_upwards [ae_all_iff.mpr hd_bool] with ω hω
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hjm : j = m
    · subst hjm; simp [offDiag_apply_diag]
    · simp only [hjm, ↓reduceIte, offDiag_apply_ne _ hjm, offDiag_apply_ne _ (Ne.symm hjm),
        outerProd_apply, Y, mcarObs_apply]
      rcases hω j with hj | hj <;> rcases hω m with hm | hm <;> simp [hj, hm]; ring
  have hd_abs (j : Fin p) : ∀ᵐ ω ∂μ, |d ω j| ≤ 1 :=
    (hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h]
  have hterm_int (j m : Fin p) : Integrable (fun ω ↦
      if j = m then (0 : ℝ) else (d ω j * d ω m) * ((X ω j) ^ 2 * (X ω m) ^ 2)) μ := by
    by_cases hjm : j = m
    · simp only [hjm, ↓reduceIte]; exact integrable_const 0
    · simp only [hjm, ↓reduceIte]
      refine integrable_bounded_mul_u (C := 1) ((hdm j).mul (hdm m)).aestronglyMeasurable ?_
        (integrable_coord_sq_mul_sq hX j m)
      filter_upwards [hd_abs j, hd_abs m] with ω hj hm
      exact abs_mul_le_one_of_le_one hj hm
  rw [integral_congr_ae htr,
    integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ hterm_int j m]
  have hstep : ∑ j : Fin p, ∫ ω, (∑ m : Fin p,
      if j = m then (0 : ℝ) else (d ω j * d ω m) * ((X ω j) ^ 2 * (X ω m) ^ 2)) ∂μ ≤
      ∑ j : Fin p, ∑ m : Fin p, 2 * K ^ 4 * δ_max ^ 2 * S j j * S m m := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦ hterm_int j m]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hjm : j = m
    · simp only [hjm, ↓reduceIte, integral_zero]
      have hnn := covMatrix_diag_nonneg hX.2.1 hX.2.2.1 m
      positivity
    · simp only [hjm, ↓reduceIte]
      have hind : IndepFun (fun ω ↦ d ω j * d ω m) (fun ω ↦ (X ω j) ^ 2 * (X ω m) ^ 2) μ :=
        hd_indepX.comp ((proj_meas_u j).mul (proj_meas_u m))
          (((proj_meas_u j).pow_const 2).mul ((proj_meas_u m).pow_const 2))
      rw [hind.integral_fun_mul_eq_mul_integral ((hdm j).mul (hdm m)).aestronglyMeasurable
          (((continuous_pow 2).comp_aestronglyMeasurable
              (memLp_coord_u hX.2.1 j).aestronglyMeasurable).mul
            ((continuous_pow 2).comp_aestronglyMeasurable
              (memLp_coord_u hX.2.1 m).aestronglyMeasurable)),
        (hd_iIndep.indepFun hjm).integral_fun_mul_eq_mul_integral
          (hdm j).aestronglyMeasurable (hdm m).aestronglyMeasurable, hd_mean j, hd_mean m]
      have hδj := delta_nonneg_le_one hd_bool hd_mean j
      have hδm := delta_nonneg_le_one hd_bool hd_mean m
      have hdd : δ j * δ m ≤ δ_max ^ 2 := by
        rw [sq]; exact mul_le_mul (hδ_le j) (hδ_le m) hδm.1 hδ_nn
      have hXX := hX.integral_coord_sq_mul_sq_le j m
      have hXX_nn : 0 ≤ ∫ ω, (X ω j) ^ 2 * (X ω m) ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
      exact (mul_le_mul hdd hXX hXX_nn (sq_nonneg δ_max)).trans_eq (by ring)
  refine hstep.trans_eq ?_
  have htrS : S.trace = ∑ j : Fin p, S j j := rfl
  calc ∑ j : Fin p, ∑ m : Fin p, 2 * K ^ 4 * δ_max ^ 2 * S j j * S m m
      = ∑ j : Fin p, (2 * K ^ 4 * δ_max ^ 2 * S j j) * (∑ m : Fin p, S m m) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    _ = (∑ j : Fin p, 2 * K ^ 4 * δ_max ^ 2 * S j j) * (∑ m : Fin p, S m m) :=
          (Finset.sum_mul _ _ _).symm
    _ = 2 * K ^ 4 * δ_max ^ 2 * S.trace ^ 2 := by
          rw [← Finset.mul_sum, ← htrS]; ring

/-- **Appendix F.2, First Lemma (off-diagonal operator-norm bound)**: under the same hypotheses
with `δ_max ≤ 1`,
`‖∫ (offDiag (Y ⊗ Y)) ^ 2 ∂μ‖ ≤ 10 * K ^ 4 * δ_max ^ 2 * Σ.trace * ‖Σ‖`. -/
theorem l2_opNorm_integral_offDiag_outerProd_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K δ_max : ℝ} {δ : Fin p → ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j)
    (hδ_le : ∀ j, δ j ≤ δ_max) (hδ_nn : 0 ≤ δ_max) (hδ_le1 : δ_max ≤ 1) :
    let Y := fun ω ↦ mcarObs (d ω) (X ω)
    let S := TauCeti.covMatrix (μ.map X)
    ‖∫ ω, (offDiag (outerProd (Y ω) (Y ω))) ^ 2 ∂μ‖ ≤
      10 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ := by
  intro Y S
  have hdm (j : Fin p) : Measurable (fun ω ↦ d ω j) := (proj_meas_u j).comp hd_meas
  have hd_abs (j : Fin p) : ∀ᵐ ω ∂μ, |d ω j| ≤ 1 :=
    (hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h]
  have hint := (outerProd_mcarObs_sq_integrable hX hd_meas hd_bool).1
  have hW_symm (ω : Ω) : (offDiag (outerProd (Y ω) (Y ω))).IsSymm := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [offDiag_apply_diag]
    · simp [offDiag_apply_ne _ hjk, offDiag_apply_ne _ (Ne.symm hjk), outerProd_apply, mul_comm]
  have hM_psd : (∫ ω, (offDiag (outerProd (Y ω) (Y ω))) ^ 2 ∂μ).PosSemidef :=
    posSemidef_integral_mat hint (.of_forall fun ω ↦ by
      have h : (offDiag (outerProd (Y ω) (Y ω))) ^ 2 =
          (offDiag (outerProd (Y ω) (Y ω)))ᴴ * offDiag (outerProd (Y ω) (Y ω)) := by
        rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, (hW_symm ω).eq]
      rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _)
  have htr_nn : 0 ≤ S.trace := covMatrix_trace_nonneg hX.2.1 hX.2.2.1
  refine l2_opNorm_le_of_posSemidef_quadForm hM_psd (by positivity) fun u hu ↦ ?_
  have hu_sq : ∑ j : Fin p, (u j) ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at h1
    rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ⟪u, M.toEuclideanLin u⟫_ℝ
      map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right] }
  rw [show ⟪u, (∫ ω, (offDiag (outerProd (Y ω) (Y ω))) ^ 2 ∂μ).toEuclideanLin u⟫_ℝ =
      ∫ ω, ⟪u, ((offDiag (outerProd (Y ω) (Y ω))) ^ 2).toEuclideanLin u⟫_ℝ ∂μ from
      (L.integral_comp_comm hint).symm]
  have hexp : (fun ω ↦ ⟪u, ((offDiag (outerProd (Y ω) (Y ω))) ^ 2).toEuclideanLin u⟫_ℝ) =ᵐ[μ]
      fun ω ↦ ∑ k : Fin p, ∑ m : Fin p, ∑ r : Fin p,
        if m = k ∨ r = k then (0 : ℝ) else
          (d ω k * d ω m * d ω r) * ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r)) := by
    filter_upwards [ae_all_iff.mpr hd_bool] with ω hω
    have hW := hW_symm ω
    have hinner : ⟪u, ((offDiag (outerProd (Y ω) (Y ω))) ^ 2).toEuclideanLin u⟫_ℝ =
        ‖(offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 := (offDiag (outerProd (Y ω) (Y ω))).inner_toEuclideanLin_toEuclideanLin
        (1 : Matrix (Fin p) (Fin p) ℝ) u
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        Matrix.mul_one] at h1
      rw [h1, Matrix.conjTranspose_eq_transpose_of_trivial, hW.eq, ← sq]
    rw [hinner, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow : ((offDiag (outerProd (Y ω) (Y ω))).toEuclideanLin u) k =
        ∑ m : Fin p, offDiag (outerProd (Y ω) (Y ω)) k m * u m := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, sq_abs, hrow, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hmk : m = k
    · subst hmk; simp [offDiag_apply_diag]
    · by_cases hrk : r = k
      · subst hrk; simp [hmk, offDiag_apply_diag]
      · simp only [hmk, hrk, or_self, ↓reduceIte, offDiag_apply_ne _ (Ne.symm hmk),
          offDiag_apply_ne _ (Ne.symm hrk), outerProd_apply, Y, mcarObs_apply]
        rcases hω k with hk | hk <;> simp [hk]; ring
  have hterm_int (k m r : Fin p) : Integrable (fun ω ↦
      if m = k ∨ r = k then (0 : ℝ) else
        (d ω k * d ω m * d ω r) * ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r))) μ := by
    by_cases h : m = k ∨ r = k
    · simp only [h, ↓reduceIte]; exact integrable_const 0
    · simp only [h, ↓reduceIte]
      have hXint : Integrable (fun ω ↦ (X ω k) ^ 2 * X ω m * X ω r * (u m * u r)) μ := by
        simpa only [sq, mul_assoc] using
          (integrable_coord_four_prod hX k k m r).mul_const (u m * u r)
      refine integrable_bounded_mul_u (C := 1)
        (((hdm k).mul (hdm m)).mul (hdm r)).aestronglyMeasurable ?_ hXint
      filter_upwards [hd_abs k, hd_abs m, hd_abs r] with ω hk hm hr
      exact abs_mul_le_one_of_le_one (abs_mul_le_one_of_le_one hk hm) hr
  have h_int_d : ∫ ω, ⟪u, ((offDiag (outerProd (Y ω) (Y ω))) ^ 2).toEuclideanLin u⟫_ℝ ∂μ =
      ∫ ω, (∑ k : Fin p, δ k * (X ω k) ^ 2 *
        ((∑ m : Fin p, if m = k then (0 : ℝ) else δ m * (1 - δ m) * (X ω m * u m) ^ 2) +
          (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m) ^ 2)) ∂μ := by
    rw [integral_congr_ae hexp,
      integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦
          integrable_finsetSum Finset.univ fun r _ ↦ hterm_int k m r]
    have hsplit_X (k m r : Fin p) :
        ∫ ω, (if m = k ∨ r = k then (0 : ℝ) else
          (d ω k * d ω m * d ω r) * ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r))) ∂μ =
        ∫ ω, (if m = k ∨ r = k then (0 : ℝ) else
          (if m = r then δ k * δ m else δ k * δ m * δ r) *
            ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r))) ∂μ := by
      by_cases h : m = k ∨ r = k
      · simp [h]
      · simp only [h, ↓reduceIte]
        push Not at h
        have hind : IndepFun (fun ω ↦ d ω k * d ω m * d ω r)
            (fun ω ↦ (X ω k) ^ 2 * X ω m * X ω r * (u m * u r)) μ :=
          hd_indepX.comp (((proj_meas_u k).mul (proj_meas_u m)).mul (proj_meas_u r))
            (((((proj_meas_u k).pow_const 2).mul (proj_meas_u m)).mul (proj_meas_u r)).mul
              measurable_const)
        rw [hind.integral_fun_mul_eq_mul_integral
            (((hdm k).mul (hdm m)).mul (hdm r)).aestronglyMeasurable
            (((((continuous_pow 2).comp_aestronglyMeasurable
                  (memLp_coord_u hX.2.1 k).aestronglyMeasurable).mul
                (memLp_coord_u hX.2.1 m).aestronglyMeasurable).mul
              (memLp_coord_u hX.2.1 r).aestronglyMeasurable).mul_const _),
          integral_bernoulli_triple hd_meas hd_iIndep hd_bool hd_mean h.1 h.2,
          integral_const_mul]
    have hint_rhs (k m r : Fin p) : Integrable (fun ω ↦
        if m = k ∨ r = k then (0 : ℝ) else
          (if m = r then δ k * δ m else δ k * δ m * δ r) *
            ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r))) μ := by
      by_cases h : m = k ∨ r = k
      · simp only [h, ↓reduceIte]; exact integrable_const 0
      · simp only [h, ↓reduceIte]
        have hXint : Integrable (fun ω ↦ (X ω k) ^ 2 * X ω m * X ω r * (u m * u r)) μ := by
          simpa only [sq, mul_assoc] using
            (integrable_coord_four_prod hX k k m r).mul_const (u m * u r)
        exact hXint.const_mul _
    calc ∑ k : Fin p, ∫ ω, (∑ m : Fin p, ∑ r : Fin p,
            if m = k ∨ r = k then (0 : ℝ) else
              (d ω k * d ω m * d ω r) * ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r))) ∂μ
        = ∑ k : Fin p, ∑ m : Fin p, ∑ r : Fin p,
            ∫ ω, (if m = k ∨ r = k then (0 : ℝ) else
              (if m = r then δ k * δ m else δ k * δ m * δ r) *
                ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r))) ∂μ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun m _ ↦
            integrable_finsetSum Finset.univ fun r _ ↦ hterm_int k m r]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun r _ ↦ hterm_int k m r]
          exact Finset.sum_congr rfl fun r _ ↦ hsplit_X k m r
      _ = ∫ ω, (∑ k : Fin p, ∑ m : Fin p, ∑ r : Fin p,
            if m = k ∨ r = k then (0 : ℝ) else
              (if m = r then δ k * δ m else δ k * δ m * δ r) *
                ((X ω k) ^ 2 * X ω m * X ω r * (u m * u r))) ∂μ := by
          rw [integral_finsetSum Finset.univ fun k _ ↦
            integrable_finsetSum Finset.univ fun m _ ↦
              integrable_finsetSum Finset.univ fun r _ ↦ hint_rhs k m r]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun m _ ↦
            integrable_finsetSum Finset.univ fun r _ ↦ hint_rhs k m r]
          exact Finset.sum_congr rfl fun m _ ↦
            (integral_finsetSum Finset.univ fun r _ ↦ hint_rhs k m r).symm
      _ = _ := by
          congr 1; ext ω
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sq (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m), Finset.sum_mul,
            mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hmk : m = k
          · simp [hmk]
          · simp only [hmk, false_or, ↓reduceIte, Finset.mul_sum]
            have hdiag : δ k * (X ω k) ^ 2 * (δ m * (1 - δ m) * (X ω m * u m) ^ 2) =
                ∑ r : Fin p, if r = m then
                  δ k * (X ω k) ^ 2 * (δ m * (1 - δ m) * (X ω m * u m) ^ 2) else 0 := by
              simp
            rw [hdiag, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hrk : r = k
            · subst hrk; simp [Ne.symm hmk]
            · by_cases hmr : m = r
              · subst hmr; simp only [hrk, ↓reduceIte]; ring
              · simp only [hrk, hmr, Ne.symm hmr, ↓reduceIte, zero_add]; ring
  rw [h_int_d]
  let δu : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j ↦ δ j * u j
  have hδu_norm : ‖δu‖ ≤ δ_max := by
    have hsq : ‖δu‖ ^ 2 ≤ δ_max ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin p, ‖δu j‖ ^ 2
          = ∑ j : Fin p, (δ j) ^ 2 * (u j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
              simp only [δu, Real.norm_eq_abs, sq_abs, mul_pow]
        _ ≤ ∑ j : Fin p, δ_max ^ 2 * (u j) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hδj := delta_nonneg_le_one hd_bool hd_mean j
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδj.1 (hδ_le j) 2) (sq_nonneg _)
        _ = δ_max ^ 2 := by rw [← Finset.mul_sum, hu_sq, mul_one]
    exact le_of_sq_le_sq hsq hδ_nn
  have hpt (ω : Ω) :
      ∑ k : Fin p, δ k * (X ω k) ^ 2 *
        ((∑ m : Fin p, if m = k then (0 : ℝ) else δ m * (1 - δ m) * (X ω m * u m) ^ 2) +
          (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m) ^ 2) ≤
      (∑ k : Fin p, ∑ m : Fin p, δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) +
      (2 * δ_max * (‖X ω‖ ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2) +
        ∑ k : Fin p, 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4) := by
    have hinner_δu : ⟪X ω, δu⟫_ℝ = ∑ m : Fin p, δ m * X ω m * u m := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, δu]; ring
    have hsum_k (k : Fin p) :
        δ k * (X ω k) ^ 2 *
          ((∑ m : Fin p, if m = k then (0 : ℝ) else δ m * (1 - δ m) * (X ω m * u m) ^ 2) +
            (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m) ^ 2) ≤
        (∑ m : Fin p, δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) +
        (2 * δ_max * (X ω k) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 + 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4) := by
      have hδk := delta_nonneg_le_one hd_bool hd_mean k
      have hpart1 : δ k * (X ω k) ^ 2 *
          (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * (1 - δ m) * (X ω m * u m) ^ 2) ≤
          ∑ m : Fin p, δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases hmk : m = k
        · simp only [hmk, ↓reduceIte, mul_zero]; positivity
        · simp only [hmk, ↓reduceIte]
          have hδm := delta_nonneg_le_one hd_bool hd_mean m
          have hdm1 : δ m * (1 - δ m) ≤ δ_max := by nlinarith [hδ_le m]
          have hprod : δ k * (δ m * (1 - δ m)) ≤ δ_max ^ 2 := by
            rw [sq]; exact mul_le_mul (hδ_le k) hdm1 (by nlinarith) hδ_nn
          have hcoef : 0 ≤ (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2) := by positivity
          calc δ k * (X ω k) ^ 2 * (δ m * (1 - δ m) * (X ω m * u m) ^ 2)
              = (δ k * (δ m * (1 - δ m))) * ((u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) := by ring
            _ ≤ δ_max ^ 2 * ((u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) :=
                mul_le_mul_of_nonneg_right hprod hcoef
            _ = _ := by ring
      have hsub_eq : (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m) =
          ⟪X ω, δu⟫_ℝ - δ k * X ω k * u k := by
        rw [hinner_δu, eq_sub_iff_add_eq]
        rw [show δ k * X ω k * u k = ∑ m : Fin p, if m = k then δ m * X ω m * u m else 0 by simp,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by by_cases hmk : m = k <;> simp [hmk]
      have hpart2 : δ k * (X ω k) ^ 2 *
          (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m) ^ 2 ≤
          2 * δ_max * (X ω k) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 +
            2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4 := by
        rw [hsub_eq]
        have hsq2 : (⟪X ω, δu⟫_ℝ - δ k * X ω k * u k) ^ 2 ≤
            2 * ⟪X ω, δu⟫_ℝ ^ 2 + 2 * (δ k * X ω k * u k) ^ 2 := by
          nlinarith [sq_nonneg (⟪X ω, δu⟫_ℝ + δ k * X ω k * u k)]
        have h1 : δ k * (X ω k) ^ 2 * (⟪X ω, δu⟫_ℝ - δ k * X ω k * u k) ^ 2 ≤
            δ k * (X ω k) ^ 2 * (2 * ⟪X ω, δu⟫_ℝ ^ 2 + 2 * (δ k * X ω k * u k) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (mul_nonneg hδk.1 (sq_nonneg _))
        have hδk3 : (δ k) ^ 3 ≤ δ_max ^ 3 := pow_le_pow_left₀ hδk.1 (hδ_le k) 3
        have h2 : δ k * (X ω k) ^ 2 * (2 * ⟪X ω, δu⟫_ℝ ^ 2) ≤
            2 * δ_max * (X ω k) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 := by
          have := mul_le_mul_of_nonneg_right (hδ_le k)
            (show 0 ≤ 2 * (X ω k) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 by positivity)
          linarith
        have h3 : δ k * (X ω k) ^ 2 * (2 * (δ k * X ω k * u k) ^ 2) ≤
            2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4 := by
          have : δ k * (X ω k) ^ 2 * (2 * (δ k * X ω k * u k) ^ 2) =
              2 * (δ k) ^ 3 * (u k) ^ 2 * (X ω k) ^ 4 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδk3 zero_le_two) (sq_nonneg _)) (by positivity)
        linarith
      rw [mul_add]; linarith
    calc ∑ k : Fin p, δ k * (X ω k) ^ 2 *
          ((∑ m : Fin p, if m = k then (0 : ℝ) else δ m * (1 - δ m) * (X ω m * u m) ^ 2) +
            (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m) ^ 2)
        ≤ ∑ k : Fin p, ((∑ m : Fin p, δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) +
          (2 * δ_max * (X ω k) ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 +
            2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4)) := Finset.sum_le_sum fun k _ ↦ hsum_k k
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1; congr 1
          rw [show ‖X ω‖ ^ 2 = ∑ k : Fin p, (X ω k) ^ 2 by
            rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [Real.norm_eq_abs, sq_abs], Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint1 : Integrable (fun ω ↦
      ∑ k : Fin p, ∑ m : Fin p, δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
      (integrable_coord_sq_mul_sq hX k m).const_mul _
  have hint2 : Integrable (fun ω ↦ 2 * δ_max * (‖X ω‖ ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2)) μ :=
    ((memLp_norm_sq_two hX).integrable_mul (memLp_inner_sq_two hX δu)).const_mul _
  have hint3 : Integrable (fun ω ↦ ∑ k : Fin p, 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ (integrable_coord_pow_four hX k).const_mul _
  have hmono : ∫ ω, (∑ k : Fin p, δ k * (X ω k) ^ 2 *
        ((∑ m : Fin p, if m = k then (0 : ℝ) else δ m * (1 - δ m) * (X ω m * u m) ^ 2) +
          (∑ m : Fin p, if m = k then (0 : ℝ) else δ m * X ω m * u m) ^ 2)) ∂μ ≤
      (∫ ω, ∑ k : Fin p, ∑ m : Fin p, δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2) ∂μ) +
      ((∫ ω, 2 * δ_max * (‖X ω‖ ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2) ∂μ) +
        ∫ ω, ∑ k : Fin p, 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4 ∂μ) := by
    have hle := integral_mono_of_nonneg (.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ by
      have hδk := delta_nonneg_le_one hd_bool hd_mean k
      refine mul_nonneg (mul_nonneg hδk.1 (sq_nonneg _))
        (add_nonneg (Finset.sum_nonneg fun m _ ↦ ?_) (sq_nonneg _))
      by_cases hmk : m = k
      · simp [hmk]
      · simp only [hmk, ↓reduceIte]
        have hδm := delta_nonneg_le_one hd_bool hd_mean m
        exact mul_nonneg (mul_nonneg hδm.1 (sub_nonneg.mpr hδm.2)) (sq_nonneg _))
      (show Integrable (fun ω ↦
        (∑ k : Fin p, ∑ m : Fin p, δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) +
          ((2 * δ_max * (‖X ω‖ ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2)) +
            ∑ k : Fin p, 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4)) μ from
        hint1.add (hint2.add hint3))
      (.of_forall hpt)
    refine hle.trans_eq ?_
    have hint23 : Integrable (fun ω ↦ 2 * δ_max * (‖X ω‖ ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2) +
        ∑ k : Fin p, 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4) μ := hint2.add hint3
    rw [integral_add hint1 hint23, integral_add hint2 hint3]
  have hb1 : ∫ ω, (∑ k : Fin p, ∑ m : Fin p,
        δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) ∂μ ≤
      2 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
      (integrable_coord_sq_mul_sq hX k m).const_mul _]
    have hle : ∑ k : Fin p, ∫ ω, (∑ m : Fin p,
          δ_max ^ 2 * (u m) ^ 2 * ((X ω k) ^ 2 * (X ω m) ^ 2)) ∂μ ≤
        ∑ k : Fin p, ∑ m : Fin p, 2 * K ^ 4 * δ_max ^ 2 * (u m) ^ 2 * S k k * ‖S‖ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun m _ ↦ (integrable_coord_sq_mul_sq hX k m).const_mul _]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hX.integral_coord_sq_mul_sq_le k m)
        (mul_nonneg (sq_nonneg δ_max) (sq_nonneg (u m)))
      have h2 : S m m ≤ ‖S‖ := covMatrix_diag_le_norm hX.2.1 hX.2.2.1 m
      have h3 : 0 ≤ 2 * K ^ 4 * δ_max ^ 2 * (u m) ^ 2 * S k k :=
        mul_nonneg (by positivity) (covMatrix_diag_nonneg hX.2.1 hX.2.2.1 k)
      nlinarith
    refine hle.trans_eq ?_
    have htrS : S.trace = ∑ k : Fin p, S k k := rfl
    calc ∑ k : Fin p, ∑ m : Fin p, 2 * K ^ 4 * δ_max ^ 2 * (u m) ^ 2 * S k k * ‖S‖
        = ∑ k : Fin p, (2 * K ^ 4 * δ_max ^ 2 * S k k * ‖S‖) * (∑ m : Fin p, (u m) ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ k : Fin p, (2 * K ^ 4 * δ_max ^ 2 * ‖S‖) * S k k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hu_sq]; ring
      _ = 2 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ := by rw [← Finset.mul_sum, ← htrS]; ring
  have hb2 : ∫ ω, 2 * δ_max * (‖X ω‖ ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2) ∂μ ≤
      4 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ := by
    rw [integral_const_mul]
    have hcs := integral_mul_le_sqrt_mul_sqrt (memLp_norm_sq_two hX) (memLp_inner_sq_two hX δu)
    have hnorm4 : ∫ ω, (‖X ω‖ ^ 2) ^ 2 ∂μ ≤ 2 * K ^ 4 * S.trace ^ 2 := by
      simpa only [← pow_mul] using hX.integral_norm_pow_four_le
    have hinner2 : ∫ ω, ⟪X ω, δu⟫_ℝ ^ 2 ∂μ ≤ δ_max ^ 2 * ‖S‖ := by
      rw [integral_inner_sq_eq_quadForm_covMatrix hX.2.1 hX.2.2.1 δu]
      have h1 := real_inner_le_norm δu (S.toEuclideanLin δu)
      have h2 := S.l2_opNorm_mulVec δu
      have h3 : ‖δu‖ * (‖S‖ * ‖δu‖) = ‖δu‖ ^ 2 * ‖S‖ := by ring
      have h4 : ‖δu‖ ^ 2 ≤ δ_max ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδu_norm 2
      have h5 : ‖δu‖ * ‖S.toEuclideanLin δu‖ ≤ ‖δu‖ * (‖S‖ * ‖δu‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      nlinarith [norm_nonneg S]
    have hinner4 : ∫ ω, (⟪X ω, δu⟫_ℝ ^ 2) ^ 2 ∂μ ≤ 2 * K ^ 4 * δ_max ^ 4 * ‖S‖ ^ 2 := by
      have h1 := hX.integral_inner_pow_four_le δu
      have h2 : (∫ ω, ⟪X ω, δu⟫_ℝ ^ 2 ∂μ) ^ 2 ≤ (δ_max ^ 2 * ‖S‖) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hinner2 2
      have h3 : 2 * K ^ 4 * (∫ ω, ⟪X ω, δu⟫_ℝ ^ 2 ∂μ) ^ 2 ≤
          2 * K ^ 4 * (δ_max ^ 2 * ‖S‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [show (fun ω ↦ (⟪X ω, δu⟫_ℝ ^ 2) ^ 2) = fun ω ↦ ⟪X ω, δu⟫_ℝ ^ 4 from
        funext fun _ ↦ by ring]
      exact (h1.trans h3).trans_eq (by ring)
    have hs1 : Real.sqrt (∫ ω, (‖X ω‖ ^ 2) ^ 2 ∂μ) ≤
        Real.sqrt 2 * K ^ 2 * S.trace := by
      refine (Real.sqrt_le_sqrt hnorm4).trans_eq ?_
      rw [show 2 * K ^ 4 * S.trace ^ 2 = 2 * (K ^ 2 * S.trace) ^ 2 by ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]; ring
    have hs2 : Real.sqrt (∫ ω, (⟪X ω, δu⟫_ℝ ^ 2) ^ 2 ∂μ) ≤
        Real.sqrt 2 * K ^ 2 * δ_max ^ 2 * ‖S‖ := by
      refine (Real.sqrt_le_sqrt hinner4).trans_eq ?_
      rw [show 2 * K ^ 4 * δ_max ^ 4 * ‖S‖ ^ 2 = 2 * (K ^ 2 * δ_max ^ 2 * ‖S‖) ^ 2 by ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]; ring
    have hprod : ∫ ω, ‖X ω‖ ^ 2 * ⟪X ω, δu⟫_ℝ ^ 2 ∂μ ≤
        2 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ := by
      refine hcs.trans ((mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      linear_combination (K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖) * h2
    have h3 := mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two hδ_nn)
    have hδ3 : δ_max ^ 3 ≤ δ_max ^ 2 := by nlinarith
    nlinarith [show 0 ≤ 4 * K ^ 4 * S.trace * ‖S‖ by positivity]
  have hb3 : ∫ ω, (∑ k : Fin p, 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4) ∂μ ≤
      4 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ (integrable_coord_pow_four hX k).const_mul _]
    have hle : ∑ k : Fin p, ∫ ω, 2 * δ_max ^ 3 * (u k) ^ 2 * (X ω k) ^ 4 ∂μ ≤
        ∑ k : Fin p, 4 * K ^ 4 * δ_max ^ 3 * (u k) ^ 2 * (S.trace * ‖S‖) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [integral_const_mul]
      have h4 := hX.integral_coord_pow_four_le k
      have hSkk_nn : 0 ≤ S k k := covMatrix_diag_nonneg hX.2.1 hX.2.2.1 k
      have hSkk_tr : S k k ≤ S.trace := Finset.single_le_sum
        (fun j _ ↦ covMatrix_diag_nonneg hX.2.1 hX.2.2.1 j) (Finset.mem_univ k)
      have hSkk_n : S k k ≤ ‖S‖ := covMatrix_diag_le_norm hX.2.1 hX.2.2.1 k
      have hsq : (S k k) ^ 2 ≤ S.trace * ‖S‖ := by
        rw [sq]; exact mul_le_mul hSkk_tr hSkk_n hSkk_nn htr_nn
      have hmul : 2 * δ_max ^ 3 * (u k) ^ 2 * ∫ ω, (X ω k) ^ 4 ∂μ ≤
          2 * δ_max ^ 3 * (u k) ^ 2 * (2 * K ^ 4 * (S k k) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      nlinarith [show 0 ≤ 4 * K ^ 4 * δ_max ^ 3 * (u k) ^ 2 by positivity]
    have hsum_eq : ∑ k : Fin p, 4 * K ^ 4 * δ_max ^ 3 * (u k) ^ 2 * (S.trace * ‖S‖) =
        4 * K ^ 4 * δ_max ^ 3 * S.trace * ‖S‖ := by
      calc ∑ k : Fin p, 4 * K ^ 4 * δ_max ^ 3 * (u k) ^ 2 * (S.trace * ‖S‖)
          = (4 * K ^ 4 * δ_max ^ 3 * (S.trace * ‖S‖)) * (∑ k : Fin p, (u k) ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 4 * K ^ 4 * δ_max ^ 3 * S.trace * ‖S‖ := by rw [hu_sq]; ring
    rw [hsum_eq] at hle
    have hδ3 : δ_max ^ 3 ≤ δ_max ^ 2 := by nlinarith
    nlinarith [show 0 ≤ 4 * K ^ 4 * S.trace * ‖S‖ by positivity]
  linarith

/-- **Counterexample to Lemma 3 (`main.tex:774-779`) without sub-Gaussianity**:
for every `C > 0`, there exist a finite-support probability space `(Ω, μ)`, a centered `L²` random
vector `X : Ω → EuclideanSpace ℝ (Fin 1)` with unit covariance `Σ = 1` and integrable fourth moment,
and a deterministic observation mask `d ≡ 1` (`δ_max = 1`) such that
`‖∫ ω, (diagPart (outerProd (Y ω) (Y ω))) ^ 2 ∂μ‖ > C * δ_max * ‖Σ‖ ^ 2`. -/
theorem not_l2_opNorm_integral_diagPart_outerProd_sq_le_without_subgaussian (C : ℝ) (hC : 0 < C) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X d : Ω → EuclideanSpace ℝ (Fin 1)) (δ : Fin 1 → ℝ) (δ_max : ℝ),
      MemLp X 2 μ ∧ ∫ ω, X ω ∂μ = 0 ∧
      Integrable (fun ω ↦ (diagPart (outerProd (mcarObs (d ω) (X ω))
        (mcarObs (d ω) (X ω)))) ^ 2) μ ∧
      Measurable d ∧ IndepFun d X μ ∧ iIndepFun (fun j ω ↦ d ω j) μ ∧
      (∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) ∧ (∀ j, ∫ ω, d ω j ∂μ = δ j) ∧
      (∀ j, δ j ≤ δ_max) ∧ 0 ≤ δ_max ∧ δ_max ≤ 1 ∧
      TauCeti.covMatrix (μ.map X) = 1 ∧
      ¬ (‖∫ ω, (diagPart (outerProd (mcarObs (d ω) (X ω))
            (mcarObs (d ω) (X ω)))) ^ 2 ∂μ‖ ≤
          C * δ_max * ‖TauCeti.covMatrix (μ.map X)‖ ^ 2) := by
  set ε : ℝ := (C + 2)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set a : ℝ := Real.sqrt (C + 2)
  have ha_sq : a ^ 2 = C + 2 := Real.sq_sqrt (by positivity)
  have hεa2 : ε * a ^ 2 = 1 := by rw [ha_sq]; exact inv_mul_cancel₀ (by positivity)
  let μ : Measure (Fin 3) :=
    ENNReal.ofReal (ε / 2) • Measure.dirac 0 +
      ENNReal.ofReal (ε / 2) • Measure.dirac 1 +
      ENNReal.ofReal (1 - ε) • Measure.dirac 2
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by linarith)]
    ring_nf; exact ENNReal.ofReal_one⟩
  have hμ_int : ∀ f : Fin 3 → ℝ, ∫ ω, f ω ∂μ =
      (ε / 2) * f 0 + (ε / 2) * f 1 + (1 - ε) * f 2 := fun f ↦ by
    have hi : ∀ ν : Measure (Fin 3), [IsFiniteMeasure ν] → Integrable f ν :=
      fun _ _ ↦ Integrable.of_finite
    have hfin (c : ℝ) (i : Fin 3) :
        IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac i) := ⟨by simp⟩
    have _ := hfin (ε / 2) 0
    have _ := hfin (ε / 2) 1
    have _ : IsFiniteMeasure (ENNReal.ofReal (ε / 2) • Measure.dirac (0 : Fin 3) +
        ENNReal.ofReal (ε / 2) • Measure.dirac 1) := inferInstance
    have _ := hfin (1 - ε) 2
    simp only [μ]
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    simp [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 2),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ε)]
  let val : Fin 3 → ℝ := ![a, -a, 0]
  have hv0 : val 0 = a := rfl
  have hv1 : val 1 = -a := rfl
  have hv2 : val 2 = 0 := rfl
  let X : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 ![val ω]
  let d : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  have hX_lp : MemLp X 2 μ := MemLp.of_discrete
  have hX_mean : ∫ ω, X ω ∂μ = 0 := by
    ext j; rw [Fin.eq_zero j]
    have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm
      (Integrable.of_finite (f := X) (μ := μ))).symm
    simp only [EuclideanSpace.coe_proj] at hproj
    rw [hproj, hμ_int]; simp [X, hv0, hv1, hv2]
  have hcov : TauCeti.covMatrix (μ.map X) = 1 := by
    ext j k; rw [covMatrix_map_apply_eq_integral_mul hX_lp hX_mean j k,
      Fin.eq_zero j, Fin.eq_zero k, hμ_int]
    simp only [X, Matrix.cons_val_zero, hv0, hv1, hv2, Matrix.one_apply_eq]
    nlinarith [hεa2]
  have hind1 : iIndepFun (fun (j : Fin 1) (ω : Fin 3) ↦ d ω j) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s _ _
    by_cases h0 : (0 : Fin 1) ∈ s
    · rw [show s = {0} by ext i; rw [Fin.eq_zero i]; simp [h0]]; simp
    · rw [show s = ∅ by ext i; rw [Fin.eq_zero i]; simp [h0]]; simp
  refine ⟨Fin 3, inferInstance, μ, hprob, X, d, fun _ ↦ 1, 1, hX_lp, hX_mean,
    Integrable.of_finite, measurable_const, indepFun_const_left _ X, hind1,
    fun j ↦ .of_forall fun _ ↦ by rw [Fin.eq_zero j]; exact Or.inr rfl,
    fun j ↦ by rw [Fin.eq_zero j, hμ_int]; simp only [d, Matrix.cons_val_zero]; ring,
    fun _ ↦ le_rfl, zero_le_one, le_rfl, hcov, ?_⟩
  rw [hcov]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ 1) by ext i j; simp,
      Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
    have hle := norm_le_pi_norm (fun _ : Fin 1 ↦ (1 : ℝ)) 0
    rwa [norm_one] at hle
  have hentry := Matrix.norm_apply_le_l2_opNorm
    (∫ ω, (diagPart (outerProd (mcarObs (d ω) (X ω)) (mcarObs (d ω) (X ω)))) ^ 2 ∂μ) 0 0
  have h00 : (∫ ω, (diagPart (outerProd (mcarObs (d ω) (X ω))
      (mcarObs (d ω) (X ω)))) ^ 2 ∂μ) 0 0 = C + 2 := by
    rw [integral_matrix_apply Integrable.of_finite 0 0, hμ_int]
    have hpt (ω : Fin 3) :
        ((diagPart (outerProd (mcarObs (d ω) (X ω)) (mcarObs (d ω) (X ω)))) ^ 2) 0 0 =
          (val ω) ^ 4 := by
      rw [sq, Matrix.mul_apply, Fin.sum_univ_one]
      simp [diagPart_apply_diag, outerProd_apply, mcarObs_apply, d, X]; ring
    rw [hpt 0, hpt 1, hpt 2, hv0, hv1, hv2]
    have ha4 : a ^ 4 = (C + 2) ^ 2 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha_sq]
    have hεC : ε * (C + 2) = 1 := inv_mul_cancel₀ (by positivity)
    calc ε / 2 * a ^ 4 + ε / 2 * (-a) ^ 4 + (1 - ε) * 0 ^ 4
        = ε * a ^ 4 := by ring
      _ = (ε * (C + 2)) * (C + 2) := by rw [ha4]; ring
      _ = C + 2 := by rw [hεC, one_mul]
  rw [h00, Real.norm_eq_abs, abs_of_pos (by positivity)] at hentry
  rw [hnorm1]; linarith

end AppendixF2FirstLemma

end Papers.arxiv_2306_00752
