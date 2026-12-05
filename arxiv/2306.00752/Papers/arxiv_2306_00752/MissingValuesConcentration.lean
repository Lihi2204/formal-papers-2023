module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v1), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_00752.HeterogeneousMoments

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Operator-Norm Concentration Bounds Under Missing Values (Lemma 1 and Theorem 2(i))

Formalization of Theorem 2(i) (`\label{thm:MAR}`, `\eqref{eq:upper_hetero}`), Lemma 1
(`\label{th:upper}`, `\eqref{eq:mainupperboundmissing}`), the pre-debiasing MCAR sample-covariance
concentration bound (`\eqref{eq:proof_contaminated_proof2}`), and the Gaussian counterexample
refuting unguarded logarithms at `r = 1, n = 1` in Lemma 1 (`main.tex:206`), proved under standard
Lean axioms for `arXiv:2306.00752v1`.

## Main declarations

* `Papers.«arxiv-2306.00752».mcar_sampleCov_opNorm_upper_bound`
* `Papers.«arxiv-2306.00752».mar_covEst_opNorm_upper_bound`
* `Papers.«arxiv-2306.00752».mcar_covEst_opNorm_upper_bound`
* `Papers.«arxiv-2306.00752».not_mcar_covEst_upper_bound_unguarded_log`

## Source correspondence

* Appendix F.3 (`\eqref{eq:proof_contaminated_proof2}`): `mcar_sampleCov_opNorm_upper_bound`.
* Theorem 2(i) (`\label{thm:MAR}`, `\eqref{eq:upper_hetero}`): `mar_covEst_opNorm_upper_bound`.
* Lemma 1 (`\label{th:upper}`, `\eqref{eq:mainupperboundmissing}`):
  `mcar_covEst_opNorm_upper_bound`, `not_mcar_covEst_upper_bound_unguarded_log`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2306_00752

section ConcentrationHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}

private lemma proj_meas_m (j : Fin p) :
    Measurable (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin p) → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma memLp_coord_m {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (j : Fin p) : MemLp (fun ω ↦ X ω j) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX

private lemma delta_bounds_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} {δ : Fin p → ℝ}
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1)
    (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) (j : Fin p) : 0 ≤ δ j ∧ δ j ≤ 1 := by
  refine ⟨hd_mean j ▸ integral_nonneg_of_ae ((hd_bool j).mono fun _ h ↦ by
      change (0 : ℝ) ≤ _; rcases h with h | h <;> linarith), ?_⟩
  rw [← hd_mean j]; by_cases hint : Integrable (fun ω ↦ d ω j) μ
  · simpa only [integral_const, probReal_univ, one_smul] using integral_mono_ae hint
      (integrable_const (1 : ℝ)) ((hd_bool j).mono fun _ h ↦ by
        change _ ≤ (1 : ℝ); rcases h with h | h <;> linarith)
  · rw [integral_undef hint]; exact zero_le_one

private lemma integrable_bernoulli_coord {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : Ω → EuclideanSpace ℝ (Fin p)} (hd_meas : Measurable d)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (j : Fin p) :
    Integrable (fun ω ↦ d ω j) μ :=
  Integrable.of_bound ((proj_meas_m j).comp hd_meas).aestronglyMeasurable 1
    ((hd_bool j).mono fun _ h ↦ by rcases h with h | h <;> norm_num [h])

private lemma iIndepFun_fin_one {β : Fin 1 → Type*} [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : ∀ i : Fin 1, Ω → β i) : iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s _ _
  by_cases h0 : (0 : Fin 1) ∈ s
  · rw [show s = {0} by ext i; rw [Fin.eq_zero i]; simp [h0]]; simp
  · rw [show s = ∅ by ext i; rw [Fin.eq_zero i]; simp [h0]]; simp

private lemma l2_opNorm_diagonal_fin1 (c : ℝ) : ‖Matrix.diagonal (fun _ : Fin 1 ↦ c)‖ = |c| := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr fun j ↦ by
    rw [Fin.eq_zero j, Real.norm_eq_abs]) ?_
  have h0 := norm_le_pi_norm (fun _ : Fin 1 ↦ c) 0; rwa [Real.norm_eq_abs] at h0

private lemma gaussianReal_isSubgaussianCovVec_fin1 (v : ℝ≥0) (hv : 0 < v) :
    IsSubgaussianCovVec (fun x : ℝ ↦ WithLp.toLp 2 ![x] : ℝ → EuclideanSpace ℝ (Fin 1))
      (gaussianReal 0 v) 3 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  let X : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x]
  have hX_memLp : MemLp X 2 (gaussianReal 0 v) := by
    have hX_cont : Continuous X := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun j ↦ by fin_cases j; exact continuous_id)
    rw [memLp_two_iff_integrable_sq_norm hX_cont.aestronglyMeasurable,
      show (fun x : ℝ ↦ ‖X x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 from funext fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [X, Real.norm_eq_abs, sq_abs]]
    simpa only [id_eq] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hX_mean : ∫ x, X x ∂(gaussianReal 0 v) = 0 := by
    ext j; rw [Fin.eq_zero j]
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.zero_apply, X,
      Matrix.cons_val_zero, integral_id_gaussianReal] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm
        (hX_memLp.integrable one_le_two)).symm
  have hid_orlicz : eOrliczPsiNorm 2 (fun x : ℝ ↦ x) (gaussianReal 0 v) ≤
      ENNReal.ofReal (3 * Real.sqrt (v : ℝ)) := by
    set c : ℝ := 3 * Real.sqrt (v : ℝ); have hc_pos : 0 < c := by positivity
    set cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
    have hc_sq : c ^ 2 = 9 * (v : ℝ) := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring
    have hlint : ∫⁻ x, ENNReal.ofReal (psiOrlicz 2 (|x| / c)) ∂(gaussianReal 0 v) ≤ 1 := by
      rw [gaussianReal_of_var_ne_zero 0 hv.ne', lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF 0 v) (by simp_rw [psiOrlicz_def]; fun_prop)]
      have hint_g : Integrable (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(7 / (18 * (v : ℝ))) * x ^ 2)) :=
        (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      have hfun_eq : (fun x : ℝ ↦ gaussianPDFReal 0 v x * Real.exp (x ^ 2 / (9 * (v : ℝ)))) =
          fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(7 / (18 * (v : ℝ))) * x ^ 2) := funext fun x ↦ by
        simp only [gaussianPDFReal_def, sub_zero]
        rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hv_pos.ne']; ring
      simp only [Pi.mul_apply, show ∀ x : ℝ, gaussianPDF 0 v x * ENNReal.ofReal
          (psiOrlicz 2 (|x| / c)) = ENNReal.ofReal (gaussianPDFReal 0 v x *
            Real.exp (x ^ 2 / (9 * (v : ℝ))) - gaussianPDFReal 0 v x) from fun x ↦ by
          rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x),
            psiOrlicz_def, Real.rpow_two, div_pow, sq_abs, hc_sq, mul_sub, mul_one]]
      rw [← ofReal_integral_eq_lintegral_ofReal
            ((hfun_eq ▸ hint_g).sub (integrable_gaussianPDFReal 0 v)) (.of_forall fun x ↦ by
              change (0 : ℝ) ≤ _
              nlinarith [Real.one_le_exp (show 0 ≤ x ^ 2 / (9 * (v : ℝ)) by positivity),
                gaussianPDFReal_nonneg 0 v x]),
        integral_sub (hfun_eq ▸ hint_g) (integrable_gaussianPDFReal 0 v), hfun_eq,
        integral_const_mul, integral_gaussian, integral_gaussianPDFReal_eq_one 0 hv.ne',
        ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hval : (2 * Real.pi * (v : ℝ))⁻¹ * (Real.pi / (7 / (18 * (v : ℝ)))) = 9 / 7 := by
        field_simp [hv_pos.ne', Real.pi_pos.ne']; ring
      linarith [hval ▸ (show Real.sqrt (9 / 7) ≤ 2 by rw [Real.sqrt_le_left zero_le_two]; norm_num)]
    rw [eOrliczPsiNorm_def,
      show ENNReal.ofReal c = (cNN : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hc_pos.le]
    exact iInf₂_le_of_le cNN (NNReal.coe_pos.2 hc_pos) (iInf_le _ hlint)
  refine ⟨by norm_num, hX_memLp, hX_mean, fun u ↦ ?_⟩
  simp_rw [show ∀ x : ℝ, ⟪(WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)), u⟫_ℝ = u 0 * x from
    fun x ↦ by rw [PiLp.inner_apply, Fin.sum_univ_one]; simp]
  refine ⟨by rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul two_pos]
             exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
               (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hid_orlicz), ?_⟩
  rw [psiOrliczNorm_const_mul two_pos,
    show (fun x : ℝ ↦ (u 0 * x) ^ 2) = fun x : ℝ ↦ (u 0) ^ 2 * x ^ 2 from funext fun _ ↦ by ring,
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero,
    add_zero, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hpsi_le : psiOrliczNorm 2 (fun x : ℝ ↦ x) (gaussianReal 0 v) ≤ 3 * Real.sqrt (v : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hid_orlicz
  exact (mul_le_mul_of_nonneg_left hpsi_le (abs_nonneg (u 0))).trans_eq (by ring)


end ConcentrationHelpers

/-! ### Section 3: Theorem 2(i) (MAR), Lemma 1 (MCAR), and Sample-Covariance Bound -/

section UpperBoundConcentration
variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}

private lemma l2_opNorm_outerProd_self_le (x : EuclideanSpace ℝ (Fin p)) :
    ‖outerProd x x‖ ≤ ‖x‖ ^ 2 := by
  by_cases h0 : outerProd x x = 0; · simp [h0]
  · have h1 := (outerProd_self_posSemidef x).one_le_intrinsicDim_of_ne_zero h0
    rwa [Matrix.intrinsicDim_def, trace_outerProd_self, one_le_div (norm_pos_iff.mpr h0)] at h1

private lemma integral_mat_apply_m {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : Integrable f μ) (j k : Fin p) : (∫ ω, f ω ∂μ) j k = ∫ ω, f ω j k ∂μ := by
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M j k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (L.integral_comp_comm hf).symm

private lemma isSymm_integral_m {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : Integrable f μ) (hs : ∀ᵐ ω ∂μ, (f ω).IsSymm) : (∫ ω, f ω ∂μ).IsSymm := by
  ext j k; rw [Matrix.transpose_apply, integral_mat_apply_m hf k j, integral_mat_apply_m hf j k]
  exact integral_congr_ae (hs.mono fun _ hω ↦ by
    simpa [Matrix.IsSymm] using congr_fun (congr_fun hω j) k)

private lemma posSemidef_integral_m {μ : Measure Ω} {f : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hf : Integrable f μ) (hpsd : ∀ᵐ ω ∂μ, (f ω).PosSemidef) : (∫ ω, f ω ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_integral_m hf (hpsd.mono fun _ h ↦ Matrix.isHermitian_iff_isSymm.mp h.1))) fun v ↦ ?_
  let L : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  change 0 ≤ L (∫ ω, f ω ∂μ); rw [← L.integral_comp_comm hf]
  exact integral_nonneg_of_ae (hpsd.mono fun _ h ↦ h.re_dotProduct_nonneg v)

private lemma covMatrix_posSemidef_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    (TauCeti.covMatrix (μ.map X)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr (by
    ext j k; rw [Matrix.transpose_apply, covMatrix_map_apply_eq_integral_mul hX hmean k j,
      covMatrix_map_apply_eq_integral_mul hX hmean j k]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))) fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  rw [show star v ⬝ᵥ TauCeti.covMatrix (μ.map X) *ᵥ v =
      ⟪u, (TauCeti.covMatrix (μ.map X)).toEuclideanLin u⟫_ℝ by
      simp [u, PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, mul_comm], ← integral_inner_sq_eq_quadForm_covMatrix hX hmean u]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma norm_le_of_posSemidef_le_m {P Q : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hle : P ≤ Q) : ‖P‖ ≤ ‖Q‖ := by
  by_cases hp : p = 0; · subst hp; rw [Subsingleton.elim P Q]
  · have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
    rw [← hP.lambdaMax_eq_norm, ← hQ.lambdaMax_eq_norm, hP.isHermitian.lambdaMax_le_iff_le_smul_one]
    exact hle.trans ((hQ.isHermitian.lambdaMax_le_iff_le_smul_one Q.lambdaMax).mp le_rfl)

private lemma integral_sq_sub_mean_le_m {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Matrix (Fin p) (Fin p) ℝ} (hW_sym : ∀ ω, (W ω).IsSymm)
    (hW_int : Integrable W μ) (hW2_int : Integrable (fun ω ↦ (W ω) ^ 2) μ) :
    let E := ∫ ω, W ω ∂μ
    ∫ ω, (W ω - E) ^ 2 ∂μ ≤ ∫ ω, (W ω) ^ 2 ∂μ ∧
      ∀ u : EuclideanSpace ℝ (Fin p),
        ∫ ω, (⟪u, (W ω - E).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
          ∫ ω, (⟪u, (W ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ := by
  intro E
  have hE_sym : E.IsSymm := isSymm_integral_m hW_int (.of_forall hW_sym)
  let Lr : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := (· * E)
        map_add' := fun _ _ ↦ add_mul _ _ _
        map_smul' := fun _ _ ↦ smul_mul_assoc _ _ _ }
  let Ll : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := (E * ·)
        map_add' := fun _ _ ↦ mul_add _ _ _
        map_smul' := fun _ _ ↦ mul_smul_comm _ _ _ }
  have hLr : Integrable (fun ω ↦ W ω * E) μ := Lr.integrable_comp hW_int
  have hLl : Integrable (fun ω ↦ E * W ω) μ := Ll.integrable_comp hW_int
  have hlin_int : Integrable (fun ω ↦ W ω * E + E * W ω) μ := hLr.add hLl
  have hsub_int : Integrable (fun ω ↦ (W ω) ^ 2 - (W ω * E + E * W ω)) μ := hW2_int.sub hlin_int
  have hint_eq : ∫ ω, (W ω - E) ^ 2 ∂μ = (∫ ω, (W ω) ^ 2 ∂μ) - E ^ 2 := by
    rw [show (fun ω ↦ (W ω - E) ^ 2) = fun ω ↦ (W ω) ^ 2 - (W ω * E + E * W ω) + E ^ 2 from
        funext fun ω ↦ by ext j k; simp only [sq, mul_sub, sub_mul, Matrix.sub_apply,
          Matrix.add_apply]; ring,
      integral_add hsub_int (integrable_const (E ^ 2)), integral_sub hW2_int hlin_int,
      integral_add hLr hLl, integral_const, probReal_univ, one_smul,
      show ∫ ω, W ω * E ∂μ = E * E from Lr.integral_comp_comm hW_int,
      show ∫ ω, E * W ω ∂μ = E * E from Ll.integral_comp_comm hW_int, ← sq]; abel
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [Matrix.le_iff, hint_eq, sub_sub_cancel, sq,
      show E * E = Eᴴ * E by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hE_sym.eq]]
    exact Matrix.posSemidef_conjTranspose_mul_self E
  · let Lu : Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ ⟪u, M.toEuclideanLin u⟫_ℝ
        map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
        map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right] }
    have hf_int : Integrable (fun ω ↦ Lu (W ω)) μ := Lu.integrable_comp hW_int
    have hf2_int : Integrable (fun ω ↦ (Lu (W ω)) ^ 2) μ := by
      refine ((Lu.integrable_comp hW2_int).const_mul (‖u‖ ^ 2)).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hdot (a b : EuclideanSpace ℝ (Fin p)) : ⟪a, b⟫_ℝ = a.ofLp ⬝ᵥ b.ofLp := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have h2 : ‖(W ω).toEuclideanLin u‖ ^ 2 = Lu ((W ω) ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, hdot,
          show Lu ((W ω) ^ 2) = u.ofLp ⬝ᵥ (W ω ^ 2) *ᵥ u.ofLp from hdot u _]
        change (W ω *ᵥ u.ofLp) ⬝ᵥ (W ω *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (W ω ^ 2) *ᵥ u.ofLp
        symm; rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, (hW_sym ω).eq]
      have hsq := pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm u ((W ω).toEuclideanLin u)) 2
      rwa [sq_abs, mul_pow, h2] at hsq
    have hmul_int : Integrable (fun ω ↦ 2 * Lu E * Lu (W ω)) μ := hf_int.const_mul (2 * Lu E)
    have hsub_u : Integrable (fun ω ↦ (Lu (W ω)) ^ 2 - 2 * Lu E * Lu (W ω)) μ :=
      hf2_int.sub hmul_int
    rw [show (fun ω ↦ (⟪u, (W ω - E).toEuclideanLin u⟫_ℝ) ^ 2) =
        fun ω ↦ (Lu (W ω)) ^ 2 - 2 * Lu E * Lu (W ω) + (Lu E) ^ 2 from funext fun ω ↦ by
          change (Lu (W ω - E)) ^ 2 = _; rw [map_sub]; ring,
      integral_add hsub_u (integrable_const ((Lu E) ^ 2)), integral_sub hf2_int hmul_int,
      integral_const_mul, integral_const, probReal_univ, one_smul, Lu.integral_comp_comm hW_int]
    change ∫ ω, (Lu (W ω)) ^ 2 ∂μ - 2 * Lu E * Lu E + (Lu E) ^ 2 ≤ ∫ ω, (Lu (W ω)) ^ 2 ∂μ
    nlinarith [sq_nonneg (Lu E)]

private lemma mcarObs_continuous :
    Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ mcarObs q.2 q.1) := by
  have h : (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ mcarObs q.2 q.1) =
      fun q ↦ WithLp.toLp 2 (fun j ↦ q.2 j * q.1 j) := funext fun q ↦ by ext j; simp [mcarObs_apply]
  rw [h]; exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst))

private lemma outerProd_self_continuous :
    Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ outerProd y y) := by
  have h : (fun y : EuclideanSpace ℝ (Fin p) ↦ outerProd y y) =
      fun y ↦ Matrix.of fun j k ↦ y j * y k := funext fun y ↦ by ext j k; simp [outerProd_apply]
  rw [h]; exact continuous_matrix fun j k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

private lemma mar_obs_moment_pack {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X d : Ω → EuclideanSpace ℝ (Fin p)} {K : ℝ} {δ : Fin p → ℝ}
    (hX : IsSubgaussianCovVec X μ K) (hd_meas : Measurable d) (hd_indepX : IndepFun d X μ)
    (hd_iIndep : iIndepFun (fun j ω ↦ d ω j) μ)
    (hd_bool : ∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) (hd_mean : ∀ j, ∫ ω, d ω j ∂μ = δ j) :
    let Y := fun ω ↦ mcarObs (d ω) (X ω)
    let S := TauCeti.covMatrix (μ.map X)
    let SY := Matrix.of fun j k : Fin p ↦ if j = k then δ j * S j j else δ j * δ k * S j k
    (∀ᵐ ω ∂μ, ‖Y ω‖ ^ 2 ≤ ‖X ω‖ ^ 2) ∧ Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ ∧
    Integrable (fun ω ↦ outerProd (Y ω) (Y ω)) μ ∧ ∫ ω, outerProd (Y ω) (Y ω) ∂μ = SY := by
  intro Y S SY
  have hY_le : ∀ᵐ ω ∂μ, ‖Y ω‖ ^ 2 ≤ ‖X ω‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hd_bool] with ω hω
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Y, mcarObs_apply, Real.norm_eq_abs, sq_abs]
    rcases hω j with h | h <;> simp only [h, zero_mul, one_mul, zero_pow two_ne_zero, le_refl,
      sq_nonneg]
  have hY_aesm : AEStronglyMeasurable Y μ := (mcarObs_continuous.measurable.comp_aemeasurable
    (hX.2.1.aestronglyMeasurable.aemeasurable.prodMk hd_meas.aemeasurable)).aestronglyMeasurable
  have hX2_int := (memLp_two_iff_integrable_sq_norm hX.2.1.aestronglyMeasurable).mp hX.2.1
  have hX4_int : Integrable (fun ω ↦ ‖X ω‖ ^ 4) μ :=
    ((hX.memOrliczPsi_one_norm_sq.memLp zero_lt_one ((continuous_pow 2).comp_aestronglyMeasurable
      hX.2.1.aestronglyMeasurable.norm) 2).integrable_sq).congr (.of_forall fun _ ↦ by ring)
  have hOP_int : Integrable (fun ω ↦ outerProd (Y ω) (Y ω)) μ :=
    hX2_int.mono' (outerProd_self_continuous.comp_aestronglyMeasurable hY_aesm)
      (hY_le.mono fun ω hω ↦ (l2_opNorm_outerProd_self_le (Y ω)).trans hω)
  refine ⟨hY_le, hX4_int, hOP_int, ?_⟩
  have hY_mem : MemLp Y 2 μ := (memLp_two_iff_integrable_sq_norm hY_aesm).mpr
    (hX2_int.mono' ((continuous_pow 2).comp_aestronglyMeasurable hY_aesm.norm)
      (hY_le.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
  have hY_zero : ∫ ω, Y ω ∂μ = 0 := by
    ext j; change (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ ω, Y ω ∂μ) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hY_mem.integrable one_le_two)]
    have hXj0 : ∫ ω, X ω j ∂μ = 0 := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, hX.2.2.1, map_zero] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hX.2.1.integrable one_le_two)
    have hind : IndepFun (fun ω ↦ d ω j) (fun ω ↦ X ω j) μ :=
      hd_indepX.comp (proj_meas_m j) (proj_meas_m j)
    simp only [EuclideanSpace.coe_proj, Y, mcarObs_apply]
    rw [hind.integral_fun_mul_eq_mul_integral ((proj_meas_m j).comp hd_meas).aestronglyMeasurable
      (memLp_coord_m hX.2.1 j).aestronglyMeasurable, hXj0, mul_zero]
  ext j k; rw [integral_mat_apply_m hOP_int j k]; simp_rw [outerProd_apply]
  rw [← covMatrix_map_apply_eq_integral_mul hY_mem hY_zero j k,
    covMatrix_marObs hX.2.1 hX.2.2.1 hd_meas hd_indepX hd_iIndep hd_bool hd_mean j k]; rfl

private lemma psiOrliczNorm_sup_le_of_norm_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hn : 0 < n) {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} {K K_pis : ℝ}
    (hX : ∀ i, IsSubgaussianCovVec (X i) μ K)
    (hS : ∀ i, TauCeti.covMatrix (μ.map (X i)) = S) (hS0 : S ≠ 0)
    (hpis : ∀ (Y : Fin n → Ω → ℝ), (∀ i, AEStronglyMeasurable (Y i) μ) →
      (∀ i, MemOrliczPsi 1 (Y i) μ) →
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      psiOrliczNorm 1 (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y i ω|)) μ ≤
        K_pis * (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ psiOrliczNorm 1 (Y i) μ)) *
          (Real.log ((max n 2 : ℕ) : ℝ)) ^ (1 / (1 : ℝ)))
    (hK_pis_nn : 0 ≤ K_pis) {A : Fin n → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA_le : ∀ i, ∀ᵐ ω ∂μ, ‖A i ω‖ ≤ (2 / (n : ℝ)) * (‖X i ω‖ ^ 2 + S.trace)) :
    MemOrliczPsi 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ∧
      psiOrliczNorm 1 (fun ω ↦ ⨆ i : Fin n, ‖A i ω‖) μ ≤
        K_pis * (2 * (1 + 1 / Real.log 2)) * K ^ 2 * S.trace * Real.log (max 2 (n : ℝ)) / n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS_psd := hS ⟨0, hn⟩ ▸ covMatrix_posSemidef_m (hX ⟨0, hn⟩).2.1 (hX ⟨0, hn⟩).2.2.1
  have htr_pos : 0 < S.trace := by
    have h1 := hS_psd.one_le_intrinsicDim_of_ne_zero hS0
    rw [Matrix.intrinsicDim_def, one_le_div (norm_pos_iff.mpr hS0)] at h1
    exact lt_of_lt_of_le (norm_pos_iff.mpr hS0) h1
  have hK2_ge1 : 1 ≤ K ^ 2 := by
    have h0 := hX ⟨0, hn⟩
    have h1 : S.trace ≤ psiOrliczNorm 1 (fun ω ↦ ‖X ⟨0, hn⟩ ω‖ ^ 2) μ := by
      rw [← hS ⟨0, hn⟩, ← integral_norm_sq_eq_trace_covMatrix h0.2.1 h0.2.2.1,
        show ∫ ω, ‖X ⟨0, hn⟩ ω‖ ^ 2 ∂μ = ∫ ω, |‖X ⟨0, hn⟩ ω‖ ^ 2| ∂μ from
          integral_congr_ae (.of_forall fun _ ↦ (abs_of_nonneg (sq_nonneg _)).symm)]
      exact integral_abs_le_psiOrliczNorm_one
        ((continuous_pow 2).comp_aestronglyMeasurable h0.2.1.aestronglyMeasurable.norm)
        h0.memOrliczPsi_one_norm_sq
    have h2 := h0.psiOrliczNorm_one_norm_sq_le; rw [hS ⟨0, hn⟩] at h2; nlinarith [h1.trans h2]
  have hconst_mem : MemOrliczPsi 1 (fun _ : Ω ↦ S.trace) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]; exact ENNReal.ofReal_ne_top
  let Z : Fin n → Ω → ℝ := fun i ω ↦ (2 / (n : ℝ)) * (‖X i ω‖ ^ 2 + S.trace)
  have hZ_aesm (i : Fin n) : AEStronglyMeasurable (Z i) μ :=
    (((continuous_pow 2).comp_aestronglyMeasurable (hX i).2.1.aestronglyMeasurable.norm).add
      aestronglyMeasurable_const).const_mul _
  have hZ_mem (i : Fin n) : MemOrliczPsi 1 (Z i) μ := by
    have hadd := memOrliczPsi_one_add ((continuous_pow 2).comp_aestronglyMeasurable
      (hX i).2.1.aestronglyMeasurable.norm) aestronglyMeasurable_const
      (hX i).memOrliczPsi_one_norm_sq hconst_mem
    dsimp only [Z]
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul zero_lt_one,
      show (fun ω ↦ ‖X i ω‖ ^ 2 + S.trace) = (fun ω ↦ ‖X i ω‖ ^ 2) + fun _ ↦ S.trace from rfl]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memOrliczPsi_iff.mp hadd)
  have hZ_norm (i : Fin n) :
      psiOrliczNorm 1 (Z i) μ ≤ (2 / (n : ℝ)) * (1 + 1 / Real.log 2) * K ^ 2 * S.trace := by
    have hadd_le := psiOrliczNorm_one_add_le ((continuous_pow 2).comp_aestronglyMeasurable
      (hX i).2.1.aestronglyMeasurable.norm) aestronglyMeasurable_const
      (hX i).memOrliczPsi_one_norm_sq hconst_mem
    have h1 := (hX i).psiOrliczNorm_one_norm_sq_le; rw [hS i] at h1
    have h2 : psiOrliczNorm 1 (fun _ : Ω ↦ S.trace) μ = S.trace / Real.log 2 := by
      rw [psiOrliczNorm_const zero_lt_one, abs_of_pos htr_pos, div_self one_ne_zero, Real.rpow_one]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h3 : S.trace / Real.log 2 ≤ (1 / Real.log 2) * K ^ 2 * S.trace :=
      (le_mul_of_one_le_left (by positivity) hK2_ge1).trans_eq (by ring)
    dsimp only [Z]
    rw [psiOrliczNorm_const_mul zero_lt_one, abs_of_pos (by positivity : (0 : ℝ) < 2 / (n : ℝ))]
    have hsum_psi : psiOrliczNorm 1 (fun ω ↦ ‖X i ω‖ ^ 2 + S.trace) μ ≤
        (1 + 1 / Real.log 2) * K ^ 2 * S.trace := by
      rw [show (fun ω ↦ ‖X i ω‖ ^ 2 + S.trace) =
          (fun ω ↦ ‖X i ω‖ ^ 2) + fun _ ↦ S.trace from rfl]
      refine hadd_le.trans ?_
      rw [h2]
      exact (add_le_add h1 h3).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hsum_psi (by positivity)).trans_eq (by ring)
  have hle_supZ : ∀ᵐ ω ∂μ, |⨆ i : Fin n, ‖A i ω‖| ≤
      |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Z i ω|)| := by
    filter_upwards [ae_all_iff.mpr hA_le] with ω hω
    have hsup : (⨆ i : Fin n, ‖A i ω‖) = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖A i ω‖) :=
      le_antisymm (ciSup_le fun i ↦ Finset.le_sup' (fun i ↦ ‖A i ω‖) (Finset.mem_univ i))
        (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (f := fun j : Fin n ↦ ‖A j ω‖)
          (Set.finite_range _).bddAbove i)
    rw [hsup, abs_of_nonneg ((norm_nonneg (A ⟨0, hn⟩ ω)).trans
        (Finset.le_sup' (fun i ↦ ‖A i ω‖) (Finset.mem_univ _))),
      abs_of_nonneg ((abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |Z i ω|) (Finset.mem_univ ⟨0, hn⟩)))]
    exact Finset.sup'_le _ _ fun i _ ↦
      (hω i).trans ((le_abs_self _).trans (Finset.le_sup' (fun j ↦ |Z j ω|) (Finset.mem_univ i)))
  have hsupZ_mem : MemOrliczPsi 1
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Z i ω|)) μ :=
    ne_top_of_le_ne_top
      (memOrliczPsi_one_sum Finset.univ (fun i _ ↦ hZ_aesm i) (fun i _ ↦ hZ_mem i))
      (eOrliczPsiNorm_mono_ae zero_lt_one (.of_forall fun ω ↦ by
        have hZnn (i : Fin n) : 0 ≤ Z i ω := by dsimp only [Z]; positivity
        rw [abs_of_nonneg ((abs_nonneg _).trans
            (Finset.le_sup' (fun i ↦ |Z i ω|) (Finset.mem_univ ⟨0, hn⟩))),
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hZnn i)]
        exact Finset.sup'_le _ _ fun i _ ↦ by
          rw [abs_of_nonneg (hZnn i)]
          exact Finset.single_le_sum (fun j _ ↦ hZnn j) (Finset.mem_univ i)))
  refine ⟨ne_top_of_le_ne_top hsupZ_mem (eOrliczPsiNorm_mono_ae zero_lt_one hle_supZ),
    (psiOrliczNorm_mono_ae zero_lt_one hsupZ_mem hle_supZ).trans ((hpis Z hZ_aesm hZ_mem).trans ?_)⟩
  rw [div_self one_ne_zero, Real.rpow_one, Nat.cast_max, Nat.cast_ofNat, max_comm]
  have hlog_nn : 0 ≤ Real.log (max (2 : ℝ) (n : ℝ)) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sup'_le _ _ fun i _ ↦ hZ_norm i) hK_pis_nn) hlog_nn).trans_eq (by ring)

private lemma mar_offDiag_and_diagPart_sampleCov_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ} (_ : 0 < n) {X d : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
        {S : Matrix (Fin p) (Fin p) ℝ} {K δ_max : ℝ} {δ : Fin p → ℝ},
        iIndepFun (fun i ω ↦ (X i ω, d i ω)) μ → (∀ i, IsSubgaussianCovVec (X i) μ K) →
        (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) → (∀ i, Measurable (d i)) →
        (∀ i, IndepFun (d i) (X i) μ) → (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
        (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) → (∀ i j, ∫ ω, d i ω j ∂μ = δ j) →
        (∀ j, δ j ≤ δ_max) → 0 ≤ δ_max → δ_max ≤ 1 → ∀ t : ℝ, 0 < t →
          let SY : Matrix (Fin p) (Fin p) ℝ :=
            Matrix.of fun j k ↦ if j = k then δ j * S j j else δ j * δ k * S j k
          1 - Real.exp (-t) ≤ μ.real {ω |
            ‖offDiag (sampleCov (fun i ↦ mcarObs (d i ω) (X i ω)) - SY)‖ ≤ C * K ^ 2 * ‖S‖ *
              (δ_max * Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) / n) +
               δ_max * Real.sqrt (t / n) + effectiveRank S *
                (t + Real.log (max 2 (effectiveRank S))) / n * Real.log (max 2 (n : ℝ))) ∧
            ‖diagPart (sampleCov (fun i ↦ mcarObs (d i ω) (X i ω)) - SY)‖ ≤ C * K ^ 2 * ‖S‖ *
              (Real.sqrt δ_max * Real.sqrt (effectiveRank S *
                  Real.log (max 2 (effectiveRank S)) / n) +
               Real.sqrt δ_max * Real.sqrt (t / n) + effectiveRank S *
                (t + Real.log (max 2 (effectiveRank S))) / n * Real.log (max 2 (n : ℝ)))} := by
  obtain ⟨C_B, hC_B_pos, hbern⟩ := Matrix.exists_unbounded_intrinsic_matrix_bernstein
  obtain ⟨K_pis, hK_pis_pos, hpis⟩ :=
    ProbabilityTheory.exists_pisier_max_psiOrliczNorm_le_max_two zero_lt_one
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_M : ℝ := K_pis * (2 * (1 + 1 / Real.log 2)); set C : ℝ := C_B * max 19 (3 * C_M)
  refine ⟨C, by positivity, fun {Ω} _ {μ} _ {p n} hn {X d S K δ_max δ} hjoint hX hS hd_m
      hd_indX hd_iInd hd_bool hd_mean hδ_le hδ_nn hδ_le1 t ht ↦ ?_⟩
  intro SY
  let Y : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ mcarObs (d i ω) (X i ω)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_pos : 0 < K := (hX ⟨0, hn⟩).1
  have hS_psd := hS ⟨0, hn⟩ ▸ covMatrix_posSemidef_m (hX ⟨0, hn⟩).2.1 (hX ⟨0, hn⟩).2.2.1
  have hr_nn : 0 ≤ effectiveRank S := effectiveRank_nonneg_of_posSemidef hS_psd
  have hlog_ge2 (x : ℝ) : 0 ≤ Real.log (max 2 x) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hlogr_nn := hlog_ge2 (effectiveRank S); have hlogn_nn := hlog_ge2 (n : ℝ)
  by_cases htriv : S = 0 ∨ δ_max = 0
  · have hzero_ae : ∀ᵐ ω ∂μ, sampleCov (fun i ↦ Y i ω) - SY = 0 := by
      rcases htriv with rfl | rfl
      · have hX0 (i : Fin n) : ∀ᵐ ω ∂μ, X i ω = 0 := by
          have h0 : ∫ ω, ‖X i ω‖ ^ 2 ∂μ = 0 := by
            rw [integral_norm_sq_eq_trace_covMatrix (hX i).2.1 (hX i).2.2.1, hS i]; simp
          exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
            ((memLp_two_iff_integrable_sq_norm (hX i).2.1.aestronglyMeasurable).mp
              (hX i).2.1)).mp h0).mono fun _ h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp h)
        filter_upwards [ae_all_iff.mpr hX0] with ω hω
        have hSY0 : SY = 0 := by ext j k; by_cases h : j = k <;> simp [SY, h]
        have hY0 (i : Fin n) : outerProd (Y i ω) (Y i ω) = 0 := by
          ext j k; simp [Y, mcarObs_apply, hω i]
        simp [hSY0, sampleCov_def, hY0]
      · have hδ0 (j : Fin p) : δ j = 0 :=
          le_antisymm (hδ_le j) (delta_bounds_m (hd_bool ⟨0, hn⟩) (hd_mean ⟨0, hn⟩) j).1
        have hd0 (i : Fin n) (j : Fin p) : ∀ᵐ ω ∂μ, d i ω j = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae ((hd_bool i j).mono fun _ h ↦ by
              change (0 : ℝ) ≤ _; rcases h with h | h <;> linarith)
            (integrable_bernoulli_coord (hd_m i) (hd_bool i) j)).mp (by rw [hd_mean i j, hδ0 j])
        filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hd0 i)] with ω hω
        have hSY0 : SY = 0 := by ext j k; by_cases h : j = k <;> simp [SY, h, hδ0]
        have hY0 (i : Fin n) : outerProd (Y i ω) (Y i ω) = 0 := by
          ext j k; simp [Y, mcarObs_apply, hω i]
        simp [hSY0, sampleCov_def, hY0]
    refine (show 1 - Real.exp (-t) ≤ 1 by linarith [Real.exp_pos (-t)]).trans_eq ?_
    rw [← probReal_univ (μ := μ)]
    refine (measureReal_congr (hzero_ae.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)).symm
    change ‖offDiag (sampleCov (fun i ↦ Y i ω) - SY)‖ ≤ _ ∧
      ‖diagPart (sampleCov (fun i ↦ Y i ω) - SY)‖ ≤ _
    have hoff0 : offDiag (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
      ext j k; by_cases h : j = k <;> simp [h]
    have hdiag0 : diagPart (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
      ext j k; by_cases h : j = k <;> simp [h]
    rw [hω, hoff0, hdiag0, norm_zero]
    have hCKS : 0 ≤ C * K ^ 2 * ‖S‖ := by positivity
    exact ⟨mul_nonneg hCKS (by positivity), mul_nonneg hCKS (by positivity)⟩
  push Not at htriv; obtain ⟨hS0, hδ_ne0⟩ := htriv
  have hδ_pos : 0 < δ_max := lt_of_le_of_ne hδ_nn (Ne.symm hδ_ne0)
  have hS_norm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  have hr_ge1 : 1 ≤ effectiveRank S := by
    rw [effectiveRank_def]; exact hS_psd.one_le_intrinsicDim_of_ne_zero hS0
  have htr_eq : S.trace = effectiveRank S * ‖S‖ := by
    rw [effectiveRank_def, Matrix.intrinsicDim_def, div_mul_cancel₀ _ hS_norm_pos.ne']
  have htr_pos : 0 < S.trace := by rw [htr_eq]; positivity
  set Lr : ℝ := Real.log (max 2 (effectiveRank S)); set Ln : ℝ := Real.log (max 2 (n : ℝ))
  set t' : ℝ := t + Real.log 2; have ht' : 0 < t' := by linarith
  have hlog2_le_Lr : Real.log 2 ≤ Lr := Real.log_le_log zero_lt_two (le_max_left _ _)
  have hpack (i : Fin n) := mar_obs_moment_pack (hX i) (hd_m i) (hd_indX i) (hd_iInd i)
    (hd_bool i) (hd_mean i)
  have hSY_sym : SY.IsSymm := by
    have hS_sym : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.1
    ext j k; by_cases hjk : j = k; · subst hjk; simp [SY]
    · simp only [Matrix.transpose_apply, SY, Matrix.of_apply, hjk, Ne.symm hjk, ↓reduceIte]
      rw [show S k j = S j k by simpa [Matrix.IsSymm] using congr_fun (congr_fun hS_sym j) k]; ring
  set M_psi : ℝ := C_M * K ^ 2 * S.trace * Ln / n
  have htail_of (T : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ)
      (hT_sym : ∀ M, M.IsSymm → (T M).IsSymm) (hT_norm : ∀ M, ‖T M‖ ≤ 2 * ‖M‖)
      {α β γ : ℝ} (hα : 0 < α) (hβ : β ≤ α) (hγ : 0 ≤ γ)
      (hnorm_sq : ∀ i, ‖∫ ω, (T (outerProd (Y i ω) (Y i ω))) ^ 2 ∂μ‖ ≤ α * ‖S‖)
      (htrace_sq : ∀ i, (∫ ω, (T (outerProd (Y i ω) (Y i ω))) ^ 2 ∂μ).trace ≤ β * S.trace)
      (hweak_sq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
        ∫ ω, (⟪u, (T (outerProd (Y i ω) (Y i ω))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ γ ^ 2) :
      μ.real {ω | C_B * (2 * Real.sqrt (α * ‖S‖ * Lr / n) + (γ / Real.sqrt n) * Real.sqrt t' +
          M_psi * (t' + 2 * Lr)) < ‖T (sampleCov (fun i ↦ Y i ω) - SY)‖} ≤ Real.exp (-t') := by
    let W (i : Fin n) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ := T (outerProd (Y i ω) (Y i ω))
    let A (i : Fin n) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • (W i ω - T SY)
    have hsum_A (ω : Ω) : ∑ i : Fin n, A i ω = T (sampleCov (fun i ↦ Y i ω) - SY) := by
      simp only [A, W, sampleCov_def, map_sub, map_smul, map_sum, ← Finset.smul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    have hφ_cont : Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        (n : ℝ)⁻¹ • (T (outerProd (mcarObs q.2 q.1) (mcarObs q.2 q.1)) - T SY)) :=
      (continuous_const_smul (n : ℝ)⁻¹).comp ((continuous_sub_right (T SY)).comp
        (T.continuous.comp (outerProd_self_continuous.comp mcarObs_continuous)))
    have hA_ind : iIndepFun A μ := hjoint.comp (fun _ ↦ _) (fun _ ↦ hφ_cont.measurable)
    have hA_m (i : Fin n) : AEMeasurable (A i) μ := hφ_cont.measurable.comp_aemeasurable
      ((hX i).2.1.aestronglyMeasurable.aemeasurable.prodMk (hd_m i).aemeasurable)
    have hTW_sym (i : Fin n) (ω : Ω) : (W i ω).IsSymm := hT_sym _ (outerProd_self_isSymm _)
    have hA_sym (i : Fin n) : ∀ᵐ ω ∂μ, (A i ω).IsSymm := .of_forall fun ω ↦ by
      have h1 := hTW_sym i ω; have h2 := hT_sym SY hSY_sym
      ext j k; simp only [A, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply]
      rw [show W i ω k j = W i ω j k by simpa [Matrix.IsSymm] using congr_fun (congr_fun h1 j) k,
        show T SY k j = T SY j k by simpa [Matrix.IsSymm] using congr_fun (congr_fun h2 j) k]
    have hTW_int (i : Fin n) : Integrable (W i) μ := T.integrable_comp (hpack i).2.2.1
    have hTW_mean (i : Fin n) : ∫ ω, W i ω ∂μ = T SY := by
      have hE := (hpack i).2.2.2; rw [hS i] at hE
      exact (T.integral_comp_comm (hpack i).2.2.1).trans (by rw [hE])
    have hTW2_int (i : Fin n) : Integrable (fun ω ↦ (W i ω) ^ 2) μ :=
      ((hpack i).2.1.const_mul 4).mono'
        ((continuous_pow 2).comp_aestronglyMeasurable (hTW_int i).aestronglyMeasurable)
        ((hpack i).1.mono fun ω hω ↦ by
          have h1 : ‖W i ω‖ ≤ 2 * ‖X i ω‖ ^ 2 :=
            (hT_norm _).trans (by linarith [l2_opNorm_outerProd_self_le (Y i ω)])
          calc ‖(W i ω) ^ 2‖ ≤ ‖W i ω‖ ^ 2 := by rw [sq, sq]; exact Matrix.l2_opNorm_mul _ _
            _ ≤ (2 * ‖X i ω‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = 4 * ‖X i ω‖ ^ 4 := by ring)
    have hA_mean (i : Fin n) : ∫ ω, A i ω ∂μ = 0 := by
      simp only [A, integral_smul, integral_sub (hTW_int i) (integrable_const _), integral_const,
        probReal_univ, one_smul, hTW_mean i, sub_self, smul_zero]
    have hnorm_TSY : ‖T SY‖ ≤ 2 * S.trace := by
      rw [← hTW_mean ⟨0, hn⟩]; refine (norm_integral_le_integral_norm _).trans ?_
      have hX2 := (memLp_two_iff_integrable_sq_norm (hX ⟨0, hn⟩).2.1.aestronglyMeasurable).mp
        (hX ⟨0, hn⟩).2.1
      exact (integral_mono_ae (hTW_int ⟨0, hn⟩).norm (hX2.const_mul 2) ((hpack ⟨0, hn⟩).1.mono
        fun ω hω ↦ (hT_norm _).trans
          (by linarith [l2_opNorm_outerProd_self_le (Y ⟨0, hn⟩ ω)]))).trans_eq
        (by rw [integral_const_mul, integral_norm_sq_eq_trace_covMatrix (hX ⟨0, hn⟩).2.1
          (hX ⟨0, hn⟩).2.2.1, hS ⟨0, hn⟩])
    have hM_pack := psiOrliczNorm_sup_le_of_norm_bound (A := A) hn hX hS hS0
      (fun Z hm hme ↦ hpis hn Z hm hme) hK_pis_pos.le fun i ↦ (hpack i).1.mono fun ω hω ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
        have h1 : ‖W i ω‖ ≤ 2 * ‖X i ω‖ ^ 2 :=
          (hT_norm _).trans (by linarith [l2_opNorm_outerProd_self_le (Y i ω)])
        have h2 := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add h1 hnorm_TSY)) (inv_nonneg.mpr hn_pos.le)
        linarith [show (n : ℝ)⁻¹ * (2 * ‖X i ω‖ ^ 2 + 2 * S.trace) =
          (2 / (n : ℝ)) * (‖X i ω‖ ^ 2 + S.trace) by ring]
    let E : Matrix (Fin p) (Fin p) ℝ := ∑ i : Fin n, ((n : ℝ)⁻¹ ^ 2) • ∫ ω, (W i ω) ^ 2 ∂μ
    let V : Matrix (Fin p) (Fin p) ℝ := E + (α / n) • S
    have hE_psd : E.PosSemidef := Finset.sum_induction _
      (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
      (Matrix.PosSemidef.zero : (0 : Matrix (Fin p) (Fin p) ℝ).PosSemidef) fun i _ ↦
        (posSemidef_integral_m (hTW2_int i) (.of_forall fun ω ↦ by
          rw [sq]; nth_rw 1 [← (hTW_sym i ω).eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact Matrix.posSemidef_conjTranspose_mul_self _)).smul (sq_nonneg _)
    have hαn_nn : (0 : ℝ) ≤ α / n := by positivity
    have hV_psd : V.PosSemidef := hE_psd.add (hS_psd.smul hαn_nn)
    have hA_var : ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ V := by
      have hsum_le : ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ ≤ E :=
        Finset.sum_le_sum fun i _ ↦ by
          have hc := (integral_sq_sub_mean_le_m (hTW_sym i) (hTW_int i) (hTW2_int i)).1
          rw [hTW_mean i] at hc
          have hA2 : (fun ω ↦ (A i ω) ^ 2) = fun ω ↦ ((n : ℝ)⁻¹ ^ 2) • (W i ω - T SY) ^ 2 :=
            funext fun ω ↦ by
              ext j k; simp only [A, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rw [hA2, integral_smul, Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp hc).smul (sq_nonneg _)
      exact hsum_le.trans (Matrix.le_iff.mpr (by
        dsimp only [V]; rw [add_sub_cancel_left]; exact hS_psd.smul hαn_nn))
    have hV_lo : α * ‖S‖ / n ≤ ‖V‖ := by
      have h1 := norm_le_of_posSemidef_le_m (hS_psd.smul hαn_nn) hV_psd
        (Matrix.le_iff.mpr (by dsimp only [V]; rw [add_sub_cancel_right]; exact hE_psd))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαn_nn] at h1
      linarith [show α / n * ‖S‖ = α * ‖S‖ / n by ring]
    have hV_hi : ‖V‖ ≤ 2 * α * ‖S‖ / n := by
      have hEn : ‖E‖ ≤ α * ‖S‖ / n := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (n : ℝ)⁻¹ ^ 2 * (α * ‖S‖))
          fun i _ ↦ ?_).trans_eq ?_
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hnorm_sq i) (sq_nonneg _)
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
      have h2 : ‖(α / n) • S‖ = α * ‖S‖ / n := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαn_nn]; ring
      dsimp only [V]
      linarith [norm_add_le E ((α / n) • S),
        show α * ‖S‖ / n + α * ‖S‖ / n = 2 * α * ‖S‖ / n by ring]
    have hV_log : Real.log (max 2 V.intrinsicDim) ≤ 2 * Lr := by
      have htr_hi : V.trace ≤ 2 * α * S.trace / n := by
        have hEtr : E.trace ≤ β * S.trace / n := by
          dsimp only [E]
          rw [Matrix.trace_sum]
          refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (n : ℝ)⁻¹ ^ 2 * (β * S.trace))
            fun i _ ↦ ?_).trans_eq ?_
          · rw [Matrix.trace_smul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (htrace_sq i) (sq_nonneg _)
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
        dsimp only [V]
        rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        have hβ_le :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβ htr_pos.le) hn_pos.le
        linarith [show α * S.trace / n + α / n * S.trace = 2 * α * S.trace / n by ring]
      have hid_le : V.intrinsicDim ≤ 2 * effectiveRank S := by
        rw [Matrix.intrinsicDim_def, effectiveRank_def, Matrix.intrinsicDim_def]
        exact (div_le_div₀ (by positivity) htr_hi (by positivity) hV_lo).trans_eq (by
          field_simp [hn_pos.ne', hα.ne', hS_norm_pos.ne'])
      have hmax : max 2 V.intrinsicDim ≤ 2 * max 2 (effectiveRank S) :=
        max_le (by linarith [le_max_left (2 : ℝ) (effectiveRank S)])
          (hid_le.trans (mul_le_mul_of_nonneg_left (le_max_right 2 _) zero_le_two))
      have hpos2 : (0 : ℝ) < max 2 (effectiveRank S) := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
      exact (Real.log_le_log (lt_of_lt_of_le zero_lt_two (le_max_left _ _)) hmax).trans
        (by rw [Real.log_mul two_ne_zero hpos2.ne']; linarith)
    have hA_weak (u : EuclideanSpace ℝ (Fin p)) (hu : ‖u‖ = 1) :
        ∑ i : Fin n, ∫ ω, (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤ (γ / Real.sqrt n) ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (n : ℝ)⁻¹ ^ 2 * γ ^ 2)
        fun i _ ↦ ?_).trans_eq ?_
      · have hc := (integral_sq_sub_mean_le_m (hTW_sym i) (hTW_int i) (hTW2_int i)).2 u
        rw [hTW_mean i] at hc
        rw [show (fun ω ↦ (⟪u, (A i ω).toEuclideanLin u⟫_ℝ) ^ 2) = fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
            (⟪u, (W i ω - T SY).toEuclideanLin u⟫_ℝ) ^ 2 from funext fun _ ↦ by
              simp only [A, map_smul, LinearMap.smul_apply, inner_smul_right, mul_pow],
          integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hc.trans (hweak_sq i u hu)) (sq_nonneg _)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']
    have htail := hbern hA_ind hA_m hA_sym hA_mean hV_psd hA_var (by positivity) hA_weak
      (by positivity : 0 ≤ M_psi) hM_pack.1 hM_pack.2 t' ht'
    have hrad_le : C_B * (Real.sqrt (‖V‖ * Real.log (max 2 V.intrinsicDim)) +
        (γ / Real.sqrt n) * Real.sqrt t' + M_psi * (t' + Real.log (max 2 V.intrinsicDim))) ≤
        C_B * (2 * Real.sqrt (α * ‖S‖ * Lr / n) + (γ / Real.sqrt n) * Real.sqrt t' +
          M_psi * (t' + 2 * Lr)) := by
      have hv : Real.sqrt (‖V‖ * Real.log (max 2 V.intrinsicDim)) ≤
          2 * Real.sqrt (α * ‖S‖ * Lr / n) := by
        have hp : ‖V‖ * Real.log (max 2 V.intrinsicDim) ≤ 4 * (α * ‖S‖ * Lr / n) := by
          have hm := mul_le_mul hV_hi hV_log (hlog_ge2 _) (by positivity)
          linarith [show 2 * α * ‖S‖ / n * (2 * Lr) = 4 * (α * ‖S‖ * Lr / n) by ring]
        exact (Real.sqrt_le_sqrt hp).trans_eq (by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
      have hm_log : M_psi * (t' + Real.log (max 2 V.intrinsicDim)) ≤ M_psi * (t' + 2 * Lr) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hV_log) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hC_B_pos.le
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail
    simp only [Set.mem_ofPred_eq, hsum_A] at hω ⊢; exact lt_of_le_of_lt hrad_le hω
  let Ldiag : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := diagPart
        map_add' := fun _ _ ↦ by ext j k; by_cases h : j = k <;> simp [h]
        map_smul' := fun _ _ ↦ by ext j k; by_cases h : j = k <;> simp [h] }
  let Loff : Matrix (Fin p) (Fin p) ℝ →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    ContinuousLinearMap.id ℝ _ - Ldiag
  have hLoff (M : Matrix (Fin p) (Fin p) ℝ) : Loff M = offDiag M := by rw [offDiag_def]; rfl
  have hLdiag (M : Matrix (Fin p) (Fin p) ℝ) : Ldiag M = diagPart M := rfl
  have hLoff_sym (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.IsSymm) : (Loff M).IsSymm := by
    rw [hLoff]; ext j k; by_cases h : j = k; · subst h; simp
    · simp only [Matrix.transpose_apply, offDiag_apply_ne _ h, offDiag_apply_ne _ (Ne.symm h)]
      simpa [Matrix.IsSymm] using congr_fun (congr_fun hM j) k
  have hLdiag_sym (M : Matrix (Fin p) (Fin p) ℝ) (_ : M.IsSymm) : (Ldiag M).IsSymm := by
    rw [hLdiag]; ext j k; by_cases h : j = k; · subst h; simp
    · simp [h, Ne.symm h]
  have hoff_n (i : Fin n) :
      ‖∫ ω, (Loff (outerProd (Y i ω) (Y i ω))) ^ 2 ∂μ‖ ≤
        (10 * K ^ 4 * δ_max ^ 2 * S.trace) * ‖S‖ := by
    simp_rw [hLoff]
    have hb := l2_opNorm_integral_offDiag_outerProd_sq_le (hX i) (hd_m i) (hd_indX i) (hd_iInd i)
      (hd_bool i) (hd_mean i) hδ_le hδ_nn hδ_le1
    dsimp only at hb; rwa [hS i] at hb
  have hoff_tr (i : Fin n) :
      (∫ ω, (Loff (outerProd (Y i ω) (Y i ω))) ^ 2 ∂μ).trace ≤
        (2 * K ^ 4 * δ_max ^ 2 * S.trace) * S.trace := by
    simp_rw [hLoff]
    have hb := trace_integral_offDiag_outerProd_sq_le (hX i) (hd_m i) (hd_indX i) (hd_iInd i)
      (hd_bool i) (hd_mean i) hδ_le hδ_nn
    dsimp only at hb; rw [hS i] at hb; exact hb.trans_eq (by ring)
  have hoff_wk (i : Fin n) (u : EuclideanSpace ℝ (Fin p)) (hu : ‖u‖ = 1) :
      ∫ ω, (⟪u, (Loff (outerProd (Y i ω) (Y i ω))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
        (12 * K ^ 2 * δ_max * ‖S‖) ^ 2 := by
    simp_rw [hLoff]
    have hb := integral_inner_offDiag_outerProd_sq_le (hX i) (hd_m i) (hd_indX i) (hd_iInd i)
      (hd_bool i) (hd_mean i) hδ_le hδ_nn hδ_le1 hu
    dsimp only at hb; rw [hS i] at hb
    rw [show (12 * K ^ 2 * δ_max * ‖S‖) ^ 2 = 144 * K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2 by ring]
    linarith [show 0 ≤ K ^ 4 * δ_max ^ 2 * ‖S‖ ^ 2 by positivity]
  have htail_off := htail_of Loff hLoff_sym (fun M ↦ by rw [hLoff]; exact l2_opNorm_offDiag_le M)
    (α := 10 * K ^ 4 * δ_max ^ 2 * S.trace) (β := 2 * K ^ 4 * δ_max ^ 2 * S.trace)
    (γ := 12 * K ^ 2 * δ_max * ‖S‖) (by positivity)
    (by linarith [show 0 ≤ K ^ 4 * δ_max ^ 2 * S.trace by positivity]) (by positivity)
    hoff_n hoff_tr hoff_wk
  have hdiag_n (i : Fin n) :
      ‖∫ ω, (Ldiag (outerProd (Y i ω) (Y i ω))) ^ 2 ∂μ‖ ≤ (2 * K ^ 4 * δ_max * ‖S‖) * ‖S‖ := by
    simp_rw [hLdiag]
    have hb := l2_opNorm_integral_diagPart_outerProd_sq_le (hX i) (hd_m i) (hd_indX i)
      (hd_bool i) (hd_mean i) hδ_le hδ_nn
    dsimp only at hb; rw [hS i] at hb; exact hb.trans_eq (by ring)
  have hdiag_tr (i : Fin n) :
      (∫ ω, (Ldiag (outerProd (Y i ω) (Y i ω))) ^ 2 ∂μ).trace ≤
        (2 * K ^ 4 * δ_max * ‖S‖) * S.trace := by
    simp_rw [hLdiag]
    have hb := trace_integral_diagPart_outerProd_sq_le (hX i) (hd_m i) (hd_indX i)
      (hd_bool i) (hd_mean i) hδ_le hδ_nn
    dsimp only at hb; rw [hS i] at hb; exact hb.trans_eq (by ring)
  have hdiag_wk (i : Fin n) (u : EuclideanSpace ℝ (Fin p)) (hu : ‖u‖ = 1) :
      ∫ ω, (⟪u, (Ldiag (outerProd (Y i ω) (Y i ω))).toEuclideanLin u⟫_ℝ) ^ 2 ∂μ ≤
        (2 * K ^ 2 * Real.sqrt δ_max * ‖S‖) ^ 2 := by
    simp_rw [hLdiag]
    have hb := integral_inner_diagPart_outerProd_sq_le (hX i) (hd_m i) (hd_indX i) (hd_iInd i)
      (hd_bool i) (hd_mean i) hδ_le hδ_nn hδ_le1 hu
    dsimp only at hb; rw [hS i] at hb
    rw [show (2 * K ^ 2 * Real.sqrt δ_max * ‖S‖) ^ 2 = 4 * K ^ 4 * δ_max * ‖S‖ ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hδ_nn]; ring]
    linarith [show 0 ≤ K ^ 4 * δ_max * ‖S‖ ^ 2 by positivity]
  have htail_diag := htail_of Ldiag hLdiag_sym
    (fun M ↦ by rw [hLdiag]; linarith [l2_opNorm_diagPart_le M, norm_nonneg M])
    (α := 2 * K ^ 4 * δ_max * ‖S‖) (β := 2 * K ^ 4 * δ_max * ‖S‖)
    (γ := 2 * K ^ 2 * Real.sqrt δ_max * ‖S‖) (by positivity) le_rfl (by positivity)
    hdiag_n hdiag_tr hdiag_wk
  simp_rw [hLoff] at htail_off; simp_rw [hLdiag] at htail_diag
  set T1 : ℝ := Real.sqrt (effectiveRank S * Lr / n); set T2 : ℝ := Real.sqrt (t / n)
  set T3 : ℝ := effectiveRank S * (t + Lr) / n * Ln
  set B_off : ℝ := C * K ^ 2 * ‖S‖ * (δ_max * T1 + δ_max * T2 + T3)
  set B_diag : ℝ := C * K ^ 2 * ‖S‖ * (Real.sqrt δ_max * T1 + Real.sqrt δ_max * T2 + T3)
  have hsqrt_t' : Real.sqrt t' / Real.sqrt n ≤ T2 + T1 := by
    have h1 : Real.sqrt t' ≤ Real.sqrt t + Real.sqrt (effectiveRank S * Lr) := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      rw [add_sq, Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity)]
      have : Real.log 2 ≤ effectiveRank S * Lr := by nlinarith
      linarith [mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg (effectiveRank S * Lr))]
    dsimp only [T1, T2]; rw [Real.sqrt_div ht.le, Real.sqrt_div (by positivity), ← add_div]
    exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hM_le : M_psi * (t' + 2 * Lr) ≤ 3 * C_M * K ^ 2 * ‖S‖ * T3 := by
    refine (mul_le_mul_of_nonneg_left (by dsimp only [t']; linarith :
      t' + 2 * Lr ≤ 3 * (t + Lr)) (by positivity)).trans_eq ?_
    dsimp only [M_psi, T3]; rw [htr_eq]; ring
  have hcomb_rad {q a1 a2 v w : ℝ} (hq : 0 ≤ q) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha : a1 + a2 ≤ 19)
      (hv : v ≤ a1 * K ^ 2 * ‖S‖ * q * T1) (hw : w ≤ a2 * K ^ 2 * ‖S‖ * q * (T2 + T1)) :
      C_B * (v + w + M_psi * (t' + 2 * Lr)) ≤ C * K ^ 2 * ‖S‖ * (q * T1 + q * T2 + T3) := by
    set R := max 19 (3 * C_M)
    have h1 : (a1 + a2) * (K ^ 2 * ‖S‖ * (q * T1)) ≤ R * (K ^ 2 * ‖S‖ * (q * T1)) :=
      mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _)) (by positivity)
    have h2 : a2 * (K ^ 2 * ‖S‖ * (q * T2)) ≤ R * (K ^ 2 * ‖S‖ * (q * T2)) :=
      mul_le_mul_of_nonneg_right ((by linarith : a2 ≤ 19).trans (le_max_left _ _)) (by positivity)
    have h3 : (3 * C_M) * (K ^ 2 * ‖S‖ * T3) ≤ R * (K ^ 2 * ‖S‖ * T3) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hvw : v + w ≤ R * (K ^ 2 * ‖S‖ * (q * T1)) + R * (K ^ 2 * ‖S‖ * (q * T2)) := by
      linarith [show a1 * K ^ 2 * ‖S‖ * q * T1 + a2 * K ^ 2 * ‖S‖ * q * (T2 + T1) =
        (a1 + a2) * (K ^ 2 * ‖S‖ * (q * T1)) + a2 * (K ^ 2 * ‖S‖ * (q * T2)) by ring]
    have hm3 : M_psi * (t' + 2 * Lr) ≤ R * (K ^ 2 * ‖S‖ * T3) :=
      hM_le.trans ((show 3 * C_M * K ^ 2 * ‖S‖ * T3 = (3 * C_M) * (K ^ 2 * ‖S‖ * T3) by
        ring).trans_le h3)
    have hsum_all : v + w + M_psi * (t' + 2 * Lr) ≤
        R * (K ^ 2 * ‖S‖ * (q * T1 + q * T2 + T3)) :=
      (add_le_add hvw hm3).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hsum_all hC_B_pos.le).trans_eq (by dsimp only [C, R]; ring)
  have hRoff : C_B * (2 * Real.sqrt (10 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ * Lr / n) +
      (12 * K ^ 2 * δ_max * ‖S‖ / Real.sqrt n) * Real.sqrt t' + M_psi * (t' + 2 * Lr)) ≤ B_off :=
    hcomb_rad hδ_nn (by norm_num) (by norm_num) (by norm_num : (7 : ℝ) + 12 ≤ 19) (by
        rw [show 10 * K ^ 4 * δ_max ^ 2 * S.trace * ‖S‖ * Lr / n =
            10 * ((K ^ 2 * ‖S‖ * δ_max) ^ 2 * (effectiveRank S * Lr / n)) by rw [htr_eq]; ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        change 2 * (Real.sqrt 10 * (K ^ 2 * ‖S‖ * δ_max * T1)) ≤ 7 * K ^ 2 * ‖S‖ * δ_max * T1
        have hsq : Real.sqrt 10 ≤ 7 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact (show 2 * (Real.sqrt 10 * (K ^ 2 * ‖S‖ * δ_max * T1)) =
            (2 * Real.sqrt 10) * (K ^ 2 * ‖S‖ * δ_max * T1) by ring).trans_le
          ((mul_le_mul_of_nonneg_right (show 2 * Real.sqrt 10 ≤ 7 by linarith)
            (show 0 ≤ K ^ 2 * ‖S‖ * δ_max * T1 by positivity)).trans_eq (by ring)))
      (by rw [show (12 * K ^ 2 * δ_max * ‖S‖ / Real.sqrt n) * Real.sqrt t' =
            12 * K ^ 2 * ‖S‖ * δ_max * (Real.sqrt t' / Real.sqrt n) by ring]
          exact mul_le_mul_of_nonneg_left hsqrt_t' (by positivity))
  have hRdiag : C_B * (2 * Real.sqrt (2 * K ^ 4 * δ_max * ‖S‖ * ‖S‖ * Lr / n) +
      (2 * K ^ 2 * Real.sqrt δ_max * ‖S‖ / Real.sqrt n) * Real.sqrt t' +
      M_psi * (t' + 2 * Lr)) ≤ B_diag :=
    hcomb_rad (Real.sqrt_nonneg _) (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) + 2 ≤ 19) (by
        have hp : 2 * K ^ 4 * δ_max * ‖S‖ * ‖S‖ * Lr / n ≤
            2 * ((K ^ 2 * ‖S‖ * Real.sqrt δ_max) ^ 2 * (effectiveRank S * Lr / n)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hδ_nn,
            show 2 * ((K ^ 2) ^ 2 * ‖S‖ ^ 2 * δ_max * (effectiveRank S * Lr / n)) =
              (2 * K ^ 4 * δ_max * ‖S‖ * ‖S‖ * Lr) * effectiveRank S / n by ring]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hr_ge1) hn_pos.le
        have hsq : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) zero_le_two).trans ?_
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        change 2 * (Real.sqrt 2 * (K ^ 2 * ‖S‖ * Real.sqrt δ_max * T1)) ≤
          3 * K ^ 2 * ‖S‖ * Real.sqrt δ_max * T1
        exact (show 2 * (Real.sqrt 2 * (K ^ 2 * ‖S‖ * Real.sqrt δ_max * T1)) =
            (2 * Real.sqrt 2) * (K ^ 2 * ‖S‖ * Real.sqrt δ_max * T1) by ring).trans_le
          ((mul_le_mul_of_nonneg_right (show 2 * Real.sqrt 2 ≤ 3 by linarith)
            (show 0 ≤ K ^ 2 * ‖S‖ * Real.sqrt δ_max * T1 by positivity)).trans_eq (by ring)))
      (by rw [show (2 * K ^ 2 * Real.sqrt δ_max * ‖S‖ / Real.sqrt n) * Real.sqrt t' =
            2 * K ^ 2 * ‖S‖ * Real.sqrt δ_max * (Real.sqrt t' / Real.sqrt n) by ring]
          exact mul_le_mul_of_nonneg_left hsqrt_t' (by positivity))
  let f_off (ω : Ω) := ‖offDiag (sampleCov (fun i ↦ Y i ω) - SY)‖
  let f_diag (ω : Ω) := ‖diagPart (sampleCov (fun i ↦ Y i ω) - SY)‖
  have hSC_m : AEMeasurable (fun ω ↦ sampleCov (fun i ↦ Y i ω) - SY) μ := by
    have h1 (i : Fin n) : AEMeasurable (fun ω ↦ outerProd (Y i ω) (Y i ω)) μ :=
      (outerProd_self_continuous.comp mcarObs_continuous).measurable.comp_aemeasurable
        ((hX i).2.1.aestronglyMeasurable.aemeasurable.prodMk (hd_m i).aemeasurable)
    simpa only [Function.comp_def, sampleCov_def] using
      ((continuous_sub_right SY).comp
        (continuous_const_smul (n : ℝ)⁻¹)).measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ h1 i)
  have hf_off : AEMeasurable f_off μ := by
    simpa only [Function.comp_def, hLoff] using
      (continuous_norm.comp Loff.continuous).measurable.comp_aemeasurable hSC_m
  have hf_diag : AEMeasurable f_diag μ := by
    simpa only [Function.comp_def, hLdiag] using
      (continuous_norm.comp Ldiag.continuous).measurable.comp_aemeasurable hSC_m
  let g_off := hf_off.mk f_off; let g_diag := hf_diag.mk f_diag
  have hg_off : g_off =ᵐ[μ] f_off := hf_off.ae_eq_mk.symm
  have hg_diag : g_diag =ᵐ[μ] f_diag := hf_diag.ae_eq_mk.symm
  have hmeas_u : MeasurableSet ({ω | B_off < g_off ω} ∪ {ω | B_diag < g_diag ω}) :=
    ((isOpen_lt continuous_const continuous_id).measurableSet.preimage hf_off.measurable_mk).union
      ((isOpen_lt continuous_const continuous_id).measurableSet.preimage hf_diag.measurable_mk)
  have hexp_half : Real.exp (-t') = Real.exp (-t) / 2 := by
    dsimp only [t']
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log zero_lt_two, div_eq_mul_inv]
  have h1 : μ.real {ω | B_off < g_off ω} ≤ Real.exp (-t) / 2 := by
    rw [measureReal_congr (hg_off.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω] :
      ({ω | B_off < g_off ω} : Set Ω) =ᵐ[μ] {ω | B_off < f_off ω}), ← hexp_half]
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail_off
    exact lt_of_le_of_lt hRoff hω
  have h2 : μ.real {ω | B_diag < g_diag ω} ≤ Real.exp (-t) / 2 := by
    rw [measureReal_congr (hg_diag.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω] :
      ({ω | B_diag < g_diag ω} : Set Ω) =ᵐ[μ] {ω | B_diag < f_diag ω}), ← hexp_half]
    refine (measureReal_mono fun ω hω ↦ ?_).trans htail_diag
    exact lt_of_le_of_lt hRdiag hω
  have hcompl : ({ω | f_off ω ≤ B_off ∧ f_diag ω ≤ B_diag} : Set Ω) =ᵐ[μ]
      ({ω | B_off < g_off ω} ∪ {ω | B_diag < g_diag ω})ᶜ := by
    filter_upwards [hg_off, hg_diag] with ω h1 h2
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or,
      not_lt, h1, h2]
  change 1 - Real.exp (-t) ≤ μ.real {ω | f_off ω ≤ B_off ∧ f_diag ω ≤ B_diag}
  rw [measureReal_congr hcompl, probReal_compl_eq_one_sub hmeas_u]
  linarith [measureReal_union_le (μ := μ) {ω | B_off < g_off ω} {ω | B_diag < g_diag ω}]

/-- **Pre-debiasing MCAR sample-covariance concentration bound** (repaired diagonal scaling
`√δ` and guarded logarithms `max 2 r(Σ)`, `max 2 n`, valid for all `0 ≤ δ ≤ 1`). -/
theorem mcar_sampleCov_opNorm_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ} (_ : 0 < n) {X d : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
        {S : Matrix (Fin p) (Fin p) ℝ} {K δ : ℝ},
        iIndepFun (fun i ω ↦ (X i ω, d i ω)) μ → (∀ i, IsSubgaussianCovVec (X i) μ K) →
        (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) → (∀ i, Measurable (d i)) →
        (∀ i, IndepFun (d i) (X i) μ) → (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
        (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) → (∀ i j, ∫ ω, d i ω j ∂μ = δ) →
        0 ≤ δ → δ ≤ 1 → ∀ t : ℝ, 0 < t →
          1 - Real.exp (-t) ≤
            μ.real {ω | ‖sampleCov (fun i ↦ mcarObs (d i ω) (X i ω)) -
                (δ ^ 2 • S + (δ - δ ^ 2) • diagPart S)‖ ≤
              C * K ^ 2 * ‖S‖ *
                max (max (Real.sqrt (δ * effectiveRank S *
                            Real.log (max 2 (effectiveRank S)) / n))
                         (Real.sqrt (δ * t / n)))
                    (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) / n *
                      Real.log (max 2 (n : ℝ)))} := by
  obtain ⟨C, hC_pos, hmaster⟩ := mar_offDiag_and_diagPart_sampleCov_upper_bound
  refine ⟨6 * C, by positivity, fun {Ω} _ {μ} _ {p n} hn {X d S K δ} hjoint hX hS hd_m
      hd_indX hd_iInd hd_bool hd_mean hδ_nn hδ_le1 t ht ↦ ?_⟩
  refine (hmaster hn hjoint hX hS hd_m hd_indX hd_iInd hd_bool hd_mean (fun _ ↦ le_rfl) hδ_nn hδ_le1
    t ht).trans (measureReal_mono fun ω ⟨hoff, hdiag⟩ ↦ ?_)
  rw [show (Matrix.of fun j k : Fin p ↦ if j = k then δ * S j j else δ * δ * S j k) =
      δ ^ 2 • S + (δ - δ ^ 2) • diagPart S by
        ext j k; by_cases hjk : j = k
        · subst hjk; simp only [Matrix.of_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, diagPart_apply_diag]; ring
        · simp only [Matrix.of_apply, hjk, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, diagPart_apply_ne _ hjk, mul_zero, add_zero]; ring] at hoff hdiag
  set D : Matrix (Fin p) (Fin p) ℝ :=
    sampleCov (fun i ↦ mcarObs (d i ω) (X i ω)) - (δ ^ 2 • S + (δ - δ ^ 2) • diagPart S)
  have htri : ‖D‖ ≤ ‖offDiag D‖ + ‖diagPart D‖ := by
    nth_rw 1 [← diagPart_add_offDiag D]; rw [add_comm]; exact norm_add_le _ _
  have hδ_le_sq : δ ≤ Real.sqrt δ := by
    nth_rw 1 [← Real.sqrt_sq hδ_nn]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_right hδ_nn hδ_le1)
  have hs1 : Real.sqrt δ * Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) / n) =
      Real.sqrt (δ * effectiveRank S * Real.log (max 2 (effectiveRank S)) / n) := by
    rw [← Real.sqrt_mul hδ_nn]; congr 1; ring
  have hs2 : Real.sqrt δ * Real.sqrt (t / n) = Real.sqrt (δ * t / n) := by
    rw [← Real.sqrt_mul hδ_nn]; congr 1; ring
  set M := max (max (Real.sqrt (δ * effectiveRank S * Real.log (max 2 (effectiveRank S)) / n))
    (Real.sqrt (δ * t / n)))
    (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) / n * Real.log (max 2 (n : ℝ)))
  have hm1 : _ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hm2 : _ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hm3 : _ ≤ M := le_max_right _ _
  have hK2S : 0 ≤ C * K ^ 2 * ‖S‖ := by positivity
  have hoff_le : ‖offDiag D‖ ≤ C * K ^ 2 * ‖S‖ * (3 * M) := hoff.trans <|
    mul_le_mul_of_nonneg_left (by
      have := mul_le_mul_of_nonneg_right hδ_le_sq
        (Real.sqrt_nonneg (effectiveRank S * Real.log (max 2 (effectiveRank S)) / n))
      have := mul_le_mul_of_nonneg_right hδ_le_sq (Real.sqrt_nonneg (t / n)); linarith) hK2S
  have hdiag_le : ‖diagPart D‖ ≤ C * K ^ 2 * ‖S‖ * (3 * M) :=
    hdiag.trans <| mul_le_mul_of_nonneg_left (by linarith) hK2S
  change ‖D‖ ≤ 6 * C * K ^ 2 * ‖S‖ * M; linarith

/-- **Theorem 2(i) (MAR operator-norm upper bound, `\label{thm:MAR}`, `\eqref{eq:upper_hetero}`)**
with guarded logarithms `max 2 (effectiveRank S)` and `max 2 n` (`0 < δ_min ≤ δ j ≤ δ_max ≤ 1`). -/
theorem mar_covEst_opNorm_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ} (_ : 0 < n) {X d : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
        {S : Matrix (Fin p) (Fin p) ℝ} {K δ_min δ_max : ℝ} {δ : Fin p → ℝ},
        iIndepFun (fun i ω ↦ (X i ω, d i ω)) μ → (∀ i, IsSubgaussianCovVec (X i) μ K) →
        (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) → (∀ i, Measurable (d i)) →
        (∀ i, IndepFun (d i) (X i) μ) → (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
        (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) → (∀ i j, ∫ ω, d i ω j ∂μ = δ j) →
        0 < δ_min → (∀ j, δ_min ≤ δ j) → (∀ j, δ j ≤ δ_max) → δ_max ≤ 1 → ∀ t : ℝ, 0 < t →
          1 - Real.exp (-t) ≤
            μ.real {ω | ‖marCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω)) - S‖ ≤
              C * K ^ 2 * ‖S‖ * (δ_max / δ_min ^ 2) *
                max (max (Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) / n))
                         (Real.sqrt (t / n)))
                    (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) / (δ_max * n) *
                      Real.log (max 2 (n : ℝ)))} := by
  obtain ⟨C, hC_pos, hmaster⟩ := mar_offDiag_and_diagPart_sampleCov_upper_bound
  refine ⟨6 * C, by positivity, fun {Ω} _ {μ} _ {p n} hn {X d S K δ_min δ_max δ} hjoint hX hS
      hd_m hd_indX hd_iInd hd_bool hd_mean hδmin hδ_ge hδ_le hδ_le1 t ht ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp
    refine (show 1 - Real.exp (-t) ≤ 1 by linarith [Real.exp_pos (-t)]).trans_eq ?_
    rw [← probReal_univ (μ := μ)]
    refine (measureReal_congr (.of_forall fun ω ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)).symm
    have h0 : marCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω)) - S = 0 := Subsingleton.elim _ _
    have hS0 : S = 0 := Subsingleton.elim _ _
    change ‖marCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω)) - S‖ ≤ _
    rw [h0, hS0]; simp
  · have hδ_le_max := (hδ_ge ⟨0, Nat.pos_of_ne_zero hp⟩).trans (hδ_le ⟨0, Nat.pos_of_ne_zero hp⟩)
    have hδmax_pos : 0 < δ_max := lt_of_lt_of_le hδmin hδ_le_max
    refine (hmaster hn hjoint hX hS hd_m hd_indX hd_iInd hd_bool hd_mean hδ_le hδmax_pos.le
      hδ_le1 t ht).trans (measureReal_mono fun ω ⟨hoff, hdiag⟩ ↦ ?_)
    set SY : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of fun j k ↦ if j = k then δ j * S j j else δ j * δ k * S j k
    have hmar_SY : marDebias δ SY = S := by
      ext j k; rw [marDebias_apply]
      have hδj : δ j ≠ 0 := (lt_of_lt_of_le hδmin (hδ_ge j)).ne'
      have hδk : δ k ≠ 0 := (lt_of_lt_of_le hδmin (hδ_ge k)).ne'
      by_cases hjk : j = k; · subst hjk; simp [SY, hδj]
      · simp only [hjk, ↓reduceIte, SY, Matrix.of_apply]; field_simp [hδj, hδk]
    have hschur := l2_opNorm_marDebias_sub_le hδmin hδ_ge
      (sampleCov fun i ↦ mcarObs (d i ω) (X i ω)) SY
    rw [← marCovEst_def, hmar_SY] at hschur
    set T1 : ℝ := Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) / n)
    set T2 : ℝ := Real.sqrt (t / n)
    set T3 : ℝ := effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) / (δ_max * n) *
      Real.log (max 2 (n : ℝ))
    set M := max (max T1 T2) T3
    have hT3_eq : effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) / n *
        Real.log (max 2 (n : ℝ)) = δ_max * T3 := by dsimp only [T3]; field_simp [hδmax_pos.ne']
    have hK2S : 0 ≤ C * K ^ 2 * ‖S‖ := by positivity
    have hcoeff2 : δ_min⁻¹ * Real.sqrt δ_max ≤ δ_max / δ_min ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow, sq, ← mul_assoc, mul_comm δ_min⁻¹]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hδmin.le)
      rw [le_mul_inv_iff₀ hδmin]
      have hsq1 : Real.sqrt δ_max ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ_le1
      nlinarith
    have hcoeff3 : δ_min⁻¹ * δ_max ≤ δ_max / δ_min ^ 2 := by
      have h1_le : 1 ≤ δ_min⁻¹ := (one_le_inv₀ hδmin).mpr (hδ_le_max.trans hδ_le1)
      rw [div_eq_mul_inv, ← inv_pow, sq]
      nlinarith [mul_nonneg (inv_nonneg.mpr hδmin.le) hδmax_pos.le]
    have hT1_le : T1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hT2_le : T2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hT3_le : T3 ≤ M := le_max_right _ _
    have hoff' : δ_min⁻¹ ^ 2 * ‖offDiag (sampleCov (fun i ↦ mcarObs (d i ω) (X i ω)) - SY)‖ ≤
        3 * C * K ^ 2 * ‖S‖ * (δ_max / δ_min ^ 2) * M := by
      refine (mul_le_mul_of_nonneg_left hoff (sq_nonneg _)).trans ?_; rw [hT3_eq]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (show δ_max * T1 + δ_max * T2 + δ_max * T3 ≤ 3 * δ_max * M by nlinarith) hK2S)
        (sq_nonneg δ_min⁻¹)
      linarith [show δ_min⁻¹ ^ 2 * (C * K ^ 2 * ‖S‖ * (3 * δ_max * M)) =
        3 * C * K ^ 2 * ‖S‖ * (δ_max / δ_min ^ 2) * M by ring]
    have hdiag' : δ_min⁻¹ * ‖diagPart (sampleCov (fun i ↦ mcarObs (d i ω) (X i ω)) - SY)‖ ≤
        3 * C * K ^ 2 * ‖S‖ * (δ_max / δ_min ^ 2) * M := by
      refine (mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hδmin.le)).trans ?_; rw [hT3_eq]
      have ha := mul_le_mul hcoeff2 hT1_le (Real.sqrt_nonneg _) (by positivity)
      have hb := mul_le_mul hcoeff2 hT2_le (Real.sqrt_nonneg _) (by positivity)
      have hT3_nn : 0 ≤ T3 := by
        dsimp only [T3]
        have := effectiveRank_nonneg_of_posSemidef
          (hS ⟨0, hn⟩ ▸ covMatrix_posSemidef_m (hX ⟨0, hn⟩).2.1 (hX ⟨0, hn⟩).2.2.1)
        have :=
          Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ (effectiveRank S)))
        have := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ (n : ℝ)))
        positivity
      have hc := mul_le_mul hcoeff3 hT3_le hT3_nn (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (show δ_min⁻¹ * (Real.sqrt δ_max * T1 +
          Real.sqrt δ_max * T2 + δ_max * T3) ≤ 3 * (δ_max / δ_min ^ 2) * M by linarith) hK2S
      linarith [show δ_min⁻¹ * (C * K ^ 2 * ‖S‖ * (Real.sqrt δ_max * T1 + Real.sqrt δ_max * T2 +
          δ_max * T3)) = C * K ^ 2 * ‖S‖ * (δ_min⁻¹ * (Real.sqrt δ_max * T1 +
          Real.sqrt δ_max * T2 + δ_max * T3)) by ring]
    change ‖marCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω)) - S‖ ≤
      6 * C * K ^ 2 * ‖S‖ * (δ_max / δ_min ^ 2) * M; linarith

/-- **Lemma 1 (MCAR operator-norm upper bound, `\label{th:upper}`,
`\eqref{eq:mainupperboundmissing}`)** with guarded logarithms `max 2 (effectiveRank S)` and
`max 2 n`: specialization of `mar_covEst_opNorm_upper_bound` to constant `0 < δ ≤ 1`. -/
theorem mcar_covEst_opNorm_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {p n : ℕ} (_ : 0 < n) {X d : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
        {S : Matrix (Fin p) (Fin p) ℝ} {K δ : ℝ},
        iIndepFun (fun i ω ↦ (X i ω, d i ω)) μ → (∀ i, IsSubgaussianCovVec (X i) μ K) →
        (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) → (∀ i, Measurable (d i)) →
        (∀ i, IndepFun (d i) (X i) μ) → (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) →
        (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) → (∀ i j, ∫ ω, d i ω j ∂μ = δ) →
        0 < δ → δ ≤ 1 → ∀ t : ℝ, 0 < t →
          1 - Real.exp (-t) ≤
            μ.real {ω | ‖mcarCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω)) - S‖ ≤
              C * K ^ 2 * ‖S‖ *
                max (max (Real.sqrt (effectiveRank S * Real.log (max 2 (effectiveRank S)) /
                            (δ ^ 2 * n)))
                         (Real.sqrt (t / (δ ^ 2 * n))))
                    (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) /
                      (δ ^ 2 * n) * Real.log (max 2 (n : ℝ)))} := by
  obtain ⟨C, hC_pos, hmar⟩ := mar_covEst_opNorm_upper_bound
  refine ⟨C, hC_pos, fun {Ω} _ {μ} _ {p n} hn {X d S K δ} hjoint hX hS hd_m hd_indX hd_iInd
      hd_bool hd_mean hδ0 hδ1 t ht ↦ ?_⟩
  have h1 := hmar hn hjoint hX hS hd_m hd_indX hd_iInd hd_bool hd_mean hδ0 (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) hδ1 t ht
  have hrew (x : ℝ) : (δ / δ ^ 2) * Real.sqrt (x / n) = Real.sqrt (x / (δ ^ 2 * n)) := by
    rw [show δ / δ ^ 2 = Real.sqrt ((δ ^ 2)⁻¹) by
        rw [Real.sqrt_inv, Real.sqrt_sq hδ0.le]; field_simp [hδ0.ne'],
      ← Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg δ))]
    congr 1; field_simp [hδ0.ne']
  refine h1.trans_eq (congrArg μ.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, marCovEst_def, mcarCovEst_def, marDebias_const_eq_mcarDebias]
  rw [mul_assoc (C * K ^ 2 * ‖S‖), mul_max_of_nonneg _ _ (by positivity : 0 ≤ δ / δ ^ 2),
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ δ / δ ^ 2), hrew, hrew,
    show (δ / δ ^ 2) * (effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) / (δ * n) *
      Real.log (max 2 (n : ℝ))) = effectiveRank S * (t + Real.log (max 2 (effectiveRank S))) /
        (δ ^ 2 * n) * Real.log (max 2 (n : ℝ)) by field_simp [hδ0.ne']]

end UpperBoundConcentration

/-! ### Section 4: Unguarded-Logarithm Counterexample for Lemma 1 (`main.tex:206`) -/

section UnguardedLogCounterexample

/-- **Erratum counterexample for unguarded logarithms in Lemma 1 (`main.tex:206`)**:
for `K = 3`, `p = 1`, `n = 1`, `δ = 1`, `X₀ ~ N(0, 1)`, `log r(Σ) = log n = 0`, collapsing
the bound to `|X₀² - 1| ≤ 9 C √t`; at `t = (9 C + 7)²`, `P(|X₀² - 1| > 9 C √t) > exp (-t)`. -/
theorem not_mcar_covEst_upper_bound_unguarded_log :
    ∃ K : ℝ, 0 < K ∧ ∀ C : ℝ, 0 < C →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X d : Fin 1 → Ω → EuclideanSpace ℝ (Fin 1)) (S : Matrix (Fin 1) (Fin 1) ℝ) (δ t : ℝ),
        iIndepFun (fun i ω ↦ (X i ω, d i ω)) μ ∧ (∀ i, IsSubgaussianCovVec (X i) μ K) ∧
        (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) ∧ (∀ i, Measurable (d i)) ∧
        (∀ i, IndepFun (d i) (X i) μ) ∧ (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) ∧
        (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) ∧ (∀ i j, ∫ ω, d i ω j ∂μ = δ) ∧
        0 < δ ∧ δ ≤ 1 ∧ 0 < t ∧ ¬ (1 - Real.exp (-t) ≤
            μ.real {ω | ‖mcarCovEst δ (fun i ↦ mcarObs (d i ω) (X i ω)) - S‖ ≤
              C * K ^ 2 * ‖S‖ *
                max (max (Real.sqrt (effectiveRank S * Real.log (effectiveRank S) / (δ ^ 2 * 1)))
                         (Real.sqrt (t / (δ ^ 2 * 1))))
                    (effectiveRank S * (t + Real.log (effectiveRank S)) / (δ ^ 2 * 1) *
                      Real.log 1)}) := by
  refine ⟨3, by norm_num, fun C hC ↦ ?_⟩
  let μ : Measure ℝ := gaussianReal 0 1
  let X : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ WithLp.toLp 2 ![x]
  let d : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 ![1]
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ 1)
  have hX0 := gaussianReal_isSubgaussianCovVec_fin1 1 zero_lt_one
  have hS_eq : TauCeti.covMatrix (μ.map (X 0)) = S := by
    ext j k; rw [covMatrix_map_apply_eq_integral_mul hX0.2.1 hX0.2.2.1 j k, Fin.eq_zero j,
      Fin.eq_zero k]
    simp only [S, Matrix.cons_val_zero, ← sq, Matrix.diagonal_apply_eq,
      TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero, NNReal.coe_one]
  have hS_norm : ‖S‖ = 1 := by rw [l2_opNorm_diagonal_fin1, abs_one]
  have hS_rank : effectiveRank S = 1 := by
    rw [effectiveRank_def, Matrix.intrinsicDim_def, hS_norm, div_one, Matrix.trace]; simp [S]
  set A : ℝ := 9 * C; have hA_pos : 0 < A := by positivity
  set t : ℝ := (A + 7) ^ 2; have ht_pos : 0 < t := by positivity
  have hsqrt_t : Real.sqrt t = A + 7 := Real.sqrt_sq (by positivity)
  refine ⟨ℝ, inferInstance, μ, inferInstance, X, d, S, 1, t,
    iIndepFun_fin_one _, fun _ ↦ hX0, fun _ ↦ hS_eq, fun _ ↦ measurable_const,
    fun _ ↦ indepFun_const_left _ _, fun _ ↦ iIndepFun_fin_one _,
    fun _ j ↦ .of_forall fun _ ↦ by rw [Fin.eq_zero j]; exact Or.inr rfl,
    fun _ j ↦ by rw [Fin.eq_zero j]; simp [d, integral_const, probReal_univ],
    zero_lt_one, le_rfl, ht_pos, ?_⟩
  rw [hS_rank, hS_norm, Real.log_one]
  simp only [mul_zero, Real.sqrt_zero, one_pow, mul_one, div_one,
    max_eq_right (Real.sqrt_nonneg t), max_eq_left (Real.sqrt_nonneg t)]
  have hnorm_eq (x : ℝ) : ‖mcarCovEst 1 (fun i ↦ mcarObs (d i x) (X i x)) - S‖ = |x ^ 2 - 1| := by
    rw [show mcarCovEst 1 (fun i ↦ mcarObs (d i x) (X i x)) - S =
        Matrix.diagonal (fun _ : Fin 1 ↦ x ^ 2 - 1) by
          ext j k; rw [Fin.eq_zero j, Fin.eq_zero k]
          simp [mcarCovEst_def, sampleCov_def, mcarDebias_apply, X, d, S, sq],
      l2_opNorm_diagonal_fin1]
  simp_rw [hnorm_eq, show C * (3 : ℝ) ^ 2 * Real.sqrt t = A * Real.sqrt t by dsimp only [A]; ring]
  set s : ℝ := Real.sqrt (1 + A * Real.sqrt t) + 1; have hs_pos : 0 < s := by positivity
  have hsub : Set.Icc s (s + 1) ⊆ ({x : ℝ | |x ^ 2 - 1| ≤ A * Real.sqrt t})ᶜ := fun x ⟨hsx, _⟩ ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have h1 : 1 + A * Real.sqrt t < s ^ 2 := by
      dsimp only [s]; nlinarith [Real.sq_sqrt (show 0 ≤ 1 + A * Real.sqrt t by positivity),
        Real.sqrt_nonneg (1 + A * Real.sqrt t)]
    linarith [pow_le_pow_left₀ hs_pos.le hsx 2, le_abs_self (x ^ 2 - 1)]
  set c_lb : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((s + 1) ^ 2 / 2))
  have hc_lb_gt : Real.exp (-t) < c_lb := by
    have hpi : Real.sqrt (2 * Real.pi) < Real.exp 2 := by
      have h1 : Real.sqrt (2 * Real.pi) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_le_four]
      linarith [Real.add_one_le_exp (2 : ℝ)]
    have hinv : Real.exp (-2) < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.exp_neg]; exact inv_strictAnti₀ (by positivity) hpi
    have hexp_le : 2 + (s + 1) ^ 2 / 2 ≤ t := by
      have hsq : (s + 1) ^ 2 ≤ 2 * (1 + A * Real.sqrt t) + 8 := by
        dsimp only [s]; nlinarith [sq_nonneg (Real.sqrt (1 + A * Real.sqrt t) - 2),
          Real.sq_sqrt (show 0 ≤ 1 + A * Real.sqrt t by positivity)]
      rw [hsqrt_t] at hsq; dsimp only [t]; nlinarith
    calc Real.exp (-t) ≤ Real.exp (-(2 + (s + 1) ^ 2 / 2)) :=
          Real.exp_le_exp.mpr (neg_le_neg hexp_le)
      _ = Real.exp (-2) * Real.exp (-((s + 1) ^ 2 / 2)) := by rw [neg_add, Real.exp_add]
      _ < c_lb := mul_lt_mul_of_pos_right hinv (Real.exp_pos _)
  have hmeas_Icc : c_lb ≤ μ.real (Set.Icc s (s + 1)) := by
    have hle_enn : ENNReal.ofReal c_lb ≤ μ (Set.Icc s (s + 1)) := by
      rw [show μ = volume.withDensity (gaussianPDF 0 1) from
        gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
      calc ENNReal.ofReal c_lb
          = ENNReal.ofReal c_lb * volume (Set.Icc s (s + 1)) := by rw [Real.volume_Icc]; simp
        _ = ∫⁻ _ in Set.Icc s (s + 1), ENNReal.ofReal c_lb ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Set.Icc s (s + 1), gaussianPDF 0 1 x ∂volume :=
            setLIntegral_mono' measurableSet_Icc fun x ⟨hsx, hxs1⟩ ↦ by
              rw [gaussianPDF]; refine ENNReal.ofReal_le_ofReal ?_
              simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, c_lb]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              linarith [pow_le_pow_left₀ (hs_pos.le.trans hsx) hxs1 2]
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hle_enn
  have hmeas_good : MeasurableSet {x : ℝ | |x ^ 2 - 1| ≤ A * Real.sqrt t} :=
    (isClosed_le (continuous_abs.comp ((continuous_pow 2).sub continuous_const))
      continuous_const).measurableSet
  linarith [probReal_compl_eq_one_sub (μ := μ) hmeas_good, measureReal_mono (μ := μ) hsub]

end UnguardedLogCounterexample

end Papers.arxiv_2306_00752
