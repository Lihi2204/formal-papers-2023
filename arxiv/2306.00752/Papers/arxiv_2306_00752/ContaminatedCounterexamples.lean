module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Karim Lounici, Grégoire Pacreau, "Robust covariance estimation with missing values and cell-wise
contamination", arXiv:2306.00752 (v3), https://arxiv.org/abs/2306.00752. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2306_00752.ContaminatedUpperBound

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian

/-!
# Cell-Wise Contamination Non-Vacuity Witness and Counterexamples to Printed Bounds

Constructs genuine multivariate Gaussian and Bernoulli probability models under standard Lean
axioms establishing:
1. **Joint non-vacuity (`exists_contaminated_covEst_nonvacuous_witness`)**: for every `n ≥ 2`, a
   non-isotropic `S.PosDef` model in dimension `p = 8` satisfying all hypotheses of Theorem 4 and
   all four post-filtering regime conditions of Display `\eqref{eq:corcontaminated}`.
2. **Appendix F.3 counterexamples** (`main.tex:964-974, 1003-1005, 1082, 1112, 1118`):
   `not_lem_VarZi_printed`, `not_psiOrliczNorm_bernoulli_mul_gaussian_decay`,
   `not_lem_maxZi_printed`, and `not_noise_sampleCov_bound_with_inv_sqrt_log`.
3. **Headline Section 3.3 counterexamples** (`main.tex:280-307`):
   `not_contaminated_covEst_upper_bound_printed` (refuting printed Theorem 4) and
   `not_contaminated_filtered_upper_bound_printed` (refuting printed `\eqref{eq:corcontaminated}`).
-/

public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2306_00752

section ModelInfrastructure

private def K_gauss : ℝ :=
  2 * max ((Real.log (3 / 2)) ^ (-(1 / 2 : ℝ))) ((6 : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt 2

private lemma K_gauss_pos : 0 < K_gauss :=
  mul_pos (mul_pos two_pos (lt_of_lt_of_le
    (Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)) _) (le_max_left _ _)))
    (Real.sqrt_pos.mpr two_pos)

private lemma psi_two_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {c : ℝ≥0} (hY : HasSubgaussianMGF Y c μ) :
    MemOrliczPsi 2 Y μ ∧ psiOrliczNorm 2 Y μ ≤ K_gauss * Real.sqrt (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    have heq : eOrliczPsiNorm 2 Y μ = 0 :=
      (eOrliczPsiNorm_congr_ae hY.ae_eq_zero_of_hasSubgaussianMGF_zero).trans
        (eOrliczPsiNorm_zero two_pos μ)
    exact ⟨memOrliczPsi_iff.mpr (by rw [heq]; exact ENNReal.zero_ne_top), by
      simp [psiOrliczNorm_def, heq]⟩
  · have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    set B : ℝ := Real.sqrt (2 * (c : ℝ))
    have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
    have htail (t : ℝ) (ht : 0 ≤ t) :
        μ.real {ω | 0 + t ≤ |Y ω|} ≤ 2 * Real.exp (-((t / B) ^ (2 : ℝ))) := by
      have hsub : {ω | 0 + t ≤ |Y ω|} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, zero_add] at hω; exact le_abs.mp hω
      have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
      have h1 := hY.measure_ge_le ht; have h2 := hY.neg.measure_ge_le ht
      dsimp only [Pi.neg_apply] at h2
      rw [show -((t / B) ^ (2 : ℝ)) = -t ^ 2 / (2 * (c : ℝ)) by
        rw [Real.rpow_two, div_pow, Real.sq_sqrt (by positivity)]; ring]
      linarith
    refine ⟨memOrliczPsi_of_subWeibull_tail two_pos zero_le_two le_rfl hB hY.aestronglyMeasurable
      htail, (psiOrliczNorm_le_of_subWeibull_tail two_pos zero_le_two le_rfl hB
      hY.aestronglyMeasurable htail).trans_eq ?_⟩
    dsimp only [B]; rw [zero_add, Real.sqrt_mul zero_le_two (c : ℝ)]
    unfold K_gauss; norm_num; ring

private lemma hasSubgaussianMGF_comp_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {v : ℝ≥0} (hmp : MeasurePreserving f μ (gaussianReal 0 v)) :
    HasSubgaussianMGF f v μ := by
  have hc (t : ℝ) : Continuous (fun x : ℝ ↦ Real.exp (t * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine ⟨fun t ↦ (integrable_map_measure (hc t).aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ integrable_exp_mul_gaussianReal t),
    fun t ↦ ?_⟩
  change ∫ ω, Real.exp (t * f ω) ∂μ ≤ _
  rw [← integral_map (f := fun x : ℝ ↦ Real.exp (t * x)) hmp.measurable.aemeasurable
      (hc t).aestronglyMeasurable, hmp.map_eq]
  exact (congr_fun mgf_id_gaussianReal t).trans_le (by simp)

private lemma le_psiOrliczNorm_of_lintegral_eq_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α a : ℝ} {f : Ω → ℝ} (hα : 0 < α) (hf : AEStronglyMeasurable f μ) (hmem : MemOrliczPsi α f μ)
    (htop : ∀ c : ℝ≥0, 0 < c → (c : ℝ) < a →
      ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|f ω| / (c : ℝ))) ∂μ = ⊤) :
    a ≤ psiOrliczNorm α f μ := by
  by_contra hlt; push Not at hlt
  let c : ℝ≥0 := ⟨(psiOrliczNorm α f μ + a) / 2, by linarith [psiOrliczNorm_nonneg α f μ]⟩
  have hc_pos : 0 < c := by
    change (0 : ℝ) < (psiOrliczNorm α f μ + a) / 2; linarith [psiOrliczNorm_nonneg α f μ]
  have hle : eOrliczPsiNorm α f μ ≤ (c : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal
      (by change psiOrliczNorm α f μ ≤ (psiOrliczNorm α f μ + a) / 2; linarith)
  have h1 := (eOrliczPsiNorm_le_coe_iff hα hf hc_pos).mp hle
  rw [htop c hc_pos (by change (psiOrliczNorm α f μ + a) / 2 < a; linarith)] at h1; simp at h1

private lemma exp_div_two_le_exp_sub_one {u : ℝ} (hu : 1 ≤ u) :
    Real.exp u / 2 ≤ Real.exp u - 1 := by
  have h2 := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
    (Real.exp_le_exp.mpr hu)
  linarith

private lemma measurable_ofReal_psiOrlicz {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) (α : ℝ) (c : ℝ≥0) :
    Measurable fun ω ↦ ENNReal.ofReal (psiOrlicz α (|f ω| / (c : ℝ))) := by
  simp_rw [psiOrlicz_def]; exact ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (((continuous_abs.measurable.comp hf).div_const _).pow_const _)).sub
      measurable_const)

private lemma eOrliczPsiNorm_comp_measurePreserving {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {μ : Measure Ω} {μ₀ : Measure Ω₀} {g : Ω → Ω₀}
    (hmp : MeasurePreserving g μ μ₀) (α : ℝ) {X : Ω₀ → ℝ} (hX : Measurable X) :
    eOrliczPsiNorm α (X ∘ g) μ = eOrliczPsiNorm α X μ₀ := by
  simp only [eOrliczPsiNorm_def]; congr! 3 with c _
  rw [← hmp.map_eq, lintegral_map (measurable_ofReal_psiOrlicz hX α c) hmp.measurable]; rfl

private lemma l2_opNorm_outerProd_le {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    ‖outerProd x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg x) (norm_nonneg y)) fun v ↦ ?_
  have heq : (outerProd x y).toEuclideanLin v = ⟪y, v⟫ • x := by
    ext j; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, outerProd_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change ‖(outerProd x y).toEuclideanLin v‖ ≤ ‖x‖ * ‖y‖ * ‖v‖
  rw [heq, norm_smul, Real.norm_eq_abs, mul_comm |⟪y, v⟫|]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (norm_nonneg x)).trans_eq (by ring)

private lemma continuous_contaminatedCrossMat (p : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ×
        EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      contaminatedCrossMat q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp_rw [contaminatedCrossMat_apply]
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  fun_prop

private abbrev ModelSpace (p : ℕ) := Fin 4 → (Fin p → ℝ)

private def diagModelFactors {p : ℕ} (vX vξ : Fin p → ℝ≥0) (qδ qε : unitInterval)
    (i : Fin 4) : Measure (Fin p → ℝ) :=
  if i = 0 then Measure.pi fun j ↦ gaussianReal 0 (vX j)
  else if i = 1 then Measure.pi fun j ↦ gaussianReal 0 (vξ j)
  else if i = 2 then Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 qδ
  else Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 qε

@[irreducible] private def diagModelMeasure {p : ℕ} (vX vξ : Fin p → ℝ≥0)
    (qδ qε : unitInterval) : Measure (ModelSpace p) :=
  Measure.pi (diagModelFactors vX vξ qδ qε)

@[irreducible] private def sampleDiagModelMeasure (n : ℕ) {p : ℕ} (vX vξ : Fin p → ℝ≥0)
    (qδ qε : unitInterval) : Measure (Fin n → ModelSpace p) :=
  Measure.pi fun _ : Fin n ↦ diagModelMeasure vX vξ qδ qε

private lemma isProb_diagModelFactors {p : ℕ} (vX vξ : Fin p → ℝ≥0) (qδ qε : unitInterval) :
    ∀ i : Fin 4, IsProbabilityMeasure (diagModelFactors vX vξ qδ qε i) := fun i ↦ by
  fin_cases i <;> dsimp [diagModelFactors] <;> infer_instance

private lemma pi_eval_iIndepFun {p : ℕ} {ν : Fin 4 → Measure (Fin p → ℝ)}
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin 4) {η : Fin p → Measure ℝ}
    [∀ j, IsProbabilityMeasure (η j)] (hν : ν i = Measure.pi η) :
    iIndepFun (fun (j : Fin p) (ω : ModelSpace p) ↦ ω i j) (Measure.pi ν) := by
  have hmp : MeasurePreserving (fun ω : ModelSpace p ↦ ω i) (Measure.pi ν) (Measure.pi η) :=
    hν ▸ measurePreserving_eval ν i
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  have hpre : (⋂ j ∈ S, (fun ω : ModelSpace p ↦ ω i j) ⁻¹' s j) =
      (fun ω : ModelSpace p ↦ ω i) ⁻¹' (⋂ j ∈ S, (fun x : Fin p → ℝ ↦ x j) ⁻¹' s j) := by
    ext ω; simp
  have hms : MeasurableSet (⋂ j ∈ S, (fun x : Fin p → ℝ ↦ x j) ⁻¹' s j) :=
    MeasurableSet.biInter S.countable_toSet fun j hj ↦ (measurable_pi_apply j) (hs j hj)
  have hpi := iIndepFun_pi (μ := η) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi
  rw [hpre, hmp.measure_preimage hms.nullMeasurableSet, hpi S hs]
  exact Finset.prod_congr rfl fun j hj ↦
    (hmp.measure_preimage ((measurable_pi_apply j) (hs j hj)).nullMeasurableSet).symm

private lemma diagGauss_factor_props {p : ℕ} {ν : Fin 4 → Measure (Fin p → ℝ)}
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin 4) (v : Fin p → ℝ≥0)
    (hν : ν i = Measure.pi fun j ↦ gaussianReal 0 (v j)) :
    let μ := Measure.pi ν
    let V : ModelSpace p → EuclideanSpace ℝ (Fin p) := fun ω ↦ WithLp.toLp 2 (ω i)
    IsSubgaussianCovVec V μ K_gauss ∧
      TauCeti.covMatrix (μ.map V) = Matrix.diagonal (fun j ↦ (v j : ℝ)) ∧
      iIndepFun (fun j ω ↦ V ω j) μ := by
  intro μ V
  have hmp (j : Fin p) : MeasurePreserving (fun ω ↦ V ω j) μ (gaussianReal 0 (v j)) :=
    (measurePreserving_eval (fun j ↦ gaussianReal 0 (v j)) j).comp (hν ▸ measurePreserving_eval ν i)
  have h_ind : iIndepFun (fun j ω ↦ V ω j) μ := pi_eval_iIndepFun i hν
  have h_sg (j : Fin p) : HasSubgaussianMGF (fun ω ↦ V ω j) (v j) μ :=
    hasSubgaussianMGF_comp_gaussianReal (hmp j)
  have h_coord_lp (j : Fin p) : MemLp (fun ω ↦ V ω j) 2 μ := (h_sg j).memLp 2
  have hV_lp : MemLp V 2 μ := by
    rw [show V = fun ω ↦ ∑ j : Fin p, (V ω j) • WithLp.toLp 2 (Pi.single j (1 : ℝ)) by
      ext ω k; simp [Finset.sum_apply, Pi.single_apply]]
    refine memLp_finsetSum Finset.univ fun j _ ↦ (h_coord_lp j).norm.mono'
      (((h_coord_lp j).aestronglyMeasurable).smul continuous_const.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    have he : ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin p → ℝ)‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin p → ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Pi.single_apply]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin p → ℝ))]
    rw [norm_smul, he, mul_one]
  have h_coord_mean (j : Fin p) : ∫ ω, V ω j ∂μ = 0 := by
    rw [← integral_map (f := fun x : ℝ ↦ x) (hmp j).measurable.aemeasurable
      measurable_id.aestronglyMeasurable, (hmp j).map_eq]; exact integral_id_gaussianReal
  have hV_mean : ∫ ω, V ω ∂μ = 0 := by
    ext j; simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.zero_apply,
      h_coord_mean j] using
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hV_lp.integrable one_le_two)).symm
  have h_coord_sq (j : Fin p) : ∫ ω, (V ω j) ^ 2 ∂μ = (v j : ℝ) := by
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) (hmp j).measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable, (hmp j).map_eq]
    have hv := variance_id_gaussianReal (μ := 0) (v := v j)
    rw [variance_eq_integral aemeasurable_id] at hv
    simpa only [id_eq, integral_id_gaussianReal, sub_zero] using hv
  have hV_cov : TauCeti.covMatrix (μ.map V) = Matrix.diagonal (fun j ↦ (v j : ℝ)) := by
    ext j k; rw [covMatrix_map_apply_eq_integral_mul hV_lp hV_mean j k]
    by_cases hjk : j = k
    · subst hjk; simp_rw [← sq]; rw [h_coord_sq j, Matrix.diagonal_apply_eq]
    · rw [(h_ind.indepFun hjk).integral_fun_mul_eq_mul_integral
          (h_coord_lp j).aestronglyMeasurable (h_coord_lp k).aestronglyMeasurable,
        h_coord_mean j, zero_mul, Matrix.diagonal_apply_ne _ hjk]
  refine ⟨⟨K_gauss_pos, hV_lp, hV_mean, fun u ↦ ?_⟩, hV_cov, h_ind⟩
  have h_sg_u : HasSubgaussianMGF (fun ω ↦ ⟪V ω, u⟫)
      (∑ j : Fin p, ⟨(u j) ^ 2, sq_nonneg _⟩ * v j) μ := by
    rw [show (fun ω ↦ ⟪V ω, u⟫) = fun ω ↦ ∑ j : Fin p, u j * V ω j from funext fun ω ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]]
    exact HasSubgaussianMGF.sum_of_iIndepFun
      (h_ind.comp (fun j x ↦ u j * x) fun _ ↦ measurable_const.mul measurable_id)
      fun j _ ↦ (h_sg j).const_mul (u j)
  have h_var_eq : ∫ ω, ⟪V ω, u⟫ ^ 2 ∂μ =
      ((∑ j : Fin p, ⟨(u j) ^ 2, sq_nonneg _⟩ * v j : ℝ≥0) : ℝ) := by
    rw [integral_inner_sq_eq_quadForm_covMatrix hV_lp hV_mean u, hV_cov]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change (v j : ℝ) * u.ofLp j * u.ofLp j = u.ofLp j ^ 2 * (v j : ℝ); ring
  simpa only [h_var_eq] using psi_two_of_hasSubgaussianMGF h_sg_u

private lemma bernVec_factor_props {p : ℕ} {ν : Fin 4 → Measure (Fin p → ℝ)}
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin 4) (q : unitInterval)
    (hν : ν i = Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 q) :
    let μ := Measure.pi ν
    let V : ModelSpace p → EuclideanSpace ℝ (Fin p) := fun ω ↦ WithLp.toLp 2 (ω i)
    Measurable V ∧ iIndepFun (fun j ω ↦ V ω j) μ ∧
      (∀ j, ∀ᵐ ω ∂μ, V ω j = 0 ∨ V ω j = 1) ∧ (∀ j, ∫ ω, V ω j ∂μ = (q : ℝ)) := by
  intro μ V
  have hmp (j : Fin p) : MeasurePreserving (fun ω ↦ V ω j) μ (bernoulliMeasure (1 : ℝ) 0 q) :=
    (measurePreserving_eval (fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 q) j).comp
      (hν ▸ measurePreserving_eval ν i)
  refine ⟨(PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp (measurable_pi_apply i),
    pi_eval_iIndepFun i hν, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [ae_iff]
    have hms : MeasurableSet (({(0 : ℝ), 1} : Set ℝ)ᶜ) :=
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
    rw [show {ω : ModelSpace p | ¬(V ω j = 0 ∨ V ω j = 1)} =
        (fun ω ↦ V ω j) ⁻¹' (({(0 : ℝ), 1} : Set ℝ)ᶜ) by ext ω; simp,
      (hmp j).measure_preimage hms.nullMeasurableSet]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q hms (by simp) (by simp)
  · rw [← integral_map (f := fun x : ℝ ↦ x) (hmp j).measurable.aemeasurable
      measurable_id.aestronglyMeasurable, (hmp j).map_eq, integral_bernoulliMeasure]; simp

private lemma diagModel_bundle {p : ℕ} (vX vξ : Fin p → ℝ≥0) (qδ qε : unitInterval) :
    let μ := diagModelMeasure vX vξ qδ qε
    let X : ModelSpace p → EuclideanSpace ℝ (Fin p) := fun ω ↦ WithLp.toLp 2 (ω 0)
    let ξ : ModelSpace p → EuclideanSpace ℝ (Fin p) := fun ω ↦ WithLp.toLp 2 (ω 1)
    let d : ModelSpace p → EuclideanSpace ℝ (Fin p) := fun ω ↦ WithLp.toLp 2 (ω 2)
    let e : ModelSpace p → EuclideanSpace ℝ (Fin p) := fun ω ↦ WithLp.toLp 2 (ω 3)
    IsProbabilityMeasure μ ∧
      IsSubgaussianCovVec X μ K_gauss ∧
      TauCeti.covMatrix (μ.map X) = Matrix.diagonal (fun j ↦ (vX j : ℝ)) ∧
      IsSubgaussianCovVec ξ μ K_gauss ∧
      TauCeti.covMatrix (μ.map ξ) = Matrix.diagonal (fun j ↦ (vξ j : ℝ)) ∧
      iIndepFun (fun j ω ↦ ξ ω j) μ ∧ Measurable d ∧ Measurable e ∧
      iIndepFun (fun j ω ↦ d ω j) μ ∧ iIndepFun (fun j ω ↦ e ω j) μ ∧
      (∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) ∧ (∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1) ∧
      (∀ j, ∫ ω, d ω j ∂μ = (qδ : ℝ)) ∧ (∀ j, ∫ ω, e ω j ∂μ = (qε : ℝ)) ∧
      iIndepFun ![X, ξ, d, e] μ := by
  intro μ X ξ d e; dsimp only [μ]; unfold diagModelMeasure
  have : ∀ i : Fin 4, IsProbabilityMeasure (diagModelFactors vX vξ qδ qε i) :=
    isProb_diagModelFactors vX vξ qδ qε
  obtain ⟨hX_sg, hX_cov, _⟩ := diagGauss_factor_props (ν := diagModelFactors vX vξ qδ qε) 0 vX rfl
  obtain ⟨hξ_sg, hξ_cov, hξ_ind⟩ :=
    diagGauss_factor_props (ν := diagModelFactors vX vξ qδ qε) 1 vξ rfl
  obtain ⟨hd_m, hd_ind, hd_b, hd_mean⟩ :=
    bernVec_factor_props (ν := diagModelFactors vX vξ qδ qε) 2 qδ rfl
  obtain ⟨he_m, he_ind, he_b, he_mean⟩ :=
    bernVec_factor_props (ν := diagModelFactors vX vξ qδ qε) 3 qε rfl
  have h_mut : iIndepFun ![X, ξ, d, e] (Measure.pi (diagModelFactors vX vξ qδ qε)) := by
    rw [show (![X, ξ, d, e] : Fin 4 → ModelSpace p → EuclideanSpace ℝ (Fin p)) =
      fun i ω ↦ WithLp.toLp 2 (ω i) by funext i; fin_cases i <;> rfl]
    exact iIndepFun_pi fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.aemeasurable
  exact ⟨inferInstance, hX_sg, hX_cov, hξ_sg, hξ_cov, hξ_ind, hd_m, he_m, hd_ind, he_ind,
    hd_b, he_b, hd_mean, he_mean, h_mut⟩

private lemma iIndepFun_comp_measurePreserving {Ω Ω₀ ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {β : ι → Type*} [∀ k, MeasurableSpace (β k)]
    {μ : Measure Ω} {μ₀ : Measure Ω₀} {g : Ω → Ω₀} (hmp : MeasurePreserving g μ μ₀)
    {f : ∀ k, Ω₀ → β k} (hf_m : ∀ k, Measurable (f k)) (hind : iIndepFun f μ₀) :
    iIndepFun (fun k ω ↦ f k (g ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢; intro S s hs
  have hpre : (⋂ k ∈ S, (fun ω ↦ f k (g ω)) ⁻¹' s k) = g ⁻¹' (⋂ k ∈ S, f k ⁻¹' s k) := by
    ext ω; simp
  have hms : MeasurableSet (⋂ k ∈ S, f k ⁻¹' s k) :=
    MeasurableSet.biInter S.countable_toSet fun k hk ↦ (hf_m k) (hs k hk)
  rw [hpre, hmp.measure_preimage hms.nullMeasurableSet, hind S hs]
  exact Finset.prod_congr rfl fun k hk ↦
    (hmp.measure_preimage ((hf_m k) (hs k hk)).nullMeasurableSet).symm

private lemma isSubgaussianCovVec_comp_measurePreserving {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {p : ℕ} {μ : Measure Ω} {μ₀ : Measure Ω₀}
    {g : Ω → Ω₀} (hmp : MeasurePreserving g μ μ₀)
    {V : Ω₀ → EuclideanSpace ℝ (Fin p)} (hV_m : Measurable V) {K : ℝ}
    (hV : IsSubgaussianCovVec V μ₀ K) : IsSubgaussianCovVec (V ∘ g) μ K := by
  refine ⟨hV.1, hV.2.1.comp_measurePreserving hmp, ?_, fun u ↦ ?_⟩
  · rw [Function.comp_def, ← integral_map hmp.measurable.aemeasurable hV_m.aestronglyMeasurable,
      hmp.map_eq, hV.2.2.1]
  · have hu_m : Measurable (fun m : Ω₀ ↦ ⟪V m, u⟫) :=
      (continuous_id.inner continuous_const).measurable.comp hV_m
    have heo := eOrliczPsiNorm_comp_measurePreserving hmp 2 hu_m
    have hsq_m : Measurable (fun m : Ω₀ ↦ ⟪V m, u⟫ ^ 2) := hu_m.pow_const 2
    have hint_sq : ∫ ω, ⟪V (g ω), u⟫ ^ 2 ∂μ = ∫ m, ⟪V m, u⟫ ^ 2 ∂μ₀ := by
      rw [← integral_map hmp.measurable.aemeasurable hsq_m.aestronglyMeasurable, hmp.map_eq]
    obtain ⟨hmem0, hbd0⟩ := hV.2.2.2 u
    have hcomp_eq : (fun ω ↦ ⟪(V ∘ g) ω, u⟫) = (fun m ↦ ⟪V m, u⟫) ∘ g := rfl
    refine ⟨memOrliczPsi_iff.mpr (by rw [hcomp_eq, heo]; exact memOrliczPsi_iff.mp hmem0), ?_⟩
    rw [psiOrliczNorm_def, hcomp_eq, heo, ← psiOrliczNorm_def,
      show (fun ω ↦ ⟪(V ∘ g) ω, u⟫ ^ 2) = fun ω ↦ ⟪V (g ω), u⟫ ^ 2 from rfl, hint_sq]
    exact hbd0

private lemma sampleDiagModel_bundle (n : ℕ) {p : ℕ} (vX vξ : Fin p → ℝ≥0)
    (qδ qε : unitInterval) :
    let μ := sampleDiagModelMeasure n vX vξ qδ qε
    let X (i : Fin n) (ω : Fin n → ModelSpace p) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (ω i 0)
    let ξ (i : Fin n) (ω : Fin n → ModelSpace p) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (ω i 1)
    let d (i : Fin n) (ω : Fin n → ModelSpace p) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (ω i 2)
    let e (i : Fin n) (ω : Fin n → ModelSpace p) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (ω i 3)
    IsProbabilityMeasure μ ∧
      iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ ∧
      (∀ i, IsSubgaussianCovVec (X i) μ K_gauss) ∧
      (∀ i, TauCeti.covMatrix (μ.map (X i)) = Matrix.diagonal (fun j ↦ (vX j : ℝ))) ∧
      (∀ i, IsSubgaussianCovVec (ξ i) μ K_gauss) ∧
      (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = Matrix.diagonal (fun j ↦ (vξ j : ℝ))) ∧
      (∀ i, iIndepFun (fun j ω ↦ ξ i ω j) μ) ∧ (∀ i, Measurable (d i)) ∧ (∀ i, Measurable (e i)) ∧
      (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) ∧ (∀ i, iIndepFun (fun j ω ↦ e i ω j) μ) ∧
      (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) ∧ (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) ∧
      (∀ i j, ∫ ω, d i ω j ∂μ = (qδ : ℝ)) ∧ (∀ i j, ∫ ω, e i ω j ∂μ = (qε : ℝ)) ∧
      (∀ i, iIndepFun ![X i, ξ i, d i, e i] μ) := by
  intro μ X ξ d e
  obtain ⟨hprob0, hX0_sg, hX0_cov, hξ0_sg, hξ0_cov, hξ0_ind, hd0_m, he0_m,
    hd0_ind, he0_ind, hd0_b, he0_b, hd0_mean, he0_mean, h0_mut⟩ := diagModel_bundle vX vξ qδ qε
  have _ : IsProbabilityMeasure (diagModelMeasure vX vξ qδ qε) := hprob0
  have hprob : IsProbabilityMeasure μ := by
    dsimp only [μ]; unfold sampleDiagModelMeasure; infer_instance
  have _ : IsProbabilityMeasure μ := hprob
  have htoLp_m (r : Fin 4) :
      Measurable (fun m : ModelSpace p ↦ (WithLp.toLp 2 (m r) : EuclideanSpace ℝ (Fin p))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp (measurable_pi_apply r)
  have hmp (i : Fin n) :
      MeasurePreserving (fun ω : Fin n → ModelSpace p ↦ ω i) μ (diagModelMeasure vX vξ qδ qε) := by
    dsimp only [μ]; unfold sampleDiagModelMeasure
    exact measurePreserving_eval (fun _ : Fin n ↦ diagModelMeasure vX vξ qδ qε) i
  have hsample : iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ := by
    dsimp only [μ]; unfold sampleDiagModelMeasure
    exact (iIndepFun_pi (μ := fun _ : Fin n ↦ diagModelMeasure vX vξ qδ qε)
      (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).comp
      (fun _ m ↦ (WithLp.toLp 2 (m 0), WithLp.toLp 2 (m 1),
        WithLp.toLp 2 (m 2), WithLp.toLp 2 (m 3)))
      (fun _ ↦ (htoLp_m 0).prodMk ((htoLp_m 1).prodMk ((htoLp_m 2).prodMk (htoLp_m 3))))
  have hmap_eq (i : Fin n) (r : Fin 4) :
      μ.map (fun ω : Fin n → ModelSpace p ↦ (WithLp.toLp 2 (ω i r) : EuclideanSpace ℝ (Fin p))) =
      (diagModelMeasure vX vξ qδ qε).map (fun m ↦ WithLp.toLp 2 (m r)) := by
    rw [show (fun ω : Fin n → ModelSpace p ↦ (WithLp.toLp 2 (ω i r) : EuclideanSpace ℝ (Fin p))) =
        (fun m : ModelSpace p ↦ WithLp.toLp 2 (m r)) ∘ (fun ω ↦ ω i) from rfl,
      ← Measure.map_map (htoLp_m r) (measurable_pi_apply i), (hmp i).map_eq]
  refine ⟨hprob, hsample,
    fun i ↦ isSubgaussianCovVec_comp_measurePreserving (hmp i) (htoLp_m 0) hX0_sg,
    fun i ↦ by rw [hmap_eq i 0, hX0_cov],
    fun i ↦ isSubgaussianCovVec_comp_measurePreserving (hmp i) (htoLp_m 1) hξ0_sg,
    fun i ↦ by rw [hmap_eq i 1, hξ0_cov],
    fun i ↦ iIndepFun_comp_measurePreserving (hmp i)
      (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (htoLp_m 1)) hξ0_ind,
    fun i ↦ hd0_m.comp (measurable_pi_apply i), fun i ↦ he0_m.comp (measurable_pi_apply i),
    fun i ↦ iIndepFun_comp_measurePreserving (hmp i)
      (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (htoLp_m 2)) hd0_ind,
    fun i ↦ iIndepFun_comp_measurePreserving (hmp i)
      (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (htoLp_m 3)) he0_ind,
    fun i j ↦ (hmp i).quasiMeasurePreserving.ae (hd0_b j),
    fun i j ↦ (hmp i).quasiMeasurePreserving.ae (he0_b j),
    fun i j ↦ by
      let fd : ModelSpace p → ℝ := fun m ↦ (WithLp.toLp 2 (m 2) : EuclideanSpace ℝ (Fin p)) j
      have hf : Measurable fd := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (htoLp_m 2)
      rw [show (fun ω : Fin n → ModelSpace p ↦ d i ω j) = fun ω ↦ fd (ω i) from rfl,
        ← integral_map (hmp i).measurable.aemeasurable hf.aestronglyMeasurable,
        (hmp i).map_eq, hd0_mean j],
    fun i j ↦ by
      let fe : ModelSpace p → ℝ := fun m ↦ (WithLp.toLp 2 (m 3) : EuclideanSpace ℝ (Fin p)) j
      have hf : Measurable fe := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (htoLp_m 3)
      rw [show (fun ω : Fin n → ModelSpace p ↦ e i ω j) = fun ω ↦ fe (ω i) from rfl,
        ← integral_map (hmp i).measurable.aemeasurable hf.aestronglyMeasurable,
        (hmp i).map_eq, he0_mean j],
    fun i ↦ ?_⟩
  have hcomp := iIndepFun_comp_measurePreserving (hmp i)
    (f := ![(fun m : ModelSpace p ↦ (WithLp.toLp 2 (m 0) : EuclideanSpace ℝ (Fin p))),
      fun m ↦ WithLp.toLp 2 (m 1), fun m ↦ WithLp.toLp 2 (m 2), fun m ↦ WithLp.toLp 2 (m 3)])
    (fun k ↦ by fin_cases k <;> exact htoLp_m _) h0_mut
  convert hcomp using 1; ext k ω; fin_cases k <;> rfl

private lemma posDef_diagonal_of_pos {p : ℕ} {v : Fin p → ℝ} (hv : ∀ j, 0 < v j) :
    (Matrix.diagonal v).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal v)) fun x hx ↦ ?_
  obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_pos' (fun j _ ↦ by nlinarith [hv j, sq_nonneg (x j)])
    ⟨j₀, Finset.mem_univ j₀, by
      rw [show x j₀ * (v j₀ * x j₀) = v j₀ * (x j₀ * x j₀) by ring]
      exact mul_pos (hv j₀) (mul_self_pos.mpr hj₀)⟩

end ModelInfrastructure

/-! ### Section 2: Joint non-vacuity witness for Theorem 4 and Display `(4)` -/

section NonVacuityWitness

/-- **Joint non-vacuity witness (`Theorem 4` and Display `\eqref{eq:corcontaminated}`)**: for every
sample size `n ≥ 2`, there exists a genuine `n`-sample Gaussian/Bernoulli probability model in
dimension `p = 8` with positive-definite, non-isotropic signal covariance `S` simultaneously
satisfying all standing assumptions of Theorem 4 (`contaminated_covEst_opNorm_upper_bound`) and all
four post-filtering regime inequalities of `\eqref{eq:corcontaminated}` (`main.tex:299, 307`). -/
theorem exists_contaminated_covEst_nonvacuous_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X ξ d e : Fin n → Ω → EuclideanSpace ℝ (Fin 8))
      (S : Matrix (Fin 8) (Fin 8) ℝ) (δ ε σ_ξ K_X K_ξ : ℝ),
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧ 0 < σ_ξ ∧ S.PosDef ∧ (¬ ∃ c : ℝ, S = c • 1) ∧
      (1 - δ) * ε * ((8 : ℝ) * σ_ξ ^ 2) ≤ δ * S.trace ∧ ε * σ_ξ ^ 2 ≤ δ * ‖S‖ ∧
      S.trace ≤ δ * ((8 : ℝ) - 2) ∧ ‖S‖ ≤ σ_ξ ^ 2 ∧
      iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ ∧
      (∀ i, IsSubgaussianCovVec (X i) μ K_X) ∧ (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) ∧
      (∀ i, IsSubgaussianCovVec (ξ i) μ K_ξ) ∧
      (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = σ_ξ ^ 2 • 1) ∧
      (∀ i, iIndepFun (fun j ω ↦ ξ i ω j) μ) ∧ (∀ i, Measurable (d i)) ∧ (∀ i, Measurable (e i)) ∧
      (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) ∧ (∀ i, iIndepFun (fun j ω ↦ e i ω j) μ) ∧
      (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) ∧ (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) ∧
      (∀ i j, ∫ ω, d i ω j ∂μ = δ) ∧ (∀ i j, ∫ ω, e i ω j ∂μ = ε) ∧
      (∀ i, iIndepFun ![X i, ξ i, d i, e i] μ) := by
  let _ := hn
  let vX : Fin 8 → ℝ≥0 := fun j ↦ if j = 0 then 2 else if j = 1 then 1 else (1 / 4 : ℝ≥0)
  let qδ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let qε : unitInterval := ⟨1 / 32, by norm_num, by norm_num⟩
  obtain ⟨hprob, hsample, hX_sg, hX_cov, hξ_sg, hξ_cov, hξ_ind, hd_m, he_m,
    hd_ind, he_ind, hd_b, he_b, hd_mean, he_mean, h_mut⟩ :=
    sampleDiagModel_bundle n vX (fun _ : Fin 8 ↦ 4) qδ qε
  set S : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal (fun j ↦ (vX j : ℝ))
  have hS_pd : S.PosDef := posDef_diagonal_of_pos fun _ ↦ by dsimp only [vX]; split_ifs <;> norm_num
  have hS_noniso : ¬ ∃ c : ℝ, S = c • 1 := by
    rintro ⟨c, hc⟩; have h0 := congrFun (congrFun hc 0) 0; have h1 := congrFun (congrFun hc 1) 1
    simp [S, vX] at h0 h1; linarith
  have hStr : S.trace = 9 / 2 := by simp [S, vX, Matrix.trace, Fin.sum_univ_eight]; norm_num
  have hSnorm : ‖S‖ = 2 := by
    rw [Matrix.l2_opNorm_diagonal]; refine le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_two).mpr fun j ↦ by fin_cases j <;> norm_num [vX]) ?_
    have hle := norm_le_pi_norm (fun j : Fin 8 ↦ (vX j : ℝ)) 0; norm_num [vX] at hle; exact hle
  have hξ_eq : Matrix.diagonal (fun _ : Fin 8 ↦ ((4 : ℝ≥0) : ℝ)) = (2 : ℝ) ^ 2 • 1 := by
    ext j k; by_cases hjk : j = k <;> simp [hjk]; norm_num
  refine ⟨Fin n → ModelSpace 8, inferInstance, sampleDiagModelMeasure n vX (fun _ ↦ 4) qδ qε,
    hprob, fun i ω ↦ WithLp.toLp 2 (ω i 0), fun i ω ↦ WithLp.toLp 2 (ω i 1),
    fun i ω ↦ WithLp.toLp 2 (ω i 2), fun i ω ↦ WithLp.toLp 2 (ω i 3),
    S, 3 / 4, 1 / 32, 2, K_gauss, K_gauss,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hS_pd, hS_noniso,
    by rw [hStr]; norm_num, by rw [hSnorm]; norm_num,
    by rw [hStr]; norm_num, by rw [hSnorm]; norm_num,
    hsample, hX_sg, hX_cov, hξ_sg, fun i ↦ (hξ_cov i).trans hξ_eq,
    hξ_ind, hd_m, he_m, hd_ind, he_ind, hd_b, he_b, hd_mean, he_mean, h_mut⟩

end NonVacuityWitness

/-! ### Section 3: Appendix F.3 counterexamples to printed bounds -/

section AppendixF3Counterexamples

private lemma lintegral_psiOrlicz_one_mul_gaussian_eq_top {c : ℝ≥0} (hc_pos : 0 < c)
    (hc_lt : (c : ℝ) < 1) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (psiOrlicz 1 (|p.1 * p.2| / (c : ℝ)))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = ⊤ := by
  have hpsi_m : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|p.1 * p.2| / (c : ℝ))) :=
    measurable_ofReal_psiOrlicz (f := fun p : ℝ × ℝ ↦ p.1 * p.2)
      (measurable_fst.mul measurable_snd) 1 c
  rw [lintegral_prod _ hpsi_m.aemeasurable, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      hpsi_m.lintegral_prod_right']
  set η : ℝ := (c : ℝ)⁻¹ - 1
  have hη : 0 < η := sub_pos.mpr ((one_lt_inv₀ (NNReal.coe_pos.mpr hc_pos)).mpr hc_lt)
  have htop_sub : ∫⁻ _ in Set.Ici (max 2 η⁻¹), ENNReal.ofReal ((4 * Real.pi)⁻¹) ∂volume = ⊤ := by
    rw [setLIntegral_const, Real.volume_Ici,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  refine eq_top_iff.mpr <| htop_sub ▸
    (setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  simp only [Pi.mul_apply]
  have hy_m : Measurable fun y : ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|x * y| / (c : ℝ))) :=
    measurable_ofReal_psiOrlicz (f := fun y : ℝ ↦ x * y) (measurable_const.mul measurable_id) 1 c
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hy_m,
    ← lintegral_const_mul _ ((measurable_gaussianPDF 0 1).mul hy_m)]
  have hvol : ∫⁻ _ in Set.Icc x (x + 1), ENNReal.ofReal ((4 * Real.pi)⁻¹) ∂volume =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) := by
    rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  refine hvol ▸ (setLIntegral_mono' measurableSet_Icc fun y hy ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxη : η⁻¹ ≤ x := le_trans (le_max_right _ _) hx
  have hxy_ge : (1 : ℝ) ≤ x * y / (c : ℝ) := by
    have hxy1 : (1 : ℝ) ≤ x * y := by nlinarith [hy.1]
    rw [div_eq_mul_inv]; nlinarith [hxy1, (one_lt_inv₀ (NNReal.coe_pos.mpr hc_pos)).mpr hc_lt]
  have hpsi : Real.exp (x * y / (c : ℝ)) / 2 ≤ psiOrlicz 1 (|x * y| / (c : ℝ)) := by
    rw [psiOrlicz_def, abs_of_nonneg (mul_nonneg (by linarith) (by linarith [hy.1])), Real.rpow_one]
    exact exp_div_two_le_exp_sub_one hxy_ge
  have hexp_nn : 0 ≤ -x ^ 2 / 2 + (-y ^ 2 / 2) + x * y / (c : ℝ) := by
    have hηx : 1 ≤ η * x := by
      have := mul_le_mul_of_nonneg_left hxη hη.le; rwa [mul_inv_cancel₀ hη.ne'] at this
    rw [show -x ^ 2 / 2 + (-y ^ 2 / 2) + x * y / (c : ℝ) = η * x ^ 2 + η * x * (y - x) -
      (y - x) ^ 2 / 2 by dsimp only [η]; rw [div_eq_mul_inv]; ring]
    nlinarith [hy.1, hy.2, sq_nonneg (y - x)]
  have hbd : (4 * Real.pi)⁻¹ ≤
      gaussianPDFReal 0 1 x * (gaussianPDFReal 0 1 y * psiOrlicz 1 (|x * y| / (c : ℝ))) := by
    have h1 : (4 * Real.pi)⁻¹ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / 2) *
      1 := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]; ring
    have h2 := mul_le_mul_of_nonneg_left (Real.one_le_exp hexp_nn)
      (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / 2)
    rw [Real.exp_add, Real.exp_add] at h2
    have h3 : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ / 2 *
        (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2) * Real.exp (x * y / (c : ℝ))) =
        gaussianPDFReal 0 1 x * (gaussianPDFReal 0 1 y * (Real.exp (x * y / (c : ℝ)) / 2)) := by
      rw [gaussianPDFReal_def]; simp; ring
    exact h1.le.trans (h2.trans (h3.le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      hpsi (gaussianPDFReal_nonneg 0 1 y)) (gaussianPDFReal_nonneg 0 1 x))))
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]; exact ENNReal.ofReal_le_ofReal hbd

private lemma model2_mask_lintegral_eq_top (qδ qε : unitInterval)
    (hδ0 : 0 < (qδ : ℝ)) (hδ1 : (qδ : ℝ) < 1) (hε0 : 0 < (qε : ℝ))
    {c : ℝ≥0} (hc_pos : 0 < c) (hc_lt : (c : ℝ) < 1) :
    ∫⁻ ω : ModelSpace 2,
      ENNReal.ofReal (psiOrlicz 1 (|‖contaminatedCrossMat (WithLp.toLp 2 (ω 2))
        (WithLp.toLp 2 (ω 3)) (WithLp.toLp 2 (ω 0)) (WithLp.toLp 2 (ω 1))‖| / (c : ℝ)))
      ∂(diagModelMeasure (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) qδ qε) = ⊤ := by
  unfold diagModelMeasure
  let ν := diagModelFactors (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) qδ qε
  have : ∀ i : Fin 4, IsProbabilityMeasure (ν i) := isProb_diagModelFactors _ _ qδ qε
  let μ := Measure.pi ν
  let E_mask : Set (ModelSpace 2) := {ω | ω 2 0 = 1 ∧ ω 2 1 = 0 ∧ ω 3 1 = 1}
  have hE_m : MeasurableSet E_mask :=
    ((measurable_pi_apply 0).comp (measurable_pi_apply 2) (measurableSet_singleton 1)).inter
      (((measurable_pi_apply 1).comp (measurable_pi_apply 2) (measurableSet_singleton 0)).inter
        ((measurable_pi_apply 1).comp (measurable_pi_apply 3) (measurableSet_singleton 1)))
  have hμE_ne : μ E_mask ≠ 0 := by
    let E2 : Set (Fin 2 → ℝ) := Set.univ.pi ![({1} : Set ℝ), {0}]
    let E3 : Set (Fin 2 → ℝ) := (fun v : Fin 2 → ℝ ↦ v 1) ⁻¹' {1}
    have hE2_m : MeasurableSet E2 :=
      MeasurableSet.univ_pi fun j ↦ by fin_cases j <;> exact measurableSet_singleton _
    have hE3_m : MeasurableSet E3 := (measurable_pi_apply 1) (measurableSet_singleton 1)
    have hind23 : IndepFun (fun ω : ModelSpace 2 ↦ ω 2) (fun ω ↦ ω 3) μ :=
      (iIndepFun_pi (μ := ν) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).indepFun
        (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide)
    rw [show E_mask = (fun ω : ModelSpace 2 ↦ ω 2) ⁻¹' E2 ∩ (fun ω ↦ ω 3) ⁻¹' E3 by
        ext ω; simp [E_mask, E2, E3, Fin.forall_fin_two, and_assoc],
      hind23.measure_inter_preimage_eq_mul _ _ hE2_m hE3_m,
      (measurePreserving_eval ν 2).measure_preimage hE2_m.nullMeasurableSet,
      (measurePreserving_eval ν 3).measure_preimage hE3_m.nullMeasurableSet]
    have hm2 : ν 2 E2 = (unitInterval.toNNReal qδ : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm qδ) : ℝ≥0∞) := by
      change (Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) 0 qδ) E2 = _
      rw [Measure.pi_pi, Fin.prod_univ_two]
      simp [bernoulliMeasure_apply_of_mem_of_notMem, bernoulliMeasure_apply_of_notMem_of_mem]
    have hm3 : ν 3 E3 = (unitInterval.toNNReal qε : ℝ≥0∞) := by
      change (Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) 0 qε) E3 = _
      rw [(measurePreserving_eval (fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) 0 qε)
        1).measure_preimage (measurableSet_singleton 1).nullMeasurableSet]
      exact bernoulliMeasure_apply_of_mem_of_notMem qε (measurableSet_singleton 1) rfl (by norm_num)
    rw [hm2, hm3]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]; exact hδ0.ne'
    · rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]; exact sub_ne_zero.mpr hδ1.ne'
    · rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]; exact hε0.ne'
  let g₁ : ModelSpace 2 → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (psiOrlicz 1 (|ω 0 0 * ω 1 1| / (c : ℝ)))
  let g₂ : ModelSpace 2 → ℝ≥0∞ := E_mask.indicator 1
  have hg₁_m : Measurable g₁ :=
    measurable_ofReal_psiOrlicz (f := fun ω : ModelSpace 2 ↦ ω 0 0 * ω 1 1) (by fun_prop) 1 c
  have hind_12 : IndepFun g₁ g₂ μ := by
    let S23 : Set (({2, 3} : Finset (Fin 4)) → Fin 2 → ℝ) :=
      {f | f ⟨2, by decide⟩ 0 = 1 ∧ f ⟨2, by decide⟩ 1 = 0 ∧ f ⟨3, by decide⟩ 1 = 1}
    have hm23 (i : ({2, 3} : Finset (Fin 4))) (j : Fin 2) :
        Measurable (fun f : (({2, 3} : Finset (Fin 4)) → Fin 2 → ℝ) ↦ f i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hS23_m : MeasurableSet S23 :=
      (measurableSet_eq_fun (hm23 ⟨2, by decide⟩ 0) measurable_const).inter <|
      (measurableSet_eq_fun (hm23 ⟨2, by decide⟩ 1) measurable_const).inter <|
      measurableSet_eq_fun (hm23 ⟨3, by decide⟩ 1) measurable_const
    have hg23_m : Measurable (S23.indicator
        (1 : (({2, 3} : Finset (Fin 4)) → Fin 2 → ℝ) → ℝ≥0∞)) :=
      measurable_const.indicator hS23_m
    have hind_raw :=
      ((iIndepFun_pi (μ := ν) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).indepFun_finset
        ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) (by decide)
        (fun i ↦ measurable_pi_apply i)).comp
        (measurable_ofReal_psiOrlicz
          (f := fun f : (({0, 1} : Finset (Fin 4)) → Fin 2 → ℝ) ↦
              f ⟨0, by decide⟩ 0 * f ⟨1, by decide⟩ 1) (by fun_prop) 1 c) hg23_m
    have hg2_eq : g₂ = S23.indicator 1 ∘ fun (a : ModelSpace 2) (i : ({2, 3} : Finset (Fin 4))) ↦
        a ↑i := funext fun ω ↦ by
      dsimp only [g₂]; by_cases h : ω ∈ E_mask
      · rw [Set.indicator_of_mem h, Function.comp_apply, Set.indicator_of_mem (s := S23) h]; rfl
      · rw [Set.indicator_of_notMem h, Function.comp_apply, Set.indicator_of_notMem (s := S23) h]
    rw [hg2_eq]; exact hind_raw
  have hlaw01 : μ.map (fun ω : ModelSpace 2 ↦ (ω 0 0, ω 1 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have hm00 : Measurable (fun ω : ModelSpace 2 ↦ ω 0 0) :=
      (measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply (0 : Fin 4))
    have hm11 : Measurable (fun ω : ModelSpace 2 ↦ ω 1 1) :=
      (measurable_pi_apply (1 : Fin 2)).comp (measurable_pi_apply (1 : Fin 4))
    have hind01 : IndepFun (fun ω : ModelSpace 2 ↦ ω 0 0) (fun ω : ModelSpace 2 ↦ ω 1 1) μ :=
      ((iIndepFun_pi (μ := ν) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).indepFun
        (i := (0 : Fin 4)) (j := (1 : Fin 4)) (by decide)).comp
        (measurable_pi_apply (0 : Fin 2)) (measurable_pi_apply (1 : Fin 2))
    rw [(indepFun_iff_map_prod_eq_prod_map_map hm00.aemeasurable hm11.aemeasurable).mp hind01]
    have h0 : μ.map (fun ω : ModelSpace 2 ↦ ω 0 0) = gaussianReal 0 1 :=
      ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) (0 : Fin 2)).comp
        (show MeasurePreserving (fun ω : ModelSpace 2 ↦ ω 0) μ
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) from measurePreserving_eval ν 0)).map_eq
    have h1 : μ.map (fun ω : ModelSpace 2 ↦ ω 1 1) = gaussianReal 0 1 :=
      ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) (1 : Fin 2)).comp
        (show MeasurePreserving (fun ω : ModelSpace 2 ↦ ω 1) μ
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) from measurePreserving_eval ν 1)).map_eq
    rw [h0, h1]
  have hprod_top : ∫⁻ ω, (g₁ * g₂) ω ∂μ = ⊤ := by
    have hg₁_top : ∫⁻ ω, g₁ ω ∂μ = ⊤ := by
      rw [← lintegral_psiOrlicz_one_mul_gaussian_eq_top hc_pos hc_lt, ← hlaw01,
        lintegral_map (measurable_ofReal_psiOrlicz (f := fun p : ℝ × ℝ ↦ p.1 * p.2)
          (measurable_fst.mul measurable_snd) 1 c)
          (((measurable_pi_apply (0 : Fin 2)).comp (measurable_pi_apply (0 : Fin 4))).prodMk
            ((measurable_pi_apply (1 : Fin 2)).comp (measurable_pi_apply (1 : Fin 4))))]
    have hg₂_m : Measurable g₂ := measurable_const.indicator hE_m
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hg₁_m hg₂_m hind_12, hg₁_top]
    dsimp only [g₂]; rw [lintegral_indicator_one hE_m, ENNReal.top_mul hμE_ne]
  refine eq_top_iff.mpr <| hprod_top ▸ lintegral_mono fun ω ↦ ?_
  by_cases hω : ω ∈ E_mask
  · simp only [Pi.mul_apply, g₁, g₂, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal (psiOrlicz_mono zero_lt_one (div_nonneg (abs_nonneg _) c.2) <|
      div_le_div_of_nonneg_right ?_ c.2)
    rw [abs_of_nonneg (norm_nonneg _)]
    have h01 := Matrix.norm_apply_le_l2_opNorm (contaminatedCrossMat (WithLp.toLp 2 (ω 2))
      (WithLp.toLp 2 (ω 3)) (WithLp.toLp 2 (ω 0)) (WithLp.toLp 2 (ω 1))) 0 1
    rw [contaminatedCrossMat_apply, Real.norm_eq_abs] at h01
    simpa only [hω.1, hω.2.1, hω.2.2, sub_zero, sub_self, one_mul, zero_mul, add_zero] using h01
  · simp [g₂, Set.indicator_of_notMem hω]

/-- **Counterexample to printed Lemma 5 (`\label{lem:VarZi}`, `main.tex:1003-1005`)**:
on a genuine Gaussian/Bernoulli probability space at `p = 10`, `δ = 1/100`, `ε = 1/2`, `σ_ξ = 1`,
and `S = 1000 • Matrix.single 0 0 1`, all standing assumptions hold while
`‖∫ ω, Z ω ^ 2 ∂μ‖ = 44.55 > 10.692...` violates the printed upper bound. -/
theorem not_lem_VarZi_printed :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X ξ d e : Ω → EuclideanSpace ℝ (Fin 10)) (K : ℝ),
      let δ : ℝ := 1 / 100; let ε : ℝ := 1 / 2; let σ_ξ : ℝ := 1
      let S : Matrix (Fin 10) (Fin 10) ℝ := 1000 • Matrix.single 0 0 1
      IsSubgaussianCovVec X μ K ∧ TauCeti.covMatrix (μ.map X) = S ∧
      IsSubgaussianCovVec ξ μ K ∧ TauCeti.covMatrix (μ.map ξ) = σ_ξ ^ 2 • 1 ∧
      iIndepFun (fun j ω ↦ ξ ω j) μ ∧ Measurable d ∧ Measurable e ∧
      iIndepFun (fun j ω ↦ d ω j) μ ∧ iIndepFun (fun j ω ↦ e ω j) μ ∧
      (∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) ∧ (∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1) ∧
      (∀ j, ∫ ω, d ω j ∂μ = δ) ∧ (∀ j, ∫ ω, e ω j ∂μ = ε) ∧
      iIndepFun ![X, ξ, d, e] μ ∧
      ¬ (‖∫ ω, (contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)) ^ 2 ∂μ‖ ≤
        δ ^ 2 * (1 - δ) * ε * ((10 : ℝ) - 2) * σ_ξ ^ 2 * (2 * ‖S‖ + σ_ξ ^ 2) +
          δ * (1 - δ) * ε * σ_ξ ^ 4 * (|S.trace - δ * ((10 : ℝ) - 2)| + ‖S‖)) := by
  let vX : Fin 10 → ℝ≥0 := fun j ↦ if j = 0 then 1000 else 0
  let qδ : unitInterval := ⟨1 / 100, by norm_num, by norm_num⟩
  let qε : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hprob, hX_sg, hX_cov, hξ_sg, hξ_cov, hξ_ind, hd_m, he_m, hd_ind, he_ind,
    hd_b, he_b, hd_mean, he_mean, h_mut⟩ := diagModel_bundle vX (fun _ ↦ 1) qδ qε
  have _ : IsProbabilityMeasure (diagModelMeasure vX (fun _ ↦ 1) qδ qε) := hprob
  set S : Matrix (Fin 10) (Fin 10) ℝ := 1000 • Matrix.single 0 0 1
  have hS_eq : Matrix.diagonal (fun j : Fin 10 ↦ (vX j : ℝ)) = S := by
    ext j k; by_cases hj : j = 0 <;> by_cases hk : k = 0
    · subst hj hk; simp [S, vX, Matrix.single]
    · subst hj; simp [S, vX, Ne.symm hk, Matrix.single]
    · subst hk; simp [S, vX, hj, Ne.symm hj, Matrix.single]
    · by_cases hjk : j = k
      · subst hjk; simp [S, vX, hj, Ne.symm hj, Matrix.single]
      · simp [S, vX, Ne.symm hj, hjk, Matrix.single]
  have hξ_eq : Matrix.diagonal (fun _ : Fin 10 ↦ ((1 : ℝ≥0) : ℝ)) = (1 : ℝ) ^ 2 • 1 := by
    ext j k; by_cases hjk : j = k <;> simp [hjk]
  refine ⟨ModelSpace 10, inferInstance, diagModelMeasure vX (fun _ ↦ 1) qδ qε, hprob,
    fun ω ↦ WithLp.toLp 2 (ω 0), fun ω ↦ WithLp.toLp 2 (ω 1),
    fun ω ↦ WithLp.toLp 2 (ω 2), fun ω ↦ WithLp.toLp 2 (ω 3), K_gauss,
    hX_sg, hX_cov.trans hS_eq, hξ_sg, hξ_cov.trans hξ_eq, hξ_ind, hd_m, he_m, hd_ind, he_ind,
    hd_b, he_b, hd_mean, he_mean, h_mut, ?_⟩
  have hStr : S.trace = 1000 := by
    rw [Matrix.trace, Finset.sum_eq_single (0 : Fin 10)] <;>
      simp [S, Matrix.single, eq_comm]
  have hSnorm : ‖S‖ = 1000 := by
    refine le_antisymm ?_ (by simpa [S, Matrix.single] using Matrix.norm_apply_le_l2_opNorm S 0 0)
    let e0 : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 (Pi.single (0 : Fin 10) (1 : ℝ))
    have hS_op : S = (1000 : ℝ) • outerProd e0 e0 := by
      ext j k; by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
        simp [S, e0, outerProd_apply, Matrix.single, hj, hk, eq_comm]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0, Pi.single_apply]
      nlinarith [norm_nonneg e0]
    rw [hS_op, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := l2_opNorm_outerProd_le e0 e0; rw [he0, mul_one] at h1; linarith
  have hV := integral_contaminatedCrossMat_sq_eq hX_sg.2.1 hX_sg.2.2.1 hξ_sg.2.1 hξ_sg.2.2.1
    (hξ_cov.trans hξ_eq) hd_m he_m hd_ind hd_b he_b hd_mean he_mean h_mut
  rw [hX_cov.trans hS_eq] at hV
  have h00 := Matrix.norm_apply_le_l2_opNorm (∫ ω, (contaminatedCrossMat (WithLp.toLp 2 (ω 2))
    (WithLp.toLp 2 (ω 3)) (WithLp.toLp 2 (ω 0)) (WithLp.toLp 2 (ω 1))) ^ 2
    ∂(diagModelMeasure vX (fun _ ↦ 1) qδ qε)) 0 0
  have hS00 : S 0 0 = 1000 := by simp [S, Matrix.single]
  have hval : (∫ ω, (contaminatedCrossMat (WithLp.toLp 2 (ω 2)) (WithLp.toLp 2 (ω 3))
      (WithLp.toLp 2 (ω 0)) (WithLp.toLp 2 (ω 1))) ^ 2
      ∂(diagModelMeasure vX (fun _ ↦ 1) qδ qε)) 0 0 = 891 / 20 := by
    rw [hV]; dsimp only [qδ, qε]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, offDiag_apply_diag, mul_zero,
      zero_add, Matrix.one_apply_eq, diagPart_apply_diag, hStr, hS00]; norm_num
  rw [hval, Real.norm_eq_abs] at h00; rw [hStr, hSnorm]; norm_num at h00 ⊢; linarith

/-- **Counterexample to Bernoulli-Gaussian `\psi_2` decay (`main.tex:1112, 1118`)**:
for every `ε' ∈ (0, 1]`, if `B ~ Bern(ε')` and `G ~ N(0, 1)` are independent, then
`B * G ∈ L^{\psi_2}` and `√2 ≤ ‖B * G‖_{\psi_2}`, refuting any `\sqrt{ε'}` decay as `ε' → 0+`. -/
theorem not_psiOrliczNorm_bernoulli_mul_gaussian_decay {ε' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) :
    let q : unitInterval := ⟨ε', hε'0.le, hε'1⟩
    let μ : Measure (ℝ × ℝ) := (bernoulliMeasure (1 : ℝ) 0 q).prod (gaussianReal 0 1)
    MemOrliczPsi 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) μ ∧
      Real.sqrt 2 ≤ psiOrliczNorm 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) μ := by
  intro q μ
  have hf_m : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
  have h_sg : HasSubgaussianMGF (fun p : ℝ × ℝ ↦ p.2) 1 μ :=
    hasSubgaussianMGF_comp_gaussianReal MeasureTheory.measurePreserving_snd
  have h_b01 : ∀ᵐ p ∂μ, p.1 = 0 ∨ p.1 = 1 := by
    rw [ae_iff]
    have hms : MeasurableSet (({(0 : ℝ), 1} : Set ℝ)ᶜ) :=
      ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
    rw [show {p : ℝ × ℝ | ¬(p.1 = 0 ∨ p.1 = 1)} = Prod.fst ⁻¹' (({(0 : ℝ), 1} : Set ℝ)ᶜ) by
        ext p; simp, MeasureTheory.measurePreserving_fst.measure_preimage hms.nullMeasurableSet]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q hms (by simp) (by simp)
  have hmem : MemOrliczPsi 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) μ :=
    ne_top_of_le_ne_top (psi_two_of_hasSubgaussianMGF h_sg).1 <| eOrliczPsiNorm_mono_ae two_pos <|
      h_b01.mono fun p hp ↦ by rcases hp with h | h <;> simp [h]
  refine ⟨hmem, le_psiOrliczNorm_of_lintegral_eq_top two_pos hf_m.aestronglyMeasurable hmem
    fun c hc_pos hc_lt ↦ ?_⟩
  have hcsq : (c : ℝ) ^ 2 < 2 := by
    have h0 : 0 ≤ (c : ℝ) := c.2; nlinarith [Real.sq_sqrt zero_le_two]
  have hgauss_top :
      ∫⁻ g : ℝ, ENNReal.ofReal (psiOrlicz 2 (|g| / (c : ℝ))) ∂(gaussianReal 0 1) = ⊤ := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
        (measurable_ofReal_psiOrlicz (f := fun g : ℝ ↦ g) measurable_id 2 c)]
    have htop_sub : ∫⁻ _ in Set.Ioi (c : ℝ), ENNReal.ofReal ((2 * Real.sqrt (2 * Real.pi))⁻¹)
        ∂volume = ⊤ := by
      rw [setLIntegral_const, Real.volume_Ioi,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    refine eq_top_iff.mpr <| htop_sub ▸
      (setLIntegral_mono' measurableSet_Ioi fun g hg ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hg_pos : (0 : ℝ) < g := lt_trans (NNReal.coe_pos.mpr hc_pos) hg
    have hgc : (1 : ℝ) ≤ g / (c : ℝ) := (one_le_div (NNReal.coe_pos.mpr hc_pos)).mpr hg.le
    have hpsi : Real.exp ((g / (c : ℝ)) ^ 2) / 2 ≤ psiOrlicz 2 (|g| / (c : ℝ)) := by
      rw [psiOrlicz_def, abs_of_pos hg_pos, Real.rpow_two]
      exact exp_div_two_le_exp_sub_one (by nlinarith)
    have hexp_ge : (1 : ℝ) ≤ Real.exp (-g ^ 2 / 2) * Real.exp ((g / (c : ℝ)) ^ 2) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hinv := inv_anti₀ (sq_pos_of_pos (NNReal.coe_pos.mpr hc_pos)) hcsq.le
      rw [show -g ^ 2 / 2 + (g / (c : ℝ)) ^ 2 = g ^ 2 * (((c : ℝ) ^ 2)⁻¹ - 2⁻¹) by
        rw [div_pow]; ring]
      exact mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hinv)
    have hmul : (2 * Real.sqrt (2 * Real.pi))⁻¹ ≤
        gaussianPDFReal 0 1 g * psiOrlicz 2 (|g| / (c : ℝ)) := by
      calc (2 * Real.sqrt (2 * Real.pi))⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ / 2 * 1 := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ / 2 *
              (Real.exp (-g ^ 2 / 2) * Real.exp ((g / (c : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        _ = gaussianPDFReal 0 1 g * (Real.exp ((g / (c : ℝ)) ^ 2) / 2) := by
            rw [gaussianPDFReal_def]; simp; ring
        _ ≤ gaussianPDFReal 0 1 g * psiOrlicz 2 (|g| / (c : ℝ)) :=
            mul_le_mul_of_nonneg_left hpsi (gaussianPDFReal_nonneg 0 1 g)
    simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 g)]; exact ENNReal.ofReal_le_ofReal hmul
  rw [lintegral_prod _
      (measurable_ofReal_psiOrlicz (f := fun p : ℝ × ℝ ↦ p.1 * p.2) hf_m 2 c).aemeasurable,
    bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  simp only [one_mul, hgauss_top, ENNReal.smul_def, smul_eq_mul]
  have hq_ne : (unitInterval.toNNReal q : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]; exact hε'0.ne'
  rw [ENNReal.mul_top hq_ne, top_add]

/-- **Counterexample to printed Lemma 6 (`\label{lem:maxZi}`, `main.tex:1082`)**:
there is a uniform sub-Gaussian constant `K > 0` such that for every `δ ∈ (0, 1)` and `ε ∈ (0, 1]`,
at `p = 2, n = 1, Σ = Λ = 1`, a genuine independent Gaussian/Bernoulli model satisfies
`MemOrliczPsi 1 (‖Z‖)` and `1 ≤ psiOrliczNorm 1 (‖Z‖)`, refuting any `\sqrt{δ(1-δ)ε}` decay as
`δ → 0, δ → 1`, or `ε → 0+`. -/
theorem not_lem_maxZi_printed :
    ∃ K : ℝ, 0 < K ∧
      ∀ {δ ε : ℝ}, 0 < δ → δ < 1 → 0 < ε → ε ≤ 1 →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (X ξ d e : Ω → EuclideanSpace ℝ (Fin 2)),
          IsSubgaussianCovVec X μ K ∧ TauCeti.covMatrix (μ.map X) = 1 ∧
          IsSubgaussianCovVec ξ μ K ∧ TauCeti.covMatrix (μ.map ξ) = 1 ∧
          iIndepFun (fun j ω ↦ ξ ω j) μ ∧ Measurable d ∧ Measurable e ∧
          iIndepFun (fun j ω ↦ d ω j) μ ∧ iIndepFun (fun j ω ↦ e ω j) μ ∧
          (∀ j, ∀ᵐ ω ∂μ, d ω j = 0 ∨ d ω j = 1) ∧ (∀ j, ∀ᵐ ω ∂μ, e ω j = 0 ∨ e ω j = 1) ∧
          (∀ j, ∫ ω, d ω j ∂μ = δ) ∧ (∀ j, ∫ ω, e ω j ∂μ = ε) ∧
          iIndepFun ![X, ξ, d, e] μ ∧
          MemOrliczPsi 1 (fun ω ↦ ‖contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)‖) μ ∧
          1 ≤ psiOrliczNorm 1 (fun ω ↦ ‖contaminatedCrossMat (d ω) (e ω) (X ω) (ξ ω)‖) μ := by
  refine ⟨K_gauss, K_gauss_pos, fun {δ ε} hδ0 hδ1 hε0 hε1 ↦ ?_⟩
  let qδ : unitInterval := ⟨δ, hδ0.le, hδ1.le⟩; let qε : unitInterval := ⟨ε, hε0.le, hε1⟩
  let μ₀ := diagModelMeasure (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) qδ qε
  obtain ⟨hprob, hX_sg, hX_cov, hξ_sg, hξ_cov, hξ_ind, hd_m, he_m, hd_ind, he_ind,
    hd_b, he_b, hd_mean, he_mean, h_mut⟩ := diagModel_bundle (fun _ : Fin 2 ↦ 1) (fun _ ↦ 1) qδ qε
  have _ : IsProbabilityMeasure μ₀ := hprob
  have hdiag1 : Matrix.diagonal (fun _ : Fin 2 ↦ ((1 : ℝ≥0) : ℝ)) = 1 := by
    ext j k; by_cases hjk : j = k <;> simp [hjk, Matrix.one_apply]
  obtain ⟨_, _, hmem1⟩ := psiOrliczNorm_max_contaminatedCrossMat_le
  have hmem : MemOrliczPsi 1 (fun ω : ModelSpace 2 ↦
      ‖contaminatedCrossMat (WithLp.toLp 2 (ω 2)) (WithLp.toLp 2 (ω 3))
        (WithLp.toLp 2 (ω 0)) (WithLp.toLp 2 (ω 1))‖) μ₀ := by
    simpa only [ciSup_unique] using (hmem1 le_rfl (fun _ ↦ hX_sg) (fun _ ↦ hξ_sg)
      (fun _ ↦ hX_cov.trans hdiag1) (fun _ ↦ hξ_cov.trans hdiag1) (fun _ ↦ hd_m) (fun _ ↦ he_m)
      (fun _ ↦ hd_b) (fun _ ↦ he_b)).1
  have hZ_m : Measurable (fun ω : ModelSpace 2 ↦ ‖contaminatedCrossMat (WithLp.toLp 2 (ω 2))
      (WithLp.toLp 2 (ω 3)) (WithLp.toLp 2 (ω 0)) (WithLp.toLp 2 (ω 1))‖) := by
    let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap).toLinearMap
    have hnorm_m : Measurable (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖M‖) := by
      rw [show (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖M‖) = fun M ↦ ‖L M‖ by
        ext M; rw [Matrix.l2_opNorm_def]; rfl]
      exact (LinearMap.continuous_of_finiteDimensional L).norm.measurable
    have htoLp (r : Fin 4) := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_apply r : Measurable fun m : ModelSpace 2 ↦ m r)
    exact hnorm_m.comp ((continuous_contaminatedCrossMat 2).measurable.comp
      (hd_m.prodMk (he_m.prodMk ((htoLp 0).prodMk (htoLp 1)))))
  exact ⟨ModelSpace 2, inferInstance, μ₀, hprob,
    fun ω ↦ WithLp.toLp 2 (ω 0), fun ω ↦ WithLp.toLp 2 (ω 1),
    fun ω ↦ WithLp.toLp 2 (ω 2), fun ω ↦ WithLp.toLp 2 (ω 3),
    hX_sg, hX_cov.trans hdiag1, hξ_sg, hξ_cov.trans hdiag1, hξ_ind, hd_m, he_m, hd_ind, he_ind,
    hd_b, he_b, hd_mean, he_mean, h_mut, hmem,
    le_psiOrliczNorm_of_lintegral_eq_top zero_lt_one hZ_m.aestronglyMeasurable hmem
      fun _ hc_pos hc_lt ↦ model2_mask_lintegral_eq_top qδ qε hδ0 hδ1 hε0 hc_pos hc_lt⟩

/-- **Counterexample to `\eqref{eq:proof_contaminated_proof3}` (`main.tex:972`)**:
at `p = 1, n = 1, σ_ξ = 1, t = 1`, for every constant `C > 0` there exists `ε' ∈ (0, 1/4)` such
that for independent `B ~ Bern(ε')` and `G ~ N(0, 1)`, the empirical noise deviation
`|(B * G)^2 - ε'|` violates the printed `C * ε' / √|log ε'|` bound with probability exceeding
`exp (-1)`. -/
theorem not_noise_sampleCov_bound_with_inv_sqrt_log :
    ∀ C : ℝ, 0 < C →
      ∃ (ε' : ℝ) (h0 : 0 < ε') (h14 : ε' < 1 / 4),
        let q : unitInterval := ⟨ε', h0.le, by linarith⟩
        let μ : Measure (ℝ × ℝ) := (bernoulliMeasure (1 : ℝ) 0 q).prod (gaussianReal 0 1)
        ¬ (1 - Real.exp (-1) ≤
          μ.real {p : ℝ × ℝ | |(p.1 * p.2) ^ 2 - ε'| ≤ C * (ε' / Real.sqrt |Real.log ε'|)}) := by
  intro C hC
  let ε' : ℝ := Real.exp (-(C ^ 2 + 2))
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hε'0 : 0 < ε' := Real.exp_pos _
  have hε'14 : ε' < 1 / 4 := by
    have h1 : Real.exp (-(C ^ 2 + 2)) < Real.exp (-2) := Real.exp_lt_exp.mpr (by nlinarith)
    have h2 : Real.exp (-2) = ((Real.exp 1) ^ 2)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    have h3 : ((Real.exp 1) ^ 2)⁻¹ < (4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) (by nlinarith)
    linarith
  refine ⟨ε', hε'0, hε'14, fun hle ↦ ?_⟩
  let q : unitInterval := ⟨ε', hε'0.le, by linarith⟩
  let μ : Measure (ℝ × ℝ) := (bernoulliMeasure (1 : ℝ) 0 q).prod (gaussianReal 0 1)
  have hlog : |Real.log ε'| = C ^ 2 + 2 := by
    rw [Real.log_exp, abs_neg, abs_of_pos (by positivity)]
  have hC_lt : C < Real.sqrt |Real.log ε'| := by rw [hlog, Real.lt_sqrt hC.le]; linarith
  have hrhs_lt : C * (ε' / Real.sqrt |Real.log ε'|) < ε' := by
    rw [show C * (ε' / Real.sqrt |Real.log ε'|) = ε' * (C / Real.sqrt |Real.log ε'|) by ring]
    exact mul_lt_of_lt_one_right hε'0 ((div_lt_one (lt_trans hC hC_lt)).mpr hC_lt)
  have hsub : {p : ℝ × ℝ | |(p.1 * p.2) ^ 2 - ε'| ≤ C * (ε' / Real.sqrt |Real.log ε'|)} ⊆
      Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) := by
    intro p hp h0; have hp1 : p.1 = 0 := by simpa using h0
    simp only [Set.mem_ofPred_eq, hp1, zero_mul, zero_pow two_ne_zero, zero_sub, abs_neg,
      abs_of_pos hε'0] at hp; linarith
  have hmeas : μ.real (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ)) = ε' := by
    rw [measureReal_def, MeasureTheory.measurePreserving_fst.measure_preimage
        (measurableSet_singleton 0).compl.nullMeasurableSet,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton 0).compl (by norm_num)
        (by simp), ENNReal.coe_toReal]
    rfl
  have hbd : 1 - Real.exp (-1) ≤ ε' := hle.trans ((measureReal_mono hsub).trans_eq hmeas)
  have hexp_half : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ two_pos he1
  linarith

end AppendixF3Counterexamples

/-! ### Section 4: Headline counterexamples to printed Theorem 4 and Display `(4)` -/

section HeadlineCounterexamples

private def gaussTailProb2 : ℝ := (gaussianReal 0 1).real {z : ℝ | 2 ≤ |z|}

private lemma gaussTailProb2_pos_and_le_one : 0 < gaussTailProb2 ∧ gaussTailProb2 ≤ 1 := by
  refine ⟨?_, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  rw [gaussTailProb2, measureReal_def]; refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  have hsub : Set.Icc (2 : ℝ) 3 ⊆ {z : ℝ | 2 ≤ |z|} := fun z hz ↦ hz.1.trans (le_abs_self z)
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 2)
  have hvol : ∫⁻ _ in Set.Icc (2 : ℝ) 3, ENNReal.ofReal c ∂volume = ENNReal.ofReal c := by
    rw [setLIntegral_const, Real.volume_Icc, show (3 : ℝ) - 2 = 1 by norm_num,
      ENNReal.ofReal_one, mul_one]
  refine lt_of_lt_of_le (by rw [hvol]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (setLIntegral_mono' measurableSet_Icc fun z hz ↦ ?_)
  rw [gaussianPDF_def]; refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hz.1, hz.2])) (by positivity)

private lemma log_le_two_mul_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [← Real.log_rpow hsq, Real.rpow_two, Real.sq_sqrt hu.le]
  linarith [Real.log_le_sub_one_of_pos hsq]

private lemma exp_two_lt_sixty_four : Real.exp 2 < 64 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    rw [← Real.exp_neg, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at h; linarith
  have he1_le4 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2)]
  rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_pos 1]

private def halfUI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma sample2_hit_prob_and_est_ge {p : ℕ} (hp : 1 ≤ p) (vX : Fin p → ℝ≥0)
    {σ_ξ : ℝ} (hσ : 0 < σ_ξ) (qε : unitInterval) :
    let vξ : Fin p → ℝ≥0 := fun _ ↦ ⟨σ_ξ ^ 2, sq_nonneg σ_ξ⟩
    let μ := sampleDiagModelMeasure 2 vX vξ halfUI qε
    let j₀ : Fin p := ⟨0, hp⟩
    let E_hit : Set (Fin 2 → ModelSpace p) :=
      {ω | ω 0 2 j₀ = 0 ∧ ω 0 3 j₀ = 1 ∧ 2 * σ_ξ ≤ |ω 0 1 j₀|}
    MeasurableSet E_hit ∧
      μ.real E_hit = (1 / 2 : ℝ) * (qε : ℝ) * gaussTailProb2 ∧
      ∀ ω ∈ E_hit, ∀ (S : Matrix (Fin p) (Fin p) ℝ), S j₀ j₀ ≤ 4 * σ_ξ ^ 2 →
        4 * σ_ξ ^ 2 - S j₀ j₀ ≤
          ‖mcarCovEst (1 / 2) (fun i : Fin 2 ↦
            contaminatedObs (WithLp.toLp 2 (ω i 2)) (WithLp.toLp 2 (ω i 3))
              (WithLp.toLp 2 (ω i 0)) (WithLp.toLp 2 (ω i 1))) - S‖ := by
  intro vξ μ j₀ E_hit
  have hm1 : MeasurableSet {x : ℝ | 2 * σ_ξ ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hm_ev (r : Fin 4) : Measurable (fun m : ModelSpace p ↦ m r j₀) :=
    (measurable_pi_apply j₀).comp (measurable_pi_apply r)
  have hE0_m : MeasurableSet {m : ModelSpace p |
      m 2 j₀ = 0 ∧ m 3 j₀ = 1 ∧ 2 * σ_ξ ≤ |m 1 j₀|} :=
    (measurableSet_eq_fun (hm_ev 2) measurable_const).inter <|
    (measurableSet_eq_fun (hm_ev 3) measurable_const).inter <|
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hm_ev 1) : Measurable fun m : ModelSpace p ↦ |m 1 j₀|)
  have hE_m : MeasurableSet E_hit := hE0_m.preimage (measurable_pi_apply 0)
  refine ⟨hE_m, ?_, fun ω hω S hS_le ↦ ?_⟩
  · have hprob0 := (diagModel_bundle vX vξ halfUI qε).1
    have _ : IsProbabilityMeasure (diagModelMeasure vX vξ halfUI qε) := hprob0
    have hmp0 : MeasurePreserving (fun ω : Fin 2 → ModelSpace p ↦ ω 0) μ
        (diagModelMeasure vX vξ halfUI qε) := by
      dsimp only [μ]; unfold sampleDiagModelMeasure
      exact measurePreserving_eval (fun _ : Fin 2 ↦ diagModelMeasure vX vξ halfUI qε) 0
    rw [show E_hit = (fun ω : Fin 2 → ModelSpace p ↦ ω 0) ⁻¹'
        {m : ModelSpace p | m 2 j₀ = 0 ∧ m 3 j₀ = 1 ∧ 2 * σ_ξ ≤ |m 1 j₀|} from rfl,
      measureReal_def, hmp0.measure_preimage hE0_m.nullMeasurableSet]
    unfold diagModelMeasure
    let ν := diagModelFactors vX vξ halfUI qε
    have _ : ∀ k : Fin 4, IsProbabilityMeasure (ν k) := isProb_diagModelFactors vX vξ halfUI qε
    let F : Fin 4 → Set (Fin p → ℝ) := fun i ↦
      if i = 0 then Set.univ
      else if i = 1 then (fun v : Fin p → ℝ ↦ v j₀) ⁻¹' {x | 2 * σ_ξ ≤ |x|}
      else if i = 2 then (fun v : Fin p → ℝ ↦ v j₀) ⁻¹' {0}
      else (fun v : Fin p → ℝ ↦ v j₀) ⁻¹' {1}
    rw [show {m : ModelSpace p | m 2 j₀ = 0 ∧ m 3 j₀ = 1 ∧ 2 * σ_ξ ≤ |m 1 j₀|} =
        Set.univ.pi F by
        ext m; constructor
        · rintro ⟨h2, h3, h1⟩ i _; fin_cases i <;> simp [F, h1, h2, h3]
        · intro h; exact ⟨by simpa [F] using h 2 ⟨⟩, by simpa [F] using h 3 ⟨⟩,
            by simpa [F] using h 1 ⟨⟩⟩,
      Measure.pi_pi, Fin.prod_univ_four]
    simp only [F, ↓reduceIte, Fin.isValue, Fin.reduceEq, measure_univ, one_mul]
    have hg_scale : (gaussianReal 0 ⟨σ_ξ ^ 2, sq_nonneg σ_ξ⟩) {x : ℝ | 2 * σ_ξ ≤ |x|} =
        (gaussianReal 0 1) {z : ℝ | 2 ≤ |z|} := by
      have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ σ_ξ * z) =
          gaussianReal 0 ⟨σ_ξ ^ 2, sq_nonneg σ_ξ⟩ := by
        have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) σ_ξ
        rwa [mul_zero, mul_one] at h
      rw [← hmap, Measure.map_apply (measurable_const_mul σ_ξ) hm1]
      congr 1; ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hσ]
      exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hσ, fun h ↦ by nlinarith⟩
    have hm_1 : ν 1 ((fun v : Fin p → ℝ ↦ v j₀) ⁻¹' {x | 2 * σ_ξ ≤ |x|}) =
        (gaussianReal 0 1) {z : ℝ | 2 ≤ |z|} := by
      change (Measure.pi fun j : Fin p ↦ gaussianReal 0 (vξ j)) _ = _
      rw [(measurePreserving_eval (fun j : Fin p ↦ gaussianReal 0 (vξ j)) j₀).measure_preimage
        hm1.nullMeasurableSet]; exact hg_scale
    have hm_2 : ν 2 ((fun v : Fin p → ℝ ↦ v j₀) ⁻¹' {0}) = ENNReal.ofReal (1 / 2) := by
      change (Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 halfUI) _ = _
      rw [(measurePreserving_eval (fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 halfUI)
          j₀).measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
        bernoulliMeasure_apply_of_notMem_of_mem halfUI (measurableSet_singleton 0)
          (by norm_num) rfl, ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
      congr 1; ext; dsimp [halfUI, unitInterval.symm]; norm_num
    have hm_3 : ν 3 ((fun v : Fin p → ℝ ↦ v j₀) ⁻¹' {1}) = ENNReal.ofReal (qε : ℝ) := by
      change (Measure.pi fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 qε) _ = _
      rw [(measurePreserving_eval (fun _ : Fin p ↦ bernoulliMeasure (1 : ℝ) 0 qε)
          j₀).measure_preimage (measurableSet_singleton 1).nullMeasurableSet,
        bernoulliMeasure_apply_of_mem_of_notMem qε (measurableSet_singleton 1) rfl (by norm_num),
        ENNReal.ofReal_eq_coe_nnreal qε.2.1]; rfl
    rw [hm_1, hm_2, hm_3, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal qε.2.1]
    dsimp only [gaussTailProb2, measureReal_def]; ring
  · set Y : Fin 2 → EuclideanSpace ℝ (Fin p) := fun i ↦
      contaminatedObs (WithLp.toLp 2 (ω i 2)) (WithLp.toLp 2 (ω i 3))
        (WithLp.toLp 2 (ω i 0)) (WithLp.toLp 2 (ω i 1))
    have hY0 : Y 0 j₀ = ω 0 1 j₀ := by simp [Y, contaminatedObs_apply, hω.1, hω.2.1]
    have hY0_sq : 4 * σ_ξ ^ 2 ≤ (Y 0 j₀) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hω.2.2 2
      rw [sq_abs] at hsq; rw [hY0]; linarith
    have hest_jj : 4 * σ_ξ ^ 2 ≤ mcarCovEst (1 / 2) Y j₀ j₀ := by
      simp only [mcarCovEst_def, mcarDebias_apply, ↓reduceIte, sampleCov_def, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, Matrix.add_apply, outerProd_apply, Nat.cast_ofNat]
      linarith [sq_nonneg (Y 1 j₀), hY0_sq,
        show (1 / 2 : ℝ)⁻¹ * (2⁻¹ * (Y 0 j₀ * Y 0 j₀ + Y 1 j₀ * Y 1 j₀)) =
          (Y 0 j₀) ^ 2 + (Y 1 j₀) ^ 2 by ring]
    have hnorm := Matrix.norm_apply_le_l2_opNorm (mcarCovEst (1 / 2) Y - S) j₀ j₀
    rw [Matrix.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hnorm
    linarith

/-- **Headline counterexample to literal printed Theorem 4 (`\label{th:upper_contaminated}`,
`main.tex:280-296`)**: there is a uniform sub-Gaussian parameter `K > 0` such that for every
constant `C > 0`, in dimension `p = 2` with sample size `n = 2`, observation rate `δ = 1 / 2`,
and outlier standard deviation `σ_ξ = 1`, there exist `ε ∈ (0, 1)`, `t > 0`, a positive-definite
covariance `S` (`effectiveRank S = 2`), and a genuine i.i.d. Gaussian/Bernoulli model violating
the literal printed Theorem 4 high-probability inequality. -/
theorem not_contaminated_covEst_upper_bound_printed :
    ∃ K : ℝ, 0 < K ∧
      ∀ C : ℝ, 0 < C →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (X ξ d e : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
          (S : Matrix (Fin 2) (Fin 2) ℝ) (ε t : ℝ),
          let δ : ℝ := 1 / 2
          let σ_ξ : ℝ := 1
          let D : ℝ := Real.sqrt (
            ((1 - δ) / δ ^ 2) * ε * ((2 : ℝ) - 2) * σ_ξ ^ 2 * (2 * ‖S‖ + σ_ξ ^ 2) +
              ((1 - δ) / δ ^ 3) * ε * σ_ξ ^ 4 * (|S.trace - δ * ((2 : ℝ) - 2)| + ‖S‖))
          0 < ε ∧ ε < 1 ∧ 0 < t ∧ S.PosDef ∧ effectiveRank S = 2 ∧
          iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ ∧
          (∀ i, IsSubgaussianCovVec (X i) μ K) ∧
          (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) ∧
          (∀ i, IsSubgaussianCovVec (ξ i) μ K) ∧
          (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = σ_ξ ^ 2 • 1) ∧
          (∀ i, iIndepFun (fun j ω ↦ ξ i ω j) μ) ∧
          (∀ i, Measurable (d i)) ∧ (∀ i, Measurable (e i)) ∧
          (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) ∧
          (∀ i, iIndepFun (fun j ω ↦ e i ω j) μ) ∧
          (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) ∧
          (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) ∧
          (∀ i j, ∫ ω, d i ω j ∂μ = δ) ∧
          (∀ i j, ∫ ω, e i ω j ∂μ = ε) ∧
          (∀ i, iIndepFun ![X i, ξ i, d i, e i] μ) ∧
          ¬ (1 - Real.exp (-t) ≤
            μ.real {ω |
              ‖mcarCovEst δ (fun i ↦ contaminatedObs (d i ω) (e i ω) (X i ω) (ξ i ω)) - S‖ ≤
                C * (‖S‖ * max (max (Real.sqrt (effectiveRank S *
                                      Real.log (effectiveRank S) / (δ ^ 2 * (2 : ℝ))))
                                   (Real.sqrt (t / (δ ^ 2 * (2 : ℝ)))))
                              (effectiveRank S * (t + Real.log (effectiveRank S)) /
                                (δ ^ 2 * (2 : ℝ)) * Real.log (2 : ℝ)) +
                    ε * (1 - δ) * σ_ξ ^ 2 / δ +
                    ((1 - δ) * ε / (δ ^ 2 * Real.sqrt |Real.log ((1 - δ) * ε)|)) * σ_ξ ^ 2 *
                      max (max (Real.sqrt ((2 : ℝ) / (2 : ℝ))) ((2 : ℝ) / (2 : ℝ)))
                          (max (Real.sqrt (t / (2 : ℝ))) (t / (2 : ℝ))) +
                    D * Real.sqrt ((t + Real.log (2 : ℝ)) / (2 : ℝ)) +
                    Real.sqrt (δ * (1 - δ) * ε * σ_ξ ^ 2 * (2 : ℝ)) * Real.sqrt S.trace *
                      Real.log (2 : ℝ) * ((t + Real.log (2 : ℝ)) / (2 : ℝ)))}) := by
  refine ⟨K_gauss, K_gauss_pos, fun C hC ↦ ?_⟩
  obtain ⟨hp2_pos, hp2_le1⟩ := gaussTailProb2_pos_and_le_one
  obtain ⟨ε, hε_def⟩ : ∃ x : ℝ, x = min (Real.exp (-4)) (gaussTailProb2 / (64 * C + 4) ^ 2) :=
    ⟨_, rfl⟩
  have hε_pos : 0 < ε := hε_def ▸ lt_min (Real.exp_pos _) (by positivity)
  have hε_le1 : ε ≤ Real.exp (-4) := hε_def ▸ min_le_left _ _
  have hε_le2 : ε ≤ gaussTailProb2 / (64 * C + 4) ^ 2 := hε_def ▸ min_le_right _ _
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_m4 : Real.exp (-4) < 1 / 16 := by
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith only [he1]
    have he4 : (16 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by ring, Real.exp_add]; nlinarith only [he2]
    rw [Real.exp_neg]; exact (inv_strictAnti₀ (by norm_num) he4).trans_eq (by norm_num)
  have hε_lt_16 : ε < 1 / 16 := hε_le1.trans_lt hexp_m4
  have hε_lt1 : ε < 1 := by linarith only [hε_lt_16]
  obtain ⟨t, ht_def⟩ : ∃ x : ℝ, x = Real.log (4 / (gaussTailProb2 * ε)) := ⟨_, rfl⟩
  have hu_gt : 64 < 4 / (gaussTailProb2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hp2_le1 hε_pos.le, hε_lt_16]
  have ht_gt2 : 2 < t :=
    ht_def ▸ (Real.lt_log_iff_exp_lt (by positivity)).mpr (exp_two_lt_sixty_four.trans hu_gt)
  have ht_pos : 0 < t := by linarith only [ht_gt2]
  let vX : Fin 2 → ℝ≥0 := fun _ ↦ ⟨ε, hε_pos.le⟩
  let vξ : Fin 2 → ℝ≥0 := fun _ ↦ ⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩
  let qε : unitInterval := ⟨ε, hε_pos.le, hε_lt1.le⟩
  obtain ⟨hprob, hsample, hX_sg, hX_cov, hξ_sg, hξ_cov, hξ_ind, hd_m, he_m,
    hd_ind, he_ind, hd_b, he_b, hd_mean, he_mean, h_mut⟩ :=
    sampleDiagModel_bundle 2 vX vξ halfUI qε
  have _ : IsProbabilityMeasure (sampleDiagModelMeasure 2 vX vξ halfUI qε) := hprob
  obtain ⟨S, hS_def⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M = ε • 1 := ⟨_, rfl⟩
  have hS_diag : Matrix.diagonal (fun _ : Fin 2 ↦ ((⟨ε, hε_pos.le⟩ : ℝ≥0) : ℝ)) = S := by
    ext j k; by_cases hjk : j = k <;> simp [hS_def, hjk]
  have hξ_diag : Matrix.diagonal (fun j : Fin 2 ↦ (vξ j : ℝ)) = (1 : ℝ) ^ 2 • 1 := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [vξ]; rfl
    · simp [vξ, hjk]
  have hS_pd : S.PosDef := by rw [← hS_diag]; exact posDef_diagonal_of_pos fun _ ↦ hε_pos
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
    le_antisymm (Matrix.l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ))
      (by simpa only [Matrix.one_apply_eq, norm_one] using
        Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
  have hSnorm : ‖S‖ = ε := by rw [hS_def, norm_smul, Real.norm_of_nonneg hε_pos.le, hnorm1, mul_one]
  have hStr : S.trace = 2 * ε := by simp [hS_def, Matrix.trace]
  have hS00 : S ⟨0, by decide⟩ ⟨0, by decide⟩ = ε := by simp [hS_def]
  have herS : effectiveRank S = 2 := by
    rw [effectiveRank_def, Matrix.intrinsicDim_def, hStr, hSnorm]
    exact mul_div_cancel_right₀ 2 hε_pos.ne'
  obtain ⟨hE_m, hE_prob, hE_est⟩ :=
    sample2_hit_prob_and_est_ge (by decide : 1 ≤ 2) vX zero_lt_one qε
  have hlog2_lt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr he1
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hεt_le : ε * t ≤ 4 * Real.sqrt (ε / gaussTailProb2) := by
    have h1 : ε * t ≤ ε * (2 * Real.sqrt (4 / (gaussTailProb2 * ε))) :=
      ht_def ▸ mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt (by positivity)) hε_pos.le
    calc ε * t ≤ ε * (2 * Real.sqrt (4 / (gaussTailProb2 * ε))) := h1
      _ = 4 * Real.sqrt (ε ^ 2 * (1 / (gaussTailProb2 * ε))) := by
          rw [show 4 / (gaussTailProb2 * ε) = 4 * (1 / (gaussTailProb2 * ε)) by ring,
            Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
            show ε * (2 * (2 * Real.sqrt (1 / (gaussTailProb2 * ε)))) =
              4 * (Real.sqrt (ε ^ 2) * Real.sqrt (1 / (gaussTailProb2 * ε))) by
              rw [Real.sqrt_sq hε_pos.le]; ring,
            ← Real.sqrt_mul (sq_nonneg ε)]
      _ = 4 * Real.sqrt (ε / gaussTailProb2) := by
          congr 2; rw [show ε ^ 2 * (1 / (gaussTailProb2 * ε)) = (ε * ε) / (gaussTailProb2 * ε) by
            ring]; exact mul_div_mul_right ε gaussTailProb2 hε_pos.ne'
  have hsqrt_small : Real.sqrt (ε / gaussTailProb2) ≤ 1 / (64 * C + 4) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hp2_pos (by positivity), one_mul]
    exact (le_div_iff₀ (by positivity)).mp hε_le2
  have hεt_small : ε * t ≤ 4 / (64 * C + 4) :=
    hεt_le.trans ((mul_le_mul_of_nonneg_left hsqrt_small (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
      (by ring))
  have hlog_eps : 1 ≤ Real.sqrt |Real.log ((1 - (1 / 2 : ℝ)) * ε)| := by
    rw [Real.le_sqrt zero_le_one (abs_nonneg _), one_pow]
    have hle : (1 - (1 / 2 : ℝ)) * ε ≤ Real.exp (-4) := by linarith only [hε_le1, hε_pos]
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_exp] at hlog; rw [abs_of_neg (by linarith only [hlog])]; linarith only [hlog]
  have hT1 : ‖S‖ * max (max (Real.sqrt (effectiveRank S *
        Real.log (effectiveRank S) / ((1 / 2 : ℝ) ^ 2 * 2)))
        (Real.sqrt (t / ((1 / 2 : ℝ) ^ 2 * 2))))
        (effectiveRank S * (t + Real.log (effectiveRank S)) /
          ((1 / 2 : ℝ) ^ 2 * 2) * Real.log 2) ≤ 8 * (ε * t) := by
    rw [hSnorm, herS, show 2 * Real.log 2 / ((1 / 2 : ℝ) ^ 2 * 2) = 4 * Real.log 2 by ring,
      show t / ((1 / 2 : ℝ) ^ 2 * 2) = 2 * t by ring,
      show 2 * (t + Real.log 2) / ((1 / 2 : ℝ) ^ 2 * 2) = 4 * (t + Real.log 2) by ring]
    have hm1 : Real.sqrt (4 * Real.log 2) ≤ 8 * t := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hlog2_lt1, ht_gt2]
    have hm2 : Real.sqrt (2 * t) ≤ 8 * t := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ht_gt2]
    have hm3 : 4 * (t + Real.log 2) * Real.log 2 ≤ 8 * t := by
      nlinarith only [ht_gt2, hlog2_lt1, hlog2_nn]
    exact (mul_le_mul_of_nonneg_left (max_le (max_le hm1 hm2) hm3) hε_pos.le).trans_eq (by ring)
  have hT2 : ε * (1 - (1 / 2 : ℝ)) * 1 ^ 2 / (1 / 2 : ℝ) ≤ ε * t := by
    rw [show ε * (1 - (1 / 2 : ℝ)) * 1 ^ 2 / (1 / 2 : ℝ) = ε by ring]
    exact le_mul_of_one_le_right hε_pos.le (by linarith only [ht_gt2])
  have hT3 : (((1 - (1 / 2 : ℝ)) * ε) /
        ((1 / 2 : ℝ) ^ 2 * Real.sqrt |Real.log ((1 - (1 / 2 : ℝ)) * ε)|)) * 1 ^ 2 *
        max (max (Real.sqrt ((2 : ℝ) / 2)) ((2 : ℝ) / 2))
            (max (Real.sqrt (t / 2)) (t / 2)) ≤ ε * t := by
    have hcoef : ((1 - (1 / 2 : ℝ)) * ε) /
        ((1 / 2 : ℝ) ^ 2 * Real.sqrt |Real.log ((1 - (1 / 2 : ℝ)) * ε)|) ≤ 2 * ε := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hlog_eps hε_pos.le]
    have hmx : max (max (Real.sqrt ((2 : ℝ) / 2)) ((2 : ℝ) / 2))
        (max (Real.sqrt (t / 2)) (t / 2)) ≤ t / 2 := by
      refine max_le (max_le ?_ (by linarith only [ht_gt2])) (max_le ?_ le_rfl)
      · rw [div_self two_ne_zero, Real.sqrt_one]; linarith only [ht_gt2]
      · rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ht_gt2]
    have hmx_nn : 0 ≤ max (max (Real.sqrt ((2 : ℝ) / 2)) ((2 : ℝ) / 2))
        (max (Real.sqrt (t / 2)) (t / 2)) :=
      (Real.sqrt_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc _ ≤ (2 * ε) * (t / 2) := by
          rw [one_pow, mul_one]; exact mul_le_mul hcoef hmx hmx_nn (by positivity)
      _ = ε * t := by ring
  have hT4 : Real.sqrt (
        ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2) * ε * ((2 : ℝ) - 2) * 1 ^ 2 * (2 * ‖S‖ + 1 ^ 2) +
          ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 3) * ε * 1 ^ 4 *
            (|S.trace - (1 / 2 : ℝ) * ((2 : ℝ) - 2)| + ‖S‖)) *
        Real.sqrt ((t + Real.log 2) / 2) ≤ 4 * (ε * t) := by
    have hrad : ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2) * ε * ((2 : ℝ) - 2) * 1 ^ 2 *
          (2 * ‖S‖ + 1 ^ 2) + ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 3) * ε * 1 ^ 4 *
          (|S.trace - (1 / 2 : ℝ) * ((2 : ℝ) - 2)| + ‖S‖) = 12 * ε ^ 2 := by
      simp only [hSnorm, hStr, sub_self, mul_zero, zero_mul, sub_zero,
        abs_of_pos (by positivity : 0 < 2 * ε)]; ring
    rw [hrad]
    have hD_le : Real.sqrt (12 * ε ^ 2) ≤ 4 * ε := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hε_pos]
    have hsq_t : Real.sqrt ((t + Real.log 2) / 2) ≤ t := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [ht_gt2, hlog2_lt1]
    exact (mul_le_mul hD_le hsq_t (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hT5 : Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * ε * 1 ^ 2 * 2) * Real.sqrt S.trace *
        Real.log 2 * ((t + Real.log 2) / 2) ≤ 2 * (ε * t) := by
    rw [hStr, ← Real.sqrt_mul (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 - 1 / 2) * ε * 1 ^ 2 * 2),
      show (1 / 2 : ℝ) * (1 - 1 / 2) * ε * 1 ^ 2 * 2 * (2 * ε) = ε ^ 2 by ring,
      Real.sqrt_sq hε_pos.le]
    have h1 : Real.log 2 * ((t + Real.log 2) / 2) ≤ 1 * (2 * t) :=
      mul_le_mul hlog2_lt1.le (by linarith only [ht_gt2, hlog2_lt1]) (by positivity) zero_le_one
    linarith only [mul_le_mul_of_nonneg_left h1 hε_pos.le,
      show ε * (Real.log 2 * ((t + Real.log 2) / 2)) =
        ε * Real.log 2 * ((t + Real.log 2) / 2) by ring,
      show ε * (1 * (2 * t)) = 2 * (ε * t) by ring]
  have hdiv_lt : 16 * (ε * t) < (4 * (1 : ℝ) ^ 2 - ε) / C := by
    refine (mul_le_mul_of_nonneg_left hεt_small (by norm_num)).trans_lt ?_
    rw [lt_div_iff₀ hC, show 16 * (4 / (64 * C + 4)) * C = (64 * C) / (64 * C + 4) by ring,
      div_lt_iff₀ (by positivity)]
    have h3 : 3 * (64 * C + 4) ≤ (4 * (1 : ℝ) ^ 2 - ε) * (64 * C + 4) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_lt1]) (by positivity)
    linarith only [h3, hC]
  have hexp_eq : Real.exp (-t) = gaussTailProb2 * ε / 4 := by
    rw [ht_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hpos_ep : 0 < ε * gaussTailProb2 := mul_pos hε_pos hp2_pos
  refine ⟨Fin 2 → ModelSpace 2, inferInstance, sampleDiagModelMeasure 2 vX vξ halfUI qε,
    hprob, fun i ω ↦ WithLp.toLp 2 (ω i 0), fun i ω ↦ WithLp.toLp 2 (ω i 1),
    fun i ω ↦ WithLp.toLp 2 (ω i 2), fun i ω ↦ WithLp.toLp 2 (ω i 3),
    S, ε, t, hε_pos, hε_lt1, ht_pos, hS_pd, herS,
    hsample, hX_sg, fun i ↦ (hX_cov i).trans hS_diag, hξ_sg, fun i ↦ (hξ_cov i).trans hξ_diag,
    hξ_ind, hd_m, he_m, hd_ind, he_ind, hd_b, he_b, hd_mean, he_mean, h_mut, fun hgood ↦ ?_⟩
  have hprob_ub : 1 - Real.exp (-t) ≤ 1 - (1 / 2 : ℝ) * ε * gaussTailProb2 := by
    refine (hgood.trans (measureReal_mono ?_ (measure_ne_top _ _))).trans_eq
      (by rw [probReal_compl_eq_one_sub hE_m, hE_prob])
    intro ω hω hhit; simp only [Set.mem_ofPred_eq] at hω
    have hlow := hE_est ω hhit S (by rw [hS00]; linarith only [hε_lt1])
    rw [hS00] at hlow
    have hX_lb := (div_le_iff₀ hC).mpr ((hlow.trans hω).trans_eq (mul_comm C _))
    linarith only [hX_lb, hT1, hT2, hT3, hT4, hT5, hdiv_lt]
  linarith only [hprob_ub, hexp_eq, hpos_ep,
    show gaussTailProb2 * ε / 4 = (1 / 4) * (ε * gaussTailProb2) by ring,
    show (1 / 2 : ℝ) * ε * gaussTailProb2 = (1 / 2) * (ε * gaussTailProb2) by ring]

/-- **Headline counterexample to literal printed Display `\eqref{eq:corcontaminated}`
(`main.tex:300-307`)**: there is a uniform sub-Gaussian parameter `K > 0` such that for every
constant `C > 0`, in dimension `p = 4` with sample size `n = 2` and `δ = 1 / 2`, there exist
`ε ∈ (0, 1)`, `σ_ξ > 0`, `t > 0`, `S = (1 / 4) • 1` (`S.PosDef`, `effectiveRank S = 4`), and a
genuine i.i.d. Gaussian/Bernoulli model satisfying **all four** printed regime conditions
(`(1 - δ) * ε * (4 * σ_ξ ^ 2) ≤ δ * S.trace`, `ε * σ_ξ ^ 2 ≤ δ * ‖S‖`, `S.trace ≤ δ * (4 - 2)`,
`‖S‖ ≤ σ_ξ ^ 2`) while violating the literal printed high-probability bound of
`\eqref{eq:corcontaminated}`. -/
theorem not_contaminated_filtered_upper_bound_printed :
    ∃ K : ℝ, 0 < K ∧
      ∀ C : ℝ, 0 < C →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (X ξ d e : Fin 2 → Ω → EuclideanSpace ℝ (Fin 4))
          (S : Matrix (Fin 4) (Fin 4) ℝ) (ε σ_ξ t : ℝ),
          let δ : ℝ := 1 / 2
          0 < ε ∧ ε < 1 ∧ 0 < σ_ξ ∧ 0 < t ∧ S.PosDef ∧ effectiveRank S = 4 ∧
          (1 - δ) * ε * ((4 : ℝ) * σ_ξ ^ 2) ≤ δ * S.trace ∧
          ε * σ_ξ ^ 2 ≤ δ * ‖S‖ ∧
          S.trace ≤ δ * ((4 : ℝ) - 2) ∧
          ‖S‖ ≤ σ_ξ ^ 2 ∧
          iIndepFun (fun i ω ↦ (X i ω, ξ i ω, d i ω, e i ω)) μ ∧
          (∀ i, IsSubgaussianCovVec (X i) μ K) ∧
          (∀ i, TauCeti.covMatrix (μ.map (X i)) = S) ∧
          (∀ i, IsSubgaussianCovVec (ξ i) μ K) ∧
          (∀ i, TauCeti.covMatrix (μ.map (ξ i)) = σ_ξ ^ 2 • 1) ∧
          (∀ i, iIndepFun (fun j ω ↦ ξ i ω j) μ) ∧
          (∀ i, Measurable (d i)) ∧ (∀ i, Measurable (e i)) ∧
          (∀ i, iIndepFun (fun j ω ↦ d i ω j) μ) ∧
          (∀ i, iIndepFun (fun j ω ↦ e i ω j) μ) ∧
          (∀ i j, ∀ᵐ ω ∂μ, d i ω j = 0 ∨ d i ω j = 1) ∧
          (∀ i j, ∀ᵐ ω ∂μ, e i ω j = 0 ∨ e i ω j = 1) ∧
          (∀ i j, ∫ ω, d i ω j ∂μ = δ) ∧
          (∀ i j, ∫ ω, e i ω j ∂μ = ε) ∧
          (∀ i, iIndepFun ![X i, ξ i, d i, e i] μ) ∧
          ¬ (1 - Real.exp (-t) ≤
            μ.real {ω |
              ‖mcarCovEst δ (fun i ↦ contaminatedObs (d i ω) (e i ω) (X i ω) (ξ i ω)) - S‖ ≤
                C * (‖S‖ * max (max (Real.sqrt (effectiveRank S *
                                      Real.log (effectiveRank S) / (δ ^ 2 * (2 : ℝ))))
                                   (Real.sqrt (t / (δ ^ 2 * (2 : ℝ)))))
                              (effectiveRank S * (t + Real.log (effectiveRank S)) /
                                (δ ^ 2 * (2 : ℝ)) * Real.log (2 : ℝ)) +
                    ε * (1 - δ) * σ_ξ ^ 2 / δ +
                    (1 / δ) * Real.sqrt ((1 - δ) * S.trace) *
                      Real.sqrt ((t + Real.log (4 : ℝ)) / (2 : ℝ)) *
                      (Real.sqrt (δ * σ_ξ ^ 2) +
                        Real.sqrt S.trace * Real.log (2 : ℝ) *
                          Real.sqrt ((t + Real.log (4 : ℝ)) / (2 : ℝ))))}) := by
  refine ⟨K_gauss, K_gauss_pos, fun C hC ↦ ?_⟩
  obtain ⟨hp2_pos, hp2_le1⟩ := gaussTailProb2_pos_and_le_one
  set A : ℝ := 2 * Real.sqrt (32 / gaussTailProb2) + 2
  have hA_gt2 : 2 < A := by
    have : 0 < 2 * Real.sqrt (32 / gaussTailProb2) := by positivity
    dsimp only [A]; linarith
  set M : ℝ := max 2 ((6 * C * A + 2) ^ 2)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  set ε : ℝ := 1 / (8 * M ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  set t : ℝ := Real.log (32 * M ^ 2 / gaussTailProb2)
  have hu_gt : 128 ≤ 32 * M ^ 2 / gaussTailProb2 := by
    rw [le_div_iff₀ hp2_pos]; nlinarith
  have ht_gt2 : 2 < t := by
    have h4 : Real.exp 2 < 128 := exp_two_lt_sixty_four.trans (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (h4.trans_le hu_gt)
  have ht_pos : 0 < t := by linarith
  let vX : Fin 4 → ℝ≥0 := fun _ ↦ (1 / 4 : ℝ≥0)
  let vξ : Fin 4 → ℝ≥0 := fun _ ↦ ⟨M ^ 2, sq_nonneg M⟩
  let qε : unitInterval := ⟨ε, hε_pos.le, hε_lt1.le⟩
  obtain ⟨hprob, hsample, hX_sg, hX_cov, hξ_sg, hξ_cov, hξ_ind, hd_m, he_m,
    hd_ind, he_ind, hd_b, he_b, hd_mean, he_mean, h_mut⟩ :=
    sampleDiagModel_bundle 2 vX vξ halfUI qε
  have _ : IsProbabilityMeasure (sampleDiagModelMeasure 2 vX vξ halfUI qε) := hprob
  set S : Matrix (Fin 4) (Fin 4) ℝ := (1 / 4 : ℝ) • 1
  have hS_diag : Matrix.diagonal (fun j : Fin 4 ↦ (vX j : ℝ)) = S := by
    ext j k; by_cases hjk : j = k <;> simp [S, vX, hjk]
  have hξ_diag : Matrix.diagonal (fun j : Fin 4 ↦ (vξ j : ℝ)) = M ^ 2 • 1 := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [vξ]; rfl
    · simp [vξ, hjk]
  have hS_pd : S.PosDef := by
    rw [← hS_diag]; exact posDef_diagonal_of_pos fun _ ↦ by norm_num [vX]
  have hnorm1 : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 :=
    le_antisymm (Matrix.l2_opNorm_one_le (n := Fin 4) (𝕜 := ℝ))
      (by simpa only [Matrix.one_apply_eq, norm_one] using
        Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0)
  have hSnorm : ‖S‖ = 1 / 4 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnorm1, mul_one]
  have hStr : S.trace = 1 := by simp [S, Matrix.trace]
  have herS : effectiveRank S = 4 := by
    rw [effectiveRank_def, Matrix.intrinsicDim_def, hStr, hSnorm]; norm_num
  have hεM : ε * (8 * M ^ 2) = 1 := div_mul_cancel₀ 1 (by positivity)
  have hMsq : 4 ≤ M ^ 2 :=
    (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ zero_le_two hM_ge2 2)
  obtain ⟨hE_m, hE_prob, hE_est⟩ := sample2_hit_prob_and_est_ge (by decide : 1 ≤ 4) vX hM_pos qε
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2_lt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr he1
  have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have ht_le : t + Real.log 4 ≤ A * M := by
    have h1 : t ≤ 2 * Real.sqrt (32 * M ^ 2 / gaussTailProb2) :=
      log_le_two_mul_sqrt (by positivity)
    rw [show 32 * M ^ 2 / gaussTailProb2 = (32 / gaussTailProb2) * M ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hM_pos.le] at h1
    have hrewA : 2 * (Real.sqrt (32 / gaussTailProb2) * M) + 2 * M = A * M := by dsimp [A]; ring
    linarith [h1, hrewA, hlog4_eq, hlog2_lt1, hM_ge2]
  have hsqM_ge1 : 1 ≤ Real.sqrt M := by rw [Real.le_sqrt zero_le_one hM_pos.le]; linarith
  have hsqM_le_M : Real.sqrt M ≤ M := by rw [Real.sqrt_le_left hM_pos.le]; nlinarith
  have hsqA_le_A : Real.sqrt A ≤ A := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hAM_pos : 0 < A * M := by positivity
  have hAM_ge4 : 4 ≤ A * M := by nlinarith
  have hAM_sq : A * M ≤ A * M * Real.sqrt M := le_mul_of_one_le_right hAM_pos.le hsqM_ge1
  have hT1 : ‖S‖ * max (max (Real.sqrt (effectiveRank S *
        Real.log (effectiveRank S) / ((1 / 2 : ℝ) ^ 2 * 2)))
        (Real.sqrt (t / ((1 / 2 : ℝ) ^ 2 * 2))))
        (effectiveRank S * (t + Real.log (effectiveRank S)) /
          ((1 / 2 : ℝ) ^ 2 * 2) * Real.log 2) ≤ 2 * A * M * Real.sqrt M := by
    rw [hSnorm, herS, show (4 : ℝ) * Real.log 4 / ((1 / 2 : ℝ) ^ 2 * 2) = 8 * Real.log 4 by ring,
      show t / ((1 / 2 : ℝ) ^ 2 * 2) = 2 * t by ring,
      show (4 : ℝ) * (t + Real.log 4) / ((1 / 2 : ℝ) ^ 2 * 2) = 8 * (t + Real.log 4) by ring]
    have hm1 : Real.sqrt (8 * Real.log 4) ≤ 8 * (A * M) := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [hAM_ge4]
    have hm2 : Real.sqrt (2 * t) ≤ 8 * (A * M) := by
      have ht_am : t ≤ A * M := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [hAM_ge4, ht_am]
    have hm3 : 8 * (t + Real.log 4) * Real.log 2 ≤ 8 * (A * M) :=
      (mul_le_mul_of_nonneg_left hlog2_lt1.le (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left ht_le (by norm_num))
    linarith [max_le (max_le hm1 hm2) hm3, hAM_sq,
      show 2 * (A * M * Real.sqrt M) = 2 * A * M * Real.sqrt M by ring]
  have hT2 : ε * (1 - (1 / 2 : ℝ)) * M ^ 2 / (1 / 2 : ℝ) ≤ A * M * Real.sqrt M := by
    have h1 : ε * (1 - (1 / 2 : ℝ)) * M ^ 2 / (1 / 2 : ℝ) = 1 / 8 := by
      linarith [show ε * (1 - (1 / 2 : ℝ)) * M ^ 2 / (1 / 2 : ℝ) =
        (1 / 8) * (ε * (8 * M ^ 2)) by ring, hεM]
    linarith only [h1, hAM_ge4, hAM_sq]
  have hT3 : (1 / (1 / 2 : ℝ)) * Real.sqrt ((1 - (1 / 2 : ℝ)) * S.trace) *
        Real.sqrt ((t + Real.log 4) / 2) *
        (Real.sqrt ((1 / 2 : ℝ) * M ^ 2) + Real.sqrt S.trace * Real.log 2 *
          Real.sqrt ((t + Real.log 4) / 2)) ≤ 3 * A * M * Real.sqrt M := by
    rw [hStr, mul_one, Real.sqrt_one, one_mul]
    have hfac1 : (1 / (1 / 2 : ℝ)) * Real.sqrt (1 - (1 / 2 : ℝ)) *
        Real.sqrt ((t + Real.log 4) / 2) ≤ Real.sqrt A * Real.sqrt M := by
      rw [show (1 / (1 / 2 : ℝ)) * Real.sqrt (1 - (1 / 2 : ℝ)) * Real.sqrt ((t + Real.log 4) / 2) =
          Real.sqrt (t + Real.log 4) by
          rw [show (1 / (1 / 2 : ℝ) : ℝ) = Real.sqrt 4 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num,
            ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
          congr 1; ring, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt ht_le
    have hfac2 : Real.sqrt ((1 / 2 : ℝ) * M ^ 2) + Real.log 2 *
        Real.sqrt ((t + Real.log 4) / 2) ≤ (1 + Real.sqrt A) * M := by
      have ha : Real.sqrt ((1 / 2 : ℝ) * M ^ 2) ≤ M := by
        rw [Real.sqrt_le_left hM_pos.le]; nlinarith
      have hb1 : Real.sqrt ((t + Real.log 4) / 2) ≤ Real.sqrt A * Real.sqrt M := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
      have hb : Real.log 2 * Real.sqrt ((t + Real.log 4) / 2) ≤ Real.sqrt A * M :=
        (mul_le_mul hlog2_lt1.le hb1 (by positivity) zero_le_one).trans
          (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hsqM_le_M (Real.sqrt_nonneg _))
      linarith
    calc _ ≤ (Real.sqrt A * Real.sqrt M) * ((1 + Real.sqrt A) * M) :=
          mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      _ = (Real.sqrt A + (Real.sqrt A) ^ 2) * M * Real.sqrt M := by ring
      _ ≤ 3 * A * M * Real.sqrt M := by
          rw [Real.sq_sqrt (by positivity)]
          have h1 : Real.sqrt A + A ≤ 3 * A := by linarith only [hsqA_le_A, hA_gt2]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hM_pos.le)
            (Real.sqrt_nonneg M)).trans_eq (by ring)
  have hsqM_ge_C : 6 * C * A + 2 ≤ Real.sqrt M := by
    rw [Real.le_sqrt (by positivity) hM_pos.le]; exact le_max_right _ _
  have hdiv_lt : 6 * A * M * Real.sqrt M < (4 * M ^ 2 - 1 / 4) / C := by
    rw [lt_div_iff₀ hC]
    have h2 : (6 * C * A) * (M * Real.sqrt M) ≤ (Real.sqrt M - 2) * (M * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (Real.sqrt M - 2) * (M * Real.sqrt M) = M ^ 2 - 2 * (M * Real.sqrt M) := by
      calc (Real.sqrt M - 2) * (M * Real.sqrt M)
          = M * (Real.sqrt M) ^ 2 - 2 * (M * Real.sqrt M) := by ring
        _ = M ^ 2 - 2 * (M * Real.sqrt M) := by rw [Real.sq_sqrt hM_pos.le]; ring
    have hrew : 6 * A * M * Real.sqrt M * C = (6 * C * A) * (M * Real.sqrt M) := by ring
    linarith [mul_pos hM_pos (Real.sqrt_pos.mpr hM_pos)]
  have hcomb : 2 * A * M * Real.sqrt M + A * M * Real.sqrt M + 3 * A * M * Real.sqrt M =
      6 * A * M * Real.sqrt M := by ring
  have hexp_eq : Real.exp (-t) = gaussTailProb2 * 32⁻¹ * (M ^ 2)⁻¹ := by
    dsimp only [t]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, ← div_div]
    simp only [div_eq_mul_inv]
  have hhalf_eq : (1 / 2 : ℝ) * ε * gaussTailProb2 = 2 * (gaussTailProb2 * 32⁻¹ * (M ^ 2)⁻¹) := by
    dsimp only [ε]; rw [← div_div]; simp only [div_eq_mul_inv]; ring
  have hpos_div : 0 < gaussTailProb2 * 32⁻¹ * (M ^ 2)⁻¹ := by positivity
  have hc1 : (1 - (1 / 2 : ℝ)) * ε * (4 * M ^ 2) ≤ (1 / 2 : ℝ) * S.trace := by
    rw [hStr]; linarith only [show (1 - (1 / 2 : ℝ)) * ε * (4 * M ^ 2) =
      (1 / 4) * (ε * (8 * M ^ 2)) by ring, hεM]
  have hc2 : ε * M ^ 2 ≤ (1 / 2 : ℝ) * ‖S‖ := by
    rw [hSnorm]; linarith only [show ε * M ^ 2 = (1 / 8) * (ε * (8 * M ^ 2)) by ring, hεM]
  refine ⟨Fin 2 → ModelSpace 4, inferInstance, sampleDiagModelMeasure 2 vX vξ halfUI qε,
    hprob, fun i ω ↦ WithLp.toLp 2 (ω i 0), fun i ω ↦ WithLp.toLp 2 (ω i 1),
    fun i ω ↦ WithLp.toLp 2 (ω i 2), fun i ω ↦ WithLp.toLp 2 (ω i 3),
    S, ε, M, t, hε_pos, hε_lt1, hM_pos, ht_pos, hS_pd, herS, hc1, hc2,
    by rw [hStr]; norm_num, by rw [hSnorm]; linarith only [hMsq],
    hsample, hX_sg, fun i ↦ (hX_cov i).trans hS_diag, hξ_sg, fun i ↦ (hξ_cov i).trans hξ_diag,
    hξ_ind, hd_m, he_m, hd_ind, he_ind, hd_b, he_b, hd_mean, he_mean, h_mut, fun hgood ↦ ?_⟩
  have hprob_ub : 1 - Real.exp (-t) ≤ 1 - (1 / 2 : ℝ) * ε * gaussTailProb2 := by
    refine (hgood.trans (measureReal_mono ?_ (measure_ne_top _ _))).trans_eq
      (by rw [probReal_compl_eq_one_sub hE_m, hE_prob])
    intro ω hω hhit; simp only [Set.mem_ofPred_eq] at hω
    have hlow := hE_est ω hhit S
      (by simp only [S, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          linarith only [hMsq])
    simp only [S, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hlow
    have hX_lb := (div_le_iff₀ hC).mpr ((hlow.trans hω).trans_eq (mul_comm C _))
    linarith only [hX_lb, hT1, hT2, hT3, hdiv_lt, hcomb]
  linarith only [hprob_ub, hexp_eq, hhalf_eq, hpos_div]

end HeadlineCounterexamples

end Papers.arxiv_2306_00752
