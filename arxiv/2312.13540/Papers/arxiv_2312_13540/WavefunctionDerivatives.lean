module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Tammaro, Hunter Angle, Edmund
   Mbadu, "Considering a superposition of classical reference frames", arXiv:2312.13540 (v1),
   https://arxiv.org/abs/2312.13540v1, DOI: https://doi.org/10.1063/5.0144924. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13540.ParametricIntegral
public import Papers.arxiv_2312_13540.WavefunctionChainRule

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Spatial and Temporal Differentiation of Transformed Wavefunctions

This module formalizes dominated and compactly supported differentiation under frame-superposition
wavefunction integrals in Section IV of Elliott Tammaro, Hunter Angle, and
Edmund Mbadu, *"Considering a Superposition of Classical Reference Frames"*, `arXiv:2312.13540v1`
(*Journal of Mathematical Physics* 64(12), 2023), under standard Lean axioms.

Building on `ParametricIntegral` and `WavefunctionChainRule`, we prove dominated and
compact-support commutation for first spatial partials, second
spatial partials and Laplacians, and time derivatives, together with one-particle specializations.

## Source correspondence (`SuperpositionofReferenceFrames.tex`)

- `\label{derivativetransform}` (lines 189–196): `transformWavefunction_hasFDerivAt_of_dominated`,
  `particlePartial_transformWavefunction_of_dominated`,
  `particlePartial_transformWavefunction_of_compactSupport`,
  `fderiv_transformWavefunction1_of_compactSupport`.
- `\label{laplacetrans}` (lines 197–202): `transformWavefunction_second_of_dominated`,
  `particleSecondPartial_transformWavefunction_of_dominated`,
  `particleLaplacian_transformWavefunction_of_dominated`,
  `particleSecondPartial_transformWavefunction_of_compactSupport`,
  `particleLaplacian_transformWavefunction_of_compactSupport`,
  `laplacian_transformWavefunction1_of_compactSupport`.
- `\label{tderivativetransform}` (line 204): `timeDeriv_transformWavefunction_of_dominated`,
  `timeDeriv_transformWavefunction_of_compactSupport`,
  `timeDeriv_transformWavefunction1_of_compactSupport`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_13540

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Matrix Real
open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm
open scoped MeasureTheory.VectorMeasure

/-! ### 1. Private Linear-Map and Sum-Integrability Helpers -/

private def singleCLM (N : ℕ) (I : Fin N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] Config3 N :=
  ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) I

private lemma singleCLM_apply {N : ℕ} (I : Fin N) (y : EuclideanSpace ℝ (Fin 3)) :
    singleCLM N I y = Pi.single I y := rfl

private lemma norm_singleCLM_le (N : ℕ) (I : Fin N) : ‖singleCLM N I‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [singleCLM_apply, Pi.norm_single, one_mul]

private lemma norm_lie_clm_le (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ‖(L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [L.norm_map]

private lemma continuous_lie_clm :
    Continuous (fun g : RigidEuclidean3 ↦
      (g.linearIsometryEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
  continuous_snd.comp AffineIsometryEquiv.isEmbedding_toPair.continuous

private def actionLinearI (N : ℕ) (I : Fin N) (g : RigidEuclidean3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] Config3 N :=
  (singleCLM N I).comp
    (g.linearIsometryEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))

private lemma actionLinearI_apply {N : ℕ} (I : Fin N) (g : RigidEuclidean3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actionLinearI N I g v = Pi.single I (g.linearIsometryEquiv v) := rfl

private lemma norm_actionLinearI_le (N : ℕ) (I : Fin N) (g : RigidEuclidean3) :
    ‖actionLinearI N I g‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (norm_singleCLM_le N I) (norm_lie_clm_le g.linearIsometryEquiv)
      (norm_nonneg _) zero_le_one).trans (by norm_num))

private lemma continuous_actionLinearI (N : ℕ) (I : Fin N) : Continuous (actionLinearI N I) :=
  continuous_const.clm_comp continuous_lie_clm

private lemma diagEuclideanAction_update_hasFDerivAt {N : ℕ} (g : RigidEuclidean3)
    (x' : Config3 N) (I : Fin N) (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z ↦ diagEuclideanAction g (Function.update x' I z))
      (actionLinearI N I g) y := by
  simp_rw [diagEuclideanAction_update]
  exact (update_hasFDerivAt (diagEuclideanAction g x') I (g y)).comp y
    (rigidEuclidean_hasFDerivAt g y)

private lemma integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_mul {α ι : Type*} [MeasurableSpace α]
    (Ψ : ComplexMeasure α) (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Ψ.Integrable (f i)) :
    ∫ᵛ a, (∑ i ∈ s, f i a) ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] =
      ∑ i ∈ s, ∫ᵛ a, f i a ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hadd : (fun a ↦ f i a + ∑ j ∈ s, f j a) =
        (fun a ↦ f i a) + fun a ↦ ∑ j ∈ s, f j a := rfl
    rw [hadd, VectorMeasure.integral_add (B := ContinuousLinearMap.mul ℝ ℂ)
        (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_complex s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private def clmFromBasis3 : (Fin 3 → ℂ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :=
  ∑ i : Fin 3,
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) ℂ
      (innerSL ℝ (EuclideanSpace.single i 1))).comp (ContinuousLinearMap.proj i)

private lemma clmFromBasis3_eval (c : Fin 3 → ℂ) (i : Fin 3) :
    clmFromBasis3 c (EuclideanSpace.single i 1) = c i := by
  simp only [clmFromBasis3, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRightL_apply_apply]
  have horth : ∀ k : Fin 3,
      ⟪(EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin 3)),
        EuclideanSpace.single i 1⟫_ℝ = if k = i then 1 else 0 := fun k ↦ by
    rw [PiLp.inner_apply]; by_cases hki : k = i <;> simp [hki]
  simp [horth]

private lemma clmFromBasis3_eq_self (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :
    T = clmFromBasis3 (fun i ↦ T (EuclideanSpace.single i 1)) := by
  ext v
  simp only [clmFromBasis3, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRightL_apply_apply]
  have hv : v = ∑ i : Fin 3,
      ⟪(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ •
        (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) := by
    ext k; simp [Finset.sum_apply, PiLp.inner_apply, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-! ### 2. Dominated Spatial and Temporal Differentiation -/

private def spatialShift {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (I : Fin N) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (g : RigidEuclidean3) : ℂ :=
  ψ (diagEuclideanAction g (Function.update x' I y)) t

private def spatialShiftFDeriv {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (I : Fin N)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (g : RigidEuclidean3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))).comp
    (actionLinearI N I g)

private lemma spatialShiftFDeriv_apply {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N)
    (I : Fin N) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (g : RigidEuclidean3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    spatialShiftFDeriv ψ x' I t y g v =
      fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))
        (Pi.single I (g.linearIsometryEquiv v)) := rfl

private theorem transformWavefunction_hasFDerivAt_core {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ} {I : Fin N}
    {x' : Config3 N} {t : ℝ} (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hint₀ : Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g x') t))
    (hbound₁ : ∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁) :
    (∀ i : Fin 3,
      Ψ.Integrable (fun g ↦
        particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i x' t)) ∧
    HasFDerivAt
      (fun y ↦ transformWavefunction Ψ ψ (Function.update x' I y) t)
      (clmFromBasis3 fun i ↦
        ∫ᵛ g, particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i x' t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
      (x' I) := by
  obtain ⟨C₁, hC₁⟩ := hbound₁
  have hdiff_ψ : Differentiable ℝ (fun z ↦ ψ z t) := hcd.differentiable (by norm_num)
  have hcont_F' : Continuous (spatialShiftFDeriv ψ x' I t (x' I)) :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).continuous.comp
      (continuous_diagEuclideanAction_left _)).clm_comp (continuous_actionLinearI N I)
  have hbd : ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖spatialShiftFDeriv ψ x' I t y g‖ ≤ C₁ := by
    filter_upwards [hC₁] with g hg y hy
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_actionLinearI_le N I g)).trans (hg y hy))
  have h_diff : ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      HasFDerivAt (fun y ↦ spatialShift ψ x' I t y g) (spatialShiftFDeriv ψ x' I t y g) y :=
    Eventually.of_forall fun g y _ ↦
      (hdiff_ψ _).hasFDerivAt.comp y (diagEuclideanAction_update_hasFDerivAt g x' I y)
  have hint_x : Integrable (spatialShift ψ x' I t (x' I)) Ψ.variation := by
    change Integrable (fun g ↦ ψ (diagEuclideanAction g (Function.update x' I (x' I))) t)
      Ψ.variation
    simpa only [Function.update_eq_self] using hint₀
  obtain ⟨hF'_int, D, hD, hDv⟩ := hasFDerivAt_scalarIntegral_of_dominated_of_fderiv_le Ψ
    (ball_mem_nhds (x' I) one_pos)
    (Eventually.of_forall fun y ↦
      (hcd.continuous.comp (continuous_diagEuclideanAction_left _)).aestronglyMeasurable)
    hint_x hcont_F'.aestronglyMeasurable hbd (integrable_const C₁) h_diff
  have hpart_eq : ∀ (i : Fin 3) (g : RigidEuclidean3),
      spatialShiftFDeriv ψ x' I t (x' I) g (EuclideanSpace.single i 1) =
        particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i x' t := by
    intro i g
    have hslot_diff : DifferentiableAt ℝ
        (fun z ↦ ψ (Function.update (diagEuclideanAction g x') I z) t) (g (x' I)) :=
      ((hdiff_ψ _).hasFDerivAt.comp (g (x' I))
        (update_hasFDerivAt (diagEuclideanAction g x') I (g (x' I)))).differentiableAt
    rw [particlePartial_comp_diagEuclideanAction g i hslot_diff, spatialShiftFDeriv_apply,
      Function.update_eq_self]
    conv_lhs =>
      arg 2
      rw [euclideanSpace_eq_sum_single (g.linearIsometryEquiv (EuclideanSpace.single i 1))]
    simp only [← singleCLM_apply, map_sum, map_smul, Complex.real_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [particlePartial_eq_fderiv_single (hdiff_ψ _), singleCLM_apply]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h_int_app : Ψ.Integrable
        (fun g ↦ spatialShiftFDeriv ψ x' I t (x' I) g (EuclideanSpace.single i 1)) := by
      simpa only [ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).integrable_comp hF'_int
    simpa only [hpart_eq i] using h_int_app
  · have hD_eq : D = clmFromBasis3 fun i ↦
        ∫ᵛ g, particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i x' t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
      rw [clmFromBasis3_eq_self D]
      congr 1; ext i; rw [hDv (EuclideanSpace.single i 1)]
      congr 1 with g; exact hpart_eq i g
    have hfun : (fun y ↦ transformWavefunction Ψ ψ (Function.update x' I y) t) =
        fun y ↦ ∫ᵛ g, spatialShift ψ x' I t y g ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
      ext y; rw [transformWavefunction_def]; rfl
    rw [hfun, ← hD_eq]
    exact hD

/-- **Dominated first spatial differentiation** under
`transformWavefunction`. -/
theorem transformWavefunction_hasFDerivAt_of_dominated {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ} {I : Fin N}
    {x' : Config3 N} {t : ℝ} (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hint₀ : Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g x') t))
    (hbound₁ : ∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁) :
    (∀ i : Fin 3,
      Ψ.Integrable (fun g ↦
        particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i x' t)) ∧
    DifferentiableAt ℝ
      (fun y ↦ transformWavefunction Ψ ψ (Function.update x' I y) t) (x' I) ∧
    (∀ i : Fin 3,
      particlePartial (transformWavefunction Ψ ψ) I i x' t =
        ∫ᵛ g, particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i x' t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]) := by
  obtain ⟨hint_i, hfd⟩ := transformWavefunction_hasFDerivAt_core Ψ hcd hint₀ hbound₁
  refine ⟨hint_i, hfd.differentiableAt, fun i ↦ ?_⟩
  rw [particlePartial_def, hfd.fderiv, clmFromBasis3_eval]

/-- **Dominated transformed spatial partial derivative**
in Jacobian-chain-rule form. -/
theorem particlePartial_transformWavefunction_of_dominated {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ} (I : Fin N) (i : Fin 3)
    (x' : Config3 N) (t : ℝ) (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hint₀ : Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g x') t))
    (hbound₁ : ∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁) :
    particlePartial (transformWavefunction Ψ ψ) I i x' t =
      ∫ᵛ g, ∑ j : Fin 3,
          ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp j : ℂ) *
            particlePartial ψ I j (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  rw [(transformWavefunction_hasFDerivAt_of_dominated Ψ hcd hint₀ hbound₁).2.2 i]
  congr 1 with g
  have hdiff_slot : DifferentiableAt ℝ
      (fun z ↦ ψ (Function.update (diagEuclideanAction g x') I z) t) (g (x' I)) :=
    ((hcd.differentiable (by norm_num) _).hasFDerivAt.comp (g (x' I))
      (update_hasFDerivAt (diagEuclideanAction g x') I (g (x' I)))).differentiableAt
  exact particlePartial_comp_diagEuclideanAction g i hdiff_slot

private def partialShift {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (I : Fin N)
    (i : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (g : RigidEuclidean3) : ℂ :=
  particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i (Function.update x' I y) t

private def partialEvalCLM (N : ℕ) (I : Fin N) (i : Fin 3) (g : RigidEuclidean3) :
    (Config3 N →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ
    (Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single i 1)))

private lemma norm_partialEvalCLM_le (N : ℕ) (I : Fin N) (i : Fin 3) (g : RigidEuclidean3) :
    ‖partialEvalCLM N I i g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
  have hv_norm :
      ‖(Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single i 1)) : Config3 N)‖ = 1 := by
    rw [Pi.norm_single, g.linearIsometryEquiv.norm_map]
    simp [EuclideanSpace.single]
  simpa only [partialEvalCLM, ContinuousLinearMap.apply_apply, hv_norm, mul_one, one_mul] using
    L.le_opNorm (Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single i 1)))

private def partialShiftFDeriv {N : ℕ} (ψ : Config3 N → ℝ → ℂ) (x' : Config3 N) (I : Fin N)
    (i : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (g : RigidEuclidean3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (partialEvalCLM N I i g).comp
    ((fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
      (diagEuclideanAction g (Function.update x' I y))).comp (actionLinearI N I g))

private lemma transformWavefunction_second_step {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ} {I : Fin N}
    {x' : Config3 N} {t : ℝ} (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hpart_nhds : ∀ y ∈ Metric.ball (x' I) 1,
      (∀ i : Fin 3, Ψ.Integrable (fun g ↦
        particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i
          (Function.update x' I y) t)) ∧
      fderiv ℝ (fun z ↦ transformWavefunction Ψ ψ (Function.update x' I z) t) y =
        clmFromBasis3 fun i ↦
          ∫ᵛ g, particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i
            (Function.update x' I y) t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
    {C₂ : ℝ}
    (hC₂ : ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
        (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₂)
    (i : Fin 3) :
    HasFDerivAt
      (fun y ↦ particlePartial (transformWavefunction Ψ ψ) I i (Function.update x' I y) t)
      (clmFromBasis3 fun j ↦
        ∫ᵛ g, particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I j i x' t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ])
      (x' I) ∧
    (∀ j : Fin 3, Ψ.Integrable (fun g ↦
      particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I j i x' t)) := by
  have hdiff_ψ : Differentiable ℝ (fun z ↦ ψ z t) := hcd.differentiable (by norm_num)
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ (fun z ↦ ψ z t)) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hF_eq : ∀ y (g : RigidEuclidean3),
      partialShift ψ x' I i t y g =
        fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))
          (Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single i 1))) := fun y g ↦ by
    have hslot : DifferentiableAt ℝ
        (fun z ↦ ψ (Function.update (diagEuclideanAction g (Function.update x' I y)) I z) t)
        (g ((Function.update x' I y) I)) :=
      ((hdiff_ψ _).hasFDerivAt.comp _ (update_hasFDerivAt _ I _)).differentiableAt
    dsimp only [partialShift]
    rw [particlePartial_comp_diagEuclideanAction g i hslot, diagEuclideanAction_update]
    conv_rhs =>
      arg 2; arg 2
      rw [euclideanSpace_eq_sum_single (g.linearIsometryEquiv (EuclideanSpace.single i 1))]
    simp only [← singleCLM_apply, map_sum, map_smul, Complex.real_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [particlePartial_eq_fderiv_single (hdiff_ψ _), singleCLM_apply]
  have harg_cont : Continuous fun g : RigidEuclidean3 ↦
      (Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single i 1)) : Config3 N) := by
    change Continuous fun g : RigidEuclidean3 ↦
      singleCLM N I ((g.linearIsometryEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single i 1))
    exact (singleCLM N I).continuous.comp
      (continuous_lie_clm.clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
  have hF_meas : ∀ᶠ y in 𝓝 (x' I),
      AEStronglyMeasurable (partialShift ψ x' I i t y) Ψ.variation := by
    refine Eventually.of_forall fun y ↦ ?_
    have h1 : Continuous fun g : RigidEuclidean3 ↦
        fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y)) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).continuous.comp
        (continuous_diagEuclideanAction_left _)
    exact ((h1.clm_apply harg_cont).congr fun g ↦ (hF_eq y g).symm).aestronglyMeasurable
  have hF_int : Integrable (partialShift ψ x' I i t (x' I)) Ψ.variation := by
    change Integrable (fun g ↦ particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i
      (Function.update x' I (x' I)) t) Ψ.variation
    simpa only [Function.update_eq_self] using (hpart_nhds (x' I) (mem_ball_self one_pos)).1 i
  have hcont_F' : Continuous (partialShiftFDeriv ψ x' I i t (x' I)) := by
    have h1 : Continuous fun g : RigidEuclidean3 ↦
        fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
          (diagEuclideanAction g (Function.update x' I (x' I))) :=
      ((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuous.comp (continuous_diagEuclideanAction_left _)
    have h3 : Continuous (partialEvalCLM N I i) := by
      change Continuous fun g : RigidEuclidean3 ↦
        (ContinuousLinearMap.id ℝ (Config3 N →L[ℝ] ℂ)).flip
          (Pi.single I (g.linearIsometryEquiv (EuclideanSpace.single i 1)))
      exact (ContinuousLinearMap.id ℝ (Config3 N →L[ℝ] ℂ)).flip.continuous.comp harg_cont
    exact h3.clm_comp (h1.clm_comp (continuous_actionLinearI N I))
  have hbd : ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖partialShiftFDeriv ψ x' I i t y g‖ ≤ C₂ := by
    filter_upwards [hC₂] with g hg y hy
    have h2 : ‖(fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
        (diagEuclideanAction g (Function.update x' I y))).comp (actionLinearI N I g)‖ ≤ C₂ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_actionLinearI_le N I g)).trans (hg y hy))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_partialEvalCLM_le N I i g) h2 (norm_nonneg _) zero_le_one).trans
        (by simp))
  have h_diff_pt : ∀ (g : RigidEuclidean3) (y : EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (fun z ↦ partialShift ψ x' I i t z g)
        (partialShiftFDeriv ψ x' I i t y g) y := fun g y ↦ by
    have h1 : HasFDerivAt
        (fun z ↦ fderiv ℝ (fun w ↦ ψ w t) (diagEuclideanAction g (Function.update x' I z)))
        ((fderiv ℝ (fderiv ℝ (fun w ↦ ψ w t))
          (diagEuclideanAction g (Function.update x' I y))).comp (actionLinearI N I g)) y :=
      (hfderiv_diff _).hasFDerivAt.comp y (diagEuclideanAction_update_hasFDerivAt g x' I y)
    exact ((partialEvalCLM N I i g).hasFDerivAt.comp y h1).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ hF_eq z g)
  obtain ⟨hF'_int, D, hD, hDv⟩ := hasFDerivAt_scalarIntegral_of_dominated_of_fderiv_le Ψ
    (ball_mem_nhds (x' I) one_pos) hF_meas hF_int hcont_F'.aestronglyMeasurable
    hbd (integrable_const C₂) (Eventually.of_forall fun g y _ ↦ h_diff_pt g y)
  have hsec_eq : ∀ (j : Fin 3) (g : RigidEuclidean3),
      partialShiftFDeriv ψ x' I i t (x' I) g (EuclideanSpace.single j 1) =
        particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I j i x' t := by
    intro j g
    have hfd := (h_diff_pt g (x' I)).fderiv
    rw [particleSecondPartial_def]
    change (partialShiftFDeriv ψ x' I i t (x' I) g) (EuclideanSpace.single j 1) =
      (fderiv ℝ (fun y ↦ partialShift ψ x' I i t y g) (x' I)) (EuclideanSpace.single j 1)
    rw [hfd]
  have hev_part :
      (fun y ↦ particlePartial (transformWavefunction Ψ ψ) I i (Function.update x' I y) t) =ᶠ[
        𝓝 (x' I)] fun y ↦ ∫ᵛ g, partialShift ψ x' I i t y g
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
    refine Filter.eventually_of_mem (ball_mem_nhds (x' I) one_pos) fun y hy ↦ ?_
    dsimp only
    rw [particlePartial_def, Function.update_self]
    simp_rw [Function.update_idem]
    rw [(hpart_nhds y hy).2, clmFromBasis3_eval]
    rfl
  have hD_eq : D = clmFromBasis3 fun j ↦
      ∫ᵛ g, particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I j i x' t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
    rw [clmFromBasis3_eq_self D]
    congr 1; ext j; rw [hDv (EuclideanSpace.single j 1)]
    congr 1 with g; exact hsec_eq j g
  refine ⟨hD_eq ▸ hD.congr_of_eventuallyEq hev_part, fun j ↦ ?_⟩
  have h_int_app : Ψ.Integrable
      (fun g ↦ partialShiftFDeriv ψ x' I i t (x' I) g (EuclideanSpace.single j 1)) := by
    simpa only [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).integrable_comp hF'_int
  simpa only [hsec_eq j] using h_int_app

/-- **Dominated spatial second-derivative commutation** under `transformWavefunction`. -/
theorem transformWavefunction_second_of_dominated {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ} {I : Fin N}
    {x' : Config3 N} {t : ℝ} (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hint₀ : ∀ y ∈ Metric.ball (x' I) 1,
      Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g (Function.update x' I y)) t))
    (hbound₁ : ∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 2,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁)
    (hbound₂ : ∃ C₂ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
        (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₂) :
    DifferentiableAt ℝ
      (fderiv ℝ (fun y ↦ transformWavefunction Ψ ψ (Function.update x' I y) t)) (x' I) ∧
    (∀ j i : Fin 3,
      Ψ.Integrable (fun g ↦
        particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I j i x' t) ∧
      particleSecondPartial (transformWavefunction Ψ ψ) I j i x' t =
        ∫ᵛ g, particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I j i x' t
          ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ]) := by
  obtain ⟨C₁, hC₁⟩ := hbound₁
  obtain ⟨C₂, hC₂⟩ := hbound₂
  have hpart_nhds : ∀ y ∈ Metric.ball (x' I) 1,
      (∀ i : Fin 3, Ψ.Integrable (fun g ↦
        particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i
          (Function.update x' I y) t)) ∧
      fderiv ℝ (fun z ↦ transformWavefunction Ψ ψ (Function.update x' I z) t) y =
        clmFromBasis3 fun i ↦
          ∫ᵛ g, particlePartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i
            (Function.update x' I y) t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
    intro y hy
    have hbd_y : ∀ᵐ g ∂Ψ.variation, ∀ z ∈ Metric.ball ((Function.update x' I y) I) 1,
        ‖fderiv ℝ (fun w ↦ ψ w t)
          (diagEuclideanAction g (Function.update (Function.update x' I y) I z))‖ ≤ C₁ := by
      rw [Function.update_self]
      filter_upwards [hC₁] with g hg z hz
      have hz2 : z ∈ Metric.ball (x' I) 2 :=
        (dist_triangle z y (x' I)).trans_lt (by linarith [mem_ball.mp hz, mem_ball.mp hy])
      simpa only [Function.update_idem] using hg z hz2
    have hy_upd := transformWavefunction_hasFDerivAt_core Ψ (x' := Function.update x' I y)
      hcd (hint₀ y hy) ⟨C₁, hbd_y⟩
    refine ⟨hy_upd.1, ?_⟩
    have hfd := hy_upd.2.fderiv
    simp_rw [Function.update_idem, Function.update_self] at hfd
    exact hfd
  have hstep := fun i ↦ transformWavefunction_second_step Ψ hcd hpart_nhds hC₂ i
  have hdiff_fderiv : DifferentiableAt ℝ
      (fderiv ℝ (fun y ↦ transformWavefunction Ψ ψ (Function.update x' I y) t)) (x' I) := by
    have hev_fd :
        fderiv ℝ (fun y ↦ transformWavefunction Ψ ψ (Function.update x' I y) t) =ᶠ[𝓝 (x' I)]
          fun y ↦ clmFromBasis3 (fun i ↦
            particlePartial (transformWavefunction Ψ ψ) I i (Function.update x' I y) t) := by
      refine Filter.eventually_of_mem (ball_mem_nhds (x' I) one_pos) fun y hy ↦ ?_
      rw [(hpart_nhds y hy).2]
      congr 1; ext i
      rw [particlePartial_def, Function.update_self]
      simp_rw [Function.update_idem]
      rw [(hpart_nhds y hy).2, clmFromBasis3_eval]
    exact (clmFromBasis3.differentiableAt.comp (x' I)
      (differentiableAt_pi.mpr fun i ↦ (hstep i).1.differentiableAt)).congr_of_eventuallyEq hev_fd
  refine ⟨hdiff_fderiv, fun j i ↦ ⟨(hstep i).2 j, ?_⟩⟩
  rw [particleSecondPartial_def, (hstep i).1.fderiv, clmFromBasis3_eval]

/-- **Dominated transformed second spatial partial derivative**. -/
theorem particleSecondPartial_transformWavefunction_of_dominated {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ} (I : Fin N) (j i : Fin 3)
    (x' : Config3 N) (t : ℝ) (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hint₀ : ∀ y ∈ Metric.ball (x' I) 1,
      Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g (Function.update x' I y)) t))
    (hbound₁ : ∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 2,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁)
    (hbound₂ : ∃ C₂ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
        (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₂) :
    particleSecondPartial (transformWavefunction Ψ ψ) I j i x' t =
      ∫ᵛ g, ∑ n : Fin 3, ∑ m : Fin 3,
          ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp m : ℂ) *
            ((g.linearIsometryEquiv (EuclideanSpace.single j 1)).ofLp n : ℂ) *
            particleSecondPartial ψ I n m (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  rw [((transformWavefunction_second_of_dominated Ψ hcd hint₀ hbound₁ hbound₂).2 j i).2]
  congr 1 with g
  exact particleSecondPartial_comp_diagEuclideanAction g j i hcd.contDiffAt

/-- **Laplacian commutation** from dominated second-derivative bounds. -/
theorem particleLaplacian_transformWavefunction_of_dominated {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ}
    (I : Fin N) (x' : Config3 N) (t : ℝ)
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t))
    (hint₀ : ∀ y ∈ Metric.ball (x' I) 1,
      Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g (Function.update x' I y)) t))
    (hbound₁ : ∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 2,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁)
    (hbound₂ : ∃ C₂ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
        (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₂) :
    Ψ.Integrable (fun g ↦ particleLaplacian ψ I (diagEuclideanAction g x') t) ∧
    particleLaplacian (transformWavefunction Ψ ψ) I x' t =
      ∫ᵛ g, particleLaplacian ψ I (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  obtain ⟨hdiff, hsec⟩ := transformWavefunction_second_of_dominated Ψ hcd hint₀ hbound₁ hbound₂
  have hsum_int : Ψ.Integrable (fun g ↦ ∑ i : Fin 3,
      particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i i x' t) :=
    integrable_finset_sum_complex Finset.univ _ fun i _ ↦ (hsec i i).1
  have hlap_eq : ∀ g : RigidEuclidean3,
      (∑ i : Fin 3, particleSecondPartial (fun x τ ↦ ψ (diagEuclideanAction g x) τ) I i i x' t) =
        particleLaplacian ψ I (diagEuclideanAction g x') t := fun g ↦
    particleLaplacian_comp_diagEuclideanAction_via_secondPartial g hcd.contDiffAt
  refine ⟨by simpa only [hlap_eq] using hsum_int, ?_⟩
  rw [particleLaplacian_eq_sum_secondPartial hdiff]
  simp_rw [(hsec _ _).2]
  rw [← integral_finset_sum_mul Ψ Finset.univ _ fun i _ ↦ (hsec i i).1]
  congr 1 with g
  exact hlap_eq g

/-- **Dominated temporal differentiation** under
`transformWavefunction`. -/
theorem timeDeriv_transformWavefunction_of_dominated {N : ℕ}
    (Ψ : ComplexMeasure RigidEuclidean3) {ψ : Config3 N → ℝ → ℂ}
    (x' : Config3 N) (t : ℝ)
    (hψx : ∀ τ ∈ Metric.ball t 1, Continuous (fun z ↦ ψ z τ))
    (hint₀ : Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g x') t))
    (hψt_diff : ∀ z, ∀ τ ∈ Metric.ball t 1, DifferentiableAt ℝ (fun s ↦ ψ z s) τ)
    (hψt_meas :
      AEStronglyMeasurable (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t)
        Ψ.variation)
    (hbound_t : ∃ Ct : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ τ ∈ Metric.ball t 1,
      ‖deriv (fun s ↦ ψ (diagEuclideanAction g x') s) τ‖ ≤ Ct) :
    Ψ.Integrable (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t) ∧
    deriv (fun τ ↦ transformWavefunction Ψ ψ x' τ) t =
      ∫ᵛ g, deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  obtain ⟨Ct, hbd⟩ := hbound_t
  have hF_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun g ↦ ψ (diagEuclideanAction g x') τ) Ψ.variation :=
    Filter.eventually_of_mem (ball_mem_nhds t one_pos) fun τ hτ ↦
      ((hψx τ hτ).comp (continuous_diagEuclideanAction_left x')).aestronglyMeasurable
  have hderiv := hasDerivAt_scalarIntegral_of_dominated_of_deriv_le Ψ
    (ball_mem_nhds t one_pos) hF_meas hint₀ hψt_meas hbd (integrable_const Ct)
    (Eventually.of_forall fun g τ hτ ↦
      (hψt_diff (diagEuclideanAction g x') τ hτ).hasDerivAt)
  have hfun : (fun τ ↦ transformWavefunction Ψ ψ x' τ) =
      fun τ ↦ ∫ᵛ g, ψ (diagEuclideanAction g x') τ ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
    ext τ; rw [transformWavefunction_def]
  rw [hfun]
  exact ⟨hderiv.1, hderiv.2.deriv⟩

/-! ### 3. Compactly Supported Wavefunctionals and One-Particle Corollaries -/

private lemma compact_spatial_bounds {N : ℕ} {Ψ : ComplexMeasure RigidEuclidean3}
    {K : Set RigidEuclidean3} (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : Config3 N → ℝ → ℂ}
    (I : Fin N) (x' : Config3 N) (t : ℝ) (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)) :
    (∀ y ∈ Metric.ball (x' I) 1,
      Ψ.Integrable (fun g ↦ ψ (diagEuclideanAction g (Function.update x' I y)) t)) ∧
    (∃ C₁ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 2,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁) ∧
    (∃ C₂ : ℝ, ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ ψ z t))
        (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₂) := by
  have himg : ∀ r : ℝ, IsCompact
      ((fun p : RigidEuclidean3 × EuclideanSpace ℝ (Fin 3) ↦
        diagEuclideanAction p.1 (Function.update x' I p.2)) ''
        (K ×ˢ Metric.closedBall (x' I) r)) := fun r ↦
    (hΨ.isCompact.prod (isCompact_closedBall (x' I) r)).image
      (continuous_diagEuclideanAction.comp
        (continuous_fst.prodMk (continuous_const.update I continuous_snd)))
  obtain ⟨C₁, hC₁⟩ := (himg 2).exists_bound_of_continuousOn
    (hcd.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (himg 1).exists_bound_of_continuousOn
    ((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous.continuousOn
  have hK_ae : ∀ᵐ g ∂Ψ.variation, g ∈ K := ae_iff.mpr hΨ.variation_compl_eq_zero
  refine ⟨fun y _ ↦ integrable_of_compactSupport_continuous hΨ hcd.continuous
      (Function.update x' I y), ⟨C₁, ?_⟩, ⟨C₂, ?_⟩⟩
  · filter_upwards [hK_ae] with g hg y hy
    exact hC₁ _ ⟨(g, y), ⟨hg, Metric.ball_subset_closedBall hy⟩, rfl⟩
  · filter_upwards [hK_ae] with g hg y hy
    exact hC₂ _ ⟨(g, y), ⟨hg, Metric.ball_subset_closedBall hy⟩, rfl⟩

/-- **Transformed spatial partial derivative** for compactly
supported `Ψ`. -/
theorem particlePartial_transformWavefunction_of_compactSupport {N : ℕ}
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : Config3 N → ℝ → ℂ}
    (I : Fin N) (i : Fin 3) (x' : Config3 N) (t : ℝ)
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)) :
    particlePartial (transformWavefunction Ψ ψ) I i x' t =
      ∫ᵛ g, ∑ j : Fin 3,
          ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp j : ℂ) *
            particlePartial ψ I j (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  obtain ⟨hint₀, ⟨C₁, hC₁⟩, _⟩ := compact_spatial_bounds hΨ I x' t hcd
  have hbd₁ : ∀ᵐ g ∂Ψ.variation, ∀ y ∈ Metric.ball (x' I) 1,
      ‖fderiv ℝ (fun z ↦ ψ z t) (diagEuclideanAction g (Function.update x' I y))‖ ≤ C₁ :=
    hC₁.mono fun g hg y hy ↦ hg y (Metric.ball_subset_ball (by norm_num) hy)
  exact particlePartial_transformWavefunction_of_dominated Ψ I i x' t hcd
    (by simpa only [Function.update_eq_self] using hint₀ (x' I) (mem_ball_self one_pos)) ⟨C₁, hbd₁⟩

/-- **Transformed second spatial partial derivative** for compactly
supported `Ψ`. -/
theorem particleSecondPartial_transformWavefunction_of_compactSupport {N : ℕ}
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : Config3 N → ℝ → ℂ}
    (I : Fin N) (j i : Fin 3) (x' : Config3 N) (t : ℝ)
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)) :
    particleSecondPartial (transformWavefunction Ψ ψ) I j i x' t =
      ∫ᵛ g, ∑ n : Fin 3, ∑ m : Fin 3,
          ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp m : ℂ) *
            ((g.linearIsometryEquiv (EuclideanSpace.single j 1)).ofLp n : ℂ) *
            particleSecondPartial ψ I n m (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] :=
  let ⟨hint₀, hbd₁, hbd₂⟩ := compact_spatial_bounds hΨ I x' t hcd
  particleSecondPartial_transformWavefunction_of_dominated Ψ I j i x' t hcd hint₀ hbd₁ hbd₂

/-- **Transformed particle Laplacian** for compactly supported `Ψ`. -/
theorem particleLaplacian_transformWavefunction_of_compactSupport {N : ℕ}
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : Config3 N → ℝ → ℂ}
    (I : Fin N) (x' : Config3 N) (t : ℝ)
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)) :
    Ψ.Integrable (fun g ↦ particleLaplacian ψ I (diagEuclideanAction g x') t) ∧
    particleLaplacian (transformWavefunction Ψ ψ) I x' t =
      ∫ᵛ g, particleLaplacian ψ I (diagEuclideanAction g x') t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] :=
  let ⟨hint₀, hbd₁, hbd₂⟩ := compact_spatial_bounds hΨ I x' t hcd
  particleLaplacian_transformWavefunction_of_dominated Ψ I x' t hcd hint₀ hbd₁ hbd₂

/-- **Transformed time derivative** for compactly supported
`Ψ`. -/
theorem timeDeriv_transformWavefunction_of_compactSupport {N : ℕ}
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : Config3 N → ℝ → ℂ}
    (x' : Config3 N) (t : ℝ)
    (hψx : ∀ τ, Continuous (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont : Continuous (fun p : Config3 N × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2)) :
    Ψ.Integrable (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t) ∧
    deriv (fun τ ↦ transformWavefunction Ψ ψ x' τ) t =
      ∫ᵛ g, deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  have himg : IsCompact
      ((fun p : RigidEuclidean3 × ℝ ↦ (diagEuclideanAction p.1 x', p.2)) ''
        (K ×ˢ Metric.closedBall t 1)) :=
    (hΨ.isCompact.prod (isCompact_closedBall t 1)).image
      (((continuous_diagEuclideanAction_left x').comp continuous_fst).prodMk continuous_snd)
  obtain ⟨Ct, hCt⟩ := himg.exists_bound_of_continuousOn hψt_cont.continuousOn
  have hbd : ∀ᵐ g ∂Ψ.variation, ∀ τ ∈ Metric.ball t 1,
      ‖deriv (fun s ↦ ψ (diagEuclideanAction g x') s) τ‖ ≤ Ct := by
    filter_upwards [ae_iff.mpr hΨ.variation_compl_eq_zero] with g hg τ hτ
    exact hCt _ ⟨(g, τ), ⟨hg, Metric.ball_subset_closedBall hτ⟩, rfl⟩
  have hmeas : AEStronglyMeasurable
      (fun g ↦ deriv (fun τ ↦ ψ (diagEuclideanAction g x') τ) t) Ψ.variation :=
    (hψt_cont.comp ((continuous_diagEuclideanAction_left x').prodMk
      continuous_const)).aestronglyMeasurable
  exact timeDeriv_transformWavefunction_of_dominated Ψ x' t (fun τ _ ↦ hψx τ)
    (integrable_of_compactSupport_continuous hΨ (hψx t) x') (fun z τ _ ↦ hψt_diff z τ)
    hmeas ⟨Ct, hbd⟩

private lemma fin1_contDiff {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ} {t : ℝ}
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)) :
    ContDiff ℝ (2 : WithTop ℕ∞) (fun z : Config3 1 ↦ ψ (z 0) t) :=
  hcd.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 3)) 0).contDiff

private lemma transformWavefunction1_update_eq (Ψ : ComplexMeasure RigidEuclidean3)
    (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ) (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ transformWavefunction Ψ (fun x τ ↦ ψ (x 0) τ)
        (Function.update (fun _ : Fin 1 ↦ x') 0 y) t) =
      fun y ↦ transformWavefunction1 Ψ ψ y t := by
  ext y
  have hupd : Function.update (fun _ : Fin 1 ↦ x') 0 y = fun _ : Fin 1 ↦ y := by
    ext k; rw [Fin.eq_zero k, Function.update_self]
  rw [hupd, transformWavefunction1_def]

private lemma psi_fin1_update_eq (ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (g : RigidEuclidean3) (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ψ ((Function.update (diagEuclideanAction g fun _ : Fin 1 ↦ x') 0 y) 0) t) =
      fun y ↦ ψ y t := by ext y; simp

/-- **One-particle transformed spatial partial derivative** for
compactly supported `Ψ`. -/
theorem fderiv_transformWavefunction1_of_compactSupport
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ} (i : Fin 3)
    (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)) :
    fderiv ℝ (fun y ↦ transformWavefunction1 Ψ ψ y t) x' (EuclideanSpace.single i 1) =
      ∫ᵛ g, ∑ j : Fin 3,
          ((g.linearIsometryEquiv (EuclideanSpace.single i 1)).ofLp j : ℂ) *
            fderiv ℝ (fun z ↦ ψ z t) (g x') (EuclideanSpace.single j 1)
        ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  have h := particlePartial_transformWavefunction_of_compactSupport hΨ
    (ψ := fun x τ ↦ ψ (x 0) τ) 0 i (fun _ ↦ x') t (fin1_contDiff hcd)
  rw [particlePartial_def, transformWavefunction1_update_eq] at h
  refine h.trans ?_
  congr 1 with g
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [particlePartial_def, psi_fin1_update_eq, diagEuclideanAction_apply]

/-- **One-particle transformed spatial Laplacian** for compactly
supported `Ψ`. -/
theorem laplacian_transformWavefunction1_of_compactSupport
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ}
    (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hcd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z ↦ ψ z t)) :
    Ψ.Integrable (fun g ↦ Δ (fun z ↦ ψ z t) (g x')) ∧
    Δ (fun y ↦ transformWavefunction1 Ψ ψ y t) x' =
      ∫ᵛ g, Δ (fun z ↦ ψ z t) (g x') ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  obtain ⟨hint, heq⟩ := particleLaplacian_transformWavefunction_of_compactSupport hΨ
    (ψ := fun x τ ↦ ψ (x 0) τ) 0 (fun _ ↦ x') t (fin1_contDiff hcd)
  have hlap_r : ∀ g : RigidEuclidean3,
      particleLaplacian (fun x τ ↦ ψ (x 0) τ) 0 (diagEuclideanAction g fun _ : Fin 1 ↦ x') t =
        Δ (fun z ↦ ψ z t) (g x') := fun g ↦ by
    rw [particleLaplacian_def, psi_fin1_update_eq, diagEuclideanAction_apply]
  rw [particleLaplacian_def, transformWavefunction1_update_eq] at heq
  simp_rw [hlap_r] at hint heq
  exact ⟨hint, heq⟩

/-- **One-particle transformed time derivative** for compactly
supported `Ψ`. -/
theorem timeDeriv_transformWavefunction1_of_compactSupport
    {Ψ : ComplexMeasure RigidEuclidean3} {K : Set RigidEuclidean3}
    (hΨ : IsCompactlySupportedMeasure Ψ K) {ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ}
    (x' : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hψx : ∀ τ, Continuous (fun z ↦ ψ z τ))
    (hψt_diff : ∀ z, Differentiable ℝ (fun τ ↦ ψ z τ))
    (hψt_cont :
      Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (fun τ ↦ ψ p.1 τ) p.2)) :
    Ψ.Integrable (fun g ↦ deriv (fun τ ↦ ψ (g x') τ) t) ∧
    deriv (fun τ ↦ transformWavefunction1 Ψ ψ x' τ) t =
      ∫ᵛ g, deriv (fun τ ↦ ψ (g x') τ) t ∂[ContinuousLinearMap.mul ℝ ℂ; Ψ] := by
  let ψN : Config3 1 → ℝ → ℂ := fun x τ ↦ ψ (x 0) τ
  have hfst : Continuous (fun p : Config3 1 × ℝ ↦ p.1) := continuous_fst
  have hcont_t : Continuous (fun p : Config3 1 × ℝ ↦ deriv (fun τ ↦ ψN p.1 τ) p.2) :=
    hψt_cont.comp (((continuous_apply 0).comp hfst).prodMk continuous_snd)
  have hN := timeDeriv_transformWavefunction_of_compactSupport hΨ (ψ := ψN) (fun _ ↦ x') t
    (fun τ ↦ (hψx τ).comp (continuous_apply 0)) (fun z ↦ hψt_diff (z 0)) hcont_t
  simpa only [ψN, transformWavefunction1_def, diagEuclideanAction_apply] using hN

end Papers.arxiv_2312_13540
