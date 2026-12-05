module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v1), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.Defs
public import PaperLib.Optimization.NonsmoothOptimization.WeaklyConvexRegularity
public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.CentralDifference

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.Compact

/-!
# Preliminary Results for Two-Stage Beamforming and Zeroth-Order Estimation

Formalization of Sections II.C–II.D and Appendix A of Hashmi–Pougkakiotis–Kalogerias:

1. **Lemma 1 (Compositional Wirtinger gradient, Appendix A)**:
   `hasGradientAt_secondStageObj`, `wirtingerDeriv_comp_secondStageObj_eq`,
   `compWirtingerGrad_eq_coord_re_im`, `ae_hasGradientAt_secondStageObj_of_assumptionA`, and
   `ae_hasGradientAt_secondStageObj_of_assumptionAExtended`.
2. **Lemma 2 (Boundedness of Wirtinger cogradient and compositional gradient)**:
   `exists_bound_wirtingerCograd_of_compact`, `exists_bound_wirtingerCograd_of_assumptionA`,
   `exists_bound_wirtingerCograd_of_assumptionAExtended`, and `norm_compWirtingerGrad_le`.
3. **Lemma 3 (Lower-`C²` weak convexity of the sample second-stage value)**:
   `exists_lipschitz_fderiv_secondStageObj_on`,
   `exists_lipschitz_fderiv_secondStageObj_of_isOpen`,
   `exists_isWeaklyConvexOn_secondStageObj_on`,
   `exists_isWeaklyConvexOn_secondStageVal_of_assumptionA`, and
   `exists_isWeaklyConvexOn_secondStageVal_of_assumptionAExtended`.
4. **Theorem 1 (`C¹` regularity, weak concavity, and Danskin integral gradient of `f`)**:
   `aestronglyMeasurable_secondStageVal_of_cont`,
   `firstStageObj_regularity_and_gradient_of_assumptionAExtended` (repaired open-domain
   `AssumptionAExtended`), and `firstStageObj_regularity_and_gradient_interior_of_assumptionA`
   (interior formulation under literal `AssumptionA`).
5. **Zeroth-order channel and compositional gradient bridges**:
   `zoChannelGradApprox_eq_integral_centralGaussianDiff`,
   `zoCompGradApprox_eq_integral_zoSampleGradEst_of_lipschitz`,
   `zoCompGradApprox_eq_integral_zoSampleGradEst`, `norm_zoChannelGradApprox_sub_fderiv_le`,
   `norm_zoCompGradApprox_sub_compWirtingerGrad_le`, and
   `norm_zoCompGradApprox_sub_compWirtingerGrad_le_mul`.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric PaperLib ProbabilityTheory Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section II.C / Appendix A: Compositional Wirtinger Gradient (Lemma 1) -/

section Lemma1

variable {S M_U : ℕ} {Ξ Ω : Type*}

private lemma real_inner_single_right (x : EuclideanSpace ℝ (Fin S)) (s : Fin S) :
    ⟪x, EuclideanSpace.single s (1 : ℝ)⟫ = x s := by
  classical
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single s (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · simp [EuclideanSpace.single, hj.symm]
  · simp [EuclideanSpace.single]

private lemma piLp_sum_apply {𝕜 ι α : Type*} [RCLike 𝕜] (s : Finset α)
    (f : α → EuclideanSpace 𝕜 ι) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, PiLp.zero_apply, Finset.sum_empty]
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma euclideanSpace_real_eq_sum_single (v : EuclideanSpace ℝ (Fin S)) :
    v = ∑ s : Fin S, v s • EuclideanSpace.single s (1 : ℝ) := by
  classical
  ext i
  rw [piLp_sum_apply]
  symm
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · simp [EuclideanSpace.single, hj.symm]
  · simp [EuclideanSpace.single]

private lemma euclideanSpace_complex_eq_sum_single (δ : EuclideanSpace ℂ (Fin M_U)) :
    δ = ∑ m : Fin M_U,
      ((δ m).re • EuclideanSpace.single m (1 : ℂ) +
        (δ m).im • EuclideanSpace.single m Complex.I) := by
  classical
  ext m
  rw [piLp_sum_apply]
  symm
  refine (Finset.sum_eq_single m (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · simp [EuclideanSpace.single, hj.symm]
  · simp [EuclideanSpace.single, Complex.real_smul, Complex.re_add_im]

private lemma cogradPairing_sum_right {ι : Type*} (s : Finset ι)
    (v : EuclideanSpace ℂ (Fin M_U)) (f : ι → EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing v (∑ i ∈ s, f i) = ∑ i ∈ s, cogradPairing v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cogradPairing_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, cogradPairing_add_right, Finset.sum_insert ha, ih]

private lemma two_mul_cogradPairing_wirtingerCograd
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    {W z : EuclideanSpace ℂ (Fin M_U)}
    (hFz : DifferentiableAt ℝ (fun z' ↦ F W z') z) (δ : EuclideanSpace ℂ (Fin M_U)) :
    2 * cogradPairing (wirtingerCograd F W z) δ = fderiv ℝ (fun z' ↦ F W z') z δ := by
  have hofReal : ∀ v : EuclideanSpace ℂ (Fin M_U),
      fderiv ℝ (fun z' ↦ (F W z' : ℂ)) z v = (fderiv ℝ (fun z' ↦ F W z') z v : ℂ) := by
    intro v
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp z hFz.hasFDerivAt).fderiv
    simpa [Function.comp_def] using DFunLike.congr_fun hcomp v
  have hre : ∀ m : Fin M_U,
      2 * cogradPairing (wirtingerCograd F W z) (EuclideanSpace.single m (1 : ℂ)) =
        fderiv ℝ (fun z' ↦ F W z') z (EuclideanSpace.single m (1 : ℂ)) := fun m ↦ by
    rw [cogradPairing_single_real, wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply,
      hofReal, hofReal]
    simp [Complex.mul_re]
  have him : ∀ m : Fin M_U,
      2 * cogradPairing (wirtingerCograd F W z) (EuclideanSpace.single m Complex.I) =
        fderiv ℝ (fun z' ↦ F W z') z (EuclideanSpace.single m Complex.I) := fun m ↦ by
    have hI : Complex.I • EuclideanSpace.single m (1 : ℂ) =
        EuclideanSpace.single m Complex.I := by
      ext j
      by_cases hj : j = m <;> simp [EuclideanSpace.single, hj]
    rw [cogradPairing_single_I, wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply,
      hofReal, hofReal, hI]
    set a := (fderiv ℝ (fun z' ↦ F W z') z (EuclideanSpace.single m (1 : ℂ)) : ℂ)
    set b := (fderiv ℝ (fun z' ↦ F W z') z (EuclideanSpace.single m Complex.I) : ℂ)
    have hhalf : ((2 : ℂ)⁻¹ • (a - Complex.I • b)).im =
        -(2⁻¹ * fderiv ℝ (fun z' ↦ F W z') z (EuclideanSpace.single m Complex.I)) := by
      rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, smul_eq_mul, Complex.mul_im]
      simp [a, b, Complex.mul_im, Complex.mul_re]
    rw [hhalf]
    ring
  conv_lhs => rw [euclideanSpace_complex_eq_sum_single δ]
  conv_rhs => rw [euclideanSpace_complex_eq_sum_single δ]
  rw [cogradPairing_sum_right, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [cogradPairing_add_right, cogradPairing_smul_right, cogradPairing_smul_right,
    mul_add, ← mul_assoc, mul_comm 2 (δ m).re, mul_assoc, hre m,
    ← mul_assoc, mul_comm 2 (δ m).im, mul_assoc, him m, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

private lemma inner_cogradPairing_clm
    (c : EuclideanSpace ℂ (Fin M_U))
    (A : EuclideanSpace ℝ (Fin S) →L[ℝ] EuclideanSpace ℂ (Fin M_U))
    (g v : EuclideanSpace ℝ (Fin S))
    (hg : ∀ s : Fin S, g s = 2 * cogradPairing c (A (EuclideanSpace.single s 1))) :
    ⟪g, v⟫ = 2 * cogradPairing c (A v) := by
  have hinner : ⟪g, v⟫ = ∑ s : Fin S, v s * g s := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun s _ ↦ by simp
  rw [hinner]
  conv_lhs =>
    arg 2; ext s
    rw [hg s, ← mul_assoc, mul_comm (v s) 2, mul_assoc, ← cogradPairing_smul_right, ← map_smul]
  rw [← Finset.mul_sum, ← cogradPairing_sum_right, ← map_sum,
    ← euclideanSpace_real_eq_sum_single v]

private lemma real_inner_compWirtingerGrad
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U))
    (v : EuclideanSpace ℝ (Fin S)) :
    ⟪compWirtingerGrad F H θ w₀ W, v⟫ =
      2 * cogradPairing (wirtingerCograd F W (H θ w₀))
        (fderiv ℝ (fun θ' ↦ H θ' w₀) θ v) :=
  inner_cogradPairing_clm _ _ _ v (compWirtingerGrad_apply F H θ w₀ W)

/-- **Lemma 1 (Compositional Wirtinger gradient)**: when `Function.uncurry F` is real
differentiable at `(W, H θ w₀)` and `H · w₀` is real differentiable at `θ`, the second-stage
objective `θ' ↦ secondStageObj F H θ' w₀ W` has Fréchet gradient `compWirtingerGrad F H θ w₀ W`
at `θ`. -/
theorem hasGradientAt_secondStageObj
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (W, H θ w₀))
    (hH : DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) θ) :
    HasGradientAt (fun θ' ↦ secondStageObj F H θ' w₀ W)
      (compWirtingerGrad F H θ w₀ W) θ := by
  have hFz : DifferentiableAt ℝ (fun z' ↦ F W z') (H θ w₀) :=
    hF.comp (H θ w₀) ((differentiableAt_const W).prodMk differentiableAt_id)
  have hcomp : HasFDerivAt (fun θ' ↦ secondStageObj F H θ' w₀ W)
      ((fderiv ℝ (fun z' ↦ F W z') (H θ w₀)).comp (fderiv ℝ (fun θ' ↦ H θ' w₀) θ)) θ :=
    (hFz.hasFDerivAt.comp θ hH.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun θ' ↦ secondStageObj_apply F H θ' w₀ W)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_compWirtingerGrad,
    two_mul_cogradPairing_wirtingerCograd F hFz]

/-- Appendix A coordinate expansion matching equation (3): `compWirtingerGrad` decomposes into
gradients of `Re (H · w₀)` and `Im (H · w₀)` paired with `Re (∂°F/∂z)` and `Re (j ∂°F/∂z)`. -/
theorem compWirtingerGrad_eq_coord_re_im
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)}
    (hH : DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) θ) (s : Fin S) :
    compWirtingerGrad F H θ w₀ W s =
      2 * ∑ m : Fin M_U,
        (fderiv ℝ (fun θ' ↦ (H θ' w₀ m).re) θ (EuclideanSpace.single s 1) *
            (wirtingerCograd F W (H θ w₀) m).re +
          fderiv ℝ (fun θ' ↦ (H θ' w₀ m).im) θ (EuclideanSpace.single s 1) *
            (Complex.I * wirtingerCograd F W (H θ w₀) m).re) := by
  rw [compWirtingerGrad_apply, cogradPairing_def]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [re_fderiv_apply hH, im_fderiv_apply hH]

/-- Appendix A Wirtinger chain-rule identities: viewing `secondStageObj F H (Re z) w₀ W` on
`EuclideanSpace ℂ (Fin S)`, its coordinate Wirtinger derivative equals both
`(1 / 2) * compWirtingerGrad F H (Re z) w₀ W s` and the real-part Wirtinger chain rule
`2 * Re (∑ m, ∂°F/∂z_m · ∂°H_m/∂z_s)`. -/
theorem wirtingerDeriv_comp_secondStageObj_eq
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (z : EuclideanSpace ℂ (Fin S)) {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)}
    (hF : DifferentiableAt ℝ (Function.uncurry F)
      (W, H (WithLp.toLp 2 fun k ↦ (z k).re) w₀))
    (hH : DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) (WithLp.toLp 2 fun k ↦ (z k).re))
    (s : Fin S) :
    let reVec : EuclideanSpace ℂ (Fin S) → EuclideanSpace ℝ (Fin S) :=
      fun z' ↦ WithLp.toLp 2 fun k ↦ (z' k).re
    TauCeti.wirtingerDeriv (fun z' ↦ (secondStageObj F H (reVec z') w₀ W : ℂ)) z
        (EuclideanSpace.single s 1) =
      (2 : ℂ)⁻¹ * (compWirtingerGrad F H (reVec z) w₀ W s : ℂ) ∧
    TauCeti.wirtingerDeriv (fun z' ↦ (secondStageObj F H (reVec z') w₀ W : ℂ)) z
        (EuclideanSpace.single s 1) =
      ((2 * ∑ m : Fin M_U, (wirtingerCograd F W (H (reVec z) w₀) m *
        TauCeti.wirtingerDeriv (fun z' ↦ H (reVec z') w₀) z
          (EuclideanSpace.single s 1) m).re : ℝ) : ℂ) := by
  classical
  dsimp only
  let reCLM : EuclideanSpace ℂ (Fin S) →L[ℝ] EuclideanSpace ℝ (Fin S) :=
    { toFun := fun z' ↦ WithLp.toLp 2 fun k ↦ (z' k).re
      map_add' := fun a b ↦ by ext k; simp
      map_smul' := fun r a ↦ by ext k; simp
      cont := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ Complex.continuous_re.comp (PiLp.continuous_apply 2 _ k)) }
  have hre_single : reCLM (EuclideanSpace.single s (1 : ℂ)) =
      EuclideanSpace.single s (1 : ℝ) := by
    ext k; by_cases hk : k = s <;> simp [reCLM, EuclideanSpace.single, hk]
  have hre_I_single : reCLM (Complex.I • EuclideanSpace.single s (1 : ℂ)) = 0 := by
    ext k; by_cases hk : k = s <;> simp [reCLM, EuclideanSpace.single, hk]
  have hH_comp : HasFDerivAt (fun z' ↦ H (reCLM z') w₀)
      ((fderiv ℝ (fun θ' ↦ H θ' w₀) (reCLM z)).comp reCLM) z := by
    change HasFDerivAt ((fun θ' ↦ H θ' w₀) ∘ reCLM) _ z
    exact hH.hasFDerivAt.comp z reCLM.hasFDerivAt
  have hG_at : HasGradientAt (fun θ' ↦ secondStageObj F H θ' w₀ W)
      (compWirtingerGrad F H (reCLM z) w₀ W) (reCLM z) :=
    hasGradientAt_secondStageObj hF hH
  have hG_comp : HasFDerivAt
      (fun z' ↦ (secondStageObj F H (reCLM z') w₀ W : ℂ))
      (Complex.ofRealCLM.comp
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S))
          (compWirtingerGrad F H (reCLM z) w₀ W)).comp reCLM)) z := by
    change HasFDerivAt
      (Complex.ofRealCLM ∘ ((fun θ' ↦ secondStageObj F H θ' w₀ W) ∘ reCLM)) _ z
    exact Complex.ofRealCLM.hasFDerivAt.comp z
      (hG_at.hasFDerivAt.comp z reCLM.hasFDerivAt)
  have hwG :
      TauCeti.wirtingerDeriv (fun z' ↦ (secondStageObj F H (reCLM z') w₀ W : ℂ)) z
          (EuclideanSpace.single s (1 : ℂ)) =
        (2 : ℂ)⁻¹ * (compWirtingerGrad F H (reCLM z) w₀ W s : ℂ) := by
    rw [TauCeti.wirtingerDeriv_apply, hG_comp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      InnerProductSpace.toDual_apply_apply, hre_single, hre_I_single, map_zero,
      smul_eq_mul, mul_zero, sub_zero, real_inner_single_right]
  have hwH :
      TauCeti.wirtingerDeriv (fun z' ↦ H (reCLM z') w₀) z (EuclideanSpace.single s (1 : ℂ)) =
        (2 : ℂ)⁻¹ • fderiv ℝ (fun θ' ↦ H θ' w₀) (reCLM z) (EuclideanSpace.single s (1 : ℝ)) := by
    rw [TauCeti.wirtingerDeriv_apply, hH_comp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hre_single, hre_I_single, map_zero,
      smul_zero, sub_zero]
  refine ⟨hwG, ?_⟩
  change TauCeti.wirtingerDeriv (fun z' ↦ (secondStageObj F H (reCLM z') w₀ W : ℂ)) z
      (EuclideanSpace.single s (1 : ℂ)) =
    ((2 * ∑ m : Fin M_U, (wirtingerCograd F W (H (reCLM z) w₀) m *
      TauCeti.wirtingerDeriv (fun z' ↦ H (reCLM z') w₀) z
        (EuclideanSpace.single s (1 : ℂ)) m).re : ℝ) : ℂ)
  rw [hwG, hwH]
  have hpair :
      2 * ∑ m : Fin M_U, (wirtingerCograd F W (H (reCLM z) w₀) m *
          ((2 : ℂ)⁻¹ • fderiv ℝ (fun θ' ↦ H θ' w₀) (reCLM z)
            (EuclideanSpace.single s (1 : ℝ))) m).re =
        (2 : ℝ)⁻¹ * compWirtingerGrad F H (reCLM z) w₀ W s := by
    simp_rw [mul_comm (wirtingerCograd F W (H (reCLM z) w₀) _)]
    rw [compWirtingerGrad_apply, ← cogradPairing_eq_re_sum]
    have hsmul : ((2 : ℂ)⁻¹ • fderiv ℝ (fun θ' ↦ H θ' w₀) (reCLM z)
        (EuclideanSpace.single s (1 : ℝ))) =
        (2 : ℝ)⁻¹ • fderiv ℝ (fun θ' ↦ H θ' w₀) (reCLM z) (EuclideanSpace.single s (1 : ℝ)) := by
      ext m; simp [Complex.real_smul]
    rw [hsmul, cogradPairing_smul_right]; ring
  rw [hpair]; push_cast; ring

/-- `P`-almost-everywhere compositional gradient under `AssumptionA` for any `θ ∈ 𝒰` and `W`. -/
theorem ae_hasGradientAt_secondStageObj_of_assumptionA [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ 𝒰) (W : EuclideanSpace ℂ (Fin M_U)) :
    ∀ᵐ ξ ∂P, HasGradientAt (fun θ' ↦ secondStageObj F H θ' (ω ξ) W)
      (compWirtingerGrad F H θ (ω ξ) W) θ := by
  rw [assumptionA_iff] at hA
  rcases hA with ⟨hF, _, ⟨h𝒰, _, _, _, _, _, hae⟩, _, _⟩
  filter_upwards [hae] with ξ ⟨hHcd, _⟩
  exact hasGradientAt_secondStageObj (hF.differentiable (by norm_num) (W, H θ (ω ξ)))
    ((hHcd.contDiffAt (h𝒰.mem_nhds hθ)).differentiableAt (by norm_num))

/-- `P`-almost-everywhere compositional gradient under `AssumptionAExtended` for any `θ ∈ Θ'`
and `W`. -/
theorem ae_hasGradientAt_secondStageObj_of_assumptionAExtended [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ Θ') (W : EuclideanSpace ℂ (Fin M_U)) :
    ∀ᵐ ξ ∂P, HasGradientAt (fun θ' ↦ secondStageObj F H θ' (ω ξ) W)
      (compWirtingerGrad F H θ (ω ξ) W) θ := by
  have hθ𝒰 : θ ∈ 𝒰 := by rw [assumptionAExtended_iff] at hA; exact hA.2.2.1.2.2.2.2.1 hθ
  exact ae_hasGradientAt_secondStageObj_of_assumptionA hA.toAssumptionA hθ𝒰 W

end Lemma1

/-! ### Section II.C: Boundedness of Wirtinger Cogradient (Lemma 2) -/

section Lemma2

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- **Lemma 2 (Compact Wirtinger cogradient bound)**: if `F` is `C¹` and `Wset` is compact,
then `‖wirtingerCograd F W z‖` is bounded by a positive constant uniformly on
`Wset ×ˢ Metric.closedBall 0 B_H`. -/
theorem exists_bound_wirtingerCograd_of_compact
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} (hWc : IsCompact Wset) (B_H : ℝ) :
    ∃ B_F > 0, ∀ W ∈ Wset, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M_U)) B_H,
      ‖wirtingerCograd F W z‖ ≤ B_F := by
  have hK : IsCompact (Wset ×ˢ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M_U)) B_H) :=
    hWc.prod (isCompact_closedBall 0 B_H)
  obtain ⟨B_raw, hB_raw⟩ := (hK.image ((continuous_wirtingerCograd hF).norm)).bddAbove
  refine ⟨max B_raw 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun W hW z hz ↦ ?_⟩
  exact (hB_raw ⟨(W, z), ⟨hW, hz⟩, rfl⟩).trans (le_max_left _ _)

/-- **Lemma 2 (`AssumptionA`)**: there exists `B_F > 0` such that for every `θ ∈ Θ` and
`W ∈ Wset`, `‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F` holds `P`-almost everywhere. -/
theorem exists_bound_wirtingerCograd_of_assumptionA [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∃ B_F > 0, ∀ θ ∈ Θ, ∀ W ∈ Wset, ∀ᵐ ξ ∂P,
      ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F := by
  rw [assumptionA_iff] at hA
  rcases hA with ⟨hF, ⟨_, _, _, hWc, _⟩, ⟨_, _, _, _, _, _, hae⟩, _, _⟩
  obtain ⟨B_F, hBF, hbound⟩ :=
    exists_bound_wirtingerCograd_of_compact (hF.of_le (by norm_num)) hWc B_H
  exact ⟨B_F, hBF, fun θ hθ W hW ↦ hae.mono fun ξ h ↦
    hbound W hW (H θ (ω ξ)) (mem_closedBall_zero_iff.2 (h.2.1 θ hθ))⟩

/-- **Lemma 2 (`AssumptionAExtended`)**: uniform Wirtinger cogradient bound `B_F > 0` across the
open extension `Θ'`. -/
theorem exists_bound_wirtingerCograd_of_assumptionAExtended [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∃ B_F > 0, ∀ θ ∈ Θ', ∀ W ∈ Wset, ∀ᵐ ξ ∂P,
      ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F := by
  rw [assumptionAExtended_iff] at hA
  rcases hA with ⟨hF, ⟨_, _, _, hWc, _⟩, ⟨_, _, _, _, _, _, _, _, _, hae⟩, _, _⟩
  obtain ⟨B_F, hBF, hbound⟩ :=
    exists_bound_wirtingerCograd_of_compact (hF.of_le (by norm_num)) hWc B_H
  exact ⟨B_F, hBF, fun θ hθ W hW ↦ hae.mono fun ξ h ↦
    hbound W hW (H θ (ω ξ)) (mem_closedBall_zero_iff.2 (h.2.1 θ hθ))⟩

/-- Norm bound on the compositional gradient `‖compWirtingerGrad F H θ w₀ W‖ ≤ 2 * B_F * L_H0`
from a Wirtinger cogradient bound `B_F` and channel Jacobian norm bound `L_H0`. -/
theorem norm_compWirtingerGrad_le
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)}
    {B_F L_H0 : ℝ}
    (hBF : ‖wirtingerCograd F W (H θ w₀)‖ ≤ B_F)
    (hLH : ‖fderiv ℝ (fun θ' ↦ H θ' w₀) θ‖ ≤ L_H0) :
    ‖compWirtingerGrad F H θ w₀ W‖ ≤ 2 * B_F * L_H0 := by
  have hB0 : 0 ≤ B_F := (norm_nonneg _).trans hBF
  have hL0 : 0 ≤ L_H0 := (norm_nonneg _).trans hLH
  set g := compWirtingerGrad F H θ w₀ W
  rcases eq_or_ne g 0 with hg0 | hg0
  · rw [hg0, norm_zero]; positivity
  have hsq : ‖g‖ ^ 2 ≤ (2 * B_F * L_H0) * ‖g‖ := by
    calc ‖g‖ ^ 2
        = ⟪g, g⟫ := (real_inner_self_eq_norm_sq g).symm
      _ ≤ |⟪g, g⟫| := le_abs_self _
      _ = 2 * |cogradPairing (wirtingerCograd F W (H θ w₀))
            (fderiv ℝ (fun θ' ↦ H θ' w₀) θ g)| := by
          rw [real_inner_compWirtingerGrad, abs_mul, abs_two]
      _ ≤ 2 * (‖fderiv ℝ (fun θ' ↦ H θ' w₀) θ g‖ * ‖wirtingerCograd F W (H θ w₀)‖) := by
          gcongr; exact abs_cogradPairing_le _ _
      _ ≤ 2 * ((L_H0 * ‖g‖) * B_F) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ g).trans
            (mul_le_mul_of_nonneg_right hLH (norm_nonneg g))
      _ = (2 * B_F * L_H0) * ‖g‖ := by ring
  have hpos : 0 < ‖g‖ := norm_pos_iff.2 hg0
  nlinarith

end Lemma2

/-! ### Section II.C: Weak Convexity of the Sample Second-Stage Function (Lemma 3) -/

section Lemma3

variable {S M_U : ℕ} {Ξ Ω : Type*}

private lemma exists_uniform_fderiv_bounds_of_contDiff_two
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} (hWc : IsCompact Wset) (B_H : ℝ) :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0,
      (∀ W ∈ Wset, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M_U)) B_H,
        ‖fderiv ℝ (fun z' ↦ F W z') z‖ ≤ M₁) ∧
      (∀ W ∈ Wset,
        ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M_U)) B_H,
        ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M_U)) B_H,
        ‖fderiv ℝ (fun z' ↦ F W z') z₁ - fderiv ℝ (fun z' ↦ F W z') z₂‖ ≤ M₂ * ‖z₁ - z₂‖) := by
  let E := EuclideanSpace ℂ (Fin M_U)
  let ι : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  let P₁ : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip ι
  let g : E × E → (E × E →L[ℝ] ℝ) := fderiv ℝ (Function.uncurry F)
  have hg1 : ContDiff ℝ 1 g := hF.fderiv_right (m := 1) (by norm_num)
  have hinr : ∀ W z : E, HasFDerivAt (fun z' : E ↦ (W, z')) ι z := fun W z ↦ by
    have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] E) (ContinuousLinearMap.id ℝ E) = ι := by
      ext <;> simp [ι]
    exact ((hasFDerivAt_const W z).prodMk (hasFDerivAt_id z)).congr_fderiv heq
  have hD2F : ∀ W z : E, fderiv ℝ (fun z' ↦ F W z') z = P₁ (g (W, z)) := fun W z ↦
    ((hF.differentiable (by norm_num) (W, z)).hasFDerivAt.comp z (hinr W z)).fderiv
  have hK : IsCompact (Wset ×ˢ Metric.closedBall (0 : E) B_H) :=
    hWc.prod (isCompact_closedBall 0 B_H)
  obtain ⟨M₁_raw, hM₁_raw⟩ :=
    (hK.image (P₁.continuous.comp (hF.continuous_fderiv (by norm_num))).norm).bddAbove
  let T : (E × E →L[ℝ] (E × E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ E (E × E →L[ℝ] ℝ) (E →L[ℝ] ℝ) P₁).comp
      ((ContinuousLinearMap.compL ℝ E (E × E) (E × E →L[ℝ] ℝ)).flip ι)
  obtain ⟨M₂_raw, hM₂_raw⟩ :=
    (hK.image (T.continuous.comp (hg1.continuous_fderiv one_ne_zero)).norm).bddAbove
  refine ⟨max M₁_raw 0, le_max_right _ _, max M₂_raw 0, le_max_right _ _, ?_, ?_⟩
  · intro W hW z hz
    rw [hD2F W z]
    exact (hM₁_raw ⟨(W, z), ⟨hW, hz⟩, rfl⟩).trans (le_max_left _ _)
  · intro W hW z₁ hz₁ z₂ hz₂
    rw [hD2F W z₁, hD2F W z₂]
    have hdiff_D : ∀ z ∈ Metric.closedBall (0 : E) B_H,
        HasFDerivWithinAt (fun z' ↦ P₁ (g (W, z')))
          (T (fderiv ℝ g (W, z))) (Metric.closedBall (0 : E) B_H) z := fun z _ ↦
      (P₁.hasFDerivAt.comp z ((hg1.differentiable one_ne_zero (W, z)).hasFDerivAt.comp z
        (hinr W z))).hasFDerivWithinAt
    have hbound_D : ∀ z ∈ Metric.closedBall (0 : E) B_H,
        ‖T (fderiv ℝ g (W, z))‖ ≤ max M₂_raw 0 := fun z hz ↦
      (hM₂_raw ⟨(W, z), ⟨hW, hz⟩, rfl⟩).trans (le_max_left _ _)
    exact (convex_closedBall (0 : E) B_H).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff_D hbound_D hz₂ hz₁

/-- **Lemma 3 (Uniform Lipschitz Fréchet derivative of `secondStageObj`)**: under a bound
`‖fderiv ℝ (H · w₀) θ‖ ≤ L_H0` on `C` (and `L_H1`-Lipschitzness of `fderiv ℝ (H · w₀)` on `C`),
there is a uniform constant `L_comp > 0` independent of `(w₀, W ∈ Wset)` such that
`fderiv ℝ (secondStageObj F H · w₀ W)` is `L_comp`-Lipschitz on `C`. -/
theorem exists_lipschitz_fderiv_secondStageObj_on
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} (hWc : IsCompact Wset) (B_H L_H0 L_H1 : ℝ) :
    ∃ L_comp > 0, ∀ (w₀ : Ω) {W : EuclideanSpace ℂ (Fin M_U)}
      {C : Set (EuclideanSpace ℝ (Fin S))}
      {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)},
      W ∈ Wset →
      (∀ θ ∈ C, ‖H θ w₀‖ ≤ B_H) →
      (∀ θ ∈ C, DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) θ) →
      (∀ θ ∈ C, ‖fderiv ℝ (fun θ' ↦ H θ' w₀) θ‖ ≤ L_H0) →
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C, ‖H θ₁ w₀ - H θ₂ w₀‖ ≤ L_H0 * ‖θ₁ - θ₂‖) →
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C,
        ‖fderiv ℝ (fun θ' ↦ H θ' w₀) θ₁ - fderiv ℝ (fun θ' ↦ H θ' w₀) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖) →
      ∀ θ₁ ∈ C, ∀ θ₂ ∈ C,
        ‖fderiv ℝ (fun θ' ↦ secondStageObj F H θ' w₀ W) θ₁ -
            fderiv ℝ (fun θ' ↦ secondStageObj F H θ' w₀ W) θ₂‖ ≤ L_comp * ‖θ₁ - θ₂‖ := by
  obtain ⟨M₁, hM₁, M₂, hM₂, hbd1, hbd2⟩ :=
    exists_uniform_fderiv_bounds_of_contDiff_two hF hWc B_H
  refine ⟨max (M₁ * |L_H1| + M₂ * |L_H0| * |L_H0|) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun w₀ {W C H} hW hHbd hHdiff hDf hHlip0 hHlip1 θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  have hf_eq : ∀ θ ∈ C,
      fderiv ℝ (fun θ' ↦ secondStageObj F H θ' w₀ W) θ =
        (fderiv ℝ (fun z' ↦ F W z') (H θ w₀)).comp (fderiv ℝ (fun θ' ↦ H θ' w₀) θ) := by
    intro θ hθ
    have hFz : DifferentiableAt ℝ (fun z' ↦ F W z') (H θ w₀) :=
      (hF.differentiable (by norm_num) (W, H θ w₀)).comp (H θ w₀)
        ((differentiableAt_const W).prodMk differentiableAt_id)
    exact ((hFz.hasFDerivAt.comp θ (hHdiff θ hθ).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun θ' ↦ secondStageObj_apply F H θ' w₀ W)).fderiv
  rw [hf_eq θ₁ hθ₁, hf_eq θ₂ hθ₂]
  set A₁ := fderiv ℝ (fun z' ↦ F W z') (H θ₁ w₀)
  set A₂ := fderiv ℝ (fun z' ↦ F W z') (H θ₂ w₀)
  set D₁ := fderiv ℝ (fun θ' ↦ H θ' w₀) θ₁
  set D₂ := fderiv ℝ (fun θ' ↦ H θ' w₀) θ₂
  have hsplit : A₁.comp D₁ - A₂.comp D₂ = A₁.comp (D₁ - D₂) + (A₁ - A₂).comp D₂ := by
    ext v; simp [ContinuousLinearMap.comp_apply]
  have h1 : ‖A₁.comp (D₁ - D₂)‖ ≤ M₁ * (|L_H1| * ‖θ₁ - θ₂‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      mul_le_mul (hbd1 W hW _ (mem_closedBall_zero_iff.2 (hHbd θ₁ hθ₁)))
        ((hHlip1 θ₁ hθ₁ θ₂ hθ₂).trans
          (mul_le_mul_of_nonneg_right (le_abs_self L_H1) (norm_nonneg _)))
        (norm_nonneg _) hM₁
  have h2 : ‖(A₁ - A₂).comp D₂‖ ≤ (M₂ * (|L_H0| * ‖θ₁ - θ₂‖)) * |L_H0| := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul ?_ ((hDf θ₂ hθ₂).trans (le_abs_self L_H0)) (norm_nonneg _)
      (mul_nonneg hM₂ (mul_nonneg (abs_nonneg L_H0) (norm_nonneg _)))
    exact (hbd2 W hW _ (mem_closedBall_zero_iff.2 (hHbd θ₁ hθ₁)) _
      (mem_closedBall_zero_iff.2 (hHbd θ₂ hθ₂))).trans
      (mul_le_mul_of_nonneg_left ((hHlip0 θ₁ hθ₁ θ₂ hθ₂).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L_H0) (norm_nonneg _))) hM₂)
  calc ‖A₁.comp D₁ - A₂.comp D₂‖
      ≤ ‖A₁.comp (D₁ - D₂)‖ + ‖(A₁ - A₂).comp D₂‖ := hsplit ▸ norm_add_le _ _
    _ ≤ M₁ * (|L_H1| * ‖θ₁ - θ₂‖) + (M₂ * (|L_H0| * ‖θ₁ - θ₂‖)) * |L_H0| := add_le_add h1 h2
    _ = (M₁ * |L_H1| + M₂ * |L_H0| * |L_H0|) * ‖θ₁ - θ₂‖ := by ring
    _ ≤ max (M₁ * |L_H1| + M₂ * |L_H0| * |L_H0|) 1 * ‖θ₁ - θ₂‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

private lemma norm_fderiv_le_of_lipschitz_on_isOpen
    {H₀ : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℂ (Fin M_U)}
    {C : Set (EuclideanSpace ℝ (Fin S))} (hCo : IsOpen C) {L : ℝ} (hL : 0 ≤ L)
    (hdiff : ∀ θ ∈ C, DifferentiableAt ℝ H₀ θ)
    (hlip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, ‖H₀ θ₁ - H₀ θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {θ : EuclideanSpace ℝ (Fin S)} (hθ : θ ∈ C) :
    ‖fderiv ℝ H₀ θ‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ H₀ (θ + t • v)) (fderiv ℝ H₀ θ v) 0 := by
    have ha : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have hfd : HasFDerivAt H₀ (fderiv ℝ H₀ θ) (θ + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hdiff θ hθ).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 ha
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), θ + t • v ∈ C := nhdsWithin_le_nhds
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_mem
      (by simpa using hCo.mem_nhds hθ))
  have hbd : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖(t - 0)⁻¹ • (H₀ (θ + t • v) - H₀ θ)‖ ≤ L * ‖v‖ := by
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht hne
    have ht0 : t ≠ 0 := hne
    have h := hlip (θ + t • v) ht θ hθ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    rw [sub_zero, norm_smul, norm_inv, Real.norm_eq_abs]
    calc |t|⁻¹ * ‖H₀ (θ + t • v) - H₀ θ‖
        ≤ |t|⁻¹ * (L * (|t| * ‖v‖)) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (abs_nonneg _))
      _ = L * ‖v‖ := by field_simp [abs_ne_zero.2 ht0]
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖(t - 0)⁻¹ • (H₀ (θ + t • v) - H₀ θ)‖) (𝓝[≠] 0)
      (𝓝 ‖fderiv ℝ H₀ θ v‖) := by
    simpa [slope, vsub_eq_sub, zero_smul, add_zero] using
      (hasDerivAt_iff_tendsto_slope.1 hline).norm
  exact le_of_tendsto hnorm_lim hbd

/-- **Lemma 3 (Open-domain Lipschitz Fréchet derivative of `secondStageObj`)**: on open `C`,
Lipschitz continuity of `H · w₀` and `fderiv ℝ (H · w₀)` implies `L_comp`-Lipschitz Fréchet
derivative of `secondStageObj F H · w₀ W` on `C` without an extra operator-norm hypothesis. -/
theorem exists_lipschitz_fderiv_secondStageObj_of_isOpen
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} (hWc : IsCompact Wset)
    {B_H L_H0 L_H1 : ℝ} (hL0 : 0 ≤ L_H0) :
    ∃ L_comp > 0, ∀ (w₀ : Ω) {W : EuclideanSpace ℂ (Fin M_U)}
      {C : Set (EuclideanSpace ℝ (Fin S))}
      {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)},
      IsOpen C → W ∈ Wset →
      (∀ θ ∈ C, ‖H θ w₀‖ ≤ B_H) →
      (∀ θ ∈ C, DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) θ) →
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C, ‖H θ₁ w₀ - H θ₂ w₀‖ ≤ L_H0 * ‖θ₁ - θ₂‖) →
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C,
        ‖fderiv ℝ (fun θ' ↦ H θ' w₀) θ₁ - fderiv ℝ (fun θ' ↦ H θ' w₀) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖) →
      ∀ θ₁ ∈ C, ∀ θ₂ ∈ C,
        ‖fderiv ℝ (fun θ' ↦ secondStageObj F H θ' w₀ W) θ₁ -
            fderiv ℝ (fun θ' ↦ secondStageObj F H θ' w₀ W) θ₂‖ ≤ L_comp * ‖θ₁ - θ₂‖ := by
  obtain ⟨L_comp, hLcomp, hmain⟩ :=
    exists_lipschitz_fderiv_secondStageObj_on hF hWc B_H L_H0 L_H1
  refine ⟨L_comp, hLcomp, fun w₀ {W C H} hCo hW hHbd hHdiff hHlip0 hHlip1 ↦ ?_⟩
  exact hmain w₀ hW hHbd hHdiff
    (fun θ hθ ↦ norm_fderiv_le_of_lipschitz_on_isOpen hCo hL0 hHdiff hHlip0 hθ) hHlip0 hHlip1

/-- **Lemma 3 (Uniform weak convexity of `secondStageObj` on arbitrary convex `C`)**: works on
any convex set `C` (without requiring `C` to be open) via 1D restriction along line segments. -/
theorem exists_isWeaklyConvexOn_secondStageObj_on
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} (hWc : IsCompact Wset) (B_H L_H0 L_H1 : ℝ) :
    ∃ rho_hat > 0, ∀ (w₀ : Ω) {W : EuclideanSpace ℂ (Fin M_U)}
      {C : Set (EuclideanSpace ℝ (Fin S))}
      {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)},
      Convex ℝ C → W ∈ Wset →
      (∀ θ ∈ C, ‖H θ w₀‖ ≤ B_H) →
      (∀ θ ∈ C, DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) θ) →
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C, ‖H θ₁ w₀ - H θ₂ w₀‖ ≤ L_H0 * ‖θ₁ - θ₂‖) →
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C,
        ‖fderiv ℝ (fun θ' ↦ H θ' w₀) θ₁ - fderiv ℝ (fun θ' ↦ H θ' w₀) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖) →
      NonsmoothOptimization.IsWeaklyConvexOn rho_hat C
        (fun θ ↦ secondStageObj F H θ w₀ W) := by
  obtain ⟨M₁, hM₁, M₂, hM₂, hbd1, hbd2⟩ :=
    exists_uniform_fderiv_bounds_of_contDiff_two hF hWc B_H
  let K0 : ℝ := max (M₁ * |L_H1| + M₂ * |L_H0| * |L_H0|) 1
  have hK0_pos : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K0, hK0_pos, fun w₀ {W C H} hC hW hHbd hHdiff hHlip0 hHlip1 ↦ ?_⟩
  rw [NonsmoothOptimization.isWeaklyConvexOn_iff]
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let γ : ℝ → EuclideanSpace ℝ (Fin S) := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    have h := hC hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    rwa [show (1 - t) • x + t • y = γ t by simp only [γ]; module] at h
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦
    (((hasDerivAt_id t).smul_const (y - x)).const_add x).congr_deriv (one_smul ℝ _)
  let g : ℝ → ℝ := fun t ↦ secondStageObj F H (γ t) w₀ W
  let g' : ℝ → ℝ := fun t ↦
    fderiv ℝ (fun z' ↦ F W z') (H (γ t) w₀) (fderiv ℝ (fun θ' ↦ H θ' w₀) (γ t) (y - x))
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hFz : DifferentiableAt ℝ (fun z' ↦ F W z') (H (γ t) w₀) :=
      (hF.differentiable (by norm_num) (W, H (γ t) w₀)).comp (H (γ t) w₀)
        ((differentiableAt_const W).prodMk differentiableAt_id)
    exact ((hFz.hasFDerivAt.comp (γ t) (hHdiff (γ t) (hγ_mem t ht)).hasFDerivAt).comp_hasDerivAt
      t (hγ_deriv t)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ secondStageObj_apply F H (γ s) w₀ W)
  have hline_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun θ' ↦ H θ' w₀) (γ t) (y - x)‖ ≤ |L_H0| * ‖y - x‖ := fun t ht ↦ by
    have hslope := hasDerivAt_iff_tendsto_slope.1
      ((hHdiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
    have hne_I : (𝓝[Icc (0 : ℝ) 1 \ {t}] t).NeBot := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hnb : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
        exact hnb.mono (nhdsWithin_mono 1
          (show Ico (0 : ℝ) 1 ⊆ Icc 0 1 \ {1} from fun _ hs ↦ ⟨⟨hs.1, hs.2.le⟩, hs.2.ne⟩))
      · have hnb : (𝓝[Ioc t 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ioc ht1.ne]; exact left_mem_Icc.2 ht1.le)
        exact hnb.mono (nhdsWithin_mono t
          (show Ioc t 1 ⊆ Icc 0 1 \ {t} from fun _ hs ↦
            ⟨⟨ht.1.trans hs.1.le, hs.2⟩, hs.1.ne'⟩))
    have hslope_bd : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1 \ {t}] t,
        ‖(s - t)⁻¹ • (H (γ s) w₀ - H (γ t) w₀)‖ ≤ |L_H0| * ‖y - x‖ := by
      filter_upwards [self_mem_nhdsWithin] with s ⟨hsI, hst⟩
      have hst0 : s - t ≠ 0 := sub_ne_zero.2 hst
      have h := hHlip0 (γ s) (hγ_mem s hsI) (γ t) (hγ_mem t ht)
      rw [show γ s - γ t = (s - t) • (y - x) by simp only [γ]; module,
        norm_smul, Real.norm_eq_abs] at h
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
      calc |s - t|⁻¹ * ‖H (γ s) w₀ - H (γ t) w₀‖
          ≤ |s - t|⁻¹ * (|L_H0| * (|s - t| * ‖y - x‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg _))
            exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self L_H0)
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
        _ = |L_H0| * ‖y - x‖ := by field_simp [abs_ne_zero.2 hst0]
    have hsub : Icc (0 : ℝ) 1 \ {t} ⊆ ({t}ᶜ : Set ℝ) := fun _ h ↦ h.2
    exact le_of_tendsto (hslope.norm.mono_left (nhdsWithin_mono t hsub)) hslope_bd
  have hg'_lip : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      ‖g' t₁ - g' t₂‖ ≤ (K0 * ‖y - x‖ ^ 2) * ‖t₁ - t₂‖ := fun t₁ ht₁ t₂ ht₂ ↦ by
    set A₁ := fderiv ℝ (fun z' ↦ F W z') (H (γ t₁) w₀)
    set A₂ := fderiv ℝ (fun z' ↦ F W z') (H (γ t₂) w₀)
    set v₁ := fderiv ℝ (fun θ' ↦ H θ' w₀) (γ t₁) (y - x)
    set v₂ := fderiv ℝ (fun θ' ↦ H θ' w₀) (γ t₂) (y - x)
    have hγdiff : ‖γ t₁ - γ t₂‖ = ‖t₁ - t₂‖ * ‖y - x‖ := by
      rw [show γ t₁ - γ t₂ = (t₁ - t₂) • (y - x) by simp only [γ]; module, norm_smul]
    have h1 : ‖A₁ (v₁ - v₂)‖ ≤ M₁ * (|L_H1| * ‖t₁ - t₂‖ * ‖y - x‖ ^ 2) := by
      refine (A₁.le_opNorm _).trans (mul_le_mul
        (hbd1 W hW _ (mem_closedBall_zero_iff.2 (hHbd (γ t₁) (hγ_mem t₁ ht₁)))) ?_
        (norm_nonneg _) hM₁)
      rw [show v₁ - v₂ = (fderiv ℝ (fun θ' ↦ H θ' w₀) (γ t₁) -
        fderiv ℝ (fun θ' ↦ H θ' w₀) (γ t₂)) (y - x) by simp [v₁, v₂]]
      have hl := (hHlip1 (γ t₁) (hγ_mem t₁ ht₁) (γ t₂) (hγ_mem t₂ ht₂)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L_H1) (norm_nonneg _))
      rw [hγdiff] at hl
      exact (ContinuousLinearMap.le_opNorm _ (y - x)).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (y - x))])
    have h2 : ‖(A₁ - A₂) v₂‖ ≤ M₂ * |L_H0| * |L_H0| * ‖t₁ - t₂‖ * ‖y - x‖ ^ 2 := by
      refine ((A₁ - A₂).le_opNorm _).trans ?_
      have hh := (hHlip0 (γ t₁) (hγ_mem t₁ ht₁) (γ t₂) (hγ_mem t₂ ht₂)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L_H0) (norm_nonneg _))
      rw [hγdiff] at hh
      have hA : ‖A₁ - A₂‖ ≤ M₂ * (|L_H0| * (‖t₁ - t₂‖ * ‖y - x‖)) :=
        (hbd2 W hW _ (mem_closedBall_zero_iff.2 (hHbd (γ t₁) (hγ_mem t₁ ht₁))) _
          (mem_closedBall_zero_iff.2 (hHbd (γ t₂) (hγ_mem t₂ ht₂)))).trans
          (mul_le_mul_of_nonneg_left hh hM₂)
      exact (mul_le_mul hA (hline_bd t₂ ht₂) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsplit : g' t₁ - g' t₂ = A₁ (v₁ - v₂) + (A₁ - A₂) v₂ := by simp [g', A₁, A₂, v₁, v₂]
    have hle12 : ‖g' t₁ - g' t₂‖ ≤
        (M₁ * |L_H1| + M₂ * |L_H0| * |L_H0|) * ‖y - x‖ ^ 2 * ‖t₁ - t₂‖ := by
      have htri : ‖g' t₁ - g' t₂‖ ≤ ‖A₁ (v₁ - v₂)‖ + ‖(A₁ - A₂) v₂‖ := hsplit ▸ norm_add_le _ _
      linarith
    exact hle12.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (norm_nonneg _))
  have hwc_1d : NonsmoothOptimization.IsWeaklyConvexOn (K0 * ‖y - x‖ ^ 2) (Icc (0 : ℝ) 1) g := by
    refine NonsmoothOptimization.IsWeaklyConvexOn.of_fderiv_lipschitzOn
      (convex_Icc 0 1) (mul_nonneg hK0_pos.le (sq_nonneg _))
      (f' := fun t ↦ (g' t) • ContinuousLinearMap.id ℝ ℝ)
      (fun t ht ↦ (hg_deriv t ht).hasFDerivAt.congr_fderiv (by ext; simp [mul_comm]))
      (fun t₁ ht₁ t₂ ht₂ ↦ by
        rw [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one]
        exact hg'_lip t₁ ht₁ t₂ ht₂)
  have hsec := (NonsmoothOptimization.isWeaklyConvexOn_iff.1 hwc_1d).2
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one, norm_zero, zero_pow two_ne_zero,
    norm_one, one_pow, Real.norm_eq_abs, abs_of_nonneg hb] at hsec
  have ha_eq : a = 1 - b := by linarith
  have hmid_eq : γ b = a • x + b • y := by rw [ha_eq]; simp only [γ]; module
  have hnorm_combo : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖y - x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    have ha1 : a * ‖x‖ ^ 2 = (a + b) * (a * ‖x‖ ^ 2) := by rw [hab, one_mul]
    have hb1 : b * ‖y‖ ^ 2 = (a + b) * (b * ‖y‖ ^ 2) := by rw [hab, one_mul]
    rw [real_inner_comm y x]; linarith
  rw [show g 0 = secondStageObj F H x w₀ W by simp [g, γ],
    show g 1 = secondStageObj F H y w₀ W by simp [g, γ],
    show g b = secondStageObj F H (a • x + b • y) w₀ W by simp [g, hmid_eq]] at hsec
  have hb_sq : b ^ 2 - b = -a * b := by rw [ha_eq]; ring
  have hquad : K0 / 2 * (-a * b * ‖y - x‖ ^ 2) =
      K0 * ‖y - x‖ ^ 2 / 2 * b ^ 2 - b * (K0 * ‖y - x‖ ^ 2 / 2) := by
    linear_combination -(K0 * ‖y - x‖ ^ 2 / 2) * hb_sq
  rw [hnorm_combo]
  linarith

private lemma ae_isWeaklyConvexOn_secondStageVal_of_ae [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {C 𝒰 : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {B_H L_H0 L_H1 : ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hWc : IsCompact Wset) (hWne : Wset.Nonempty) (hCc : Convex ℝ C) (h𝒰 : IsOpen 𝒰) (hC𝒰 : C ⊆ 𝒰)
    (hae : ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
      (∀ θ ∈ C, ‖H θ (ω ξ)‖ ≤ B_H) ∧
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C, ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
      (∀ θ₁ ∈ C, ∀ θ₂ ∈ C,
        ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖)) :
    ∃ rho_hat > 0, ∀ᵐ ξ ∂P,
      NonsmoothOptimization.IsWeaklyConvexOn rho_hat C
        (fun θ ↦ secondStageVal F Wset H θ (ω ξ)) := by
  obtain ⟨rho_hat, hrho_pos, hobj⟩ :=
    exists_isWeaklyConvexOn_secondStageObj_on hF hWc B_H L_H0 L_H1
  refine ⟨rho_hat, hrho_pos, ?_⟩
  filter_upwards [hae] with ξ ⟨hHcd, hHbd, hHlip0, hHlip1⟩
  have hHdiff : ∀ θ ∈ C, DifferentiableAt ℝ (fun θ' ↦ H θ' (ω ξ)) θ := fun θ hθ ↦
    (hHcd.contDiffAt (h𝒰.mem_nhds (hC𝒰 hθ))).differentiableAt (by norm_num)
  have hwc_fam : ∀ W ∈ Wset,
      NonsmoothOptimization.IsWeaklyConvexOn rho_hat C
        (fun θ ↦ secondStageObj F H θ (ω ξ) W) := fun W hW ↦
    hobj (ω ξ) hCc hW hHbd hHdiff hHlip0 hHlip1
  have hcontW : ∀ θ, Continuous (fun W ↦ secondStageObj F H θ (ω ξ) W) := fun θ ↦ by
    have hfn : (fun W ↦ secondStageObj F H θ (ω ξ) W) = fun W ↦ F W (H θ (ω ξ)) :=
      funext fun W ↦ secondStageObj_apply F H θ (ω ξ) W
    rw [hfn]
    exact hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hbd : ∀ θ ∈ C, BddAbove ((fun W ↦ secondStageObj F H θ (ω ξ) W) '' Wset) := fun θ _ ↦
    (hWc.image (hcontW θ)).bddAbove
  have hval_eq : (fun θ ↦ secondStageVal F Wset H θ (ω ξ)) =
      fun θ ↦ sSup ((fun W ↦ secondStageObj F H θ (ω ξ) W) '' Wset) := funext fun θ ↦ by
    simp only [secondStageObj_apply, secondStageVal_apply]
  rw [hval_eq]
  exact NonsmoothOptimization.isWeaklyConvexOn_sSup_of_uniform hWne hCc hwc_fam hbd

/-- **Lemma 3 (`AssumptionA`)**: there exists a deterministic modulus `rho_hat > 0` such that
`θ ↦ secondStageVal F Wset H θ (ω ξ)` is `rho_hat`-weakly convex on `Θ` `P`-a.e. -/
theorem exists_isWeaklyConvexOn_secondStageVal_of_assumptionA [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∃ rho_hat > 0, ∀ᵐ ξ ∂P,
      NonsmoothOptimization.IsWeaklyConvexOn rho_hat Θ
        (fun θ ↦ secondStageVal F Wset H θ (ω ξ)) := by
  rw [assumptionA_iff] at hA
  rcases hA with ⟨hF, ⟨_, hΘconv, _, hWc, hWne⟩, ⟨h𝒰, hΘ𝒰, _, _, _, _, hae⟩, _, _⟩
  exact ae_isWeaklyConvexOn_secondStageVal_of_ae hF hWc hWne hΘconv h𝒰 hΘ𝒰 hae

/-- **Lemma 3 (`AssumptionAExtended`)**: there exists a deterministic modulus `rho_hat > 0`
such that `θ ↦ secondStageVal F Wset H θ (ω ξ)` is `rho_hat`-weakly convex on `Θ'` `P`-a.e. -/
theorem exists_isWeaklyConvexOn_secondStageVal_of_assumptionAExtended [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∃ rho_hat > 0, ∀ᵐ ξ ∂P,
      NonsmoothOptimization.IsWeaklyConvexOn rho_hat Θ'
        (fun θ ↦ secondStageVal F Wset H θ (ω ξ)) := by
  rw [assumptionAExtended_iff] at hA
  rcases hA with ⟨hF, ⟨_, _, _, hWc, hWne⟩,
    ⟨_, hΘ'conv, h𝒰, _, hΘ'𝒰, _, _, _, _, hae⟩, _, _⟩
  exact ae_isWeaklyConvexOn_secondStageVal_of_ae hF hWc hWne hΘ'conv h𝒰 hΘ'𝒰 hae

end Lemma3

/-! ### Section II.C: Regularity and Gradient of the First-Stage Objective (Theorem 1) -/

section Theorem1

variable {S M_U : ℕ} {Ξ Ω : Type*}

private def partialMax {M_U : ℕ} (q : ℕ → EuclideanSpace ℂ (Fin M_U))
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) :
    ℕ → EuclideanSpace ℂ (Fin M_U) → ℝ
  | 0 => fun z ↦ F (q 0) z
  | N + 1 => fun z ↦ max (partialMax q F N z) (F (q (N + 1)) z)

private lemma continuous_partialMax {M_U : ℕ} (q : ℕ → EuclideanSpace ℂ (Fin M_U))
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (hF : ∀ n : ℕ, Continuous (fun z ↦ F (q n) z)) :
    ∀ N : ℕ, Continuous (partialMax q F N)
  | 0 => hF 0
  | N + 1 => (continuous_partialMax q F hF N).max (hF (N + 1))

private lemma le_partialMax {M_U : ℕ} (q : ℕ → EuclideanSpace ℂ (Fin M_U))
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (z : EuclideanSpace ℂ (Fin M_U)) :
    ∀ n : ℕ, F (q n) z ≤ partialMax q F n z
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private lemma monotone_partialMax {M_U : ℕ} (q : ℕ → EuclideanSpace ℂ (Fin M_U))
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (z : EuclideanSpace ℂ (Fin M_U)) :
    Monotone (fun N ↦ partialMax q F N z) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma partialMax_le_iSup {M_U : ℕ} (q : ℕ → EuclideanSpace ℂ (Fin M_U))
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (z : EuclideanSpace ℂ (Fin M_U)) (hbdd : BddAbove (Set.range fun n : ℕ ↦ F (q n) z)) :
    ∀ N : ℕ, partialMax q F N z ≤ ⨆ n : ℕ, F (q n) z
  | 0 => le_ciSup hbdd 0
  | N + 1 => max_le (partialMax_le_iSup q F z hbdd N) (le_ciSup hbdd (N + 1))

/-- Measurability of the second-stage optimal value `ξ ↦ secondStageVal F Wset H θ (ω ξ)` via a
countable dense subset of compact `Wset`. -/
theorem aestronglyMeasurable_secondStageVal_of_cont [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)}
    (hWc : IsCompact Wset) (hWne : Wset.Nonempty)
    (hF_W : ∀ z : EuclideanSpace ℂ (Fin M_U), Continuous (fun W ↦ F W z))
    (hF_z : ∀ W ∈ Wset, Continuous (fun z ↦ F W z))
    (hH : AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) :
    AEStronglyMeasurable (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) P := by
  have hne : Nonempty ↥Wset := hWne.to_subtype
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense (↥Wset)
  obtain ⟨q₀, hq₀_surj⟩ := hs_count.exists_surjective hs_dense.nonempty
  let q : ℕ → EuclideanSpace ℂ (Fin M_U) := fun n ↦ (q₀ n : EuclideanSpace ℂ (Fin M_U))
  have hq_mem : ∀ n : ℕ, q n ∈ Wset := fun n ↦ (q₀ n).1.2
  have hW_sub_clos : Wset ⊆ closure (Set.range q) := by
    have him : (Subtype.val '' s : Set (EuclideanSpace ℂ (Fin M_U))) = Set.range q := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩; obtain ⟨n, hn⟩ := hq₀_surj ⟨w, hw⟩; exact ⟨n, by simp [q, hn]⟩
      · rintro ⟨n, rfl⟩; exact ⟨(q₀ n).1, (q₀ n).2, rfl⟩
    have himg := image_closure_subset_closure_image
      (continuous_subtype_val (p := fun x : EuclideanSpace ℂ (Fin M_U) ↦ x ∈ Wset)) (s := s)
    rw [hs_dense.closure_eq, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, him]
      at himg
    exact himg
  have hval_eq : ∀ z : EuclideanSpace ℂ (Fin M_U),
      sSup ((fun W ↦ F W z) '' Wset) = ⨆ n : ℕ, F (q n) z := fun z ↦ by
    have hbdd_W : BddAbove ((fun W ↦ F W z) '' Wset) := (hWc.image (hF_W z)).bddAbove
    have hbdd_q : BddAbove (Set.range fun n : ℕ ↦ F (q n) z) := by
      obtain ⟨M, hM⟩ := hbdd_W
      exact ⟨M, forall_mem_range.2 fun n ↦ hM ⟨q n, hq_mem n, rfl⟩⟩
    refine le_antisymm ?_ (ciSup_le fun n ↦ le_csSup hbdd_W ⟨q n, hq_mem n, rfl⟩)
    refine csSup_le ⟨F (q 0) z, q 0, hq_mem 0, rfl⟩ ?_
    rintro _ ⟨W, hW, rfl⟩
    have hcl : IsClosed {W' : EuclideanSpace ℂ (Fin M_U) | F W' z ≤ ⨆ n : ℕ, F (q n) z} :=
      isClosed_le (hF_W z) continuous_const
    have hsub : Set.range q ⊆ {W' | F W' z ≤ ⨆ n : ℕ, F (q n) z} := by
      rintro _ ⟨n, rfl⟩; exact le_ciSup hbdd_q n
    exact (hcl.closure_subset_iff.2 hsub) (hW_sub_clos hW)
  have hmeas_pm : ∀ N : ℕ, AEStronglyMeasurable (fun ξ ↦ partialMax q F N (H θ (ω ξ))) P :=
    fun N ↦ (continuous_partialMax q F
      (fun n ↦ hF_z (q n) (hq_mem n)) N).comp_aestronglyMeasurable hH
  have htend : ∀ ξ : Ξ,
      Tendsto (fun N ↦ partialMax q F N (H θ (ω ξ))) atTop
        (𝓝 (secondStageVal F Wset H θ (ω ξ))) := fun ξ ↦ by
    set z := H θ (ω ξ)
    have hbdd_q : BddAbove (Set.range fun n : ℕ ↦ F (q n) z) := by
      obtain ⟨M, hM⟩ := (hWc.image (hF_W z)).bddAbove
      exact ⟨M, forall_mem_range.2 fun n ↦ hM ⟨q n, hq_mem n, rfl⟩⟩
    have hlub : IsLUB (Set.range fun N : ℕ ↦ partialMax q F N z) (⨆ n : ℕ, F (q n) z) :=
      ⟨by rintro _ ⟨N, rfl⟩; exact partialMax_le_iSup q F z hbdd_q N,
        fun c hc ↦ ciSup_le fun n ↦ (le_partialMax q F z n).trans (hc ⟨n, rfl⟩)⟩
    rw [secondStageVal_apply, hval_eq z]
    exact tendsto_atTop_isLUB (monotone_partialMax q F z) hlub
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_pm (ae_of_all P htend)

private lemma integrable_secondStageVal_of_bound [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {B_H : ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hWc : IsCompact Wset) (hWne : Wset.Nonempty)
    (hmeas : AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P)
    (hHbd : ∀ᵐ ξ ∂P, ‖H θ (ω ξ)‖ ≤ B_H) :
    Integrable (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) P := by
  have hK : IsCompact (Wset ×ˢ Metric.closedBall (0 : EuclideanSpace ℂ (Fin M_U)) B_H) :=
    hWc.prod (isCompact_closedBall 0 B_H)
  obtain ⟨M_raw, hM_raw⟩ := (hK.image (hF.continuous.norm)).bddAbove
  let M_val : ℝ := max M_raw 0
  have hF_W : ∀ z : EuclideanSpace ℂ (Fin M_U), Continuous (fun W ↦ F W z) := fun z ↦
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hF_z : ∀ W : EuclideanSpace ℂ (Fin M_U), Continuous (fun z ↦ F W z) := fun W ↦
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  refine Integrable.of_bound
    (aestronglyMeasurable_secondStageVal_of_cont hWc hWne hF_W (fun W _ ↦ hF_z W) hmeas) M_val ?_
  filter_upwards [hHbd] with ξ hbd
  rw [Real.norm_eq_abs, secondStageVal_apply]
  obtain ⟨W₀, hW₀⟩ := hWne
  have hmem_bd : ∀ W ∈ Wset, |F W (H θ (ω ξ))| ≤ M_val := fun W hW ↦
    (hM_raw ⟨(W, H θ (ω ξ)), ⟨hW, mem_closedBall_zero_iff.2 hbd⟩, rfl⟩).trans (le_max_left _ _)
  exact abs_le.2 ⟨(abs_le.1 (hmem_bd W₀ hW₀)).1.trans
      (le_csSup (hWc.image (hF_W (H θ (ω ξ)))).bddAbove ⟨W₀, hW₀, rfl⟩),
    csSup_le ⟨F W₀ (H θ (ω ξ)), W₀, hW₀, rfl⟩ fun _ ⟨W, hW, hWeq⟩ ↦
      hWeq ▸ (abs_le.1 (hmem_bd W hW)).2⟩

private lemma firstStageObj_openConvex_core [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {V 𝒰 : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hWc : IsCompact Wset) (hWne : Wset.Nonempty)
    (hVo : IsOpen V) (hVc : Convex ℝ V) (h𝒰 : IsOpen 𝒰) (hV𝒰 : V ⊆ 𝒰) (hL_H0 : 0 ≤ L_H0)
    (hHmeas : ∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P)
    (hae3 : ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
      (∀ θ ∈ V, ‖H θ (ω ξ)‖ ≤ B_H) ∧
      (∀ θ₁ ∈ V, ∀ θ₂ ∈ V, ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
      (∀ θ₁ ∈ V, ∀ θ₂ ∈ V,
        ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖))
    (hae4 : ∀ᵐ ξ ∂P, 0 < rho_tilde ξ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) V
        (fun θ ↦ secondStageVal F Wset H θ (ω ξ)))
    (hint_rt : Integrable rho_tilde P) :
    ∃ rho_hat > 0,
      NonsmoothOptimization.IsWeaklyConvexOn rho_hat V (firstStageObj P ω F Wset H) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn (∫ ξ, rho_tilde ξ ∂P) V
        (firstStageObj P ω F Wset H) ∧
      ContDiffOn ℝ 1 (firstStageObj P ω F Wset H) V ∧
      ∀ θ ∈ V, ∀ WStar : Ξ → EuclideanSpace ℂ (Fin M_U),
        (∀ᵐ ξ ∂P, WStar ξ ∈ secondStageArgmax F Wset H θ (ω ξ)) →
        Integrable (fun ξ ↦ compWirtingerGrad F H θ (ω ξ) (WStar ξ)) P ∧
        HasGradientAt (firstStageObj P ω F Wset H)
          (∫ ξ, compWirtingerGrad F H θ (ω ξ) (WStar ξ) ∂P) θ := by
  have hF_W : ∀ z : EuclideanSpace ℂ (Fin M_U), Continuous (fun W ↦ F W z) := fun z ↦
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hF_z : ∀ W : EuclideanSpace ℂ (Fin M_U), Continuous (fun z ↦ F W z) := fun W ↦
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hval_meas : ∀ θ ∈ V, AEStronglyMeasurable (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) P :=
    fun θ hθ ↦ aestronglyMeasurable_secondStageVal_of_cont hWc hWne hF_W (fun W _ ↦ hF_z W)
      (hHmeas θ (hV𝒰 hθ))
  have hval_int : ∀ θ ∈ V, Integrable (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) P :=
    fun θ hθ ↦ integrable_secondStageVal_of_bound hF hWc hWne (hHmeas θ (hV𝒰 hθ))
      (hae3.mono fun _ h ↦ h.2.1 θ hθ)
  obtain ⟨rho_hat, hrho_pos, hae_wc⟩ :=
    ae_isWeaklyConvexOn_secondStageVal_of_ae hF hWc hWne hVc h𝒰 hV𝒰 hae3
  have hobj_eq : firstStageObj P ω F Wset H =
      fun θ ↦ ∫ ξ, secondStageVal F Wset H θ (ω ξ) ∂P :=
    funext (firstStageObj_apply P ω F Wset H)
  have hf_wc : NonsmoothOptimization.IsWeaklyConvexOn rho_hat V (firstStageObj P ω F Wset H) := by
    have hint_wc := NonsmoothOptimization.isWeaklyConvexOn_integral hVc (integrable_const rho_hat)
      hval_int hae_wc
    have hr_eq : (∫ _ : Ξ, rho_hat ∂P) = rho_hat := by simp
    rw [hr_eq, ← hobj_eq] at hint_wc
    exact hint_wc
  have hf_wconc : NonsmoothOptimization.IsWeaklyConcaveOn (∫ ξ, rho_tilde ξ ∂P) V
      (firstStageObj P ω F Wset H) := by
    rw [hobj_eq]
    exact NonsmoothOptimization.isWeaklyConcaveOn_integral hVc hint_rt hval_int
      (hae4.mono fun _ h ↦ h.2)
  have hf_cd : ContDiffOn ℝ 1 (firstStageObj P ω F Wset H) V :=
    NonsmoothOptimization.contDiffOn_one_of_isWeaklyConvexOn_of_isWeaklyConcaveOn
      hVo hVc hf_wc hf_wconc
  obtain ⟨B_F, _, hBF_bound⟩ :=
    exists_bound_wirtingerCograd_of_compact (hF.of_le (by norm_num)) hWc B_H
  refine ⟨rho_hat, hrho_pos, hf_wc, hf_wconc, hf_cd, fun θ₀ hθ₀ WStar hWStar ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin S) → Ξ → ℝ := fun θ ξ ↦ secondStageVal F Wset H θ (ω ξ)
  let g : EuclideanSpace ℝ (Fin S) → Ξ → EuclideanSpace ℝ (Fin S) :=
    fun θ ξ ↦ ∇ (fun z ↦ secondStageVal F Wset H z (ω ξ)) θ
  have hgrad_all : ∀ᵐ ξ ∂P, ∀ θ ∈ V, HasGradientAt (fun z ↦ φ z ξ) (g θ ξ) θ := by
    filter_upwards [hae_wc, hae4] with ξ hwc ⟨_, hwconc⟩ θ hθ
    exact NonsmoothOptimization.hasGradientAt_of_isWeaklyConvexOn_of_isWeaklyConcaveOn
      hVo hVc hwc hwconc hθ
  have hdanskin : ∀ {ξ : Ξ} {θ : EuclideanSpace ℝ (Fin S)} {W : EuclideanSpace ℂ (Fin M_U)},
      θ ∈ V → W ∈ secondStageArgmax F Wset H θ (ω ξ) →
      DifferentiableAt ℝ (fun z ↦ secondStageVal F Wset H z (ω ξ)) θ →
      ContDiffOn ℝ 2 (fun θ' ↦ H θ' (ω ξ)) 𝒰 →
      g θ ξ = compWirtingerGrad F H θ (ω ξ) W := by
    intro ξ θ W hθ hW hdiff hHcd
    have hgrad_W : HasGradientAt (fun z ↦ secondStageObj F H z (ω ξ) W)
        (compWirtingerGrad F H θ (ω ξ) W) θ :=
      hasGradientAt_secondStageObj (hF.differentiable (by norm_num) (W, H θ (ω ξ)))
        ((hHcd.contDiffAt (h𝒰.mem_nhds (hV𝒰 hθ))).differentiableAt (by norm_num))
    have hle : ∀ y ∈ V, secondStageObj F H y (ω ξ) W ≤ secondStageVal F Wset H y (ω ξ) :=
      fun y _ ↦ by
        rw [secondStageObj_apply, secondStageVal_apply]
        exact le_csSup (hWc.image (hF_W (H y (ω ξ)))).bddAbove
          ⟨W, (mem_secondStageArgmax_iff.1 hW).1, rfl⟩
    have heq : secondStageObj F H θ (ω ξ) W = secondStageVal F Wset H θ (ω ξ) := by
      rw [secondStageObj_apply]; exact secondStageVal_eq_of_mem_argmax hW
    exact NonsmoothOptimization.gradient_eq_of_isMax_of_hasGradientAt
      (hVo.mem_nhds hθ) hle heq hdiff hgrad_W
  have hbound_all : ∀ᵐ ξ ∂P, ∀ θ ∈ V, ‖g θ ξ‖ ≤ 2 * B_F * L_H0 := by
    filter_upwards [hae_wc, hae4, hae3] with ξ hwc ⟨_, hwconc⟩ ⟨hHcd, hHbd, hHlip0, _⟩ θ hθ
    have hdiff_val : DifferentiableAt ℝ (fun z ↦ secondStageVal F Wset H z (ω ξ)) θ :=
      (NonsmoothOptimization.hasGradientAt_of_isWeaklyConvexOn_of_isWeaklyConcaveOn
        hVo hVc hwc hwconc hθ).differentiableAt
    obtain ⟨W₀, hW₀⟩ := secondStageArgmax_nonempty hWne hWc (hF_W (H θ (ω ξ))).continuousOn
    rw [hdanskin hθ hW₀ hdiff_val hHcd]
    have hHdiff_all : ∀ x ∈ V, DifferentiableAt ℝ (fun θ' ↦ H θ' (ω ξ)) x := fun x hx ↦
      (hHcd.contDiffAt (h𝒰.mem_nhds (hV𝒰 hx))).differentiableAt (by norm_num)
    exact norm_compWirtingerGrad_le
      (hBF_bound W₀ (mem_secondStageArgmax_iff.1 hW₀).1 (H θ (ω ξ))
        (mem_closedBall_zero_iff.2 (hHbd θ hθ)))
      (norm_fderiv_le_of_lipschitz_on_isOpen hVo hL_H0 hHdiff_all hHlip0 hθ)
  have hg_ae_eq : ∀ᵐ ξ ∂P, g θ₀ ξ = compWirtingerGrad F H θ₀ (ω ξ) (WStar ξ) := by
    filter_upwards [hae_wc, hae4, hae3, hWStar] with ξ hwc ⟨_, hwconc⟩ ⟨hHcd, _⟩ hWξ
    have hdiff_val : DifferentiableAt ℝ (fun z ↦ secondStageVal F Wset H z (ω ξ)) θ₀ :=
      (NonsmoothOptimization.hasGradientAt_of_isWeaklyConvexOn_of_isWeaklyConcaveOn
        hVo hVc hwc hwconc hθ₀).differentiableAt
    exact hdanskin hθ₀ hWξ hdiff_val hHcd
  have hg_meas : AEStronglyMeasurable (fun ξ ↦ g θ₀ ξ) P := by
    have hcoord_meas : ∀ s : Fin S, AEStronglyMeasurable (fun ξ ↦ g θ₀ ξ s) P := fun s ↦ by
      let e := EuclideanSpace.single s (1 : ℝ)
      have hline_mem : ∀ᶠ t in 𝓝 (0 : ℝ), θ₀ + t • e ∈ V :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_mem
          (by simpa using hVo.mem_nhds hθ₀)
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.eventually_nhds_iff.1 hline_mem
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
      let tseq : ℕ → ℝ := fun n ↦ ((n + N₀ + 1 : ℕ) : ℝ)⁻¹
      have htseq_mem : ∀ n : ℕ, θ₀ + tseq n • e ∈ V := fun n ↦ hδ_mem (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact (show tseq n ≤ (1 : ℝ) / ((N₀ : ℝ) + 1) by
          simp only [tseq, one_div]; gcongr; push_cast; linarith).trans_lt
          (by simpa [one_div] using hN₀))
      let dq : ℕ → Ξ → ℝ := fun n ξ ↦
        ((n + N₀ + 1 : ℕ) : ℝ) * (φ (θ₀ + tseq n • e) ξ - φ θ₀ ξ)
      have hdq_meas : ∀ n : ℕ, AEStronglyMeasurable (dq n) P := fun n ↦
        ((hval_meas _ (htseq_mem n)).sub (hval_meas θ₀ hθ₀)).const_mul _
      have hdq_tend : ∀ᵐ ξ ∂P, Tendsto (fun n ↦ dq n ξ) atTop (𝓝 (g θ₀ ξ s)) := by
        filter_upwards [hgrad_all] with ξ hξ
        have ha : HasDerivAt (fun t : ℝ ↦ θ₀ + t • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ₀
        have hfd : HasFDerivAt (fun z ↦ φ z ξ)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin S)) (g θ₀ ξ))
            (θ₀ + (0 : ℝ) • e) := by
          simpa only [zero_smul, add_zero] using (hξ θ₀ hθ₀).hasFDerivAt
        have hcomp := hfd.comp_hasDerivAt 0 ha
        rw [InnerProductSpace.toDual_apply_apply, real_inner_single_right] at hcomp
        have hnat : Tendsto (fun n : ℕ ↦ ((n + N₀ + 1 : ℕ) : ℝ)) atTop atTop := by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
            Filter.tendsto_atTop_add_const_right atTop ((N₀ : ℝ) + 1) tendsto_natCast_atTop_atTop
        have ht_tend : Tendsto tseq atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp hnat,
            Eventually.of_forall fun n ↦
              inv_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (n + N₀)))⟩
        have heq : (fun n ↦ dq n ξ) =
            fun n ↦ slope (fun t : ℝ ↦ φ (θ₀ + t • e) ξ) 0 (tseq n) := by
          ext n
          simp only [dq, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, smul_eq_mul, tseq]
          rw [inv_inv]
        exact heq ▸ (hasDerivAt_iff_tendsto_slope.1 hcomp).comp ht_tend
      exact aestronglyMeasurable_of_tendsto_ae atTop hdq_meas hdq_tend
    have hg_sum : (fun ξ ↦ g θ₀ ξ) =
        fun ξ ↦ ∑ s : Fin S, g θ₀ ξ s • EuclideanSpace.single s (1 : ℝ) := by
      ext ξ i; rw [← euclideanSpace_real_eq_sum_single (g θ₀ ξ)]
    rw [hg_sum]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun s _ ↦ (hcoord_meas s).smul_const _
  have hW_meas : AEStronglyMeasurable (fun ξ ↦ compWirtingerGrad F H θ₀ (ω ξ) (WStar ξ)) P :=
    hg_meas.congr hg_ae_eq
  have hW_int : Integrable (fun ξ ↦ compWirtingerGrad F H θ₀ (ω ξ) (WStar ξ)) P := by
    refine Integrable.of_bound hW_meas (2 * B_F * L_H0) ?_
    filter_upwards [hbound_all, hg_ae_eq] with ξ hbd heq
    rw [← heq]; exact hbd θ₀ hθ₀
  have hgrad_int : HasGradientAt (firstStageObj P ω F Wset H) (∫ ξ, g θ₀ ξ ∂P) θ₀ :=
    (NonsmoothOptimization.hasGradientAt_integral_of_bound hVo hθ₀
      (integrable_const (2 * B_F * L_H0))
      (eventually_of_mem (hVo.mem_nhds hθ₀) fun θ hθ ↦ hval_meas θ hθ)
      (hval_int θ₀ hθ₀) hg_meas hgrad_all hbound_all).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ firstStageObj_apply P ω F Wset H θ)
  exact ⟨hW_int, by rwa [integral_congr_ae hg_ae_eq] at hgrad_int⟩

/-- **Theorem 1 (Repaired under `AssumptionAExtended`)**: under `AssumptionAExtended` and a
probability measure `P`, `firstStageObj` is `rho_hat`-weakly convex and `(∫ rho_tilde)`-weakly
concave (hence `rho`-weakly concave on both `Θ'` and `Θ` for `rho = max (∫ rho_tilde) rho_hat`),
`C¹` on `Θ'`, and its gradient at every `θ ∈ Θ'` is the expectation of
`compWirtingerGrad F H θ (ω ξ) (WStar ξ)` for any `P`-a.e. second-stage maximizer `WStar`. -/
theorem firstStageObj_regularity_and_gradient_of_assumptionAExtended [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∃ rho > 0, ∃ rho_hat > 0,
      rho = max (∫ ξ, rho_tilde ξ ∂P) rho_hat ∧
      NonsmoothOptimization.IsWeaklyConvexOn rho_hat Θ' (firstStageObj P ω F Wset H) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn (∫ ξ, rho_tilde ξ ∂P) Θ'
        (firstStageObj P ω F Wset H) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn rho Θ' (firstStageObj P ω F Wset H) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H) ∧
      ContDiffOn ℝ 1 (firstStageObj P ω F Wset H) Θ' ∧
      ∀ θ ∈ Θ', ∀ WStar : Ξ → EuclideanSpace ℂ (Fin M_U),
        (∀ᵐ ξ ∂P, WStar ξ ∈ secondStageArgmax F Wset H θ (ω ξ)) →
        Integrable (fun ξ ↦ compWirtingerGrad F H θ (ω ξ) (WStar ξ)) P ∧
        HasGradientAt (firstStageObj P ω F Wset H)
          (∫ ξ, compWirtingerGrad F H θ (ω ξ) (WStar ξ) ∂P) θ := by
  have hA' := hA; rw [assumptionAExtended_iff] at hA'
  rcases hA' with ⟨hF, ⟨_, hΘconv, _, hWc, hWne⟩,
    ⟨hΘ'o, hΘ'conv, h𝒰, hΘΘ', hΘ'𝒰, _, hL0, _, hHmeas, hae3⟩, ⟨hae4, hint_rt⟩, _⟩
  obtain ⟨rho_hat, hrho_hat_pos, hf_wc, hf_wconc_rt, hf_cd, hgrad⟩ :=
    firstStageObj_openConvex_core hF hWc hWne hΘ'o hΘ'conv h𝒰 hΘ'𝒰 hL0 hHmeas hae3 hae4 hint_rt
  have hf_wconc_ext :
      NonsmoothOptimization.IsWeaklyConcaveOn (max (∫ ξ, rho_tilde ξ ∂P) rho_hat) Θ'
        (firstStageObj P ω F Wset H) :=
    hf_wconc_rt.mono (le_max_left _ _)
  exact ⟨max (∫ ξ, rho_tilde ξ ∂P) rho_hat, lt_of_lt_of_le hrho_hat_pos (le_max_right _ _),
    rho_hat, hrho_hat_pos, rfl, hf_wc, hf_wconc_rt, hf_wconc_ext,
    hf_wconc_ext.mono_set hΘΘ' hΘconv, hf_cd, hgrad⟩

/-- **Theorem 1 (Interior formulation under literal `AssumptionA`)**: under literal `AssumptionA`
and a probability measure `P`, `firstStageObj` is `rho`-weakly concave on `Θ` for some `rho > 0`,
`C¹` on `interior Θ`, and satisfies the Danskin integral gradient formula at every
`θ ∈ interior Θ`. -/
theorem firstStageObj_regularity_and_gradient_interior_of_assumptionA [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (hA : AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∃ rho > 0,
      NonsmoothOptimization.IsWeaklyConcaveOn rho Θ (firstStageObj P ω F Wset H) ∧
      ContDiffOn ℝ 1 (firstStageObj P ω F Wset H) (interior Θ) ∧
      ∀ θ ∈ interior Θ, ∀ WStar : Ξ → EuclideanSpace ℂ (Fin M_U),
        (∀ᵐ ξ ∂P, WStar ξ ∈ secondStageArgmax F Wset H θ (ω ξ)) →
        Integrable (fun ξ ↦ compWirtingerGrad F H θ (ω ξ) (WStar ξ)) P ∧
        HasGradientAt (firstStageObj P ω F Wset H)
          (∫ ξ, compWirtingerGrad F H θ (ω ξ) (WStar ξ) ∂P) θ := by
  have hA' := hA; rw [assumptionA_iff] at hA'
  rcases hA' with ⟨hF, ⟨_, hΘconv, _, hWc, hWne⟩,
    ⟨h𝒰, hΘ𝒰, _, hL0, _, hHmeas, hae3⟩, ⟨hae4, hint_rt⟩, _⟩
  obtain ⟨rho_hat, hrho_hat_pos, _, _, hf_cd, hgrad⟩ :=
    firstStageObj_openConvex_core hF hWc hWne isOpen_interior hΘconv.interior
      h𝒰 (interior_subset.trans hΘ𝒰) hL0 hHmeas
      (hae3.mono fun ξ ⟨hcd, hbd, hl0, hl1⟩ ↦
        ⟨hcd, fun θ hθ ↦ hbd θ (interior_subset hθ),
          fun θ₁ h₁ θ₂ h₂ ↦ hl0 θ₁ (interior_subset h₁) θ₂ (interior_subset h₂),
          fun θ₁ h₁ θ₂ h₂ ↦ hl1 θ₁ (interior_subset h₁) θ₂ (interior_subset h₂)⟩)
      (hae4.mono fun ξ ⟨hpos, hwconc⟩ ↦ ⟨hpos, hwconc.mono_set interior_subset hΘconv.interior⟩)
      hint_rt
  have hobj_eq : firstStageObj P ω F Wset H =
      fun θ ↦ ∫ ξ, secondStageVal F Wset H θ (ω ξ) ∂P :=
    funext (firstStageObj_apply P ω F Wset H)
  have hf_wconc_rt : NonsmoothOptimization.IsWeaklyConcaveOn (∫ ξ, rho_tilde ξ ∂P) Θ
      (firstStageObj P ω F Wset H) := by
    rw [hobj_eq]
    exact NonsmoothOptimization.isWeaklyConcaveOn_integral hΘconv hint_rt
      (fun θ hθ ↦ integrable_secondStageVal_of_bound hF hWc hWne (hHmeas θ (hΘ𝒰 hθ))
        (hae3.mono fun _ h ↦ h.2.1 θ hθ))
      (hae4.mono fun _ h ↦ h.2)
  exact ⟨max (∫ ξ, rho_tilde ξ ∂P) rho_hat, lt_of_lt_of_le hrho_hat_pos (le_max_right _ _),
    hf_wconc_rt.mono (le_max_left _ _), hf_cd, hgrad⟩

end Theorem1

/-! ### Section II.D: Zeroth-Order Channel and Compositional Gradient Bridges -/

section ZerothOrderBridges

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- Identity connecting `zoChannelGradApprox` to `Optimization.centralGaussianDiff` integrated
against `stdGaussian (EuclideanSpace ℝ (Fin S))`. -/
theorem zoChannelGradApprox_eq_integral_centralGaussianDiff (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) :
    zoChannelGradApprox μ H θ w₀ =
      ∫ u, Optimization.centralGaussianDiff μ (fun z ↦ H z w₀) θ u
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)) := by
  simp_rw [zoChannelGradApprox_def, zoChannelDelta_def, Optimization.centralGaussianDiff_def]

private lemma continuous_of_lipschitz
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)} {w₀ : Ω} {L_H0 : ℝ}
    (hLip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S), ‖H z₁ w₀ - H z₂ w₀‖ ≤ L_H0 * ‖z₁ - z₂‖) :
    Continuous (fun z ↦ H z w₀) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |L_H0|) fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg L_H0)]
    exact (hLip a b).trans
      (mul_le_mul_of_nonneg_right (le_abs_self L_H0) (norm_nonneg _))).continuous

private lemma integrable_centralGaussianDiff_of_lipschitz
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)} {w₀ : Ω} {L_H0 : ℝ}
    (hLip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S), ‖H z₁ w₀ - H z₂ w₀‖ ≤ L_H0 * ‖z₁ - z₂‖)
    (μ : ℝ) (θ : EuclideanSpace ℝ (Fin S)) :
    Integrable (fun u ↦ Optimization.centralGaussianDiff μ (fun z ↦ H z w₀) θ u)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) := by
  have hcont_H := continuous_of_lipschitz hLip
  have hcont_cd :
      Continuous (fun u ↦ Optimization.centralGaussianDiff μ (fun z ↦ H z w₀) θ u) := by
    have hfn : (fun u ↦ Optimization.centralGaussianDiff μ (fun z ↦ H z w₀) θ u) =
        fun u ↦ (2 * μ)⁻¹ • ContinuousLinearMap.smulRightL ℝ _ _
          (innerSL ℝ u) (H (θ + μ • u) w₀ - H (θ - μ • u) w₀) :=
      funext (Optimization.centralGaussianDiff_def μ (fun z ↦ H z w₀) θ)
    rw [hfn]
    exact ((ContinuousLinearMap.smulRightL ℝ _ _).continuous₂.comp ((innerSL ℝ).continuous.prodMk
      ((hcont_H.comp (by fun_prop)).sub (hcont_H.comp (by fun_prop))))).const_smul (2 * μ)⁻¹
  refine ((NonsmoothOptimization.integrable_pow_norm_stdGaussian
    (E := EuclideanSpace ℝ (Fin S)) 2).const_mul L_H0).mono'
    hcont_cd.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  exact Optimization.norm_centralGaussianDiff_le_of_lipschitz hLip μ θ u

private lemma integrable_zoSampleGradEst_of_lipschitz
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)} {w₀ : Ω} {L_H0 : ℝ}
    (hLip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S), ‖H z₁ w₀ - H z₂ w₀‖ ≤ L_H0 * ‖z₁ - z₂‖)
    (μ : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    Integrable (fun u ↦ zoSampleGradEst F μ H θ w₀ u W)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp_rw [zoSampleGradEst_apply, zoChannelDelta_zero_param, cogradPairing_apply]
    simp
  have hcont_H := continuous_of_lipschitz hLip
  let v := wirtingerCograd F W (H θ w₀)
  have hcont_est : Continuous (fun u ↦ zoSampleGradEst F μ H θ w₀ u W) := by
    have hfn : (fun u ↦ zoSampleGradEst F μ H θ w₀ u W) =
        fun u ↦ (μ⁻¹ * cogradPairing v (H (θ + μ • u) w₀ - H (θ - μ • u) w₀)) • u := by
      ext u; simp [zoSampleGradEst_apply, zoChannelDelta_apply, v]
    rw [hfn]
    exact (continuous_const.mul (continuous_cogradPairing.comp (continuous_const.prodMk
      ((hcont_H.comp (by fun_prop)).sub (hcont_H.comp (by fun_prop)))))).smul continuous_id
  refine ((NonsmoothOptimization.integrable_pow_norm_stdGaussian
    (E := EuclideanSpace ℝ (Fin S)) 2).const_mul (2 * ‖v‖ * |L_H0|)).mono'
    hcont_est.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [zoSampleGradEst_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
  have hΔ : ‖zoChannelDelta H θ w₀ μ u‖ ≤ |L_H0| * (2 * |μ| * ‖u‖) := by
    rw [zoChannelDelta_apply]
    have hsub : ‖(θ + μ • u) - (θ - μ • u)‖ = 2 * |μ| * ‖u‖ := by
      rw [show (θ + μ • u) - (θ - μ • u) = (2 * μ) • u by rw [two_mul, add_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_two, mul_assoc]
    calc ‖H (θ + μ • u) w₀ - H (θ - μ • u) w₀‖
        ≤ |L_H0| * ‖(θ + μ • u) - (θ - μ • u)‖ :=
          (hLip _ _).trans (mul_le_mul_of_nonneg_right (le_abs_self L_H0) (norm_nonneg _))
      _ = |L_H0| * (2 * |μ| * ‖u‖) := by rw [hsub]
  have hc : |cogradPairing v (zoChannelDelta H θ w₀ μ u)| ≤
      (|L_H0| * (2 * |μ| * ‖u‖)) * ‖v‖ :=
    (abs_cogradPairing_le v _).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg v))
  calc |μ|⁻¹ * |cogradPairing v (zoChannelDelta H θ w₀ μ u)| * ‖u‖
      ≤ |μ|⁻¹ * ((|L_H0| * (2 * |μ| * ‖u‖)) * ‖v‖) * ‖u‖ := by gcongr
    _ = 2 * ‖v‖ * |L_H0| * ‖u‖ ^ 2 := by field_simp [abs_ne_zero.2 hμ]

/-- **Deterministic expectation identity (`L266`–`L299`, `L345`)**: when `H(·, w₀)` is globally
`L_H0`-Lipschitz, the Gaussian expectation of `zoSampleGradEst` equals `zoCompGradApprox`. -/
theorem zoCompGradApprox_eq_integral_zoSampleGradEst_of_lipschitz
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) {L_H0 : ℝ}
    (hLip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S), ‖H z₁ w₀ - H z₂ w₀‖ ≤ L_H0 * ‖z₁ - z₂‖) :
    ∫ u, zoSampleGradEst F μ H θ w₀ u W
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)) =
      zoCompGradApprox F μ H θ w₀ W := by
  have hΦ_int := integrable_centralGaussianDiff_of_lipschitz hLip μ θ
  have hEst_int := integrable_zoSampleGradEst_of_lipschitz F hLip μ θ W
  ext s
  let proj : EuclideanSpace ℝ (Fin S) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin S ↦ ℝ) s
  change proj (∫ u, zoSampleGradEst F μ H θ w₀ u W
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S))) =
    zoCompGradApprox F μ H θ w₀ W s
  rw [← proj.integral_comp_comm hEst_int]
  let v := wirtingerCograd F W (H θ w₀)
  let T_s : (EuclideanSpace ℝ (Fin S) →L[ℝ] EuclideanSpace ℂ (Fin M_U)) →L[ℝ] ℝ :=
    { toFun := fun A ↦ 2 * cogradPairing v (A (EuclideanSpace.single s (1 : ℝ)))
      map_add' := fun A B ↦ by
        change 2 * cogradPairing v (A _ + B _) = _
        rw [cogradPairing_add_right, mul_add]
      map_smul' := fun r A ↦ by
        change 2 * cogradPairing v (r • A _) = r * (2 * cogradPairing v (A _))
        rw [cogradPairing_smul_right]; ring
      cont := continuous_const.mul (continuous_cogradPairing.comp
        (continuous_const.prodMk (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin M_U))
          (EuclideanSpace.single s (1 : ℝ))).continuous)) }
  have hT_int : T_s (zoChannelGradApprox μ H θ w₀) =
      ∫ u, T_s (Optimization.centralGaussianDiff μ (fun z ↦ H z w₀) θ u)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)) := by
    rw [zoChannelGradApprox_eq_integral_centralGaussianDiff]
    exact (T_s.integral_comp_comm hΦ_int).symm
  have hLHS_eq : ∀ u : EuclideanSpace ℝ (Fin S),
      proj (zoSampleGradEst F μ H θ w₀ u W) =
        T_s (Optimization.centralGaussianDiff μ (fun z ↦ H z w₀) θ u) := fun u ↦ by
    change zoSampleGradEst F μ H θ w₀ u W s = _
    simp only [T_s, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Optimization.centralGaussianDiff_apply, ← zoChannelDelta_def, real_inner_single_right,
      cogradPairing_smul_right, zoSampleGradEst_apply, PiLp.smul_apply, smul_eq_mul]
    have h2 : 2 * (2 * μ)⁻¹ = μ⁻¹ := by
      by_cases hμ : μ = 0
      · simp [hμ]
      · field_simp
    calc (μ⁻¹ * cogradPairing v (zoChannelDelta H θ w₀ μ u)) * u s
        = (2 * (2 * μ)⁻¹) * cogradPairing v (zoChannelDelta H θ w₀ μ u) * u s := by rw [h2]
      _ = 2 * ((2 * μ)⁻¹ * u s * cogradPairing v (zoChannelDelta H θ w₀ μ u)) := by ring
  simp_rw [hLHS_eq]
  rw [← hT_int]
  exact (zoCompGradApprox_apply F μ H θ w₀ W s).symm

/-- **Expectation bridge under `AssumptionAZO`**: for `P`-a.e. `ξ`, the Gaussian expectation of
`zoSampleGradEst` equals `zoCompGradApprox`. -/
theorem zoCompGradApprox_eq_integral_zoSampleGradEst [MeasurableSpace Ξ]
    {P : Measure Ξ} {ω : Ξ → Ω}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (θ : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U))
    {L_H0 L_H1 : ℝ} (hAZO : AssumptionAZO P ω H L_H0 L_H1) :
    ∀ᵐ ξ ∂P,
      ∫ u, zoSampleGradEst F μ H θ (ω ξ) u W
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)) =
        zoCompGradApprox F μ H θ (ω ξ) W := by
  rw [assumptionAZO_iff] at hAZO
  filter_upwards [hAZO.2.2.2] with ξ ⟨_, hLip0, _⟩
  exact zoCompGradApprox_eq_integral_zoSampleGradEst_of_lipschitz F μ θ (ω ξ) W hLip0

/-- **Channel Jacobian approximation bound**: when `H(·, w₀)` is globally differentiable with
`L_H1`-Lipschitz Fréchet derivative and `μ ≠ 0`,
`‖zoChannelGradApprox μ H θ w₀ - fderiv ℝ (H · w₀) θ‖ ≤ |μ| * L_H1 * √S`. -/
theorem norm_zoChannelGradApprox_sub_fderiv_le
    {μ L_H1 : ℝ} (hμ : μ ≠ 0)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (hHdiff : ∀ z : EuclideanSpace ℝ (Fin S), DifferentiableAt ℝ (fun z' ↦ H z' w₀) z)
    (hLip1 : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun z' ↦ H z' w₀) z₁ - fderiv ℝ (fun z' ↦ H z' w₀) z₂‖ ≤ L_H1 * ‖z₁ - z₂‖) :
    ‖zoChannelGradApprox μ H θ w₀ - fderiv ℝ (fun z' ↦ H z' w₀) θ‖ ≤
      |μ| * L_H1 * Real.sqrt (S : ℝ) := by
  rw [zoChannelGradApprox_eq_integral_centralGaussianDiff]
  have h := Optimization.norm_integral_centralGaussianDiff_sub_fderiv_le
    (fun z ↦ (hHdiff z).hasFDerivAt) hLip1 hμ θ
  simpa [finrank_euclideanSpace_fin] using h

private lemma nonneg_of_fderiv_lipschitz
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)} {w₀ : Ω} {L_H1 : ℝ}
    (hS : S ≠ 0) (hLip1 : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun z' ↦ H z' w₀) z₁ - fderiv ℝ (fun z' ↦ H z' w₀) z₂‖ ≤ L_H1 * ‖z₁ - z₂‖) :
    0 ≤ L_H1 := by
  let s0 : Fin S := ⟨0, Nat.pos_of_ne_zero hS⟩
  have hu : EuclideanSpace.single s0 (1 : ℝ) ≠ 0 := fun h ↦ by
    have hv0 := congrArg (fun x : EuclideanSpace ℝ (Fin S) ↦ x s0) h
    simp [EuclideanSpace.single] at hv0
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hLip1 _ 0)) (norm_sub_pos_iff.2 hu)

/-- **Sharp compositional gradient approximation bias bound**:
`‖zoCompGradApprox F μ H θ w₀ W - compWirtingerGrad F H θ w₀ W‖ ≤ 2 * |μ| * B_F * L_H1 * √S`. -/
theorem norm_zoCompGradApprox_sub_compWirtingerGrad_le
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {μ B_F L_H1 : ℝ} (hμ : μ ≠ 0)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)}
    (hBF : ‖wirtingerCograd F W (H θ w₀)‖ ≤ B_F)
    (hHdiff : ∀ z : EuclideanSpace ℝ (Fin S), DifferentiableAt ℝ (fun z' ↦ H z' w₀) z)
    (hLip1 : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun z' ↦ H z' w₀) z₁ - fderiv ℝ (fun z' ↦ H z' w₀) z₂‖ ≤ L_H1 * ‖z₁ - z₂‖) :
    ‖zoCompGradApprox F μ H θ w₀ W - compWirtingerGrad F H θ w₀ W‖ ≤
      2 * |μ| * B_F * L_H1 * Real.sqrt (S : ℝ) := by
  have hBF0 : 0 ≤ B_F := (norm_nonneg _).trans hBF
  set err := zoCompGradApprox F μ H θ w₀ W - compWirtingerGrad F H θ w₀ W
  have herr_inner : ∀ v : EuclideanSpace ℝ (Fin S),
      ⟪err, v⟫ = 2 * cogradPairing (wirtingerCograd F W (H θ w₀))
        ((zoChannelGradApprox μ H θ w₀ - fderiv ℝ (fun z' ↦ H z' w₀) θ) v) := fun v ↦ by
    have hzo : ⟪zoCompGradApprox F μ H θ w₀ W, v⟫ =
        2 * cogradPairing (wirtingerCograd F W (H θ w₀)) (zoChannelGradApprox μ H θ w₀ v) :=
      inner_cogradPairing_clm _ _ _ v (zoCompGradApprox_apply F μ H θ w₀ W)
    rw [inner_sub_left, hzo, real_inner_compWirtingerGrad, ← mul_sub, ← cogradPairing_sub_right]
    rfl
  rcases eq_or_ne err 0 with herr0 | herr0
  · rw [herr0, norm_zero]
    rcases eq_or_ne S 0 with rfl | hS
    · simp
    · have hL1 := nonneg_of_fderiv_lipschitz hS hLip1; positivity
  have hchan := norm_zoChannelGradApprox_sub_fderiv_le hμ θ w₀ hHdiff hLip1
  have hsq : ‖err‖ ^ 2 ≤ (2 * |μ| * B_F * L_H1 * Real.sqrt (S : ℝ)) * ‖err‖ := by
    calc ‖err‖ ^ 2
        = ⟪err, err⟫ := (real_inner_self_eq_norm_sq err).symm
      _ ≤ |⟪err, err⟫| := le_abs_self _
      _ = 2 * |cogradPairing (wirtingerCograd F W (H θ w₀))
            ((zoChannelGradApprox μ H θ w₀ - fderiv ℝ (fun z' ↦ H z' w₀) θ) err)| := by
          rw [herr_inner err, abs_mul, abs_two]
      _ ≤ 2 * (‖(zoChannelGradApprox μ H θ w₀ - fderiv ℝ (fun z' ↦ H z' w₀) θ) err‖ *
            ‖wirtingerCograd F W (H θ w₀)‖) := by gcongr; exact abs_cogradPairing_le _ _
      _ ≤ 2 * ((‖zoChannelGradApprox μ H θ w₀ - fderiv ℝ (fun z' ↦ H z' w₀) θ‖ * ‖err‖) *
            B_F) := by gcongr; exact ContinuousLinearMap.le_opNorm _ err
      _ ≤ 2 * (((|μ| * L_H1 * Real.sqrt (S : ℝ)) * ‖err‖) * B_F) := by gcongr
      _ = (2 * |μ| * B_F * L_H1 * Real.sqrt (S : ℝ)) * ‖err‖ := by ring
  have hpos : 0 < ‖err‖ := norm_pos_iff.2 herr0
  nlinarith

/-- **Paper-matched `√(M_U * S)` compositional gradient approximation bias bound** (`L346`):
valid for all `M_U : ℕ` (including `M_U = 0`, where `cogradPairing = 0` makes the LHS vanish). -/
theorem norm_zoCompGradApprox_sub_compWirtingerGrad_le_mul
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {μ B_F L_H1 : ℝ} (hμ : μ ≠ 0)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)}
    (hBF : ‖wirtingerCograd F W (H θ w₀)‖ ≤ B_F)
    (hHdiff : ∀ z : EuclideanSpace ℝ (Fin S), DifferentiableAt ℝ (fun z' ↦ H z' w₀) z)
    (hLip1 : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun z' ↦ H z' w₀) z₁ - fderiv ℝ (fun z' ↦ H z' w₀) z₂‖ ≤ L_H1 * ‖z₁ - z₂‖) :
    ‖zoCompGradApprox F μ H θ w₀ W - compWirtingerGrad F H θ w₀ W‖ ≤
      2 * |μ| * B_F * L_H1 * Real.sqrt ((M_U : ℝ) * (S : ℝ)) := by
  rcases eq_or_ne M_U 0 with rfl | hMU
  · have hzero : zoCompGradApprox F μ H θ w₀ W - compWirtingerGrad F H θ w₀ W = 0 := by
      ext s; simp [zoCompGradApprox_apply, compWirtingerGrad_apply, cogradPairing_apply]
    rw [hzero, norm_zero]; simp
  have hsharp := norm_zoCompGradApprox_sub_compWirtingerGrad_le hμ hBF hHdiff hLip1
  rcases eq_or_ne S 0 with rfl | hS
  · simpa using hsharp
  have hBF0 : 0 ≤ B_F := (norm_nonneg _).trans hBF
  have hL1 := nonneg_of_fderiv_lipschitz hS hLip1
  have hMU_ge : (1 : ℝ) ≤ (M_U : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hMU)
  have hsqrt_le : Real.sqrt (S : ℝ) ≤ Real.sqrt ((M_U : ℝ) * (S : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) S])
  exact hsharp.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))

end ZerothOrderBridges

end Papers.arxiv_2304_11464

end
