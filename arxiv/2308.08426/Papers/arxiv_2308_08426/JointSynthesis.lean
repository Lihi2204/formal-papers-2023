module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v3,
   https://arxiv.org/abs/2308.08426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08426.CoupledJacobianError
public import Papers.arxiv_2308_08426.DocAlgorithm
public import Papers.arxiv_2308_08426.RelaxedBarrier

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Joint Synthesis of DT-MPC and Differentiable Optimal Control

End-to-end joint synthesis theorem `exists_joint_dt_mpc_doc_system` on a concrete 2D Euclidean
system (`E := EuclideanSpace ℝ (Fin 2)`, horizon `N := 2`), certifying under standard Lean axioms:

1. Parameterized optimal control optimality (`IsParameterizedOcSolution`) and KKT stationarity.
2. Coupled control Hessian and full KKT Hessian invertibility (`ocCoupledQuu`,
   `ocLagrangianHessianZZ`).
3. Non-zero coupled state and control sensitivities (`ocCoupledJacState`, `ocCoupledJacControl`).
4. Implicit derivative and `docAdjointVector` hypergradient (`implicit_derivative_parameterized_oc`,
   `hasGradientAt_doc_of_implicit_derivative`).
5. End-to-end DOC Riccati primal-loss hypergradient (`docAlgorithm_primalLoss_hypergradient`) with
   explicit non-zero hypergradient `gθ = -(1 / 3 : ℝ) • xTarget ≠ 0`.
6. Full-horizon coupled OC Jacobian error bounds (`coupled_oc_jacobian_error_bound`) with `C > 0`.
7. Stagewise causal Jacobian error bounds (`jacobian_estimate_error_stagewise`).
8. Global $C^2$ smoothness and convexity of the relaxed inverse barrier
   `relaxedInvBarrier (1 / 10)`.
9. Robust positive invariance (`Dynamics.IsRobustPositiveInvariantSet`) of `safeSet h`.
10. Closed-loop `dtMpcIter` execution preserving safety and updating the ancillary parameter.

## Main declarations

- `Papers.arxiv_2308_08426.exists_joint_dt_mpc_doc_system`

## Source correspondence

Integrates Section 2, Section 3, and Section 4 of `arXiv:2308.08426v3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open Filter Set
open scoped ContDiff Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

private lemma smul_id_isInvertible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ E).IsInvertible ∧
      (c • ContinuousLinearMap.id ℝ E).inverse = c⁻¹ • ContinuousLinearMap.id ℝ E :=
  ⟨⟨{ toFun := (c • ·), invFun := (c⁻¹ • ·), left_inv := fun x ↦ by simp [hc],
      right_inv := fun x ↦ by simp [hc], map_add' := fun _ _ ↦ smul_add c _ _,
      map_smul' := fun _ _ ↦ smul_comm c _ _, continuous_toFun := continuous_id.const_smul c,
      continuous_invFun := continuous_id.const_smul c⁻¹ }, rfl⟩,
    ContinuousLinearMap.inverse_eq (by ext; simp [smul_smul, hc]) (by ext; simp [smul_smul, hc])⟩

private lemma hasGradientAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) (x - c) x := by
  have hsub : HasFDerivAt (fun y : E ↦ y - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have hfd : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ (x - c))) x :=
    hsub.norm_sq.const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  ring

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
  simpa using hasGradientAt_half_norm_sq_sub (0 : E) x

section QuadOcHelpers

private abbrev quadXi (E : Type*) : E → E := fun θ ↦ θ
private abbrev quadF (E : Type*) [Add E] : Fin 2 → E → E → E → E := fun _ x u _ ↦ x + u
private noncomputable abbrev quadEll (E : Type*) [SeminormedAddCommGroup E] :
    Fin 2 → E → E → E → ℝ :=
  fun _ _ u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
private noncomputable abbrev quadPhi (E : Type*) [SeminormedAddCommGroup E] : E → E → ℝ :=
  fun x _ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2

private lemma ocCoupledQuu_eq {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocCoupledQuu ℓ φ f z θ k = ocLagBlockUU ℓ f z θ k +
      (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L
        ocDynFDerivU f z θ k := rfl

private lemma ocCoupledQux_eq {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocCoupledQux ℓ φ f z θ k = ocLagBlockUX ℓ f z θ k +
      (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L
        ocDynFDerivX f z θ k := rfl

private lemma ocCoupledQxu_eq {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocCoupledQxu ℓ φ f z θ k = ocLagBlockXU ℓ f z θ k +
      (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L
        ocDynFDerivU f z θ k := rfl

private lemma ocCoupledQxx_eq {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocCoupledQxx ℓ φ f z θ k = ocLagBlockXX ℓ f z θ k +
      (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L
        ocDynFDerivX f z θ k := rfl

private lemma ocCoupledQuθ_eq {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocCoupledQuθ ℓ φ f z θ k = ocLagBlockUTheta ℓ f z θ k +
      (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxθ ℓ φ f z θ k.succ +
      (ocDynFDerivU f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L
        ocDynFDerivTheta f z θ k := rfl

private lemma ocCoupledQxθ_eq {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (z : OcAugmented X U N) (θ : Θ) (k : Fin N) :
    ocCoupledQxθ ℓ φ f z θ k = ocLagBlockXTheta ℓ f z θ k +
      (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxθ ℓ φ f z θ k.succ +
      (ocDynFDerivX f z θ k).adjoint ∘L ocBackwardVxx ℓ φ f z θ k.succ ∘L
        ocDynFDerivTheta f z θ k := rfl

private lemma quadOc_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ k : Fin 2, ContDiff ℝ 2 (fun p : (E × E) × E ↦ quadEll E k p.1.1 p.1.2 p.2)) ∧
      ContDiff ℝ 2 (fun p : E × E ↦ quadPhi E p.1 p.2) ∧
      (∀ k : Fin 2, ContDiff ℝ 2 (fun p : (E × E) × E ↦ quadF E k p.1.1 p.1.2 p.2)) ∧
      ContDiff ℝ 1 (quadXi E) := by
  have hℓ : ∀ k : Fin 2,
      ContDiff ℝ 2 (fun p : (E × E) × E ↦ quadEll E k p.1.1 p.1.2 p.2) := fun _ ↦ by
    have heq : (fun p : (E × E) × E ↦ (1 / 2 : ℝ) * ‖p.1.2‖ ^ 2) =
        fun p ↦ (1 / 2 : ℝ) * ⟪p.1.2, p.1.2⟫_ℝ :=
      funext fun p ↦ by rw [real_inner_self_eq_norm_sq]
    rw [show (fun p : (E × E) × E ↦ quadEll E _ p.1.1 p.1.2 p.2) =
      fun p ↦ (1 / 2 : ℝ) * ‖p.1.2‖ ^ 2 from rfl, heq]
    exact contDiff_const.mul
      ((contDiff_snd.comp contDiff_fst).inner ℝ (contDiff_snd.comp contDiff_fst))
  have hφ : ContDiff ℝ 2 (fun p : E × E ↦ quadPhi E p.1 p.2) := by
    have heq : (fun p : E × E ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) =
        fun p ↦ (1 / 2 : ℝ) * ⟪p.1, p.1⟫_ℝ :=
      funext fun p ↦ by rw [real_inner_self_eq_norm_sq]
    rw [show (fun p : E × E ↦ quadPhi E p.1 p.2) = fun p ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 from rfl,
      heq]
    exact contDiff_const.mul (contDiff_fst.inner ℝ contDiff_fst)
  have hf : ∀ k : Fin 2,
      ContDiff ℝ 2 (fun p : (E × E) × E ↦ quadF E k p.1.1 p.1.2 p.2) := fun _ ↦
    (contDiff_fst.comp contDiff_fst).add (contDiff_snd.comp contDiff_fst)
  exact ⟨hℓ, hφ, hf, contDiff_id⟩

private lemma quadOc_blocks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z : OcAugmented E E 2) (θ : E) :
    (ocTermBlockXX (quadPhi E) z θ = .id ℝ E ∧ ocTermBlockXTheta (quadPhi E) z θ = 0 ∧
      ocTermBlockThetaX (quadPhi E) z θ = 0 ∧ ocInitFDerivTheta (quadXi E) θ = .id ℝ E) ∧
    (∀ k : Fin 2, ocDynFDerivX (quadF E) z θ k = .id ℝ E ∧
      ocDynFDerivU (quadF E) z θ k = .id ℝ E ∧
      ocDynFDerivTheta (quadF E) z θ k = 0) ∧
    (∀ k : Fin 2, ocLagBlockXX (quadEll E) (quadF E) z θ k = 0 ∧
      ocLagBlockXU (quadEll E) (quadF E) z θ k = 0 ∧
      ocLagBlockUX (quadEll E) (quadF E) z θ k = 0 ∧
      ocLagBlockUU (quadEll E) (quadF E) z θ k = .id ℝ E ∧
      ocLagBlockXTheta (quadEll E) (quadF E) z θ k = 0 ∧
      ocLagBlockUTheta (quadEll E) (quadF E) z θ k = 0 ∧
      ocLagBlockThetaX (quadEll E) (quadF E) z θ k = 0 ∧
      ocLagBlockThetaU (quadEll E) (quadF E) z θ k = 0) := by
  have hadd_l (a c : E) : fderiv ℝ (fun y : E ↦ c + y) a = .id ℝ E :=
    ((hasFDerivAt_id a).const_add c).fderiv
  have hadd_r (a c : E) : fderiv ℝ (fun y : E ↦ y + c) a = .id ℝ E :=
    ((hasFDerivAt_id a).add_const c).fderiv
  have hc {g : E → E} {c x : E} (hg : g = fun _ ↦ c) : fderiv ℝ g x = 0 :=
    hg ▸ (hasFDerivAt_const (𝕜 := ℝ) c x).fderiv
  have hgφ (θ' : E) : (fun x : E ↦ ∇ (fun x' ↦ quadPhi E x' θ') x) = fun x ↦ x :=
    funext fun x ↦ (hasGradientAt_half_norm_sq x).gradient
  have hTxx : ocTermBlockXX (quadPhi E) z θ = .id ℝ E := by
    rw [ocTermBlockXX_def, hgφ θ]; exact (hasFDerivAt_id _).fderiv
  have hTxθ : ocTermBlockXTheta (quadPhi E) z θ = 0 := by
    rw [ocTermBlockXTheta_def]; simp_rw [hgφ]; exact hc rfl
  have hTθx : ocTermBlockThetaX (quadPhi E) z θ = 0 := by
    rw [ocTermBlockThetaX_def, hTxθ, map_zero]
  have hξθ : ocInitFDerivTheta (quadXi E) θ = .id ℝ E := by
    rw [ocInitFDerivTheta_def]; exact (hasFDerivAt_id θ).fderiv
  have hgx (k : Fin 2) (u lam θ' : E) :
      (fun x : E ↦ ocStageGradX (quadEll E) (quadF E) k x u lam θ') = fun _ ↦ lam :=
    funext fun x ↦ by
      rw [ocStageGradX_def]
      rw [(hasGradientAt_const x _).gradient, hadd_r x u, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply, zero_add]
  have hgu (k : Fin 2) (x lam θ' : E) :
      (fun u : E ↦ ocStageGradU (quadEll E) (quadF E) k x u lam θ') = fun u ↦ u + lam :=
    funext fun u ↦ by
      rw [ocStageGradU_def]
      rw [(hasGradientAt_half_norm_sq u).gradient, hadd_l u x, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply]
  refine ⟨⟨hTxx, hTxθ, hTθx, hξθ⟩, fun k ↦ ⟨?_, ?_, ?_⟩, fun k ↦ ?_⟩
  · rw [ocDynFDerivX_def]; exact hadd_r _ _
  · rw [ocDynFDerivU_def]; exact hadd_l _ _
  · rw [ocDynFDerivTheta_def]; exact hc rfl
  · have hXθ : ocLagBlockXTheta (quadEll E) (quadF E) z θ k = 0 := by
      rw [ocLagBlockXTheta_def]; exact hc (funext fun θ' ↦ congrFun (hgx k _ _ θ') _)
    have hUθ : ocLagBlockUTheta (quadEll E) (quadF E) z θ k = 0 := by
      rw [ocLagBlockUTheta_def]; exact hc (funext fun θ' ↦ congrFun (hgu k _ _ θ') _)
    refine ⟨?_, ?_, ?_, ?_, hXθ, hUθ, ?_, ?_⟩
    · rw [ocLagBlockXX_def]; exact hc (hgx k _ _ θ)
    · rw [ocLagBlockXU_def]; exact hc (funext fun u ↦ congrFun (hgx k u _ θ) _)
    · rw [ocLagBlockUX_def]; exact hc (funext fun x ↦ congrFun (hgu k x _ θ) _)
    · rw [ocLagBlockUU_def, hgu]; exact hadd_r _ _
    · rw [ocLagBlockThetaX_def, hXθ, map_zero]
    · rw [ocLagBlockThetaU_def, hUθ, map_zero]

private lemma quadOc_coupled_riccati {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (z : OcAugmented E E 2) (θ : E) :
    ocCoupledQuu (quadEll E) (quadPhi E) (quadF E) z θ 1 = (2 : ℝ) • .id ℝ E ∧
      ocCoupledQuu (quadEll E) (quadPhi E) (quadF E) z θ 0 = (3 / 2 : ℝ) • .id ℝ E ∧
      ocCoupledQux (quadEll E) (quadPhi E) (quadF E) z θ 1 = .id ℝ E ∧
      ocCoupledQux (quadEll E) (quadPhi E) (quadF E) z θ 0 = (1 / 2 : ℝ) • .id ℝ E ∧
      (∀ k : Fin 2, ocCoupledQuθ (quadEll E) (quadPhi E) (quadF E) z θ k = 0) ∧
      (∀ k : Fin 2, (ocCoupledQuu (quadEll E) (quadPhi E) (quadF E) z θ k).IsInvertible) ∧
      ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 0 = .id ℝ E ∧
      ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 0 =
        -(1 / 3 : ℝ) • .id ℝ E ∧
      ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 1 =
        (2 / 3 : ℝ) • .id ℝ E ∧
      ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 1 =
        -(1 / 3 : ℝ) • .id ℝ E := by
  obtain ⟨⟨hTxx, hTxθ, _, hξθ⟩, hdyn, hlag⟩ := quadOc_blocks z θ
  obtain ⟨hfx0, hfu0, hfθ0⟩ := hdyn 0
  obtain ⟨hfx1, hfu1, hfθ1⟩ := hdyn 1
  obtain ⟨hXX0, hXU0, hUX0, hUU0, _, hUθ0, _, _⟩ := hlag 0
  obtain ⟨hXX1, hXU1, hUX1, hUU1, hXθ1, hUθ1, _, _⟩ := hlag 1
  have hV2 : ocBackwardVxx (quadEll E) (quadPhi E) (quadF E) z θ 2 = (1 : ℝ) • .id ℝ E := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, ocBackwardVxx_last, hTxx, one_smul]
  have hQuu1 : ocCoupledQuu (quadEll E) (quadPhi E) (quadF E) z θ 1 = (2 : ℝ) • .id ℝ E := by
    rw [ocCoupledQuu_eq, Fin.succ_one_eq_two, hUU1, hfu1, hV2]
    ext v; simp [ContinuousLinearMap.adjoint_id]; module
  have hV1 : ocBackwardVxx (quadEll E) (quadPhi E) (quadF E) z θ 1 =
      (1 / 2 : ℝ) • .id ℝ E := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, ocBackwardVxx_castSucc,
      ocCoupledQxx_eq, ocCoupledQxu_eq, ocCoupledQux_eq, Fin.succ_one_eq_two, hXX1, hXU1, hUX1,
      hfx1, hfu1, hV2, hQuu1, (smul_id_isInvertible 2 (by norm_num)).2]
    ext v; simp [ContinuousLinearMap.adjoint_id]; module
  have hQuu0 : ocCoupledQuu (quadEll E) (quadPhi E) (quadF E) z θ 0 =
      (3 / 2 : ℝ) • .id ℝ E := by
    rw [ocCoupledQuu_eq, Fin.succ_zero_eq_one, hUU0, hfu0, hV1]
    ext v; simp [ContinuousLinearMap.adjoint_id]; module
  have hQux0 : ocCoupledQux (quadEll E) (quadPhi E) (quadF E) z θ 0 =
      (1 / 2 : ℝ) • .id ℝ E := by
    rw [ocCoupledQux_eq, Fin.succ_zero_eq_one, hUX0, hfu0, hfx0, hV1]
    ext v; simp [ContinuousLinearMap.adjoint_id]
  have hQux1 : ocCoupledQux (quadEll E) (quadPhi E) (quadF E) z θ 1 = .id ℝ E := by
    rw [ocCoupledQux_eq, Fin.succ_one_eq_two, hUX1, hfu1, hfx1, hV2]
    ext v; simp [ContinuousLinearMap.adjoint_id]
  have hVxθ2 : ocBackwardVxθ (quadEll E) (quadPhi E) (quadF E) z θ 2 = 0 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, ocBackwardVxθ_last, hTxθ]
  have hVxθ1 : ocBackwardVxθ (quadEll E) (quadPhi E) (quadF E) z θ 1 = 0 := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, ocBackwardVxθ_castSucc,
      ocCoupledQxθ_eq, ocCoupledQuθ_eq, Fin.succ_one_eq_two, hXθ1, hUθ1, hfx1, hfu1, hfθ1,
      hVxθ2]
    simp
  have hQuθ1 : ocCoupledQuθ (quadEll E) (quadPhi E) (quadF E) z θ 1 = 0 := by
    rw [ocCoupledQuθ_eq, Fin.succ_one_eq_two, hUθ1, hfθ1, hVxθ2]; simp
  have hQuθ0 : ocCoupledQuθ (quadEll E) (quadPhi E) (quadF E) z θ 0 = 0 := by
    rw [ocCoupledQuθ_eq, Fin.succ_zero_eq_one, hUθ0, hfθ0, hVxθ1]; simp
  have hdx0 : ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 0 =
      .id ℝ E := by
    rw [ocCoupledJacState_zero, hξθ]
  have hdu0 : ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 0 =
      -(1 / 3 : ℝ) • .id ℝ E := by
    rw [ocCoupledJacControl_eq, show (0 : Fin 2).castSucc = 0 from rfl, hdx0, hQuθ0, hQuu0,
      hQux0, (smul_id_isInvertible (3 / 2 : ℝ) (by norm_num)).2]
    ext v; simp; module
  have hdx1 : ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 1 =
      (2 / 3 : ℝ) • .id ℝ E := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, ocCoupledJacState_succ,
      show (0 : Fin 2).castSucc = 0 from rfl, hfx0, hfu0, hfθ0, hdx0, hdu0]
    ext v; simp; module
  have hdu1 : ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) z θ 1 =
      -(1 / 3 : ℝ) • .id ℝ E := by
    rw [ocCoupledJacControl_eq, show (1 : Fin 2).castSucc = 1 from rfl, hdx1, hQuθ1, hQuu1,
      hQux1, (smul_id_isInvertible (2 : ℝ) (by norm_num)).2]
    ext v; simp; module
  refine ⟨hQuu1, hQuu0, hQux1, hQux0, Fin.forall_fin_two.mpr ⟨hQuθ0, hQuθ1⟩,
    Fin.forall_fin_two.mpr
      ⟨hQuu0 ▸ (smul_id_isInvertible (3 / 2 : ℝ) (by norm_num)).1,
        hQuu1 ▸ (smul_id_isInvertible (2 : ℝ) (by norm_num)).1⟩,
    hdx0, hdu0, hdx1, hdu1⟩

private lemma quadOc_hessians_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (z₁ z₂ : OcAugmented E E 2) (θ : E) :
    ocLagrangianHessianZZ (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₁ θ =
      ocLagrangianHessianZZ (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₂ θ ∧
    ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₁ θ =
      ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₂ θ := by
  obtain ⟨hℓ, hφ, hf, hξ⟩ := quadOc_contDiff (E := E)
  obtain ⟨⟨hT1, hTθ1, _, _⟩, hdyn1, hlag1⟩ := quadOc_blocks z₁ θ
  obtain ⟨⟨hT2, hTθ2, _, _⟩, hdyn2, hlag2⟩ := quadOc_blocks z₂ θ
  have hZZ : ocLagrangianHessianZZ (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₁ θ =
      ocLagrangianHessianZZ (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₂ θ := by
    rw [← stagewiseKktCLM_ocLagBlock_eq_hessianZZ (ξ := quadXi E) hℓ hφ hf z₁ θ,
      ← stagewiseKktCLM_ocLagBlock_eq_hessianZZ (ξ := quadXi E) hℓ hφ hf z₂ θ]
    congr 1
    · funext k; exact (hlag1 k).1.trans (hlag2 k).1.symm
    · funext k; exact (hlag1 k).2.1.trans (hlag2 k).2.1.symm
    · funext k; exact (hlag1 k).2.2.1.trans (hlag2 k).2.2.1.symm
    · funext k; exact (hlag1 k).2.2.2.1.trans (hlag2 k).2.2.2.1.symm
    · funext k; exact (hdyn1 k).1.trans (hdyn2 k).1.symm
    · funext k; exact (hdyn1 k).2.1.trans (hdyn2 k).2.1.symm
    · exact hT1.trans hT2.symm
  have hZth : ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₁ θ =
      ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₂ θ := by
    ext dθ
    refine ocAugmented_ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun k ↦ ?_) (PiLp.ext fun i ↦ ?_)
    · refine Fin.lastCases (motive := fun i ↦
        ocAugState (ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₁ θ
          dθ) i =
        ocAugState (ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₂ θ
          dθ) i) ?_ (fun k ↦ ?_) i
      · rw [ocAugState_ocLagrangianHessianZTheta_last hℓ hφ hf hξ,
          ocAugState_ocLagrangianHessianZTheta_last hℓ hφ hf hξ, hTθ1, hTθ2]
      · rw [ocAugState_ocLagrangianHessianZTheta_castSucc hℓ hφ hf hξ,
          ocAugState_ocLagrangianHessianZTheta_castSucc hℓ hφ hf hξ,
          (hlag1 k).2.2.2.2.1, (hlag2 k).2.2.2.2.1]
    · rw [ocAugControl_ocLagrangianHessianZTheta hℓ hφ hf hξ,
        ocAugControl_ocLagrangianHessianZTheta hℓ hφ hf hξ,
        (hlag1 k).2.2.2.2.2.1, (hlag2 k).2.2.2.2.2.1]
    · refine Fin.cases (motive := fun i ↦
        ocAugCostate (ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₁ θ
          dθ) i =
        ocAugCostate (ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₂ θ
          dθ) i) ?_ (fun k ↦ ?_) i
      · rw [ocAugCostate_ocLagrangianHessianZTheta_zero hℓ hφ hf hξ,
          ocAugCostate_ocLagrangianHessianZTheta_zero hℓ hφ hf hξ]
      · rw [ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ,
          ocAugCostate_ocLagrangianHessianZTheta_succ hℓ hφ hf hξ,
          (hdyn1 k).2.2, (hdyn2 k).2.2]
  exact ⟨hZZ, hZth⟩

private lemma quadOc_doc_riccati_hypergradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (xTarget : E) :
    let θ₀ : E := 0
    let τ₀ : OcTraj E E 2 := 0
    let z₀ : OcAugmented E E 2 :=
      mkOcAugmented τ₀ (optimalCostate (quadEll E) (quadPhi E) (quadF E) θ₀ τ₀)
    let L_τ : OcTraj E E 2 → ℝ :=
      fun τ ↦ (1 / 2 : ℝ) * ‖ocTrajState τ (Fin.last 2) - xTarget‖ ^ 2
    let Lxx := ocLagBlockXX (quadEll E) (quadF E) z₀ θ₀
    let Lxu := ocLagBlockXU (quadEll E) (quadF E) z₀ θ₀
    let Lux := ocLagBlockUX (quadEll E) (quadF E) z₀ θ₀
    let Luu := ocLagBlockUU (quadEll E) (quadF E) z₀ θ₀
    let fx := ocDynFDerivX (quadF E) z₀ θ₀
    let fu := ocDynFDerivU (quadF E) z₀ θ₀
    let φxx := ocTermBlockXX (quadPhi E) z₀ θ₀
    let δz := docForwardTraj Lxx Lxu Lux Luu fx fu φxx
      (ocTrajState (∇ L_τ τ₀)) (ocTrajControl (∇ L_τ τ₀))
    let gθ := docAccumulateGrad (ocInitFDerivTheta (quadXi E) θ₀)
      (ocDynFDerivTheta (quadF E) z₀ θ₀) (ocLagBlockThetaX (quadEll E) (quadF E) z₀ θ₀)
      (ocLagBlockThetaU (quadEll E) (quadF E) z₀ θ₀) (ocTermBlockThetaX (quadPhi E) z₀ θ₀) δz
    DifferentiableAt ℝ L_τ τ₀ ∧
      (∀ k : Fin 2, (docQuu Lxx Lxu Lux Luu fx fu φxx k).IsInvertible) ∧
      gθ = -(1 / 3 : ℝ) • xTarget := by
  intro θ₀ τ₀ z₀ L_τ Lxx Lxu Lux Luu fx fu φxx δz gθ
  let S₂ : OcTraj E E 2 →L[ℝ] E :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ E) (Fin.last 2) ∘L
      WithLp.fstL 2 ℝ (OcStateTraj E 2) (OcControlTraj E 2)
  let gτ : OcTraj E E 2 := mkOcTraj (WithLp.toLp 2 ![0, 0, -xTarget]) 0
  have hgτ0 : ocTrajState gτ 0 = 0 := rfl
  have hgτ1 : ocTrajState gτ 1 = 0 := rfl
  have hgτ2 : ocTrajState gτ 2 = -xTarget := rfl
  have hgτu : ocTrajControl gτ = 0 := rfl
  have hgradLτ : HasGradientAt L_τ gτ τ₀ := by
    have hfd : HasFDerivAt L_τ (innerSL ℝ (S₂ τ₀ - xTarget) ∘L S₂) τ₀ :=
      (hasGradientAt_half_norm_sq_sub xTarget (S₂ τ₀)).hasFDerivAt.comp τ₀ S₂.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext dτ
    have hS0 : S₂ τ₀ = 0 := rfl
    have hS2 : S₂ dτ = ocTrajState dτ 2 := rfl
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, hS0, zero_sub, hS2]
    have hinner : ⟪gτ, dτ⟫_ℝ =
        (∑ j : Fin 3, ⟪ocTrajState gτ j, ocTrajState dτ j⟫_ℝ) +
          ∑ k : Fin 2, ⟪ocTrajControl gτ k, ocTrajControl dτ k⟫_ℝ := by
      simp [WithLp.prod_inner_apply, PiLp.inner_apply, ocTrajState_def, ocTrajControl_def]
    rw [hinner, Fin.sum_univ_three, Fin.sum_univ_two, hgτ0, hgτ1, hgτ2, hgτu]
    simp [Fin.isValue]
  have hgrad_eq : ∇ L_τ τ₀ = gτ := hgradLτ.gradient
  obtain ⟨⟨hTxx, _, hTθx, hξθ⟩, hdyn, hlag⟩ := quadOc_blocks (E := E) z₀ θ₀
  obtain ⟨hfx0, hfu0, hfθ0⟩ := hdyn 0
  obtain ⟨hfx1, hfu1, hfθ1⟩ := hdyn 1
  obtain ⟨hXX0, hXU0, hUX0, hUU0, _, _, hθX0, hθU0⟩ := hlag 0
  obtain ⟨hXX1, hXU1, hUX1, hUU1, _, _, hθX1, hθU1⟩ := hlag 1
  have hV2 : docValueHessian Lxx Lxu Lux Luu fx fu φxx 2 = (1 : ℝ) • .id ℝ E := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, docValueHessian_last]; dsimp only [φxx]
    rw [hTxx, one_smul]
  have hQuu1 : docQuu Lxx Lxu Lux Luu fx fu φxx 1 = (2 : ℝ) • .id ℝ E := by
    rw [docQuu_def, Fin.succ_one_eq_two, hV2]; dsimp only [Luu, fu]
    rw [hUU1, hfu1]; ext v; simp [ContinuousLinearMap.adjoint_id]; module
  have hV1 : docValueHessian Lxx Lxu Lux Luu fx fu φxx 1 = (1 / 2 : ℝ) • .id ℝ E := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, docValueHessian_castSucc,
      docQxx_def, docQxu_def, docFeedbackGain_def, docQux_def, Fin.succ_one_eq_two, hV2, hQuu1,
      (smul_id_isInvertible 2 (by norm_num)).2]
    dsimp only [Lxx, Lxu, Lux, fx, fu]
    rw [hXX1, hXU1, hUX1, hfx1, hfu1]
    ext v; simp [ContinuousLinearMap.adjoint_id]; module
  have hQuu0 : docQuu Lxx Lxu Lux Luu fx fu φxx 0 = (3 / 2 : ℝ) • .id ℝ E := by
    rw [docQuu_def, Fin.succ_zero_eq_one, hV1]; dsimp only [Luu, fu]
    rw [hUU0, hfu0]; ext v; simp [ContinuousLinearMap.adjoint_id]; module
  have hinvQuu : ∀ k : Fin 2, (docQuu Lxx Lxu Lux Luu fx fu φxx k).IsInvertible :=
    Fin.forall_fin_two.mpr
      ⟨hQuu0 ▸ (smul_id_isInvertible (3 / 2 : ℝ) (by norm_num)).1,
        hQuu1 ▸ (smul_id_isInvertible (2 : ℝ) (by norm_num)).1⟩
  let gx := ocTrajState (∇ L_τ τ₀)
  let gu := ocTrajControl (∇ L_τ τ₀)
  have hgx0 : gx (Fin.castSucc 0) = 0 := by simp [gx, hgrad_eq, hgτ0]
  have hgx1 : gx (Fin.castSucc 1) = 0 := by simp [gx, hgrad_eq, hgτ1]
  have hgx2 : gx 2 = -xTarget := by simp [gx, hgrad_eq, hgτ2]
  have hgu0 : gu 0 = 0 := by simp [gu, hgrad_eq, hgτu]
  have hgu1 : gu 1 = 0 := by simp [gu, hgrad_eq, hgτu]
  have hVg2 : docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu 2 = -xTarget := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, docValueGrad_last]; exact hgx2
  have hVg1 : docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu 1 = -(1 / 2 : ℝ) • xTarget := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, docValueGrad_castSucc,
      docQx_def, docFeedforwardGain_def, docQu_def, docQxu_def, Fin.succ_one_eq_two, hVg2, hV2,
      hQuu1, (smul_id_isInvertible 2 (by norm_num)).2, hgx1, hgu1]
    dsimp only [Lxu, fx, fu]
    rw [hXU1, hfx1, hfu1]
    simp [ContinuousLinearMap.adjoint_id]; module
  have hVg0 : docValueGrad Lxx Lxu Lux Luu fx fu φxx gx gu 0 = -(1 / 3 : ℝ) • xTarget := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, docValueGrad_castSucc,
      docQx_def, docFeedforwardGain_def, docQu_def, docQxu_def, Fin.succ_zero_eq_one, hVg1, hV1,
      hQuu0, (smul_id_isInvertible (3 / 2 : ℝ) (by norm_num)).2, hgx0, hgu0]
    dsimp only [Lxu, fx, fu]
    rw [hXU0, hfx0, hfu0]
    simp [ContinuousLinearMap.adjoint_id]; module
  have hδz0 : ocAugCostate δz 0 = -(1 / 3 : ℝ) • xTarget := by
    dsimp only [δz]; rw [ocAugCostate_docForwardTraj, docForwardCostate_zero]; exact hVg0
  have hgθ : gθ = -(1 / 3 : ℝ) • xTarget := by
    dsimp only [gθ]
    rw [docAccumulateGrad_eq_sum, hξθ, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      hδz0, hTθx, zero_apply, add_zero]
    rw [Fin.sum_univ_two, hθX0, hθX1, hθU0, hθU1, hfθ0, hfθ1]
    simp
  exact ⟨hgradLτ.differentiableAt, hinvQuu, hgθ⟩

private lemma quadOc_solution_and_stationarity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    let θ₀ : E := 0
    let τ₀ : OcTraj E E 2 := 0
    let z₀ : OcAugmented E E 2 :=
      mkOcAugmented τ₀ (optimalCostate (quadEll E) (quadPhi E) (quadF E) θ₀ τ₀)
    IsParameterizedOcSolution (quadEll E) (quadPhi E) (quadF E) (quadXi E) θ₀ τ₀ ∧
      ∇ (fun w ↦ ocLagrangian (quadEll E) (quadPhi E) (quadF E) (quadXi E) w θ₀) z₀ = 0 := by
  intro θ₀ τ₀ z₀
  obtain ⟨hℓ, hφ, hf, _⟩ := quadOc_contDiff (E := E)
  have hsol : IsParameterizedOcSolution (quadEll E) (quadPhi E) (quadF E) (quadXi E) θ₀ τ₀ := by
    refine ⟨⟨rfl, fun _ ↦ by dsimp [quadF, τ₀]; simp⟩, fun τ _ ↦ ?_⟩
    have h0 : ocCost (quadEll E) (quadPhi E) θ₀ τ₀ = 0 := by simp [quadEll, quadPhi, τ₀]
    rw [h0, ocCost_def]
    positivity
  have hℓd (k : Fin 2) : DifferentiableAt ℝ (fun p : E × E ↦ quadEll E k p.1 p.2 θ₀)
      (ocTrajState τ₀ k.castSucc, ocTrajControl τ₀ k) :=
    ((hℓ k).differentiable (by decide) _).comp _
      (differentiableAt_id.prodMk (differentiableAt_const θ₀))
  have hfd (k : Fin 2) : DifferentiableAt ℝ (fun p : E × E ↦ quadF E k p.1 p.2 θ₀)
      (ocTrajState τ₀ k.castSucc, ocTrajControl τ₀ k) :=
    ((hf k).differentiable (by decide) _).comp _
      (differentiableAt_id.prodMk (differentiableAt_const θ₀))
  have hφd : DifferentiableAt ℝ (fun x ↦ quadPhi E x θ₀) (ocTrajState τ₀ (Fin.last 2)) :=
    (hφ.differentiable (by decide) _).comp _
      (differentiableAt_id.prodMk (differentiableAt_const θ₀))
  exact ⟨hsol, (optimality_conditions_parameterized_oc hsol hℓd hfd hφd).2⟩

private lemma quadOc_coupled_error_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    let θ₀ : E := 0
    let τ₀ : OcTraj E E 2 := 0
    let z₀ : OcAugmented E E 2 :=
      mkOcAugmented τ₀ (optimalCostate (quadEll E) (quadPhi E) (quadF E) θ₀ τ₀)
    ∃ C > 0, ∀ zHat ∈ Metric.closedBall z₀ (1 : ℝ),
      (∀ j : Fin 3, ‖ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) zHat θ₀ j -
        ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₀ θ₀ j‖ ≤
        C * ‖zHat - z₀‖) ∧
      (∀ k : Fin 2,
        ‖ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) zHat θ₀ k -
          ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₀ θ₀ k‖ ≤
          C * ‖zHat - z₀‖) ∧
      (∀ j : Fin 3, ‖ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) zHat θ₀ j -
          ocCoupledJacState (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₀ θ₀ j‖ ≤ C *
        ((∑ i : Fin 3, ‖ocAugState zHat i - ocAugState z₀ i‖) +
          (∑ t : Fin 2, ‖ocAugControl zHat t - ocAugControl z₀ t‖) +
          (∑ i : Fin 3, ‖ocAugCostate zHat i - ocAugCostate z₀ i‖))) ∧
      (∀ k : Fin 2,
        ‖ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) zHat θ₀ k -
          ocCoupledJacControl (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₀ θ₀ k‖ ≤ C *
        ((∑ i : Fin 3, ‖ocAugState zHat i - ocAugState z₀ i‖) +
          (∑ t : Fin 2, ‖ocAugControl zHat t - ocAugControl z₀ t‖) +
          (∑ i : Fin 3, ‖ocAugCostate zHat i - ocAugCostate z₀ i‖))) := by
  intro θ₀ τ₀ z₀
  obtain ⟨hℓ, hφ, hf, hξ⟩ := quadOc_contDiff (E := E)
  let α : ℝ := (1 + ‖(ocLagrangianHessianZZ (quadEll E) (quadPhi E) (quadF E) (quadXi E)
    z₀ θ₀).inverse‖)⁻¹
  let γ : ℝ := ‖ocLagrangianHessianZTheta (quadEll E) (quadPhi E) (quadF E) (quadXi E) z₀ θ₀‖
  have hα : 0 < α := inv_pos.mpr (by positivity)
  refine ⟨1 / α + 1 * γ / α ^ 2, by positivity, fun zHat hzHat ↦ ?_⟩
  exact coupled_oc_jacobian_error_bound hℓ hφ hf hξ hα
    (fun z _ ↦ (quadOc_coupled_riccati z θ₀).2.2.2.2.2.1)
    (fun z _ ↦ by
      rw [one_div]; dsimp only [α]; rw [inv_inv, (quadOc_hessians_const z z₀ θ₀).1]
      linarith)
    (fun z _ ↦ by
      rw [(quadOc_hessians_const z z₀ θ₀).1, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _))
    le_rfl
    (fun z _ ↦ by
      rw [(quadOc_hessians_const z z₀ θ₀).2, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _))
    hzHat

private lemma quadOc_stagewise_error_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    let θ₀ : E := 0
    let τ₀ : OcTraj E E 2 := 0
    let z₀ : OcAugmented E E 2 :=
      mkOcAugmented τ₀ (optimalCostate (quadEll E) (quadPhi E) (quadF E) θ₀ τ₀)
    let Quu : Fin 2 → OcStagePair E E → (E →L[ℝ] E) :=
      fun k _ ↦ ocCoupledQuu (quadEll E) (quadPhi E) (quadF E) z₀ θ₀ k
    let Qux : Fin 2 → OcStagePair E E → (E →L[ℝ] E) :=
      fun k _ ↦ ocCoupledQux (quadEll E) (quadPhi E) (quadF E) z₀ θ₀ k
    let Quθ : Fin 2 → OcStagePair E E → (E →L[ℝ] E) :=
      fun k _ ↦ ocCoupledQuθ (quadEll E) (quadPhi E) (quadF E) z₀ θ₀ k
    let fxS : Fin 2 → OcStagePair E E → (E →L[ℝ] E) :=
      fun k _ ↦ ocDynFDerivX (quadF E) z₀ θ₀ k
    let fuS : Fin 2 → OcStagePair E E → (E →L[ℝ] E) :=
      fun k _ ↦ ocDynFDerivU (quadF E) z₀ θ₀ k
    let fθS : Fin 2 → OcStagePair E E → (E →L[ℝ] E) :=
      fun k _ ↦ ocDynFDerivTheta (quadF E) z₀ θ₀ k
    let ξθ : E →L[ℝ] E := ocInitFDerivTheta (quadXi E) θ₀
    ∀ τHat ∈ Metric.closedBall τ₀ (1 : ℝ),
      (∀ k : Fin 2, ‖stagewiseJacControl Quu Qux Quθ fxS fuS fθS ξθ τHat k -
          stagewiseJacControl Quu Qux Quθ fxS fuS fθS ξθ τ₀ k‖ ≤
        ∑ t : Fin (k.1 + 1), jacControlErrCoeff 1 1 1 1 1 1 1 1 1 1 1 1 1 k.1 t.1 *
          ‖ocStagePair τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
            ocStagePair τ₀ ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖) ∧
      (∀ k : Fin 2, ‖stagewiseJacState Quu Qux Quθ fxS fuS fθS ξθ τHat k.succ -
          stagewiseJacState Quu Qux Quθ fxS fuS fθS ξθ τ₀ k.succ‖ ≤
        ∑ t : Fin (k.1 + 1), jacStateErrCoeff 1 1 1 1 1 1 1 1 1 1 1 1 1 (k.1 + 1) t.1 *
          ‖ocStagePair τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
            ocStagePair τ₀ ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖) := by
  intro θ₀ τ₀ z₀ Quu Qux Quθ fxS fuS fθS ξθ τHat hτHat
  obtain ⟨hQuu1, hQuu0, hQux1, hQux0, hQuθ_eq, hQuu_inv, _⟩ := quadOc_coupled_riccati z₀ θ₀
  obtain ⟨⟨_, _, _, hξθ0⟩, hdyn0, _⟩ := quadOc_blocks (E := E) z₀ θ₀
  have hQux_bdd : ∀ k : Fin 2, ‖ocCoupledQux (quadEll E) (quadPhi E) (quadF E) z₀ θ₀ k‖ ≤ 1 :=
    Fin.forall_fin_two.mpr ⟨by
      rw [hQux0, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact (mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le).trans
        (by norm_num),
      by rw [hQux1]; exact ContinuousLinearMap.norm_id_le⟩
  have hQuu_cond : ∀ k : Fin 2, ∀ v : E,
      (1 : ℝ) * ‖v‖ ≤ ‖ocCoupledQuu (quadEll E) (quadPhi E) (quadF E) z₀ θ₀ k v‖ :=
    Fin.forall_fin_two.mpr
      ⟨fun v ↦ by
        rw [hQuu0, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
        linarith [norm_nonneg v],
      fun v ↦ by
        rw [hQuu1, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
        linarith [norm_nonneg v]⟩
  exact jacobian_estimate_error_stagewise (X := E) (U := E) (Θ := E) (N := 2)
    (Quu := Quu) (Qux := Qux) (Quθ := Quθ) (fx := fxS) (fu := fuS) (fθ := fθS) (ξθ := ξθ)
    zero_lt_one
    (fun _ _ k ↦ hQuu_inv k)
    (fun _ _ k v ↦ hQuu_cond k v)
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _))
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _))
    (fun _ _ k ↦ hQux_bdd k)
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _))
    (fun _ _ k ↦ by dsimp [Quθ]; rw [hQuθ_eq k, norm_zero]; exact zero_le_one)
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _))
    (fun _ _ k ↦ by dsimp [fxS]; rw [(hdyn0 k).1]; exact ContinuousLinearMap.norm_id_le)
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _))
    (fun _ _ k ↦ by dsimp [fuS]; rw [(hdyn0 k).2.1]; exact ContinuousLinearMap.norm_id_le)
    (fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_one (norm_nonneg _))
    (fun _ _ k ↦ by dsimp [fθS]; rw [(hdyn0 k).2.2, norm_zero]; exact zero_le_one)
    (by dsimp [ξθ]; rw [hξθ0]; exact ContinuousLinearMap.norm_id_le)
    hτHat

end QuadOcHelpers

/-- Joint synthesis theorem on a concrete 2D Euclidean system (`E := EuclideanSpace ℝ (Fin 2)`,
horizon `N := 2`), simultaneously certifying parameterized optimal control optimality, KKT and
coupled Riccati invertibility, non-zero coupled state and control sensitivities, implicit
differentiation and `docAdjointVector` hypergradients, end-to-end DOC Riccati primal-loss
hypergradients, full-horizon and stagewise causal Jacobian error bounds, $C^2$ smoothness and
convexity of `relaxedInvBarrier (1 / 10)`, robust positive invariance of `safeSet h`, and
closed-loop `dtMpcIter` execution. -/
theorem exists_joint_dt_mpc_doc_system :
    let E := EuclideanSpace ℝ (Fin 2)
    let ξ : E → E := fun θ ↦ θ
    let f : Fin 2 → E → E → E → E := fun _ x u _ ↦ x + u
    let ℓ : Fin 2 → E → E → E → ℝ := fun _ _ u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let φ : E → E → ℝ := fun x _ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let θ₀ : E := 0
    let τ₀ : OcTraj E E 2 := 0
    let z₀ : OcAugmented E E 2 := mkOcAugmented τ₀ (optimalCostate ℓ φ f θ₀ τ₀)
    let xTarget : E := WithLp.toLp 2 ![1, 0]
    let L_τ : OcTraj E E 2 → ℝ :=
      fun τ ↦ (1 / 2 : ℝ) * ‖ocTrajState τ (Fin.last 2) - xTarget‖ ^ 2
    let L : OcAugmented E E 2 → ℝ := fun w ↦ L_τ (ocAugTraj w)
    let h : E → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let B : ℝ → ℝ := relaxedInvBarrier (1 / 10)
    let fStep : E → E → E := fun x u ↦ x + u
    let solveNom : E → ℝ → E := fun xBar θBar ↦ -θBar • xBar
    let solveAnc : E → E → ℝ → ℝ → E := fun x xBar θBar θ ↦ -θBar • xBar - θ • (x - xBar)
    let loss : E → E → ℝ → ℝ → ℝ := fun x xBar θBar θ ↦
      dtMpcLoss ![x, fStep x (solveAnc x xBar θBar θ)]
        ![xBar, fStep xBar (solveNom xBar θBar)] ![0, θ]
    let x₀ : E := WithLp.toLp 2 ![1 / 2, 0]
    let cl := dtMpcIter fStep solveNom solveAnc loss (1 / 10) x₀ (1 / 2) (1 / 2) (fun _ ↦ 0)
    let Lxx := ocLagBlockXX ℓ f z₀ θ₀
    let Lxu := ocLagBlockXU ℓ f z₀ θ₀
    let Lux := ocLagBlockUX ℓ f z₀ θ₀
    let Luu := ocLagBlockUU ℓ f z₀ θ₀
    let fx := ocDynFDerivX f z₀ θ₀
    let fu := ocDynFDerivU f z₀ θ₀
    let φxx := ocTermBlockXX φ z₀ θ₀
    let δz := docForwardTraj Lxx Lxu Lux Luu fx fu φxx
      (ocTrajState (∇ L_τ τ₀)) (ocTrajControl (∇ L_τ τ₀))
    let gθ := docAccumulateGrad (ocInitFDerivTheta ξ θ₀) (ocDynFDerivTheta f z₀ θ₀)
      (ocLagBlockThetaX ℓ f z₀ θ₀) (ocLagBlockThetaU ℓ f z₀ θ₀) (ocTermBlockThetaX φ z₀ θ₀) δz
    let Quu : Fin 2 → OcStagePair E E → (E →L[ℝ] E) := fun k _ ↦ ocCoupledQuu ℓ φ f z₀ θ₀ k
    let Qux : Fin 2 → OcStagePair E E → (E →L[ℝ] E) := fun k _ ↦ ocCoupledQux ℓ φ f z₀ θ₀ k
    let Quθ : Fin 2 → OcStagePair E E → (E →L[ℝ] E) := fun k _ ↦ ocCoupledQuθ ℓ φ f z₀ θ₀ k
    let fxS : Fin 2 → OcStagePair E E → (E →L[ℝ] E) := fun k _ ↦ ocDynFDerivX f z₀ θ₀ k
    let fuS : Fin 2 → OcStagePair E E → (E →L[ℝ] E) := fun k _ ↦ ocDynFDerivU f z₀ θ₀ k
    let fθS : Fin 2 → OcStagePair E E → (E →L[ℝ] E) := fun k _ ↦ ocDynFDerivTheta f z₀ θ₀ k
    let ξθ : E →L[ℝ] E := ocInitFDerivTheta ξ θ₀
    IsParameterizedOcSolution ℓ φ f ξ θ₀ τ₀ ∧
    ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ₀) z₀ = 0 ∧
    (∀ k : Fin 2, (ocCoupledQuu ℓ φ f z₀ θ₀ k).IsInvertible) ∧
    (ocLagrangianHessianZZ ℓ φ f ξ z₀ θ₀).IsInvertible ∧
    ocCoupledJacState ℓ φ f ξ z₀ θ₀ 0 ≠ 0 ∧
    (∀ k : Fin 2, ocCoupledJacControl ℓ φ f ξ z₀ θ₀ k ≠ 0) ∧
    (∃ zStar : E → OcAugmented E E 2,
      zStar θ₀ = z₀ ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
      (∀ᶠ θ in 𝓝 θ₀, ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) (zStar θ) = 0 ∧
        (ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).IsInvertible ∧
        HasFDerivAt zStar (-(ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).inverse ∘L
          ocLagrangianHessianZTheta ℓ φ f ξ (zStar θ) θ) θ) ∧
      (∃! d : OcAugmented E E 2, ocLagrangianHessianZZ ℓ φ f ξ z₀ θ₀ d = -∇ L z₀) ∧
      ocLagrangianHessianZZ ℓ φ f ξ z₀ θ₀ (docAdjointVector ℓ φ f ξ L z₀ θ₀) = -∇ L z₀ ∧
      HasGradientAt (fun θ' ↦ L (zStar θ'))
        (ocLagrangianHessianThetaZ ℓ φ f ξ z₀ θ₀ (docAdjointVector ℓ φ f ξ L z₀ θ₀)) θ₀) ∧
    (∃ zStar : E → OcAugmented E E 2,
      zStar θ₀ = z₀ ∧ ContDiffAt ℝ 1 zStar θ₀ ∧
      (∀ᶠ θ in 𝓝 θ₀, ∇ (fun w ↦ ocLagrangian ℓ φ f ξ w θ) (zStar θ) = 0 ∧
        (ocLagrangianHessianZZ ℓ φ f ξ (zStar θ) θ).IsInvertible) ∧
      HasGradientAt (fun θ' ↦ L_τ (ocAugTraj (zStar θ'))) gθ θ₀ ∧
      ∇ (fun θ' ↦ L_τ (ocAugTraj (zStar θ'))) θ₀ = gθ) ∧
    gθ = -(1 / 3 : ℝ) • xTarget ∧ gθ ≠ 0 ∧
    (∃ C > 0, ∀ zHat ∈ Metric.closedBall z₀ (1 : ℝ),
      (∀ j : Fin 3, ‖ocCoupledJacState ℓ φ f ξ zHat θ₀ j -
        ocCoupledJacState ℓ φ f ξ z₀ θ₀ j‖ ≤ C * ‖zHat - z₀‖) ∧
      (∀ k : Fin 2, ‖ocCoupledJacControl ℓ φ f ξ zHat θ₀ k -
        ocCoupledJacControl ℓ φ f ξ z₀ θ₀ k‖ ≤ C * ‖zHat - z₀‖) ∧
      (∀ j : Fin 3, ‖ocCoupledJacState ℓ φ f ξ zHat θ₀ j -
          ocCoupledJacState ℓ φ f ξ z₀ θ₀ j‖ ≤ C *
        ((∑ i : Fin 3, ‖ocAugState zHat i - ocAugState z₀ i‖) +
          (∑ t : Fin 2, ‖ocAugControl zHat t - ocAugControl z₀ t‖) +
          (∑ i : Fin 3, ‖ocAugCostate zHat i - ocAugCostate z₀ i‖))) ∧
      (∀ k : Fin 2, ‖ocCoupledJacControl ℓ φ f ξ zHat θ₀ k -
          ocCoupledJacControl ℓ φ f ξ z₀ θ₀ k‖ ≤ C *
        ((∑ i : Fin 3, ‖ocAugState zHat i - ocAugState z₀ i‖) +
          (∑ t : Fin 2, ‖ocAugControl zHat t - ocAugControl z₀ t‖) +
          (∑ i : Fin 3, ‖ocAugCostate zHat i - ocAugCostate z₀ i‖)))) ∧
    (∀ τHat ∈ Metric.closedBall τ₀ (1 : ℝ),
      (∀ k : Fin 2, ‖stagewiseJacControl Quu Qux Quθ fxS fuS fθS ξθ τHat k -
          stagewiseJacControl Quu Qux Quθ fxS fuS fθS ξθ τ₀ k‖ ≤
        ∑ t : Fin (k.1 + 1), jacControlErrCoeff 1 1 1 1 1 1 1 1 1 1 1 1 1 k.1 t.1 *
          ‖ocStagePair τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
            ocStagePair τ₀ ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖) ∧
      (∀ k : Fin 2, ‖stagewiseJacState Quu Qux Quθ fxS fuS fθS ξθ τHat k.succ -
          stagewiseJacState Quu Qux Quθ fxS fuS fθS ξθ τ₀ k.succ‖ ≤
        ∑ t : Fin (k.1 + 1), jacStateErrCoeff 1 1 1 1 1 1 1 1 1 1 1 1 1 (k.1 + 1) t.1 *
          ‖ocStagePair τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
            ocStagePair τ₀ ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖)) ∧
    ContDiff ℝ 2 B ∧ ConvexOn ℝ Set.univ B ∧
    Dynamics.IsRobustPositiveInvariantSet (fun x w ↦ uncertainStep fStep x (-(1 / 2 : ℝ) • x) w)
      (safeSet h) (Metric.closedBall (0 : E) (1 / 4)) (Metric.closedBall (0 : E) (1 / 2)) ∧
    (cl 1).1.1 ∈ safeSet h ∧ (cl 1).2.2 = 2 / 5 := by
  intro E ξ f ℓ φ θ₀ τ₀ z₀ xTarget L_τ L h B fStep solveNom solveAnc loss x₀ cl
    Lxx Lxu Lux Luu fx fu φxx δz gθ Quu Qux Quθ fxS fuS fθS ξθ
  obtain ⟨hℓ, hφ, hf, hξ⟩ := quadOc_contDiff (E := E)
  obtain ⟨hsol, hgrad_z₀⟩ := quadOc_solution_and_stationarity (E := E)
  have hxTarget_ne : xTarget ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : E ↦ v 0) h0
    simp [xTarget] at hcoord
  obtain ⟨_, _, _, _, _, hQuu_inv, hdx0, hdu0, _, hdu1⟩ :=
    quadOc_coupled_riccati (E := E) z₀ θ₀
  have hZZ_inv : (ocLagrangianHessianZZ ℓ φ f ξ z₀ θ₀).IsInvertible :=
    isInvertible_ocLagrangianHessianZZ_of_ocCoupledQuu ℓ φ f ξ z₀ θ₀ hℓ hφ hf hQuu_inv
  obtain ⟨hLτ_diff, hdocQuu_inv, hgθ_eq⟩ := quadOc_doc_riccati_hypergradient xTarget
  refine ⟨hsol, hgrad_z₀, hQuu_inv, hZZ_inv, ?_, ?_, ?_, ?_, hgθ_eq, ?_, ?_, ?_,
    contDiff_two_relaxedInvBarrier (by norm_num),
    convexOn_relaxedInvBarrier (by norm_num), ?_, ?_, ?_⟩
  · intro h0
    have hpt := DFunLike.congr_fun h0 xTarget
    rw [hdx0, ContinuousLinearMap.id_apply, zero_apply] at hpt
    exact hxTarget_ne hpt
  · exact Fin.forall_fin_two.mpr ⟨fun h0 ↦ by
      have hpt := DFunLike.congr_fun h0 xTarget
      rw [hdu0, smul_apply, ContinuousLinearMap.id_apply, zero_apply] at hpt
      exact hxTarget_ne ((smul_eq_zero.mp hpt).resolve_left (by norm_num)),
    fun h0 ↦ by
      have hpt := DFunLike.congr_fun h0 xTarget
      rw [hdu1, smul_apply, ContinuousLinearMap.id_apply, zero_apply] at hpt
      exact hxTarget_ne ((smul_eq_zero.mp hpt).resolve_left (by norm_num))⟩
  · have hL_diff : DifferentiableAt ℝ L z₀ :=
      DifferentiableAt.comp (g := L_τ) z₀ hLτ_diff
        (ocAugTrajCLM (X := E) (U := E) (N := 2)).differentiableAt
    obtain ⟨zStar1, hz1_0, hz1_cd, hz1_ev⟩ :=
      implicit_derivative_parameterized_oc hsol hℓ hφ hf hξ hZZ_inv
    obtain ⟨_, _, hfd1⟩ := hz1_ev.self_of_nhds
    have hinv_z1 : (ocLagrangianHessianZZ ℓ φ f ξ (zStar1 θ₀) θ₀).IsInvertible := by
      rw [hz1_0]; exact hZZ_inv
    have hL_z1 : DifferentiableAt ℝ L (zStar1 θ₀) := by
      rw [hz1_0]; exact hL_diff
    obtain ⟨hdoc_uniq, hdoc_eq, hdoc_grad⟩ :=
      hasGradientAt_doc_of_implicit_derivative hℓ hφ hf hξ hinv_z1 hfd1 hL_z1
    rw [hz1_0] at hdoc_uniq hdoc_eq hdoc_grad
    exact ⟨zStar1, hz1_0, hz1_cd, hz1_ev, hdoc_uniq, hdoc_eq, hdoc_grad⟩
  · exact docAlgorithm_primalLoss_hypergradient hℓ hφ hf hξ hsol hdocQuu_inv hLτ_diff
  · dsimp only [gθ]
    rw [hgθ_eq]
    intro h0
    exact hxTarget_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  · exact quadOc_coupled_error_bounds
  · exact quadOc_stagewise_error_bounds
  · exact exists_barrier_tube_mpc_2d_witness.2.2.2.2.1
  · exact exists_barrier_tube_mpc_2d_witness.2.2.2.2.2.2.1
  · exact exists_barrier_tube_mpc_2d_witness.2.2.2.2.2.2.2

end Papers.arxiv_2308_08426
