module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v2,
   https://arxiv.org/abs/2308.08426v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08426.LagrangeBlocks
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Operator Perturbation Bounds and Stagewise Jacobian Estimate Error

Banach- and Hilbert-space operator perturbation bounds, implicit Jacobian estimate error bounds,
stagewise sensitivity recursion, and stagewise causal Jacobian estimate error bounds from Section
3.3 and Appendix H of Oshin, Almubarak, and Theodorou, *Differentiable Robust Model Predictive
Control* (`arXiv:2308.08426v2`), verified under standard Lean axioms.

## Main declarations

- `norm_inverse_comp_sub_le`, `ocJacobianEstimate`, `norm_ocJacobianEstimate_sub_le`,
  `norm_inverse_le_of_lower_bound`, `isInvertible_and_norm_inverse_le_of_lower_bound`,
  `isInvertible_and_norm_inverse_le_of_coercive`, `OcStagePair`, `ocStagePair`,
  `norm_ocStagePair_sub_le`: operator perturbation, coercivity invertibility, and stage pairs.
- `stagewiseJacState`, `stagewiseJacControl`, `jacStateBound`, `jacControlBound`,
  `bounded_jacobians_stagewise`, `jacStateErrCoeff`, `jacControlErrCoeff`,
  `jacobian_estimate_error_stagewise`, `jacobian_estimate_error_sum_norm_pos`,
  `jacobian_estimate_error_sum_norm_pos_of_coercive`: stagewise recursion and causal error bounds.

## Source correspondence

-  (`sections/3_doc.tex`): `ocJacobianEstimate`,
  `norm_inverse_comp_sub_le`, `norm_ocJacobianEstimate_sub_le`.
- ,  (`supplementary/jac_error.tex`):
  `isInvertible_and_norm_inverse_le_of_lower_bound`, `isInvertible_and_norm_inverse_le_of_coercive`,
  `stagewiseJacState`, `stagewiseJacControl`, `jacStateBound`, `jacControlBound`,
  `bounded_jacobians_stagewise`.
- , : `jacStateErrCoeff`, `jacControlErrCoeff`,
  `jacobian_estimate_error_stagewise`, `jacobian_estimate_error_sum_norm_pos`,
  `jacobian_estimate_error_sum_norm_pos_of_coercive`.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open scoped InnerProductSpace NNReal

private lemma opNorm_comp_le_mul {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {T : B →L[ℝ] C} {S : A →L[ℝ] B} {a b : ℝ} (hT : ‖T‖ ≤ a) (hS : ‖S‖ ≤ b) : ‖T ∘L S‖ ≤ a * b :=
  (ContinuousLinearMap.opNorm_comp_le T S).trans
    (mul_le_mul hT hS (norm_nonneg S) ((norm_nonneg T).trans hT))

private lemma norm_inv_comp_sub_add {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {A AHat : Z →L[ℝ] Z} {B BHat : Θ →L[ℝ] Z}
    {α K M γ d r : ℝ} (hα : 0 < α) (hA : A.IsInvertible) (hAHat : AHat.IsInvertible)
    (hAi : ‖A.inverse‖ ≤ 1 / α) (hAHi : ‖AHat.inverse‖ ≤ 1 / α) (hAd : ‖AHat - A‖ ≤ K * d)
    (hBn : ‖B‖ ≤ γ) (hBd : ‖BHat - B‖ ≤ M * d + r) :
    ‖(-AHat.inverse ∘L BHat) - (-A.inverse ∘L B)‖ ≤ (M / α + K * γ / α ^ 2) * d + r / α := by
  have heq : A.inverse - AHat.inverse = A.inverse ∘L (AHat - A) ∘L AHat.inverse := calc
    A.inverse - AHat.inverse = A.inverse ∘L .id ℝ Z - .id ℝ Z ∘L AHat.inverse := by simp
    _ = A.inverse ∘L (AHat ∘L AHat.inverse) - (A.inverse ∘L A) ∘L AHat.inverse := by
        rw [hAHat.self_comp_inverse, hA.inverse_comp_self]
    _ = A.inverse ∘L (AHat - A) ∘L AHat.inverse := by ext; simp
  have hi : ‖A.inverse - AHat.inverse‖ ≤ (1 / α) * (K * d) * (1 / α) := heq ▸
    (opNorm_comp_le_mul hAi (opNorm_comp_le_mul hAd hAHi)).trans_eq (mul_assoc _ _ _).symm
  rw [show (-AHat.inverse ∘L BHat) - (-A.inverse ∘L B) = AHat.inverse ∘L (B - BHat) +
    (A.inverse - AHat.inverse) ∘L B by ext; simp; abel]
  exact ((norm_add_le _ _).trans (add_le_add (opNorm_comp_le_mul hAHi
    (by rwa [norm_sub_rev] : ‖B - BHat‖ ≤ M * d + r)) (opNorm_comp_le_mul hi hBn))).trans_eq
    (by field_simp [hα.ne']; ring)

/-- Banach-space perturbation bound for implicit derivative operators `-A⁻¹ ∘ B`. -/
theorem norm_inverse_comp_sub_le {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {A AHat : Z →L[ℝ] Z} {B BHat : Θ →L[ℝ] Z}
    {α K M γ d : ℝ} (hα : 0 < α) (hA : A.IsInvertible) (hAHat : AHat.IsInvertible)
    (hA_inv : ‖A.inverse‖ ≤ 1 / α) (hAHat_inv : ‖AHat.inverse‖ ≤ 1 / α)
    (hA_diff : ‖AHat - A‖ ≤ K * d) (hB_norm : ‖B‖ ≤ γ) (hB_diff : ‖BHat - B‖ ≤ M * d) :
    ‖(-AHat.inverse ∘L BHat) - (-A.inverse ∘L B)‖ ≤ (M / α + K * γ / α ^ 2) * d := by
  simpa using norm_inv_comp_sub_add hα hA hAHat hA_inv hAHat_inv hA_diff hB_norm
    (by simpa using hB_diff : ‖BHat - B‖ ≤ M * d + 0)

section OcJacobianEstimate
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}

/-- Implicit Jacobian estimate `J(zHat, θ) = -(L_{zz}(zHat, θ))⁻¹ ∘ L_{zθ}(zHat, θ)`. -/
noncomputable def ocJacobianEstimate (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (zHat : OcAugmented X U N) (θ : Θ) :
    Θ →L[ℝ] OcAugmented X U N :=
  -(ocLagrangianHessianZZ ℓ φ f ξ zHat θ).inverse ∘L ocLagrangianHessianZTheta ℓ φ f ξ zHat θ
theorem ocJacobianEstimate_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (zHat : OcAugmented X U N) (θ : Θ) :
    ocJacobianEstimate ℓ φ f ξ zHat θ = -(ocLagrangianHessianZZ ℓ φ f ξ zHat θ).inverse ∘L
      ocLagrangianHessianZTheta ℓ φ f ξ zHat θ := rfl

/-- Linear error bound `‖J(zHat, θ) - J(zStar, θ)‖ ≤ (M / α + K * γ / α ^ 2) * ‖zHat - zStar‖`. -/
theorem norm_ocJacobianEstimate_sub_le {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ}
    {f : Fin N → X → U → Θ → X} {ξ : Θ → X} {zStar zHat : OcAugmented X U N} {θ : Θ}
    {α K M γ : ℝ} (hα : 0 < α) (hStar_inv : (ocLagrangianHessianZZ ℓ φ f ξ zStar θ).IsInvertible)
    (hHat_inv : (ocLagrangianHessianZZ ℓ φ f ξ zHat θ).IsInvertible)
    (hStar_norm : ‖(ocLagrangianHessianZZ ℓ φ f ξ zStar θ).inverse‖ ≤ 1 / α)
    (hHat_norm : ‖(ocLagrangianHessianZZ ℓ φ f ξ zHat θ).inverse‖ ≤ 1 / α)
    (hZZ_lip : ‖ocLagrangianHessianZZ ℓ φ f ξ zHat θ - ocLagrangianHessianZZ ℓ φ f ξ zStar θ‖ ≤
      K * ‖zHat - zStar‖) (hZθ_bdd : ‖ocLagrangianHessianZTheta ℓ φ f ξ zStar θ‖ ≤ γ)
    (hZθ_lip : ‖ocLagrangianHessianZTheta ℓ φ f ξ zHat θ -
      ocLagrangianHessianZTheta ℓ φ f ξ zStar θ‖ ≤ M * ‖zHat - zStar‖) :
    ‖ocJacobianEstimate ℓ φ f ξ zHat θ - ocJacobianEstimate ℓ φ f ξ zStar θ‖ ≤
      (M / α + K * γ / α ^ 2) * ‖zHat - zStar‖ := by
  simpa only [ocJacobianEstimate_def, ContinuousLinearMap.neg_comp] using
    norm_inverse_comp_sub_le hα hStar_inv hHat_inv hStar_norm hHat_norm hZZ_lip hZθ_bdd hZθ_lip
end OcJacobianEstimate

/-- An invertible operator with `∀ v, α * ‖v‖ ≤ ‖A v‖` (`0 < α`) satisfies `‖A.inverse‖ ≤ 1 / α`. -/
theorem norm_inverse_le_of_lower_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : U →L[ℝ] U} {α : ℝ} (hA : A.IsInvertible) (hα : 0 < α) (hlow : ∀ v : U, α * ‖v‖ ≤ ‖A v‖) :
    ‖A.inverse‖ ≤ 1 / α := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  (ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hA.surjective fun v ↦ by
    rw [one_div_mul_eq_div, le_div_iff₀ hα, mul_comm]; exact hlow v)

/-- On finite-dimensional `U`, `∀ v, α * ‖v‖ ≤ ‖A v‖` (`0 < α`) gives invertibility and
`‖A.inverse‖ ≤ 1 / α`. -/
theorem isInvertible_and_norm_inverse_le_of_lower_bound {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [FiniteDimensional ℝ U] {A : U →L[ℝ] U} {α : ℝ} (hα : 0 < α)
    (hlow : ∀ v : U, α * ‖v‖ ≤ ‖A v‖) : A.IsInvertible ∧ ‖A.inverse‖ ≤ 1 / α := by
  have hb : ∀ v : U, ‖v‖ ≤ (1 / α) * ‖A v‖ := fun v ↦ by
    rw [one_div_mul_eq_div, le_div_iff₀ hα, mul_comm]; exact hlow v
  have hi : A.IsInvertible := ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    (LinearMap.surjective_of_injective (ContinuousLinearMap.injective_of_forall_norm_le hb)) hb
  exact ⟨hi, norm_inverse_le_of_lower_bound hi hα hlow⟩

private lemma norm_lower_bound_of_coercive {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {A : U →L[ℝ] U} {α : ℝ}
    (hcoerc : ∀ v : U, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (v : U) : α * ‖v‖ ≤ ‖A v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hmul : α * ‖v‖ * ‖v‖ ≤ ‖A v‖ * ‖v‖ := calc
      α * ‖v‖ * ‖v‖ = α * ‖v‖ ^ 2 := by ring
      _ ≤ ⟪A v, v⟫_ℝ := hcoerc v
      _ ≤ ‖A v‖ * ‖v‖ := real_inner_le_norm (A v) v
    exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hv)

/-- On complete inner-product space `U`, coercivity `∀ v, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ` (`0 < α`)
gives invertibility and `‖A.inverse‖ ≤ 1 / α`. -/
theorem isInvertible_and_norm_inverse_le_of_coercive {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {A : U →L[ℝ] U} {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : U, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) : A.IsInvertible ∧ ‖A.inverse‖ ≤ 1 / α := by
  have hlow : ∀ v : U, α * ‖v‖ ≤ ‖A v‖ := norm_lower_bound_of_coercive hcoerc
  have hb : ∀ v : U, ‖v‖ ≤ (1 / α) * ‖A v‖ := fun v ↦ by
    rw [one_div_mul_eq_div, le_div_iff₀ hα, mul_comm]; exact hlow v
  have hanti : AntilipschitzWith ⟨1 / α, by positivity⟩ A :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      simp only [dist_eq_norm, ← map_sub]; exact hb (x - y)
  let K : Submodule ℝ U := LinearMap.range (A : U →ₗ[ℝ] U)
  have hclosed : IsClosed (K : Set U) := hanti.isClosed_range A.uniformContinuous
  have hortho : Kᗮ = ⊥ := by
    rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_bot, ← norm_eq_zero]
    have hsq : α * ‖w‖ ^ 2 ≤ 0 :=
      (hcoerc w).trans_eq ((Submodule.mem_orthogonal K w).mp hw (A w) ⟨w, rfl⟩)
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hsq hα) (sq_nonneg _))
  have htop : K = ⊤ := SetLike.coe_injective <| by
    rw [← hclosed.closure_eq, ← Submodule.topologicalClosure_coe,
      Submodule.topologicalClosure_eq_top_iff.mpr hortho]
  have hi : A.IsInvertible := ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    (LinearMap.range_eq_top.mp htop) hb
  exact ⟨hi, norm_inverse_le_of_lower_bound hi hα hlow⟩

/-- Stagewise state-control pair space `WithLp 2 (X × U)`. -/
abbrev OcStagePair (X U : Type*) : Type _ := WithLp 2 (X × U)
/-- Stage-`k` state-control pair `τ_k = (x_k, u_k)` from `τ : OcTraj X U N`. -/
def ocStagePair {X U : Type*} {N : ℕ} (τ : OcTraj X U N) (k : Fin N) : OcStagePair X U :=
  WithLp.toLp 2 (ocTrajState τ k.castSucc, ocTrajControl τ k)
theorem ocStagePair_def {X U : Type*} {N : ℕ} (τ : OcTraj X U N) (k : Fin N) :
    ocStagePair τ k = WithLp.toLp 2 (ocTrajState τ k.castSucc, ocTrajControl τ k) := rfl
@[simp, grind =] lemma ocStagePair_fst {X U : Type*} {N : ℕ} (τ : OcTraj X U N) (k : Fin N) :
    WithLp.fst (ocStagePair τ k) = ocTrajState τ k.castSucc := rfl
@[simp, grind =] lemma ocStagePair_snd {X U : Type*} {N : ℕ} (τ : OcTraj X U N) (k : Fin N) :
    WithLp.snd (ocStagePair τ k) = ocTrajControl τ k := rfl

/-- Stage-pair norm bounds by the trajectory norm `‖τ₁ - τ₂‖` and component sum norm. -/
theorem norm_ocStagePair_sub_le {X U : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup U] {N : ℕ} (τ₁ τ₂ : OcTraj X U N) (k : Fin N) :
    ‖ocStagePair τ₁ k - ocStagePair τ₂ k‖ ≤ ‖τ₁ - τ₂‖ ∧ ‖ocStagePair τ₁ k - ocStagePair τ₂ k‖ ≤
      ‖ocTrajState τ₁ k.castSucc - ocTrajState τ₂ k.castSucc‖ +
        ‖ocTrajControl τ₁ k - ocTrajControl τ₂ k‖ := by
  have hp : ‖ocStagePair τ₁ k - ocStagePair τ₂ k‖ ^ 2 =
      ‖ocTrajState τ₁ k.castSucc - ocTrajState τ₂ k.castSucc‖ ^ 2 +
        ‖ocTrajControl τ₁ k - ocTrajControl τ₂ k‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (ocStagePair τ₁ k - ocStagePair τ₂ k)
  have ht : ‖τ₁ - τ₂‖ ^ 2 = ‖ocTrajState τ₁ - ocTrajState τ₂‖ ^ 2 +
      ‖ocTrajControl τ₁ - ocTrajControl τ₂‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (τ₁ - τ₂)
  have hx := pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (ocTrajState τ₁ - ocTrajState τ₂) k.castSucc) 2
  have hu := pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (ocTrajControl τ₁ - ocTrajControl τ₂) k) 2
  simp only [PiLp.sub_apply] at hx hu
  have hab := mul_nonneg (norm_nonneg (ocTrajState τ₁ k.castSucc - ocTrajState τ₂ k.castSucc))
    (norm_nonneg (ocTrajControl τ₁ k - ocTrajControl τ₂ k))
  exact ⟨le_of_sq_le_sq (by linarith) (norm_nonneg _),
    le_of_sq_le_sq (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))⟩

section StagewiseSensitivities
variable {X U Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
  (Quu : Fin N → OcStagePair X U → (U →L[ℝ] U)) (Qux : Fin N → OcStagePair X U → (X →L[ℝ] U))
  (Quθ : Fin N → OcStagePair X U → (Θ →L[ℝ] U)) (fx : Fin N → OcStagePair X U → (X →L[ℝ] X))
  (fu : Fin N → OcStagePair X U → (U →L[ℝ] X)) (fθ : Fin N → OcStagePair X U → (Θ →L[ℝ] X))
  (ξθ : Θ →L[ℝ] X) (τ : OcTraj X U N)

/-- Stagewise state sensitivity recursion `∂x_j : Θ →L[ℝ] X`. -/
noncomputable def stagewiseJacState (j : Fin (N + 1)) : Θ →L[ℝ] X :=
  Fin.induction ξθ (fun k dx ↦ let p := ocStagePair τ k
    let du := -(Quu k p).inverse ∘L Quθ k p - (Quu k p).inverse ∘L Qux k p ∘L dx
    fx k p ∘L dx + fu k p ∘L du + fθ k p) j
/-- Stagewise control sensitivity `∂u_k = -Q_{uu}⁻¹ Q_{uθ} - Q_{uu}⁻¹ Q_{ux} ∂x_k`. -/
noncomputable def stagewiseJacControl (k : Fin N) : Θ →L[ℝ] U :=
  -(Quu k (ocStagePair τ k)).inverse ∘L Quθ k (ocStagePair τ k) -
    (Quu k (ocStagePair τ k)).inverse ∘L Qux k (ocStagePair τ k) ∘L
      stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ k.castSucc
@[simp, grind =] lemma stagewiseJacState_zero :
    stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ 0 = ξθ := rfl
theorem stagewiseJacControl_def (k : Fin N) : stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τ k =
    -(Quu k (ocStagePair τ k)).inverse ∘L Quθ k (ocStagePair τ k) -
      (Quu k (ocStagePair τ k)).inverse ∘L Qux k (ocStagePair τ k) ∘L
        stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ k.castSucc := rfl
@[simp, grind =] lemma stagewiseJacState_succ (k : Fin N) :
    stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ k.succ =
      fx k (ocStagePair τ k) ∘L stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ k.castSucc +
        fu k (ocStagePair τ k) ∘L stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τ k +
        fθ k (ocStagePair τ k) := by
  dsimp only [stagewiseJacState, stagewiseJacControl]; rw [Fin.induction_succ]
end StagewiseSensitivities

/-- Recursive state-Jacobian norm bound `ν_k`. -/
noncomputable def jacStateBound (α β γ ρ ζ η σ : ℝ) : ℕ → ℝ
  | 0 => ρ
  | k + 1 => let νk := jacStateBound α β γ ρ ζ η σ k; ζ * νk + η * ((γ + β * νk) / α) + σ
/-- Recursive control-Jacobian norm bound `μ_k = (γ + β ν_k) / α`. -/
noncomputable def jacControlBound (α β γ ρ ζ η σ : ℝ) (k : ℕ) : ℝ :=
  (γ + β * jacStateBound α β γ ρ ζ η σ k) / α
@[simp, grind =] lemma jacStateBound_zero (α β γ ρ ζ η σ : ℝ) :
    jacStateBound α β γ ρ ζ η σ 0 = ρ := rfl
theorem jacControlBound_def (α β γ ρ ζ η σ : ℝ) (k : ℕ) :
    jacControlBound α β γ ρ ζ η σ k = (γ + β * jacStateBound α β γ ρ ζ η σ k) / α := rfl
@[simp, grind =] lemma jacControlBound_apply (α β γ ρ ζ η σ : ℝ) (k : ℕ) :
    jacControlBound α β γ ρ ζ η σ k = (γ + β * jacStateBound α β γ ρ ζ η σ k) / α := rfl
@[simp, grind =] lemma jacStateBound_succ (α β γ ρ ζ η σ : ℝ) (k : ℕ) :
    jacStateBound α β γ ρ ζ η σ (k + 1) =
      ζ * jacStateBound α β γ ρ ζ η σ k + η * jacControlBound α β γ ρ ζ η σ k + σ := rfl

/-- Stagewise norm bounds `‖∂x_j‖ ≤ ν_j` and `‖∂u_k‖ ≤ μ_k` along trajectory `τ` under inverse,
cross-Hessian, and dynamics Jacobian operator bounds. -/
theorem bounded_jacobians_stagewise {X U Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
    {Quu : Fin N → OcStagePair X U → (U →L[ℝ] U)} {Qux : Fin N → OcStagePair X U → (X →L[ℝ] U)}
    {Quθ : Fin N → OcStagePair X U → (Θ →L[ℝ] U)} {fx : Fin N → OcStagePair X U → (X →L[ℝ] X)}
    {fu : Fin N → OcStagePair X U → (U →L[ℝ] X)} {fθ : Fin N → OcStagePair X U → (Θ →L[ℝ] X)}
    {ξθ : Θ →L[ℝ] X} {τ : OcTraj X U N} {α β γ ρ ζ η σ : ℝ} (hα : 0 < α)
    (hQuu : ∀ k : Fin N, ‖(Quu k (ocStagePair τ k)).inverse‖ ≤ 1 / α)
    (hQux : ∀ k : Fin N, ‖Qux k (ocStagePair τ k)‖ ≤ β)
    (hQuθ : ∀ k : Fin N, ‖Quθ k (ocStagePair τ k)‖ ≤ γ)
    (hfx : ∀ k : Fin N, ‖fx k (ocStagePair τ k)‖ ≤ ζ)
    (hfu : ∀ k : Fin N, ‖fu k (ocStagePair τ k)‖ ≤ η)
    (hfθ : ∀ k : Fin N, ‖fθ k (ocStagePair τ k)‖ ≤ σ) (hξθ : ‖ξθ‖ ≤ ρ) :
    (∀ j : Fin (N + 1),
      ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ j‖ ≤ jacStateBound α β γ ρ ζ η σ j.1) ∧
    (∀ k : Fin N,
      ‖stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τ k‖ ≤ jacControlBound α β γ ρ ζ η σ k.1) := by
  have hu (k : Fin N) (hdx : ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ k.castSucc‖ ≤
      jacStateBound α β γ ρ ζ η σ k.1) :
      ‖stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τ k‖ ≤ jacControlBound α β γ ρ ζ η σ k.1 := by
    rw [stagewiseJacControl_def, jacControlBound_apply]
    have h1 : ‖-(Quu k (ocStagePair τ k)).inverse ∘L Quθ k (ocStagePair τ k)‖ ≤ (1 / α) * γ := by
      simpa only [ContinuousLinearMap.neg_comp, norm_neg] using opNorm_comp_le_mul (hQuu k) (hQuθ k)
    exact ((norm_sub_le _ _).trans (add_le_add h1
      (opNorm_comp_le_mul (hQuu k) (opNorm_comp_le_mul (hQux k) hdx)))).trans_eq
      (by field_simp [hα.ne'])
  have hx : ∀ j : Fin (N + 1),
      ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τ j‖ ≤ jacStateBound α β γ ρ ζ η σ j.1 :=
    Fin.induction (by simpa using hξθ) fun k ih ↦ by
      rw [stagewiseJacState_succ, Fin.val_succ, jacStateBound_succ]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (opNorm_comp_le_mul (hfx k) ih) (opNorm_comp_le_mul (hfu k) (hu k ih))))
        (hfθ k))
  exact ⟨hx, fun k ↦ hu k (hx k.castSucc)⟩

/-- Recursive stagewise state-Jacobian error coefficient `D_{k, t}`. -/
noncomputable def jacStateErrCoeff (α β γ ρ ζ η σ K L M A B N_lip : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k + 1, t => let νk := jacStateBound α β γ ρ ζ η σ k; let μk := jacControlBound α β γ ρ ζ η σ k
      let ckk := M / α + νk * L / α + K * (γ + β * νk) / α ^ 2
      if t < k then let d := jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t
        ζ * d + η * ((β / α) * d)
      else if t = k then νk * A + μk * B + N_lip + η * ckk else 0
/-- Recursive stagewise control-Jacobian error coefficient `C_{k, t}`. -/
noncomputable def jacControlErrCoeff (α β γ ρ ζ η σ K L M A B N_lip : ℝ) (k t : ℕ) : ℝ :=
  let νk := jacStateBound α β γ ρ ζ η σ k
  if t < k then (β / α) * jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t
  else if t = k then M / α + νk * L / α + K * (γ + β * νk) / α ^ 2 else 0
@[simp, grind =] lemma jacStateErrCoeff_zero (α β γ ρ ζ η σ K L M A B N_lip : ℝ) (t : ℕ) :
    jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip 0 t = 0 := rfl
@[simp, grind =] lemma jacControlErrCoeff_diag (α β γ ρ ζ η σ K L M A B N_lip : ℝ) (k : ℕ) :
    jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k k = M / α + jacStateBound α β γ ρ ζ η σ k
      * L / α + K * (γ + β * jacStateBound α β γ ρ ζ η σ k) / α ^ 2 := by simp [jacControlErrCoeff]
/-- Off-diagonal recurrence for `jacControlErrCoeff` when `t < k`. -/
lemma jacControlErrCoeff_of_lt (α β γ ρ ζ η σ K L M A B N_lip : ℝ) {k t : ℕ} (ht : t < k) :
    jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t =
      (β / α) * jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t := by
  simp [jacControlErrCoeff, ht]
/-- Off-diagonal recurrence for `jacStateErrCoeff` at `k + 1` when `t < k`. -/
lemma jacStateErrCoeff_succ_of_lt (α β γ ρ ζ η σ K L M A B N_lip : ℝ) {k t : ℕ} (ht : t < k) :
    jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip (k + 1) t =
      ζ * jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t +
        η * jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t := by
  simp [jacStateErrCoeff, jacControlErrCoeff, ht]
@[simp, grind =] lemma jacStateErrCoeff_succ_diag (α β γ ρ ζ η σ K L M A B N_lip : ℝ) (k : ℕ) :
    jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip (k + 1) k =
      jacStateBound α β γ ρ ζ η σ k * A + jacControlBound α β γ ρ ζ η σ k * B + N_lip +
        η * jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k k := by
  simp [jacStateErrCoeff, jacControlErrCoeff]

/-- Stagewise causal Jacobian estimate error bound in terms of `‖τHat_t - τStar_t‖` (`0 ≤ t ≤ k`)
under local boundedness, Lipschitz continuity, and `Q_{uu}` well-conditioning. -/
theorem jacobian_estimate_error_stagewise {X U Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
    {Quu : Fin N → OcStagePair X U → (U →L[ℝ] U)} {Qux : Fin N → OcStagePair X U → (X →L[ℝ] U)}
    {Quθ : Fin N → OcStagePair X U → (Θ →L[ℝ] U)} {fx : Fin N → OcStagePair X U → (X →L[ℝ] X)}
    {fu : Fin N → OcStagePair X U → (U →L[ℝ] X)} {fθ : Fin N → OcStagePair X U → (Θ →L[ℝ] X)}
    {ξθ : Θ →L[ℝ] X} {τStar τHat : OcTraj X U N} {ε α β γ ρ ζ η σ K L M A B N_lip : ℝ}
    (hα : 0 < α)
    (hQuu_inv : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N,
      (Quu k (ocStagePair τ k)).IsInvertible)
    (hQuu_cond : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ∀ v : U,
      α * ‖v‖ ≤ ‖Quu k (ocStagePair τ k) v‖)
    (hQuu_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N,
      ‖Quu k (ocStagePair τ k) - Quu k (ocStagePair τStar k)‖ ≤
        K * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQux_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N,
      ‖Qux k (ocStagePair τ k) - Qux k (ocStagePair τStar k)‖ ≤
        L * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQux_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Qux k (ocStagePair τ k)‖ ≤ β)
    (hQuθ_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N,
      ‖Quθ k (ocStagePair τ k) - Quθ k (ocStagePair τStar k)‖ ≤
        M * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQuθ_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Quθ k (ocStagePair τ k)‖ ≤ γ)
    (hfx_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N,
      ‖fx k (ocStagePair τ k) - fx k (ocStagePair τStar k)‖ ≤
        A * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfx_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fx k (ocStagePair τ k)‖ ≤ ζ)
    (hfu_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N,
      ‖fu k (ocStagePair τ k) - fu k (ocStagePair τStar k)‖ ≤
        B * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfu_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fu k (ocStagePair τ k)‖ ≤ η)
    (hfθ_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N,
      ‖fθ k (ocStagePair τ k) - fθ k (ocStagePair τStar k)‖ ≤
        N_lip * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfθ_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fθ k (ocStagePair τ k)‖ ≤ σ)
    (hξθ_bdd : ‖ξθ‖ ≤ ρ) (hτHat : τHat ∈ Metric.closedBall τStar ε) :
    (∀ k : Fin N, ‖stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τHat k -
        stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τStar k‖ ≤
      ∑ t : Fin (k.1 + 1), jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1 t.1 *
        ‖ocStagePair τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
          ocStagePair τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖) ∧
    (∀ k : Fin N, ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.succ -
        stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.succ‖ ≤
      ∑ t : Fin (k.1 + 1), jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip (k.1 + 1) t.1 *
        ‖ocStagePair τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
          ocStagePair τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖) := by
  have hτStar : τStar ∈ Metric.closedBall τStar ε :=
    Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.mp hτHat))
  have hinv (τ : OcTraj X U N) (hτ : τ ∈ Metric.closedBall τStar ε) (k : Fin N) :
      ‖(Quu k (ocStagePair τ k)).inverse‖ ≤ 1 / α :=
    norm_inverse_le_of_lower_bound (hQuu_inv τ hτ k) hα (hQuu_cond τ hτ k)
  obtain ⟨hx_bdd, hu_bdd⟩ := bounded_jacobians_stagewise hα (hinv τStar hτStar)
    (hQux_bdd τStar hτStar) (hQuθ_bdd τStar hτStar) (hfx_bdd τStar hτStar)
    (hfu_bdd τStar hτStar) (hfθ_bdd τStar hτStar) hξθ_bdd
  let dNat (t : ℕ) : ℝ :=
    if ht : t < N then ‖ocStagePair τHat ⟨t, ht⟩ - ocStagePair τStar ⟨t, ht⟩‖ else 0
  have hd_eq (t : ℕ) (ht : t < N) :
      dNat t = ‖ocStagePair τHat ⟨t, ht⟩ - ocStagePair τStar ⟨t, ht⟩‖ := dite_eq_left ht
  have hu_step (k : Fin N) (hdx_err :
      ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.castSucc -
          stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.castSucc‖ ≤
        ∑ t : Fin k.1, jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1 t.1 * dNat t.1) :
      ‖stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τHat k -
          stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τStar k‖ ≤ ∑ t : Fin (k.1 + 1),
        jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1 t.1 * dNat t.1 := by
    set pH := ocStagePair τHat k; set pS := ocStagePair τStar k
    set dxH := stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.castSucc
    set dxS := stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.castSucc
    have h3 := opNorm_comp_le_mul (hQux_lip τHat hτHat k) (hx_bdd k.castSucc)
    simp only [Fin.val_castSucc] at h3
    have hB : ‖(Quθ k pH + Qux k pH ∘L dxH) - (Quθ k pS + Qux k pS ∘L dxS)‖ ≤
        (M + jacStateBound α β γ ρ ζ η σ k.1 * L) * dNat k.1 + β * ‖dxH - dxS‖ := by
      rw [show (Quθ k pH + Qux k pH ∘L dxH) - (Quθ k pS + Qux k pS ∘L dxS) = (Quθ k pH - Quθ k pS) +
        Qux k pH ∘L (dxH - dxS) + (Qux k pH - Qux k pS) ∘L dxS by ext; simp; abel, hd_eq k.1 k.2]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (hQuθ_lip τHat hτHat k) (opNorm_comp_le_mul (hQux_bdd τHat hτHat k) le_rfl))) h3)).trans_eq
        (by ring)
    have hinv_b := norm_inv_comp_sub_add hα (hQuu_inv τStar hτStar k) (hQuu_inv τHat hτHat k)
      (hinv τStar hτStar k) (hinv τHat hτHat k) (hd_eq k.1 k.2 ▸ hQuu_lip τHat hτHat k)
      (by simpa only [Fin.val_castSucc] using (norm_add_le _ _).trans (add_le_add
        (hQuθ_bdd τStar hτStar k) (opNorm_comp_le_mul (hQux_bdd τStar hτStar k)
          (hx_bdd k.castSucc))) :
        ‖Quθ k pS + Qux k pS ∘L dxS‖ ≤ γ + β * jacStateBound α β γ ρ ζ η σ k.1) hB
    rw [← show stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τHat k -
        stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τStar k =
        (-(Quu k pH).inverse ∘L (Quθ k pH + Qux k pH ∘L dxH)) -
        (-(Quu k pS).inverse ∘L (Quθ k pS + Qux k pS ∘L dxS)) by
      ext; simp [stagewiseJacControl_def, pH, pS, dxH, dxS]; abel] at hinv_b
    have hsum : (∑ t : Fin k.1, jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1
        (Fin.castSucc t).1 * dNat (Fin.castSucc t).1) = (β / α) *
        ∑ t : Fin k.1, jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1 t.1 * dNat t.1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
        rw [Fin.val_castSucc, jacControlErrCoeff_of_lt _ _ _ _ _ _ _ _ _ _ _ _ _ t.2, mul_assoc]
    rw [Fin.sum_univ_castSucc, add_comm, Fin.val_last, jacControlErrCoeff_diag, hsum]
    have hdx_mul := mul_le_mul_of_nonneg_left hdx_err
      (div_nonneg ((norm_nonneg _).trans (hQux_bdd τHat hτHat k)) hα.le)
    rw [show β * ‖dxH - dxS‖ / α = (β / α) * ‖dxH - dxS‖ by ring] at hinv_b
    exact hinv_b.trans (add_le_add (le_of_eq (by ring)) hdx_mul)
  have hx_all : ∀ j : Fin (N + 1),
      ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat j -
          stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar j‖ ≤
        ∑ t : Fin j.1, jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip j.1 t.1 * dNat t.1 :=
    Fin.induction (by simp) fun k ih ↦ by
      have hdu := hu_step k ih
      set pH := ocStagePair τHat k; set pS := ocStagePair τStar k
      set dxH := stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.castSucc
      set dxS := stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.castSucc
      set duH := stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τHat k
      set duS := stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τStar k
      have h2 := opNorm_comp_le_mul (hd_eq k.1 k.2 ▸ hfx_lip τHat hτHat k) (hx_bdd k.castSucc)
      simp only [Fin.val_castSucc] at h2 ih
      have hstep : ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.succ -
          stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.succ‖ ≤
          ζ * ‖dxH - dxS‖ + η * ‖duH - duS‖ + (jacStateBound α β γ ρ ζ η σ k.1 * A +
            jacControlBound α β γ ρ ζ η σ k.1 * B + N_lip) * dNat k.1 := by
        rw [show stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.succ -
            stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.succ =
            fx k pH ∘L (dxH - dxS) + (fx k pH - fx k pS) ∘L dxS + fu k pH ∘L (duH - duS) +
              (fu k pH - fu k pS) ∘L duS + (fθ k pH - fθ k pS) by
          ext; simp [stagewiseJacState_succ, pH, pS, dxH, dxS, duH, duS]; abel]
        exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            (opNorm_comp_le_mul (hfx_bdd τHat hτHat k) le_rfl) h2))
            (opNorm_comp_le_mul (hfu_bdd τHat hτHat k) le_rfl)))
          (opNorm_comp_le_mul (hd_eq k.1 k.2 ▸ hfu_lip τHat hτHat k) (hu_bdd k))))
          (hd_eq k.1 k.2 ▸ hfθ_lip τHat hτHat k))).trans_eq (by ring)
      simp only [Fin.val_succ]; rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, jacStateErrCoeff_succ_diag]
      rw [show (∑ x : Fin k.1, jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip (k.1 + 1) x.1 *
          dNat x.1) = ζ * (∑ t : Fin k.1, jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1 t.1 *
          dNat t.1) + η * (∑ t : Fin k.1, jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1
          t.1 * dNat t.1) by
        have hs (x : Fin k.1) : jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip (k.1 + 1) x.1 *
            dNat x.1 = ζ * (jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1 x.1 * dNat x.1) +
              η * (jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k.1 x.1 * dNat x.1) := by
          rw [jacStateErrCoeff_succ_of_lt _ _ _ _ _ _ _ _ _ _ _ _ _ x.2]; ring
        simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]]
      rw [Fin.sum_univ_castSucc] at hdu; simp only [Fin.val_castSucc, Fin.val_last] at hdu
      exact hstep.trans <| (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left ih ((norm_nonneg _).trans (hfx_bdd τHat hτHat k)))
        (mul_le_mul_of_nonneg_left hdu ((norm_nonneg _).trans (hfu_bdd τHat hτHat k))))
        le_rfl).trans_eq (by ring)
  exact ⟨fun k ↦ (hu_step k (hx_all k.castSucc)).trans_eq (Finset.sum_congr rfl fun t _ ↦ by
      rw [hd_eq t.1 (Nat.lt_of_lt_of_le t.2 k.2)]),
    fun k ↦ (hx_all k.succ).trans_eq (Finset.sum_congr rfl fun t _ ↦ by
      simp only [Fin.val_succ]; rw [hd_eq t.1 (Nat.lt_of_lt_of_le t.2 k.2)])⟩

private lemma sum_max_one_mul_le_of_stagePair {X U : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup U] {N n : ℕ} (hk : n < N) (τHat τStar : OcTraj X U N)
    (c : ℕ → ℝ) (e : ℝ) (he : e ≤ ∑ t : Fin (n + 1), c t.1 *
      ‖ocStagePair τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩ -
        ocStagePair τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩‖) :
    e ≤ ∑ t : Fin (n + 1), max (c t.1) 1 *
      (‖ocTrajState τHat ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 hk)⟩ -
          ocTrajState τStar ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 hk)⟩‖ +
        ‖ocTrajControl τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩ -
          ocTrajControl τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩‖) :=
  he.trans (Finset.sum_le_sum fun t _ ↦ mul_le_mul (le_max_left _ _)
    (norm_ocStagePair_sub_le τHat τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩).2 (norm_nonneg _)
    (zero_le_one.trans (le_max_right _ _)))

/-- Finite-dimensional sum-of-norms corollary of `jacobian_estimate_error_stagewise` with strictly
positive constants `C k t, D k t > 0`. -/
theorem jacobian_estimate_error_sum_norm_pos {X U Θ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
    {Quu : Fin N → OcStagePair X U → (U →L[ℝ] U)} {Qux : Fin N → OcStagePair X U → (X →L[ℝ] U)}
    {Quθ : Fin N → OcStagePair X U → (Θ →L[ℝ] U)} {fx : Fin N → OcStagePair X U → (X →L[ℝ] X)}
    {fu : Fin N → OcStagePair X U → (U →L[ℝ] X)} {fθ : Fin N → OcStagePair X U → (Θ →L[ℝ] X)}
    {ξθ : Θ →L[ℝ] X} {τStar : OcTraj X U N} {ε α β γ ρ ζ η σ K L M A B N_lip : ℝ} (hα : 0 < α)
    (hQuu_cond : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ∀ v : U,
      α * ‖v‖ ≤ ‖Quu k (ocStagePair τ k) v‖)
    (hQuu_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Quu k (ocStagePair τ k) -
      Quu k (ocStagePair τStar k)‖ ≤ K * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQux_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Qux k (ocStagePair τ k) -
      Qux k (ocStagePair τStar k)‖ ≤ L * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQux_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Qux k (ocStagePair τ k)‖ ≤ β)
    (hQuθ_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Quθ k (ocStagePair τ k) -
      Quθ k (ocStagePair τStar k)‖ ≤ M * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQuθ_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Quθ k (ocStagePair τ k)‖ ≤ γ)
    (hfx_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fx k (ocStagePair τ k) -
      fx k (ocStagePair τStar k)‖ ≤ A * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfx_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fx k (ocStagePair τ k)‖ ≤ ζ)
    (hfu_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fu k (ocStagePair τ k) -
      fu k (ocStagePair τStar k)‖ ≤ B * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfu_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fu k (ocStagePair τ k)‖ ≤ η)
    (hfθ_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fθ k (ocStagePair τ k) -
      fθ k (ocStagePair τStar k)‖ ≤ N_lip * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfθ_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fθ k (ocStagePair τ k)‖ ≤ σ)
    (hξθ_bdd : ‖ξθ‖ ≤ ρ) :
    ∃ C D : ℕ → ℕ → ℝ, (∀ k t : ℕ, 0 < C k t ∧ 0 < D k t) ∧
      ∀ τHat ∈ Metric.closedBall τStar ε,
        (∀ k : Fin N, ‖stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τHat k -
            stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τStar k‖ ≤
          ∑ t : Fin (k.1 + 1), C k.1 t.1 *
            (‖ocTrajState τHat ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩ -
                ocTrajState τStar ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩‖ +
              ‖ocTrajControl τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
                ocTrajControl τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖)) ∧
        (∀ k : Fin N, ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.succ -
            stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.succ‖ ≤
          ∑ t : Fin (k.1 + 1), D (k.1 + 1) t.1 *
            (‖ocTrajState τHat ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩ -
                ocTrajState τStar ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩‖ +
              ‖ocTrajControl τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
                ocTrajControl τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖)) := by
  refine ⟨fun k t ↦ max (jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t) 1,
    fun k t ↦ max (jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t) 1,
    fun _ _ ↦ ⟨zero_lt_one.trans_le (le_max_right _ _), zero_lt_one.trans_le (le_max_right _ _)⟩,
    fun τHat hτHat ↦ ?_⟩
  obtain ⟨hu, hx⟩ := jacobian_estimate_error_stagewise hα
    (fun τ hτ k ↦ (isInvertible_and_norm_inverse_le_of_lower_bound hα (hQuu_cond τ hτ k)).1)
    hQuu_cond hQuu_lip hQux_lip hQux_bdd hQuθ_lip hQuθ_bdd hfx_lip hfx_bdd hfu_lip hfu_bdd
    hfθ_lip hfθ_bdd hξθ_bdd hτHat
  exact ⟨fun k ↦ sum_max_one_mul_le_of_stagePair k.2 τHat τStar _ _ (hu k),
    fun k ↦ sum_max_one_mul_le_of_stagePair k.2 τHat τStar _ _ (hx k)⟩

/-- Hilbert-space sum-of-norms corollary of `jacobian_estimate_error_stagewise` under uniform
coercivity `α * ‖v‖ ^ 2 ≤ ⟪Quu k (ocStagePair τ k) v, v⟫_ℝ` with `C k t, D k t > 0`. -/
theorem jacobian_estimate_error_sum_norm_pos_of_coercive {X U Θ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {N : ℕ}
    {Quu : Fin N → OcStagePair X U → (U →L[ℝ] U)} {Qux : Fin N → OcStagePair X U → (X →L[ℝ] U)}
    {Quθ : Fin N → OcStagePair X U → (Θ →L[ℝ] U)} {fx : Fin N → OcStagePair X U → (X →L[ℝ] X)}
    {fu : Fin N → OcStagePair X U → (U →L[ℝ] X)} {fθ : Fin N → OcStagePair X U → (Θ →L[ℝ] X)}
    {ξθ : Θ →L[ℝ] X} {τStar : OcTraj X U N} {ε α β γ ρ ζ η σ K L M A B N_lip : ℝ} (hα : 0 < α)
    (hQuu_coerc : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ∀ v : U,
      α * ‖v‖ ^ 2 ≤ ⟪Quu k (ocStagePair τ k) v, v⟫_ℝ)
    (hQuu_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Quu k (ocStagePair τ k) -
      Quu k (ocStagePair τStar k)‖ ≤ K * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQux_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Qux k (ocStagePair τ k) -
      Qux k (ocStagePair τStar k)‖ ≤ L * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQux_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Qux k (ocStagePair τ k)‖ ≤ β)
    (hQuθ_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Quθ k (ocStagePair τ k) -
      Quθ k (ocStagePair τStar k)‖ ≤ M * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hQuθ_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖Quθ k (ocStagePair τ k)‖ ≤ γ)
    (hfx_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fx k (ocStagePair τ k) -
      fx k (ocStagePair τStar k)‖ ≤ A * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfx_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fx k (ocStagePair τ k)‖ ≤ ζ)
    (hfu_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fu k (ocStagePair τ k) -
      fu k (ocStagePair τStar k)‖ ≤ B * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfu_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fu k (ocStagePair τ k)‖ ≤ η)
    (hfθ_lip : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fθ k (ocStagePair τ k) -
      fθ k (ocStagePair τStar k)‖ ≤ N_lip * ‖ocStagePair τ k - ocStagePair τStar k‖)
    (hfθ_bdd : ∀ τ ∈ Metric.closedBall τStar ε, ∀ k : Fin N, ‖fθ k (ocStagePair τ k)‖ ≤ σ)
    (hξθ_bdd : ‖ξθ‖ ≤ ρ) :
    ∃ C D : ℕ → ℕ → ℝ, (∀ k t : ℕ, 0 < C k t ∧ 0 < D k t) ∧
      ∀ τHat ∈ Metric.closedBall τStar ε,
        (∀ k : Fin N, ‖stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τHat k -
            stagewiseJacControl Quu Qux Quθ fx fu fθ ξθ τStar k‖ ≤
          ∑ t : Fin (k.1 + 1), C k.1 t.1 *
            (‖ocTrajState τHat ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩ -
                ocTrajState τStar ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩‖ +
              ‖ocTrajControl τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
                ocTrajControl τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖)) ∧
        (∀ k : Fin N, ‖stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τHat k.succ -
            stagewiseJacState Quu Qux Quθ fx fu fθ ξθ τStar k.succ‖ ≤
          ∑ t : Fin (k.1 + 1), D (k.1 + 1) t.1 *
            (‖ocTrajState τHat ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩ -
                ocTrajState τStar ⟨t.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le t.2 k.2)⟩‖ +
              ‖ocTrajControl τHat ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩ -
                ocTrajControl τStar ⟨t.1, Nat.lt_of_lt_of_le t.2 k.2⟩‖)) := by
  refine ⟨fun k t ↦ max (jacControlErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t) 1,
    fun k t ↦ max (jacStateErrCoeff α β γ ρ ζ η σ K L M A B N_lip k t) 1,
    fun _ _ ↦ ⟨zero_lt_one.trans_le (le_max_right _ _), zero_lt_one.trans_le (le_max_right _ _)⟩,
    fun τHat hτHat ↦ ?_⟩
  obtain ⟨hu, hx⟩ := jacobian_estimate_error_stagewise hα
    (fun τ hτ k ↦ (isInvertible_and_norm_inverse_le_of_coercive hα (hQuu_coerc τ hτ k)).1)
    (fun τ hτ k ↦ norm_lower_bound_of_coercive (hQuu_coerc τ hτ k))
    hQuu_lip hQux_lip hQux_bdd hQuθ_lip hQuθ_bdd hfx_lip hfx_bdd hfu_lip hfu_bdd
    hfθ_lip hfθ_bdd hξθ_bdd hτHat
  exact ⟨fun k ↦ sum_max_one_mul_le_of_stagePair k.2 τHat τStar _ _ (hu k),
    fun k ↦ sum_max_one_mul_le_of_stagePair k.2 τHat τStar _ _ (hx k)⟩

end Papers.arxiv_2308_08426
