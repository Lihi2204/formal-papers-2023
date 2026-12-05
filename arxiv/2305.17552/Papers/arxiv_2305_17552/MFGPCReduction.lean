module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DelayedGradient.Basic
public import PaperLib.Optimization.Control.Disturbance.Basic
public import PaperLib.Optimization.Control.Disturbance.Envelope
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCBias
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model-Free GPC Similarity Reduction and Closed-Loop Isomorphism to Bandit GPC

Formalization of invertible pseudo-disturbance operator condition numbers, counterfactual DAC
policy invariance, normalized state-similarity plant and stage-cost regularity transfer, and the
exact closed-loop trajectory and stage-cost isomorphism between Model-Free GPC (`MF-GPC`) on
pseudo-disturbances `wHat_t = T w_t` and Bandit GPC on a similarity-transformed linear plant from
Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic Model-Free Reinforcement Learning*,
arXiv:2305.17552v1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.condMat`, `Papers.arxiv_2305_17552.one_le_condMat`,
  `Papers.arxiv_2305_17552.transformDacPolicy`,
  `Papers.arxiv_2305_17552.dacControl_transformDacPolicy`,
  `Papers.arxiv_2305_17552.ldsTraj_transformDacPolicy`,
  `Papers.arxiv_2305_17552.transformDacPolicy_mem_scaled`: spectral condition number of an
  invertible pseudo-disturbance map `Tmat` and counterfactual DAC invariance on the true plant.
- `Papers.arxiv_2305_17552.similarityPlant`, `Papers.arxiv_2305_17552.similarityCost`,
  `Papers.arxiv_2305_17552.ldsTraj_similarityPlant_eq`,
  `Papers.arxiv_2305_17552.dacTraj_similarityPlant_cost_eq`,
  `Papers.arxiv_2305_17552.isStronglyStable_similarityPlant`,
  `Papers.arxiv_2305_17552.similarityCost_growth_and_grad_le`,
  `Papers.arxiv_2305_17552.l2_grad_lipschitz_similarityCost`: normalized similarity plant,
  comparator stage-cost invariance, strong stability transfer at `√(condMat Tmat) * κ`, and
  stage-cost convexity, growth, gradient, and `ℓ²`-smoothness transfer.
- `Papers.arxiv_2305_17552.mfgpcGrad`, `Papers.arxiv_2305_17552.mfgpcPolicy`,
  `Papers.arxiv_2305_17552.mfgpcControl`, `Papers.arxiv_2305_17552.mfgpcState`,
  `Papers.arxiv_2305_17552.convexProj_smul`,
  `Papers.arxiv_2305_17552.dacComparatorSetScaled_smul`,
  `Papers.arxiv_2305_17552.mfgpc_eq_similarity_banditGpc`: causal closed-loop MF-GPC stochastic
  process, positive homogeneity of Hilbert projection, comparator-set scaling identity, and exact
  samplewise isomorphism to `banditGpc{Policy,Control,State,Grad}`.

## Source correspondence

- `algorithm.tex`: `\label{algo:generic}` and `\label{thm}`
  (lines 13--46).
- `proofs.tex`: `\label{thm:main_appendix}` and its proof
  (lines 7--20), `\label{algo:banditgpc}` (lines 29--46).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`, Item 1 on comparator-set and
step-size scaling in
`\label{thm:main_appendix}`).
-/

public section

namespace Papers.arxiv_2305_17552

open Finset Metric PaperLib Set
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Invertible Pseudo-Disturbance Operator Norms and Policy Transformation -/

section PseudoDisturbancePolicyTransform

/-- Spectral (`ℓ²`-operator) condition number `‖Tmat‖ * ‖Tmat⁻¹‖` of a square matrix `Tmat`. -/
noncomputable def condMat {dx : ℕ} (Tmat : Matrix (Fin dx) (Fin dx) ℝ) : ℝ :=
  ‖Tmat‖ * ‖Tmat⁻¹‖

/-- Definitional unfolding of `condMat`. -/
theorem condMat_def {dx : ℕ} (Tmat : Matrix (Fin dx) (Fin dx) ℝ) :
    condMat Tmat = ‖Tmat‖ * ‖Tmat⁻¹‖ := by rfl

/-- On a positive-dimensional Euclidean space, every invertible matrix `Tmat` satisfies
`1 ≤ condMat Tmat`. -/
theorem one_le_condMat {dx : ℕ} [NeZero dx] {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hT : IsUnit Tmat) : 1 ≤ condMat Tmat := by
  rw [condMat_def]
  let e₀ : EuclideanSpace ℝ (Fin dx) := EuclideanSpace.single ⟨0, NeZero.pos dx⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmul : Tmat * Tmat⁻¹ = 1 := Matrix.mul_nonsing_inv Tmat (hT.map Matrix.detMonoidHom)
  have hvec : Optimization.matMulVecEuc Tmat (Optimization.matMulVecEuc Tmat⁻¹ e₀) = e₀ := by
    rw [← Optimization.matMulVecEuc_mul, hmul, Optimization.one_matMulVecEuc]
  calc (1 : ℝ) = ‖Optimization.matMulVecEuc Tmat (Optimization.matMulVecEuc Tmat⁻¹ e₀)‖ := by
          rw [hvec, he₀]
    _ ≤ ‖Tmat‖ * (‖Tmat⁻¹‖ * ‖e₀‖) := (Optimization.norm_matMulVecEuc_le Tmat _).trans
          (mul_le_mul_of_nonneg_left (Optimization.norm_matMulVecEuc_le Tmat⁻¹ e₀)
            (norm_nonneg Tmat))
    _ = ‖Tmat‖ * ‖Tmat⁻¹‖ := by rw [he₀, mul_one]

/-- On a positive-dimensional space, any invertible matrix `Tmat` has `0 < ‖Tmat‖`. -/
theorem opNorm_pos_of_isUnit {dx : ℕ} [NeZero dx] {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hT : IsUnit Tmat) : 0 < ‖Tmat‖ := by
  have h1 : 1 ≤ ‖Tmat‖ * ‖Tmat⁻¹‖ := condMat_def Tmat ▸ one_le_condMat hT
  nlinarith [norm_nonneg Tmat, norm_nonneg Tmat⁻¹]

/-- On a positive-dimensional space, any invertible matrix `Tmat` has `0 < ‖Tmat⁻¹‖`. -/
theorem opNorm_inv_pos_of_isUnit {dx : ℕ} [NeZero dx] {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hT : IsUnit Tmat) : 0 < ‖Tmat⁻¹‖ := by
  have h1 : 1 ≤ ‖Tmat‖ * ‖Tmat⁻¹‖ := condMat_def Tmat ▸ one_le_condMat hT
  nlinarith [norm_nonneg Tmat, norm_nonneg Tmat⁻¹]

/-- Right-multiplication of each DAC policy block `M i` by `Tinv`, reparameterizing a DAC policy
from true disturbances `w` to linearly transformed disturbances `Tmat w`. -/
def transformDacPolicy {h dx du : ℕ} (Tinv : Matrix (Fin dx) (Fin dx) ℝ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) : Fin h → Matrix (Fin du) (Fin dx) ℝ :=
  fun i ↦ M i * Tinv

/-- Unapplied definitional unfolding of `transformDacPolicy`. -/
theorem transformDacPolicy_def {h dx du : ℕ} (Tinv : Matrix (Fin dx) (Fin dx) ℝ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) :
    transformDacPolicy Tinv M = fun i ↦ M i * Tinv := by rfl

/-- Blockwise evaluation of `transformDacPolicy` at lag `i`. -/
@[simp, grind =]
theorem transformDacPolicy_apply {h dx du : ℕ} (Tinv : Matrix (Fin dx) (Fin dx) ℝ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) (i : Fin h) :
    transformDacPolicy Tinv M i = M i * Tinv := by rfl

/-- Counterfactual DAC action invariance: applying `transformDacPolicy Tmat⁻¹ M` to
`wHat s = Tmat (w s)` produces the exact same control as applying `M` to `w`. -/
theorem dacControl_transformDacPolicy {h dx du : ℕ} {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hT : IsUnit Tmat) (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    Optimization.dacControl h (transformDacPolicy Tmat⁻¹ M)
        (fun s ↦ Optimization.matMulVecEuc Tmat (w s)) t =
      Optimization.dacControl h M w t := by
  rw [transformDacPolicy_def]
  exact Optimization.dacControl_comp_inv h M Tmat Tmat⁻¹
    (Matrix.nonsing_inv_mul Tmat (hT.map Matrix.detMonoidHom)) w t

/-- Counterfactual closed-loop state invariance: evolving `plant` under true disturbances `w` with
controls driven by `transformDacPolicy Tmat⁻¹ M` on `wHat s = Tmat (w s)` yields the exact
benchmark trajectory `Optimization.dacTraj plant h M w`. -/
theorem ldsTraj_transformDacPolicy {h dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hT : IsUnit Tmat)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    Optimization.ldsTraj plant 0
        (fun s ↦ Optimization.dacControl h (transformDacPolicy Tmat⁻¹ M)
          (fun r ↦ Optimization.matMulVecEuc Tmat (w r)) s)
        (fun k ↦ w k) t =
      Optimization.dacTraj plant h M w t := by
  rw [Optimization.dacTraj_def, show
    (fun s ↦ Optimization.dacControl h (transformDacPolicy Tmat⁻¹ M)
      (fun r ↦ Optimization.matMulVecEuc Tmat (w r)) s) =
    fun s ↦ Optimization.dacControl h M w s from
      funext fun s ↦ dacControl_transformDacPolicy hT M w s]

/-- Comparator-set containment: if `M ∈ Optimization.dacComparatorSet h dx du κ α` and
`‖Tinv‖ ≤ R`, then `transformDacPolicy Tinv M ∈ dacComparatorSetScaled h dx du κ α R`. -/
theorem transformDacPolicy_mem_scaled {h dx du : ℕ} {κ α R : ℝ}
    {Tinv : Matrix (Fin dx) (Fin dx) ℝ} {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ Optimization.dacComparatorSet h dx du κ α) (hTinv : ‖Tinv‖ ≤ R)
    (hα : 0 ≤ 1 - α) :
    transformDacPolicy Tinv M ∈ dacComparatorSetScaled h dx du κ α R := by
  rw [mem_dacComparatorSetScaled_iff]; intro i; rw [transformDacPolicy_apply]
  calc ‖M i * Tinv‖ ≤ ‖M i‖ * ‖Tinv‖ := Matrix.l2_opNorm_mul (M i) Tinv
    _ ≤ (2 * κ ^ 4 * (1 - α) ^ (i.1 + 1)) * R :=
        mul_le_mul (Optimization.mem_dacComparatorSet_iff.mp hM i) hTinv
          (norm_nonneg _) (by positivity)
    _ = 2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1) := by ring

end PseudoDisturbancePolicyTransform

/-! ### 2. Similarity-Transformed Plant and Stage-Cost Regularity Transfer -/

section SimilarityPlantAndCost

private lemma matMulVecEuc_smul_left {m n : ℕ} (a : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.matMulVecEuc (a • M) x = a • Optimization.matMulVecEuc M x := by
  ext i
  simp only [Optimization.matMulVecEuc_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply,
    Finset.mul_sum, mul_assoc]

private noncomputable def matMulVecCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := Optimization.matMulVecEuc M
      map_add' := Optimization.matMulVecEuc_add M
      map_smul' := Optimization.matMulVecEuc_smul M }

@[simp]
private lemma matMulVecCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecCLM M x = Optimization.matMulVecEuc M x := rfl

private lemma norm_matMulVecCLM_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖matMulVecCLM M‖ ≤ ‖M‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (Optimization.norm_matMulVecEuc_le M)

private noncomputable def matMulVecCLE {n : ℕ} (S Sinv : Matrix (Fin n) (Fin n) ℝ)
    (h1 : S * Sinv = 1) (h2 : Sinv * S = 1) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse (matMulVecCLM Sinv) (matMulVecCLM S)
    (fun x ↦ by simp [← Optimization.matMulVecEuc_mul, h1])
    (fun x ↦ by simp [← Optimization.matMulVecEuc_mul, h2])

private lemma fderiv_comp_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] E) (f : E → F) (x : E) :
    fderiv ℝ (fun y ↦ f (e y)) x = (fderiv ℝ f (e x)).comp (e : E →L[ℝ] E) := by
  by_cases hf : DifferentiableAt ℝ f (e x)
  · exact (hf.hasFDerivAt.comp x e.hasFDerivAt).fderiv
  · have hfe : ¬ DifferentiableAt ℝ (fun y ↦ f (e y)) x := fun hc ↦ hf <| by
      have hc' : DifferentiableAt ℝ (fun y ↦ f (e y)) (e.symm (e x)) := by
        rwa [e.symm_apply_apply]
      have hcomp := hc'.comp (e x) e.symm.differentiableAt
      rwa [show ((fun y ↦ f (e y)) ∘ e.symm) = f from
        funext fun y ↦ congrArg f (e.apply_symm_apply y)] at hcomp
    rw [fderiv_zero_of_not_differentiableAt hfe, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.zero_comp]

private lemma similarity_mul_inv {dx : ℕ} [NeZero dx] {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hT : IsUnit Tmat) :
    (‖Tmat‖⁻¹ • Tmat) * (‖Tmat‖ • Tmat⁻¹) = 1 ∧
      (‖Tmat‖ • Tmat⁻¹) * (‖Tmat‖⁻¹ • Tmat) = 1 := by
  have hs_ne : ‖Tmat‖ ≠ 0 := (opNorm_pos_of_isUnit hT).ne'
  have hdet : IsUnit Tmat.det := hT.map Matrix.detMonoidHom
  exact ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul,
      Matrix.mul_nonsing_inv Tmat hdet],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
      Matrix.nonsing_inv_mul Tmat hdet]⟩

/-- Similarity-transformed discrete-time linear plant `(S A Sinv, S B)`. -/
def similarityPlant {dx du : ℕ} (S Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (plant : Optimization.LinearPlant dx du) : Optimization.LinearPlant dx du :=
  ⟨S * plant.A * Sinv, S * plant.B⟩

/-- Definitional unfolding of `similarityPlant`. -/
theorem similarityPlant_def {dx du : ℕ} (S Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (plant : Optimization.LinearPlant dx du) :
    similarityPlant S Sinv plant = ⟨S * plant.A * Sinv, S * plant.B⟩ := by rfl

/-- State transition matrix of `similarityPlant`. -/
@[simp, grind =]
theorem similarityPlant_A {dx du : ℕ} (S Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (plant : Optimization.LinearPlant dx du) :
    (similarityPlant S Sinv plant).A = S * plant.A * Sinv := by rfl

/-- Control input matrix of `similarityPlant`. -/
@[simp, grind =]
theorem similarityPlant_B {dx du : ℕ} (S Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (plant : Optimization.LinearPlant dx du) :
    (similarityPlant S Sinv plant).B = S * plant.B := by rfl

/-- Stage cost pulled back along the inverse state similarity `xTil ↦ Sinv xTil`. -/
noncomputable def similarityCost {dx du : ℕ} (Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (t : ℕ) (xTil : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  c t (Optimization.matMulVecEuc Sinv xTil) u

/-- Unapplied definitional unfolding of `similarityCost`. -/
theorem similarityCost_def {dx du : ℕ} (Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ) :
    similarityCost Sinv c =
      fun t xTil u ↦ c t (Optimization.matMulVecEuc Sinv xTil) u := by rfl

/-- Pointwise evaluation of `similarityCost`. -/
@[simp, grind =]
theorem similarityCost_apply {dx du : ℕ} (Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (t : ℕ) (xTil : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    similarityCost Sinv c t xTil u = c t (Optimization.matMulVecEuc Sinv xTil) u := by rfl

/-- Deterministic state-trajectory covariance under `similarityPlant`: when `Sinv * S = 1`, the
zero-initialized state on `similarityPlant S Sinv plant` under transformed disturbances `S (w k)`
equals `S (ldsTraj plant 0 u w t)`, and applying `Sinv` recovers `ldsTraj plant 0 u w t`. -/
theorem ldsTraj_similarityPlant_eq {dx du : ℕ} {S Sinv : Matrix (Fin dx) (Fin dx) ℝ}
    (hSinv : Sinv * S = 1) (plant : Optimization.LinearPlant dx du)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    Optimization.ldsTraj (similarityPlant S Sinv plant) 0 u
        (fun k ↦ Optimization.matMulVecEuc S (w k)) t =
      Optimization.matMulVecEuc S (Optimization.ldsTraj plant 0 u w t) ∧
    Optimization.matMulVecEuc Sinv
        (Optimization.ldsTraj (similarityPlant S Sinv plant) 0 u
          (fun k ↦ Optimization.matMulVecEuc S (w k)) t) =
      Optimization.ldsTraj plant 0 u w t := by
  have hmat : S * plant.A * Sinv * S = S * plant.A := by
    rw [mul_assoc (S * plant.A) Sinv S, hSinv, mul_one]
  have h1 : Optimization.ldsTraj (similarityPlant S Sinv plant) 0 u
      (fun k ↦ Optimization.matMulVecEuc S (w k)) t =
      Optimization.matMulVecEuc S (Optimization.ldsTraj plant 0 u w t) := by
    induction t with
    | zero => simp [Optimization.ldsTraj_zero]
    | succ t ih =>
      rw [Optimization.ldsTraj_succ, Optimization.ldsTraj_succ, ih, Optimization.ldsNextState_def,
        Optimization.ldsNextState_def, similarityPlant_A, similarityPlant_B,
        ← Optimization.matMulVecEuc_mul, hmat, Optimization.matMulVecEuc_mul,
        Optimization.matMulVecEuc_mul, Optimization.matMulVecEuc_add,
        Optimization.matMulVecEuc_add]
  exact ⟨h1, by rw [h1, ← Optimization.matMulVecEuc_mul, hSinv, Optimization.one_matMulVecEuc]⟩

/-- Benchmark DAC action and stage-cost invariance under the normalized similarity matrices
`S = ‖Tmat‖⁻¹ • Tmat` and `Sinv = ‖Tmat‖ • Tmat⁻¹`. -/
theorem dacTraj_similarityPlant_cost_eq {h dx du : ℕ} [NeZero dx]
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hT : IsUnit Tmat)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ) (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    let S := ‖Tmat‖⁻¹ • Tmat
    let Sinv := ‖Tmat‖ • Tmat⁻¹
    let M_chk := transformDacPolicy Sinv M
    let w_chk := fun s : ℤ ↦ Optimization.matMulVecEuc S (w s)
    Optimization.dacControl h M_chk w_chk t = Optimization.dacControl h M w t ∧
      similarityCost Sinv c t
          (Optimization.dacTraj (similarityPlant S Sinv plant) h M_chk w_chk t)
          (Optimization.dacControl h M_chk w_chk t) =
        c t (Optimization.dacTraj plant h M w t) (Optimization.dacControl h M w t) := by
  intro S Sinv M_chk w_chk
  have hSinv : Sinv * S = 1 := (similarity_mul_inv hT).2
  have hu_all : ∀ s : ℕ, Optimization.dacControl h M_chk w_chk s =
      Optimization.dacControl h M w s := fun s ↦ by
    dsimp only [M_chk, w_chk]; rw [transformDacPolicy_def]
    exact Optimization.dacControl_comp_inv h M S Sinv hSinv w s
  refine ⟨hu_all t, ?_⟩
  rw [similarityCost_apply, hu_all t, Optimization.dacTraj_def, Optimization.dacTraj_def,
    show (fun s ↦ Optimization.dacControl h M_chk w_chk s) =
      fun s ↦ Optimization.dacControl h M w s from funext hu_all,
    (ldsTraj_similarityPlant_eq hSinv plant (fun s ↦ Optimization.dacControl h M w s)
      (fun k ↦ w k) t).2]

/-- Operator norms of the normalized similarity matrices `S = ‖Tmat‖⁻¹ • Tmat` and
`Sinv = ‖Tmat‖ • Tmat⁻¹`: `‖S‖ = 1` and `‖Sinv‖ = condMat Tmat`. -/
theorem norm_similarity_le {dx : ℕ} [NeZero dx] {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hT : IsUnit Tmat) :
    ‖‖Tmat‖⁻¹ • Tmat‖ = 1 ∧ ‖‖Tmat‖ • Tmat⁻¹‖ = condMat Tmat := by
  have hs_pos : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hT
  exact ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      inv_mul_cancel₀ hs_pos.ne'],
    by rw [norm_smul, Real.norm_of_nonneg hs_pos.le, condMat_def]⟩

/-- Strong stability and input-matrix norm transfer to `similarityPlant (‖Tmat‖⁻¹ • Tmat)
(‖Tmat‖ • Tmat⁻¹) plant` with stability parameter `√(condMat Tmat) * κ`. -/
theorem isStronglyStable_similarityPlant {dx du : ℕ} [NeZero dx]
    (plant : Optimization.LinearPlant dx du) {Tmat : Matrix (Fin dx) (Fin dx) ℝ}
    (hT : IsUnit Tmat) {κ α : ℝ} (hA : Optimization.IsStronglyStable plant.A κ α)
    (hκ : 0 ≤ κ) (hB : ‖plant.B‖ ≤ κ) :
    let S := ‖Tmat‖⁻¹ • Tmat
    let Sinv := ‖Tmat‖ • Tmat⁻¹
    Optimization.IsStronglyStable (similarityPlant S Sinv plant).A (√(condMat Tmat) * κ) α ∧
      ‖(similarityPlant S Sinv plant).B‖ ≤ √(condMat Tmat) * κ := by
  intro S Sinv
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hT
  have hsqrt1 : 1 ≤ √(condMat Tmat) := Real.one_le_sqrt.mpr hcond1
  have hsqrt_pos : 0 < √(condMat Tmat) := lt_of_lt_of_le zero_lt_one hsqrt1
  obtain ⟨hS_norm, hSinv_norm⟩ := norm_similarity_le hT
  obtain ⟨hSSinv, hSinvS⟩ := similarity_mul_inv hT
  refine ⟨?_, ?_⟩
  · rw [Optimization.isStronglyStable_def] at hA ⊢
    obtain ⟨Q, L, hQu, hQLQ, hQ_le, hQinv_le, hL_le⟩ := hA
    have hQdet : IsUnit Q.det := hQu.map Matrix.detMonoidHom
    let c : ℝ := √(condMat Tmat)
    let Q_chk : Matrix (Fin dx) (Fin dx) ℝ := c • (S * Q)
    let Q_chk_inv : Matrix (Fin dx) (Fin dx) ℝ := c⁻¹ • (Q⁻¹ * Sinv)
    have hmul_r : Q_chk * Q_chk_inv = 1 := by
      dsimp only [Q_chk, Q_chk_inv]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul,
        mul_assoc S Q (Q⁻¹ * Sinv), ← mul_assoc Q Q⁻¹ Sinv, Matrix.mul_nonsing_inv Q hQdet,
        one_mul, hSSinv]
    have hmul_l : Q_chk_inv * Q_chk = 1 := by
      dsimp only [Q_chk, Q_chk_inv]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul,
        mul_assoc Q⁻¹ Sinv (S * Q), ← mul_assoc Sinv S Q, hSinvS, one_mul,
        Matrix.nonsing_inv_mul Q hQdet]
    have hQchk_inv_eq : Q_chk⁻¹ = Q_chk_inv := Matrix.inv_eq_right_inv hmul_r
    refine ⟨Q_chk, L, isUnit_iff_exists.mpr ⟨Q_chk_inv, hmul_r, hmul_l⟩, ?_, ?_, ?_, hL_le⟩
    · rw [hQchk_inv_eq, similarityPlant_A]; dsimp only [Q_chk, Q_chk_inv]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hsqrt_pos.ne', one_smul, show S * Q * L * (Q⁻¹ * Sinv) =
          S * (Q * L * Q⁻¹) * Sinv by simp only [mul_assoc], hQLQ]
    · dsimp only [Q_chk]; rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      calc c * ‖S * Q‖ ≤ c * (‖S‖ * ‖Q‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul S Q) hsqrt_pos.le
        _ ≤ c * κ := by rw [hS_norm, one_mul]; exact mul_le_mul_of_nonneg_left hQ_le hsqrt_pos.le
    · rw [hQchk_inv_eq]; dsimp only [Q_chk_inv]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      have hc_sq : condMat Tmat = c * c := by
        dsimp only [c]; rw [← sq, Real.sq_sqrt (by linarith)]
      calc c⁻¹ * ‖Q⁻¹ * Sinv‖
          ≤ c⁻¹ * (‖Q⁻¹‖ * ‖Sinv‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul Q⁻¹ Sinv)
              (inv_nonneg.mpr hsqrt_pos.le)
        _ ≤ c⁻¹ * (κ * condMat Tmat) := by
            rw [hSinv_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQinv_le (by linarith)) (inv_nonneg.mpr hsqrt_pos.le)
        _ = c * κ := by
            rw [hc_sq, show c⁻¹ * (κ * (c * c)) = (c⁻¹ * c) * (c * κ) by ring,
              inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  · rw [similarityPlant_B]
    exact (Matrix.l2_opNorm_mul S plant.B).trans (by rw [hS_norm, one_mul]; nlinarith)

/-- Joint convexity of `c t` transfers to `similarityCost Sinv c t` for any `Sinv`. -/
theorem convexOn_similarityCost {dx du : ℕ} (Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ) (t : ℕ)
    (hc : ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
        similarityCost Sinv c t p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simpa only [similarityCost_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Optimization.matMulVecEuc_add, Optimization.matMulVecEuc_smul] using
    hc.2 (mem_univ (Optimization.matMulVecEuc Sinv p.1, p.2))
      (mem_univ (Optimization.matMulVecEuc Sinv q.1, q.2)) ha hb hab

/-- `ContDiff ℝ n` regularity of `c t` transfers to `similarityCost Sinv c t` for any `Sinv`. -/
theorem contDiff_similarityCost {dx du : ℕ} (Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ) (t : ℕ) {n : WithTop ℕ∞}
    (hc : ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
        similarityCost Sinv c t p.1 p.2) := by
  exact hc.comp ((matMulVecCLM Sinv).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin du)))).contDiff

/-- Joint differentiability of `c t` transfers to `similarityCost Sinv c t` for any `Sinv`. -/
theorem differentiable_similarityCost {dx du : ℕ} (Sinv : Matrix (Fin dx) (Fin dx) ℝ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ) (t : ℕ)
    (hc : Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c t p.1 p.2)) :
    Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
        similarityCost Sinv c t p.1 p.2) := by
  exact hc.comp ((matMulVecCLM Sinv).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin du)))).differentiable

/-- Stage-cost magnitude and partial gradient norm bounds transfer from `c t` at radius
`condMat Tmat * D` to `similarityCost (‖Tmat‖ • Tmat⁻¹) c t` at radius `D` with constants
`(C * (condMat Tmat) ^ 2, G * (condMat Tmat) ^ 2)`. -/
theorem similarityCost_growth_and_grad_le {dx du : ℕ} [NeZero dx]
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hT : IsUnit Tmat)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ) (t : ℕ) {C G D : ℝ}
    (hc_val : ∀ x v, ‖x‖ ≤ condMat Tmat * D → ‖v‖ ≤ condMat Tmat * D →
      |c t x v| ≤ C * max ((condMat Tmat * D) ^ 2) 1)
    (hc_grad : ∀ x v, ‖x‖ ≤ condMat Tmat * D → ‖v‖ ≤ condMat Tmat * D →
      ‖gradient (fun y ↦ c t y v) x‖ ≤ G * max (condMat Tmat * D) 1 ∧
        ‖gradient (fun w ↦ c t x w) v‖ ≤ G * max (condMat Tmat * D) 1)
    {xTil : EuclideanSpace ℝ (Fin dx)} {u : EuclideanSpace ℝ (Fin du)}
    (hx : ‖xTil‖ ≤ D) (hu : ‖u‖ ≤ D) :
    let Sinv := ‖Tmat‖ • Tmat⁻¹
    |similarityCost Sinv c t xTil u| ≤ (C * (condMat Tmat) ^ 2) * max (D ^ 2) 1 ∧
      ‖gradient (fun y ↦ similarityCost Sinv c t y u) xTil‖ ≤
        (G * (condMat Tmat) ^ 2) * max D 1 ∧
      ‖gradient (fun v ↦ similarityCost Sinv c t xTil v) u‖ ≤
        (G * (condMat Tmat) ^ 2) * max D 1 := by
  intro Sinv
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hT
  have hcond_nn : 0 ≤ condMat Tmat := by linarith
  have hCD_nn : 0 ≤ condMat Tmat * D := mul_nonneg hcond_nn ((norm_nonneg xTil).trans hx)
  have hC_nn : 0 ≤ C := by
    have h0 := hc_val 0 0 (by simpa using hCD_nn) (by simpa using hCD_nn)
    have hm : 0 < max ((condMat Tmat * D) ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    nlinarith [abs_nonneg (c t 0 0)]
  have hG_nn : 0 ≤ G := by
    have h0 := (hc_grad 0 0 (by simpa using hCD_nn) (by simpa using hCD_nn)).1
    have hm : 0 < max (condMat Tmat * D) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    nlinarith [norm_nonneg (gradient (fun y ↦ c t y 0) 0)]
  have hSinv_norm : ‖Sinv‖ = condMat Tmat := (norm_similarity_le hT).2
  have hx_img : ‖Optimization.matMulVecEuc Sinv xTil‖ ≤ condMat Tmat * D :=
    (Optimization.norm_matMulVecEuc_le Sinv xTil).trans
      (by rw [hSinv_norm]; exact mul_le_mul_of_nonneg_left hx hcond_nn)
  have hu_img : ‖u‖ ≤ condMat Tmat * D := by nlinarith
  have hmax_sq : max ((condMat Tmat * D) ^ 2) 1 ≤ (condMat Tmat) ^ 2 * max (D ^ 2) 1 := by
    refine max_le ?_ ?_
    · rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
    · exact (by nlinarith : (1 : ℝ) ≤ (condMat Tmat) ^ 2 * 1).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hmax_lin : max (condMat Tmat * D) 1 ≤ condMat Tmat * max D 1 :=
    max_le (mul_le_mul_of_nonneg_left (le_max_left D 1) hcond_nn)
      ((by linarith : (1 : ℝ) ≤ condMat Tmat * 1).trans
        (mul_le_mul_of_nonneg_left (le_max_right D 1) hcond_nn))
  obtain ⟨hSSinv, hSinvS⟩ := similarity_mul_inv hT
  let e := matMulVecCLE (‖Tmat‖⁻¹ • Tmat) Sinv hSSinv hSinvS
  refine ⟨?_, ?_, ?_⟩
  · rw [similarityCost_apply]
    exact (hc_val _ u hx_img hu_img).trans
      ((mul_le_mul_of_nonneg_left hmax_sq hC_nn).trans_eq (by ring))
  · have hfd_eq : fderiv ℝ (fun y ↦ similarityCost Sinv c t y u) xTil =
        (fderiv ℝ (fun z ↦ c t z u) (Optimization.matMulVecEuc Sinv xTil)).comp
          (matMulVecCLM Sinv) := by
      simpa [similarityCost_apply, e, matMulVecCLE] using fderiv_comp_cle e (fun z ↦ c t z u) xTil
    rw [gradient, LinearIsometryEquiv.norm_map, hfd_eq]
    calc ‖(fderiv ℝ (fun z ↦ c t z u) (Optimization.matMulVecEuc Sinv xTil)).comp
            (matMulVecCLM Sinv)‖
        ≤ ‖gradient (fun z ↦ c t z u) (Optimization.matMulVecEuc Sinv xTil)‖ *
            ‖matMulVecCLM Sinv‖ := by
          rw [gradient, LinearIsometryEquiv.norm_map]
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (G * max (condMat Tmat * D) 1) * condMat Tmat :=
          mul_le_mul (hc_grad _ u hx_img hu_img).1
            ((norm_matMulVecCLM_le Sinv).trans_eq hSinv_norm) (norm_nonneg _)
            (mul_nonneg hG_nn (le_trans zero_le_one (le_max_right _ _)))
      _ ≤ (G * (condMat Tmat) ^ 2) * max D 1 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_lin hG_nn)
            hcond_nn).trans_eq (by ring)
  · rw [show (fun v ↦ similarityCost Sinv c t xTil v) =
        fun v ↦ c t (Optimization.matMulVecEuc Sinv xTil) v from
      funext fun v ↦ similarityCost_apply Sinv c t xTil v]
    calc ‖gradient (fun v ↦ c t (Optimization.matMulVecEuc Sinv xTil) v) u‖
        ≤ G * (condMat Tmat * max D 1) :=
          (hc_grad _ u hx_img hu_img).2.trans (mul_le_mul_of_nonneg_left hmax_lin hG_nn)
      _ ≤ (G * (condMat Tmat) ^ 2) * max D 1 := by
          have hsq : condMat Tmat ≤ (condMat Tmat) ^ 2 := by nlinarith
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hG_nn)
            (le_trans zero_le_one (le_max_right D 1))

/-- Joint `ℓ²`-bilinear gradient Lipschitz smoothness transfers from `c t` with constant `L` to
`similarityCost (‖Tmat‖ • Tmat⁻¹) c t` with constant `L * (condMat Tmat) ^ 2`. -/
theorem l2_grad_lipschitz_similarityCost {dx du : ℕ} [NeZero dx]
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hT : IsUnit Tmat)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ) (t : ℕ) {L : ℝ}
    (hc_lip : ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          c t z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) :
    let Sinv := ‖Tmat‖ • Tmat⁻¹
    ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          similarityCost Sinv c t z.1 z.2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
          similarityCost Sinv c t z.1 z.2) q) d| ≤
        (L * (condMat Tmat) ^ 2) * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) *
          √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) := by
  intro Sinv p q d
  have hcond1 : 1 ≤ condMat Tmat := one_le_condMat hT
  have hcond_nn : 0 ≤ condMat Tmat := by linarith
  have hL_nn : 0 ≤ L := by
    let e₀ : EuclideanSpace ℝ (Fin dx) := EuclideanSpace.single ⟨0, NeZero.pos dx⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have h0 := (abs_nonneg _).trans (hc_lip (e₀, 0) (0, 0) (e₀, 0))
    simpa [he₀] using h0
  obtain ⟨hSSinv, hSinvS⟩ := similarity_mul_inv hT
  have hSinv_norm : ‖Sinv‖ = condMat Tmat := (norm_similarity_le hT).2
  let E_equiv : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) :=
    (matMulVecCLE (‖Tmat‖⁻¹ • Tmat) Sinv hSSinv hSinvS).prodCongr
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin du)))
  let F : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) → ℝ := fun z ↦ c t z.1 z.2
  have hF_comp : (fun z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦
      similarityCost Sinv c t z.1 z.2) = fun z ↦ F (E_equiv z) :=
    funext fun z ↦ by simp [F, E_equiv, matMulVecCLE, similarityCost_apply]
  rw [hF_comp, fderiv_comp_cle E_equiv F p, fderiv_comp_cle E_equiv F q]
  change |(fderiv ℝ F (E_equiv p) - fderiv ℝ F (E_equiv q)) (E_equiv d)| ≤ _
  have hpair_norm : ∀ z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      √(‖(E_equiv z).1‖ ^ 2 + ‖(E_equiv z).2‖ ^ 2) ≤
        condMat Tmat * √(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := fun z ↦ by
    have hz1 : ‖(E_equiv z).1‖ ≤ condMat Tmat * ‖z.1‖ := by
      simpa [E_equiv, matMulVecCLE, hSinv_norm] using Optimization.norm_matMulVecEuc_le Sinv z.1
    have hz2 : ‖(E_equiv z).2‖ ≤ condMat Tmat * ‖z.2‖ := by
      change ‖z.2‖ ≤ condMat Tmat * ‖z.2‖; nlinarith [norm_nonneg z.2]
    have hsq : ‖(E_equiv z).1‖ ^ 2 + ‖(E_equiv z).2‖ ^ 2 ≤
        (condMat Tmat) ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hz1 2, pow_le_pow_left₀ (norm_nonneg _) hz2 2,
        show (condMat Tmat * ‖z.1‖) ^ 2 + (condMat Tmat * ‖z.2‖) ^ 2 =
          (condMat Tmat) ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) by ring]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcond_nn])
  calc |(fderiv ℝ F (E_equiv p) - fderiv ℝ F (E_equiv q)) (E_equiv d)|
      ≤ L * √(‖(E_equiv (p - q)).1‖ ^ 2 + ‖(E_equiv (p - q)).2‖ ^ 2) *
          √(‖(E_equiv d).1‖ ^ 2 + ‖(E_equiv d).2‖ ^ 2) := by
        simpa only [map_sub, Prod.fst_sub, Prod.snd_sub] using
          hc_lip (E_equiv p) (E_equiv q) (E_equiv d)
    _ ≤ L * (condMat Tmat * √(‖(p - q).1‖ ^ 2 + ‖(p - q).2‖ ^ 2)) *
          (condMat Tmat * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) := by
        gcongr
        · exact hpair_norm (p - q)
        · exact hpair_norm d
    _ = (L * (condMat Tmat) ^ 2) * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) *
          √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) := by rw [Prod.fst_sub, Prod.snd_sub]; ring

end SimilarityPlantAndCost

/-! ### 3. Causal Closed-Loop MF-GPC Process and Exact Isomorphism to `BanditGPC` -/

section CausalMFGPCAndIsomorphism

/-- Causal stochastic bandit gradient `g_t(ω)` generated by Model-Free GPC (`MF-GPC`): actions and
gradient estimates use pseudo-disturbances `wHat`, whereas the physical plant evolves under the
true disturbances `w`. -/
noncomputable def mfgpcGrad (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ) :
    ℕ → BanditSampleSpace T du → EuclideanSpace ℝ (Fin h × Fin du × Fin dx)
  | t, ω =>
    let g_prev : ℕ → EuclideanSpace ℝ (Fin h × Fin du × Fin dx) := fun s ↦
      if _ : s < t then mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ s ω else 0
    let M_traj : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ := fun s ↦
      (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h g_prev s)
    let u_traj : ℕ → EuclideanSpace ℝ (Fin du) := fun s ↦
      Optimization.dacControl h (M_traj s) wHat s + δ • banditNoise T du s ω
    let x_traj : ℕ → EuclideanSpace ℝ (Fin dx) :=
      Optimization.ldsTraj plant 0 u_traj (fun k ↦ w k)
    frobEquiv h du dx
      (banditGradEst h δ (c t (x_traj t) (u_traj t))
        (fun s ↦ banditNoise T du s ω) wHat (banditSelWeight T h du t ω) t)
termination_by t _ => t

/-- Causal MF-GPC DAC policy `M_t(ω)` at round `t`. -/
noncomputable def mfgpcPolicy (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) : Fin h → Matrix (Fin du) (Fin dx) ℝ :=
  (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h
    (fun s ↦ mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ s ω) t)

/-- Definitional unfolding of `mfgpcPolicy`. -/
theorem mfgpcPolicy_def (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    mfgpcPolicy T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω =
      (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h
        (fun s ↦ mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ s ω) t) := by rfl

/-- Causal MF-GPC control action `u_t(ω)` from pseudo-disturbances `wHat` at round `t`. -/
noncomputable def mfgpcControl (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) : EuclideanSpace ℝ (Fin du) :=
  Optimization.dacControl h
    (mfgpcPolicy T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω) wHat t +
    δ • banditNoise T du t ω

/-- Definitional unfolding of `mfgpcControl`. -/
theorem mfgpcControl_def (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω =
      Optimization.dacControl h
        (mfgpcPolicy T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω) wHat t +
        δ • banditNoise T du t ω := by rfl

/-- Causal MF-GPC physical closed-loop state `x_t(ω)` evolving on `plant` with true disturbances
`w` and MF-GPC actions `mfgpcControl`. -/
noncomputable def mfgpcState (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) : EuclideanSpace ℝ (Fin dx) :=
  Optimization.ldsTraj plant 0
    (fun s ↦ mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ s ω)
    (fun k ↦ w k) t

/-- Definitional unfolding of `mfgpcState`. -/
theorem mfgpcState_def (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω =
      Optimization.ldsTraj plant 0
        (fun s ↦ mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ s ω)
        (fun k ↦ w k) t := by rfl

private lemma mfgpc_delayedOGDTraj_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (K : Set H) (M₀ : H) (η : ℝ) (h : ℕ) {g₁ g₂ : ℕ → H} {s : ℕ}
    (hg : ∀ r, r + h < s → g₁ r = g₂ r) :
    Optimization.delayedOGDTraj K M₀ η h g₁ s =
      Optimization.delayedOGDTraj K M₀ η h g₂ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Optimization.delayedOGDTraj_succ, Optimization.delayedOGDTraj_succ,
      Optimization.delayedOGDStep_def, Optimization.delayedOGDStep_def,
      ih fun r hr ↦ hg r (by omega)]
    split_ifs with hs
    · rw [hg (s - h) (by omega)]
    · rfl

private lemma mfgpc_ldsTraj_congr {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin du)}
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) {t : ℕ} (hu : ∀ s < t, u₁ s = u₂ s) :
    Optimization.ldsTraj plant x₀ u₁ w t = Optimization.ldsTraj plant x₀ u₂ w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Optimization.ldsTraj_succ, Optimization.ldsTraj_succ, ih fun s hs ↦ hu s (by omega),
      hu t (Nat.lt_succ_self t)]

/-- Unfolding identity expressing `mfgpcGrad` directly in terms of `mfgpcState`, `mfgpcControl`,
and `wHat`. -/
theorem mfgpcGrad_eq (T dx du h : ℕ) (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    (K : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx)))
    (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω =
      frobEquiv h du dx
        (banditGradEst h δ
          (c t (mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω)
            (mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω))
          (fun s ↦ banditNoise T du s ω) wHat (banditSelWeight T h du t ω) t) := by
  conv_lhs => rw [mfgpcGrad]
  have hM : ∀ s ≤ t,
      (frobEquiv h du dx).symm (Optimization.delayedOGDTraj K M₀ η h
        (fun r ↦ if _ : r < t then
          mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ r ω else 0) s) =
      mfgpcPolicy T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ s ω := fun s hs ↦ by
    rw [mfgpcPolicy_def]; congr 1
    exact mfgpc_delayedOGDTraj_congr K M₀ η h fun r hr ↦
      dite_eq_left (by omega)
  have hu : ∀ s ≤ t,
      Optimization.dacControl h ((frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h
          (fun r ↦ if _ : r < t then
            mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ r ω else 0) s)) wHat s +
        δ • banditNoise T du s ω =
      mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ s ω := fun s hs ↦ by
    rw [hM s hs, mfgpcControl_def]
  have hx :
      Optimization.ldsTraj plant 0 (fun s ↦ Optimization.dacControl h ((frobEquiv h du dx).symm
        (Optimization.delayedOGDTraj K M₀ η h
          (fun r ↦ if _ : r < t then
            mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ r ω else 0) s)) wHat s +
        δ • banditNoise T du s ω) (fun k ↦ w k) t =
      mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω := by
    rw [mfgpcState_def]; exact mfgpc_ldsTraj_congr plant 0 _ fun s hs ↦ hu s hs.le
  dsimp only; rw [hx, hu t le_rfl]

/-- Positive homogeneity of Hilbert-space convex projection onto `(r • ·) '' K` for `0 < r`. -/
theorem convexProj_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℝ} (hr : 0 < r)
    (K : Set H) (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hKne' : ((r • ·) '' K).Nonempty) (hKc' : IsClosed ((r • ·) '' K))
    (hKconv' : Convex ℝ ((r • ·) '' K)) (u : H) :
    Optimization.convexProj ((r • ·) '' K) (r • u) =
      r • Optimization.convexProj K u := by
  let p : H := Optimization.convexProj K u
  have hp : p ∈ K := Optimization.convexProj_mem hKne hKc hKconv u
  let q : H := Optimization.convexProj ((r • ·) '' K) (r • u)
  obtain ⟨y, hy, hqy⟩ : q ∈ (r • ·) '' K :=
    Optimization.convexProj_mem hKne' hKc' hKconv' (r • u)
  have h1s : ‖q - r • p‖ ^ 2 ≤ ‖r • u - r • p‖ ^ 2 - ‖q - r • u‖ ^ 2 :=
    Optimization.norm_convexProj_sub_sq_add_norm_sq_le hKne' hKc' hKconv' (r • u) ⟨p, hp, rfl⟩
  rw [← hqy, ← smul_sub, ← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hr.le] at h1s
  have h1m : r ^ 2 * ‖y - p‖ ^ 2 ≤ r ^ 2 * (‖u - p‖ ^ 2 - ‖y - u‖ ^ 2) := by
    linarith [show (r * ‖y - p‖) ^ 2 = r ^ 2 * ‖y - p‖ ^ 2 by ring,
      show (r * ‖u - p‖) ^ 2 - (r * ‖y - u‖) ^ 2 = r ^ 2 * (‖u - p‖ ^ 2 - ‖y - u‖ ^ 2) by ring]
  have h1 : ‖y - p‖ ^ 2 ≤ ‖u - p‖ ^ 2 - ‖y - u‖ ^ 2 :=
    le_of_mul_le_mul_left h1m (sq_pos_of_pos hr)
  have h2 := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hKne hKc hKconv u hy
  change ‖p - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 - ‖p - u‖ ^ 2 at h2
  rw [norm_sub_rev y p, norm_sub_rev y u] at h1
  rw [norm_sub_rev p u] at h2
  have hpy : p = y := sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  change q = r • p; rw [← hqy, hpy]

private lemma delayedOGDTraj_smul_of_set_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : ℝ} (hs : 0 < s)
    (K : Set H) (hKne : K.Nonempty) (hKc : IsClosed K) (hKconv : Convex ℝ K)
    {K' : Set H} (hK' : K' = (s • ·) '' K)
    (hKne' : K'.Nonempty) (hKc' : IsClosed K') (hKconv' : Convex ℝ K')
    (M₀ : H) (η : ℝ) (h : ℕ) {g g' : ℕ → H} {t : ℕ} (hg : ∀ r, r + h < t → g' r = s⁻¹ • g r) :
    Optimization.delayedOGDTraj K' (s • M₀) (η * s ^ 2) h g' t =
      s • Optimization.delayedOGDTraj K M₀ η h g t := by
  subst hK'
  induction t with
  | zero => rw [Optimization.delayedOGDTraj_zero, Optimization.delayedOGDTraj_zero]
  | succ t ih =>
    rw [Optimization.delayedOGDTraj_succ, Optimization.delayedOGDTraj_succ,
      Optimization.delayedOGDStep_def, Optimization.delayedOGDStep_def,
      ih fun r hr ↦ hg r (by omega)]
    have harg :
        s • Optimization.delayedOGDTraj K M₀ η h g t -
          (η * s ^ 2) • (if h ≤ t then g' (t - h) else 0) =
        s • (Optimization.delayedOGDTraj K M₀ η h g t -
          η • (if h ≤ t then g (t - h) else 0)) := by
      rw [smul_sub]; congr 1
      split_ifs with hht
      · rw [hg (t - h) (by omega), smul_smul, smul_smul,
          show η * s ^ 2 * s⁻¹ = (s * s⁻¹) * (s * η) by ring, mul_inv_cancel₀ hs.ne', one_mul]
      · simp
    rw [harg]; exact convexProj_smul hs K hKne hKc hKconv hKne' hKc' hKconv' _

/-- Comparator-set dilation identity: dilating the Frobenius image of
`dacComparatorSetScaled h dx du κ α R` by `s > 0` yields the Frobenius image of
`dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α (s * R / (condMat Tmat) ^ 2)`. -/
theorem dacComparatorSetScaled_smul {h dx du : ℕ} [NeZero dx]
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hT : IsUnit Tmat) {s : ℝ} (hs : 0 < s) (κ α R : ℝ) :
    ((s • ·) '' (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R)) =
      frobEquiv h du dx ''
        dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α (s * R / (condMat Tmat) ^ 2) := by
  have hcond_pos : 0 < condMat Tmat := lt_of_lt_of_le zero_lt_one (one_le_condMat hT)
  have hsqrt4 : (√(condMat Tmat)) ^ 4 = (condMat Tmat) ^ 2 := by
    rw [show (√(condMat Tmat)) ^ 4 = ((√(condMat Tmat)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hcond_pos.le]
  have hbound : ∀ i : Fin h,
      2 * (s * R / (condMat Tmat) ^ 2) * (√(condMat Tmat) * κ) ^ 4 * (1 - α) ^ (i.1 + 1) =
        s * (2 * R * κ ^ 4 * (1 - α) ^ (i.1 + 1)) := fun i ↦ by
    have hsq_ne : (condMat Tmat) ^ 2 ≠ 0 := pow_ne_zero 2 hcond_pos.ne'
    rw [mul_pow, hsqrt4]; field_simp [hsq_ne]
  ext v; simp only [Set.mem_image, mem_dacComparatorSetScaled_iff]
  constructor
  · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    refine ⟨s • M, fun i ↦ ?_, (map_smul (frobEquiv h du dx) s M).symm⟩
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le, hbound i]
    exact mul_le_mul_of_nonneg_left (hM i) hs.le
  · rintro ⟨M', hM', rfl⟩
    refine ⟨frobEquiv h du dx (s⁻¹ • M'), ⟨s⁻¹ • M', fun i ↦ ?_, rfl⟩, ?_⟩
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      have hi := hM' i; rw [hbound i] at hi
      exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hs.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
    · rw [← map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Benchmark comparator containment in the similarity-rescaled comparator set: if
`M ∈ Optimization.dacComparatorSet h dx du κ α` and `‖Tmat⁻¹‖ ≤ R`, then
`transformDacPolicy (‖Tmat‖ • Tmat⁻¹) M` belongs to
`dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α (‖Tmat‖ * R / (condMat Tmat) ^ 2)`. -/
theorem transformDacPolicy_similarity_mem_scaled {h dx du : ℕ} [NeZero dx]
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hT : IsUnit Tmat) {κ α R : ℝ}
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ Optimization.dacComparatorSet h dx du κ α) (hTinv : ‖Tmat⁻¹‖ ≤ R)
    (hα : 0 ≤ 1 - α) :
    transformDacPolicy (‖Tmat‖ • Tmat⁻¹) M ∈
      dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α
        (‖Tmat‖ * R / (condMat Tmat) ^ 2) := by
  have hs : 0 < ‖Tmat‖ := opNorm_pos_of_isUnit hT
  have himg : frobEquiv h du dx (‖Tmat‖ • transformDacPolicy Tmat⁻¹ M) ∈
      frobEquiv h du dx '' dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α
        (‖Tmat‖ * R / (condMat Tmat) ^ 2) := by
    rw [← dacComparatorSetScaled_smul hT hs κ α R, map_smul]
    exact ⟨frobEquiv h du dx (transformDacPolicy Tmat⁻¹ M),
      ⟨_, transformDacPolicy_mem_scaled hM hTinv hα, rfl⟩, rfl⟩
  obtain ⟨M', hM', hEq⟩ := himg
  have hM'_eq : M' = transformDacPolicy (‖Tmat‖ • Tmat⁻¹) M := by
    rw [(frobEquiv h du dx).injective hEq]; ext i a b
    simp [transformDacPolicy_apply, Matrix.mul_smul]
  rwa [← hM'_eq]

private lemma banditGradEst_smul_disturbance {dw du : ℕ} (h : ℕ) (δ c_t r : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℤ → EuclideanSpace ℝ (Fin dw))
    (sel : Fin h → ℝ) (t : ℕ) :
    banditGradEst h δ c_t n (fun k ↦ r • w k) sel t =
      r • banditGradEst h δ c_t n w sel t := by
  ext j a b
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, banditGradEst_apply, PiLp.smul_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact samplewise closed-loop trajectory and stage-cost isomorphism between `MF-GPC` on
`(plant, c, w, wHat)` projecting onto `dacComparatorSetScaled h dx du κ α R` and `BanditGPC` on
the normalized similarity-transformed system `(similarityPlant S Sinv plant,
similarityCost Sinv c, w_chk)` projecting onto `dacComparatorSetScaled h dx du
(√(condMat Tmat) * κ) α (‖Tmat‖ * R / (condMat Tmat) ^ 2)` with step size `η * ‖Tmat‖ ^ 2` and
initialization `‖Tmat‖ • M₀`. -/
theorem mfgpc_eq_similarity_banditGpc (T dx du h : ℕ) [NeZero dx]
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {Tmat : Matrix (Fin dx) (Fin dx) ℝ} (hT : IsUnit Tmat)
    (hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k)) (κ α R : ℝ)
    (hKne : (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R).Nonempty)
    (hKc : IsClosed (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R))
    (hKconv : Convex ℝ (frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R))
    (hKne_chk : (frobEquiv h du dx '' dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α
      (‖Tmat‖ * R / (condMat Tmat) ^ 2)).Nonempty)
    (hKc_chk : IsClosed (frobEquiv h du dx '' dacComparatorSetScaled h dx du
      (√(condMat Tmat) * κ) α (‖Tmat‖ * R / (condMat Tmat) ^ 2)))
    (hKconv_chk : Convex ℝ (frobEquiv h du dx '' dacComparatorSetScaled h dx du
      (√(condMat Tmat) * κ) α (‖Tmat‖ * R / (condMat Tmat) ^ 2)))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) (η δ : ℝ)
    (t : ℕ) (ω : BanditSampleSpace T du) :
    let s := ‖Tmat‖; let S := s⁻¹ • Tmat; let Sinv := s • Tmat⁻¹
    let plant_chk := similarityPlant S Sinv plant; let c_chk := similarityCost Sinv c
    let w_chk := fun k : ℤ ↦ Optimization.matMulVecEuc S (w k)
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α R
    let K_chk := frobEquiv h du dx '' dacComparatorSetScaled h dx du (√(condMat Tmat) * κ) α
      (s * R / (condMat Tmat) ^ 2)
    let M₀_chk := s • M₀; let η_chk := η * s ^ 2
    banditGpcPolicy T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
        M₀_chk η_chk δ t ω =
      s • mfgpcPolicy T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω ∧
    banditGpcControl T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
        M₀_chk η_chk δ t ω =
      mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω ∧
    banditGpcState T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
        M₀_chk η_chk δ t ω =
      Optimization.matMulVecEuc S
        (mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω) ∧
    c_chk t
        (banditGpcState T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
          M₀_chk η_chk δ t ω)
        (banditGpcControl T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
          M₀_chk η_chk δ t ω) =
      c t (mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω)
        (mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω) ∧
    banditGpcGrad T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
        M₀_chk η_chk δ t ω =
      s⁻¹ • mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω := by
  intro s S Sinv plant_chk c_chk w_chk K K_chk M₀_chk η_chk
  have hs : 0 < s := opNorm_pos_of_isUnit hT
  have hSinvS : Sinv * S = 1 := (similarity_mul_inv hT).2
  have hK_eq : K_chk = (s • ·) '' K := (dacComparatorSetScaled_smul hT hs κ α R).symm
  have hw_chk_eq : ∀ k : ℤ, w_chk k = s⁻¹ • wHat k := fun k ↦ by
    dsimp only [w_chk, S]; rw [matMulVecEuc_smul_left, hwHat k]
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hM_le : ∀ q ≤ t,
        banditGpcPolicy T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
          M₀_chk η_chk δ q ω =
        s • mfgpcPolicy T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ q ω := fun q hq ↦ by
      rw [banditGpcPolicy_def, mfgpcPolicy_def, ← map_smul]; congr 1
      exact delayedOGDTraj_smul_of_set_eq hs K hKne hKc hKconv hK_eq hKne_chk hKc_chk hKconv_chk
        M₀ η h fun r hr ↦ (ih r (by omega)).2.2.2.2
    have hu_le : ∀ q ≤ t,
        banditGpcControl T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
          M₀_chk η_chk δ q ω =
        mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ q ω := fun q hq ↦ by
      rw [banditGpcControl_def, mfgpcControl_def, hM_le q hq]; congr 1
      rw [Optimization.dacControl_def, Optimization.dacControl_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, matMulVecEuc_smul_left, hw_chk_eq, Optimization.matMulVecEuc_smul,
        smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hx_eq :
        banditGpcState T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
          M₀_chk η_chk δ t ω =
        Optimization.matMulVecEuc S
          (mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω) := by
      rw [banditGpcState_def, mfgpcState_def,
        mfgpc_ldsTraj_congr plant_chk 0 (fun k ↦ w_chk k) fun q hq ↦ hu_le q hq.le]
      exact (ldsTraj_similarityPlant_eq hSinvS plant
        (fun q ↦ mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ q ω)
        (fun k ↦ w k) t).1
    have hcost_eq :
        c_chk t
          (banditGpcState T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
            M₀_chk η_chk δ t ω)
          (banditGpcControl T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
            M₀_chk η_chk δ t ω) =
        c t (mfgpcState T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω)
          (mfgpcControl T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω) := by
      rw [hx_eq, hu_le t le_rfl]; dsimp only [c_chk]
      rw [similarityCost_apply, ← Optimization.matMulVecEuc_mul, hSinvS,
        Optimization.one_matMulVecEuc]
    have hg_eq :
        banditGpcGrad T dx du h plant_chk c_chk w_chk K_chk hKne_chk hKc_chk hKconv_chk
          M₀_chk η_chk δ t ω =
        s⁻¹ • mfgpcGrad T dx du h plant c w wHat K hKne hKc hKconv M₀ η δ t ω := by
      rw [banditGpcGrad_eq, mfgpcGrad_eq, hcost_eq,
        show w_chk = fun k ↦ s⁻¹ • wHat k from funext hw_chk_eq,
        banditGradEst_smul_disturbance, map_smul]
    exact ⟨hM_le t le_rfl, hu_le t le_rfl, hx_eq, hcost_eq, hg_eq⟩

end CausalMFGPCAndIsomorphism

end Papers.arxiv_2305_17552
