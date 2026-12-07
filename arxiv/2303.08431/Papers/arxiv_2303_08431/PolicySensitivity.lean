module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2303_08431.TrajectoryStability

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Policy Sensitivity of Trajectories and Discrete Lyapunov Perturbation

This module proves policy Fréchet differentiability and exponential sensitivity bounds for
closed-loop trajectories (Lemma 6.9), policy
Lipschitz continuity on convex stabilizing sets, and the discrete Lyapunov perturbation identity
and spectral-norm bound `‖P_{K₁} - P‖₂` (`arxiv.tex:1196`) for the nearly linear-quadratic
regulator under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08431.differentiable_traj_policy`,
  `Papers.arxiv_2303_08431.fderiv_traj_policy_zero`,
  `Papers.arxiv_2303_08431.fderiv_traj_policy_succ`,
  `Papers.arxiv_2303_08431.norm_fderiv_traj_policy_le`,
  `Papers.arxiv_2303_08431.opNorm_fderiv_traj_policy_le`: Fréchet differentiability, recursive
  directional derivative, and exponential decay bounds with respect to policy `K`.
* `Papers.arxiv_2303_08431.norm_traj_policy_sub_le`,
  `Papers.arxiv_2303_08431.norm_traj_policy_sub_le_lambda`: policy-perturbation trajectory
  Lipschitz bounds on convex stabilizing policy sets.
* `Papers.arxiv_2303_08431.dareP_eq_P_K1_linK1`,
  `Papers.arxiv_2303_08431.steinLinearMap_P_K1_sub_dareP`,
  `Papers.arxiv_2303_08431.norm_P_K1_sub_dareP_le`: DARE Lyapunov identification and exact
  quadratic-residual Stein perturbation bound for `P_K1 A B Q R (k1 K) - dareP A B Q R`.

## Source correspondence

* `arxiv.tex`, Lemma 6.9
  (`\label{lemma:directional derivative of state}`, lines 1094--1140) and
  Section 6.6 (`arxiv.tex:1196`), `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

variable {n p d : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
  {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
  {ℓ ℓ' c₁ ρ₁ c₂ σ δ : ℝ}

/-! ### 1. Policy Differentiability and Trajectory Sensitivity (Lemma 6.9) -/

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def matApplyEuclid (ι κ : Type*) [Fintype κ] [DecidableEq κ]
    (q : Matrix ι κ ℝ × EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  q.1.toEuclideanLin q.2

private lemma isBoundedBilinearMap_matApplyEuclid (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq κ] :
    IsBoundedBilinearMap ℝ (matApplyEuclid ι κ) where
  add_left M₁ M₂ v := by
    ext i; simp [matApplyEuclid, Matrix.toLpLin_apply]
  smul_left r M v := by
    ext i; simp [matApplyEuclid, Matrix.toLpLin_apply]
  add_right M v₁ v₂ := map_add M.toEuclideanLin v₁ v₂
  smul_right r M v := map_smul M.toEuclideanLin r v
  bound := ⟨1, zero_lt_one, fun M v ↦ by
    rw [one_mul]
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm M v).trans
      (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm M) (norm_nonneg v))⟩

private def mulLeftMatCLM {ι₁ ι₂ : Type*} (κ : Type*) [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (M : Matrix ι₁ ι₂ ℝ) :
    Matrix ι₂ κ ℝ →L[ℝ] Matrix ι₁ κ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ M * X
      map_add' := fun X Y ↦ Matrix.mul_add M X Y
      map_smul' := fun a X ↦ by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring }

end

private def inlEuclidCLM (n d : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim x.ofLp 0)
      map_add' := fun x y ↦ by ext s; cases s <;> simp
      map_smul' := fun a x ↦ by ext s; cases s <;> simp }

private def inrEuclidCLM (n d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (Sum.elim 0 y.ofLp)
      map_add' := fun x y ↦ by ext s; cases s <;> simp
      map_smul' := fun a x ↦ by ext s; cases s <;> simp }

private lemma psi_eq_inlCLM_add_inrCLM
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) :
    psi φ x = inlEuclidCLM n d x + inrEuclidCLM n d (φ x) := by
  ext s; cases s <;> simp [inlEuclidCLM, inrEuclidCLM]

private lemma Hmat_sub_mul_inl_add_inr (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin d)) :
    (Hmat A C - B * K).toEuclideanLin (inlEuclidCLM n d u + inrEuclidCLM n d v) =
      (A - B * k1 K).toEuclideanLin u + (C - B * k2 K).toEuclideanLin v := by
  have hxy : inlEuclidCLM n d u + inrEuclidCLM n d v =
      WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) := by
    ext s; cases s <;> simp [inlEuclidCLM, inrEuclidCLM]
  rw [hxy]
  ext i
  simp only [Hmat_def, Matrix.toLpLin_apply, PiLp.add_apply, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_mul, k1_apply, k2_apply]
  abel

private lemma traj_succ_eq_matApplyEuclid (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ (t + 1)) =
      fun K' ↦ matApplyEuclid (Fin n) (Fin n ⊕ Fin d)
        (Hmat A C - mulLeftMatCLM (Fin n ⊕ Fin d) B K',
          inlEuclidCLM n d (traj A B C φ K' x₀ t) +
            inrEuclidCLM n d (φ (traj A B C φ K' x₀ t))) :=
  funext fun K' ↦ by rw [traj_succ_Hmat, psi_eq_inlCLM_add_inrCLM]; rfl

/-- Fréchet differentiability of the closed-loop trajectory `K' ↦ traj A B C φ K' x₀ t`
with respect to the policy `K'`. -/
theorem differentiable_traj_policy (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (hφ : FeatureAssump φ ℓ ℓ')
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Differentiable ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) := by
  induction t with
  | zero =>
    rw [show (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ 0) = fun _ ↦ x₀
      from funext fun K' ↦ traj_zero A B C φ K' x₀]
    exact differentiable_const x₀
  | succ t ih =>
    rw [traj_succ_eq_matApplyEuclid]
    have hL : Differentiable ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦
        Hmat A C - mulLeftMatCLM (Fin n ⊕ Fin d) B K') :=
      (differentiable_const (Hmat A C)).sub (mulLeftMatCLM (Fin n ⊕ Fin d) B).differentiable
    have hR : Differentiable ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦
        inlEuclidCLM n d (traj A B C φ K' x₀ t) +
          inrEuclidCLM n d (φ (traj A B C φ K' x₀ t))) :=
      ((inlEuclidCLM n d).differentiable.comp ih).add
        ((inrEuclidCLM n d).differentiable.comp (hφ.differentiable.comp ih))
    exact (isBoundedBilinearMap_matApplyEuclid (Fin n) (Fin n ⊕ Fin d)).differentiable.comp
      (hL.prodMk hR)

/-- At `t = 0`, the policy Fréchet derivative of `traj` vanishes. -/
theorem fderiv_traj_policy_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ 0) K = 0 := by
  rw [show (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ 0) = fun _ ↦ x₀
    from funext fun K' ↦ traj_zero A B C φ K' x₀]
  exact fderiv_const_apply x₀

/-- Recursive chain-rule formula for the directional derivative
`fderiv ℝ (fun K' ↦ traj A B C φ K' x₀ (t + 1)) K Δ` (Lemma 6.9, `arxiv.tex:1110`). -/
theorem fderiv_traj_policy_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (hφ : FeatureAssump φ ℓ ℓ')
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ (t + 1)) K Δ =
      (A - B * k1 K).toEuclideanLin
          (fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) K Δ) +
        (C - B * k2 K).toEuclideanLin (fderiv ℝ φ (traj A B C φ K x₀ t)
          (fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) K Δ)) -
        (B * Δ).toEuclideanLin (psi φ (traj A B C φ K x₀ t)) := by
  let J := fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) K
  have hJ : HasFDerivAt (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) J K :=
    ((differentiable_traj_policy A B C hφ x₀ t) K).hasFDerivAt
  have hφd : HasFDerivAt φ (fderiv ℝ φ (traj A B C φ K x₀ t)) (traj A B C φ K x₀ t) :=
    (hφ.differentiable (traj A B C φ K x₀ t)).hasFDerivAt
  have hL : HasFDerivAt (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦
      Hmat A C - mulLeftMatCLM (Fin n ⊕ Fin d) B K') (-(mulLeftMatCLM (Fin n ⊕ Fin d) B)) K :=
    (mulLeftMatCLM (Fin n ⊕ Fin d) B).hasFDerivAt.const_sub (Hmat A C)
  have hR : HasFDerivAt (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦
      inlEuclidCLM n d (traj A B C φ K' x₀ t) +
        inrEuclidCLM n d (φ (traj A B C φ K' x₀ t)))
      ((inlEuclidCLM n d).comp J +
        (inrEuclidCLM n d).comp ((fderiv ℝ φ (traj A B C φ K x₀ t)).comp J)) K :=
    ((inlEuclidCLM n d).hasFDerivAt.comp K hJ).add
      ((inrEuclidCLM n d).hasFDerivAt.comp K (hφd.comp K hJ))
  have hbilin := isBoundedBilinearMap_matApplyEuclid (Fin n) (Fin n ⊕ Fin d)
  have hcomp := (hbilin.hasFDerivAt
    (Hmat A C - mulLeftMatCLM (Fin n ⊕ Fin d) B K,
      inlEuclidCLM n d (traj A B C φ K x₀ t) +
        inrEuclidCLM n d (φ (traj A B C φ K x₀ t)))).comp K (hL.prodMk hR)
  dsimp only [Function.comp_def] at hcomp
  rw [traj_succ_eq_matApplyEuclid]
  refine (congrArg (fun (F : _ →L[ℝ] _) ↦ F Δ) hcomp.fderiv).trans ?_
  simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply]
  change matApplyEuclid (Fin n) (Fin n ⊕ Fin d) (Hmat A C - B * K,
      inlEuclidCLM n d (J Δ) + inrEuclidCLM n d (fderiv ℝ φ (traj A B C φ K x₀ t) (J Δ))) +
    matApplyEuclid (Fin n) (Fin n ⊕ Fin d) (-(B * Δ),
      inlEuclidCLM n d (traj A B C φ K x₀ t) + inrEuclidCLM n d (φ (traj A B C φ K x₀ t))) = _
  rw [matApplyEuclid, matApplyEuclid, Hmat_sub_mul_inl_add_inr, ← psi_eq_inlCLM_add_inrCLM]
  ext i
  simp [Matrix.toLpLin_apply, J]
  abel

private theorem sum_pow_convolution_le' {ρ₁ ρ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), ρ₁ ^ (t - k) * ρ ^ k ≤ ρ ^ (t + 1) / (ρ - ρ₁) := by
  have hsub : 0 < ρ - ρ₁ := sub_pos.mpr hlt
  induction t with
  | zero => simpa [le_div_iff₀ hsub] using hρ₁
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ x ∈ Finset.range (t + 1), ρ₁ ^ (t + 1 - x) * ρ ^ x =
        ρ₁ * ∑ x ∈ Finset.range (t + 1), ρ₁ ^ (t - x) * ρ ^ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show t + 1 - k = (t - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']; ring
    rw [hsplit]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ih hρ₁) _).trans_eq
      (by rw [pow_succ]; field_simp [hsub.ne']; ring)

private theorem fderiv_traj_policy_eq_variation_of_constants (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (t : ℕ) :
    fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) K Δ =
      ∑ k ∈ Finset.range t, ((A - B * k1 K) ^ (t - 1 - k)).toEuclideanLin
        ((C - B * k2 K).toEuclideanLin (fderiv ℝ φ (traj A B C φ K x₀ k)
          (fderiv ℝ (fun K' ↦ traj A B C φ K' x₀ k) K Δ)) -
          (B * Δ).toEuclideanLin (psi φ (traj A B C φ K x₀ k))) := by
  induction t with
  | zero => rw [fderiv_traj_policy_zero]; simp
  | succ t ih =>
    rw [fderiv_traj_policy_succ A B C hφ K x₀ t Δ]; nth_rw 1 [ih]
    rw [map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      toEuclideanLin_one_apply, add_sub_assoc]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [toEuclideanLin_mul_apply, ← pow_succ',
      show (t - 1 - k) + 1 = t - k by have := Finset.mem_range.mp hk; omega]

/-- General exponential norm bound on the policy directional derivative with factor
`Real.sqrt (1 + ℓ ^ 2)` (not requiring `ℓ ≤ 1`). -/
theorem norm_fderiv_traj_policy_le_sqrt (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    ‖fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) K Δ‖ ≤
      (Real.sqrt (1 + ℓ ^ 2) * (2 * c₁) ^ 2 * Gamma A B C Q R / (1 - (ρ₁ + 1) / 2)) *
        ((ρ₁ + 1) / 2) ^ t * ‖x₀‖ * ‖Δ‖ := by
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2; let Γ := Gamma A B C Q R
  let α := Real.sqrt (1 + ℓ ^ 2) * c ^ 2 * Γ / (1 - ρ)
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
  have hc₂_nn : 0 ≤ c₂ := (Matrix.spectralNorm_nonneg _).trans (mem_omega_iff.mp hK).2
  have hℓ_pos : 0 < ℓ := hφ.pos_lip
  have hρ₁_pos : 0 < ρ₁ := hρ₁.1
  have hρ_gt : ρ₁ < ρ := by dsimp [ρ]; linarith [hρ₁.2]
  have h1mρ : 0 < 1 - ρ := by dsimp [ρ]; linarith [hρ₁.2]
  have hρ_pos : 0 < ρ := hρ₁_pos.trans hρ_gt
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le (one_le_gamma A B C Q R)
  have hα_nn : 0 ≤ α := by dsimp [α, c]; positivity
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | t
    · simp only [fderiv_traj_policy_zero, zero_apply, norm_zero]; positivity
    · rw [fderiv_traj_policy_eq_variation_of_constants A B C hφ K x₀ Δ (t + 1)]
      let S := c₁ * c₂ * ℓ * α * ‖x₀‖ * ‖Δ‖ +
        c₁ * Real.sqrt (1 + ℓ ^ 2) * Γ * c * ‖x₀‖ * ‖Δ‖
      have hterm : ∀ k ∈ Finset.range (t + 1),
          ‖((A - B * k1 K) ^ (t + 1 - 1 - k)).toEuclideanLin
            ((C - B * k2 K).toEuclideanLin (fderiv ℝ φ (traj A B C φ K x₀ k)
              (fderiv ℝ (fun K' ↦ traj A B C φ K' x₀ k) K Δ)) -
              (B * Δ).toEuclideanLin (psi φ (traj A B C φ K x₀ k)))‖ ≤
            S * (ρ₁ ^ (t - k) * ρ ^ k) := fun k hk ↦ by
        rw [Nat.add_sub_cancel]
        have hA := spectralNorm_pow_le_of_mem_omega hc₁ hK (t - k)
        have hC := (mem_omega_iff.mp hK).2
        have hih := ih k (Finset.mem_range.mp hk)
        have h1 : ‖(C - B * k2 K).toEuclideanLin (fderiv ℝ φ (traj A B C φ K x₀ k)
            (fderiv ℝ (fun K' ↦ traj A B C φ K' x₀ k) K Δ))‖ ≤
            c₂ * ℓ * (α * ρ ^ k * ‖x₀‖ * ‖Δ‖) :=
          ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
            (mul_le_mul hC ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (hφ.opNorm_fderiv_le _) hih (norm_nonneg _) hℓ_pos.le))
              (norm_nonneg _) hc₂_nn)).trans_eq (by ring)
        have h2 : ‖(B * Δ).toEuclideanLin (psi φ (traj A B C φ K x₀ k))‖ ≤
            Real.sqrt (1 + ℓ ^ 2) * Γ * c * ρ ^ k * ‖x₀‖ * ‖Δ‖ := by
          rw [← toEuclideanLin_mul_apply]
          have hBΔ := (Matrix.norm_toEuclideanLin_le_spectralNorm B
              (Δ.toEuclideanLin (psi φ (traj A B C φ K x₀ k)))).trans
            (mul_le_mul_of_nonneg_left
              (Matrix.norm_toEuclideanLin_le_spectralNorm Δ (psi φ (traj A B C φ K x₀ k)))
              (Matrix.spectralNorm_nonneg B))
          have hψ := (norm_psi_le hφ _).trans (mul_le_mul_of_nonneg_left
            (traj_norm_le hφ hc₁ hρ₁ hK hℓ x₀ k) (Real.sqrt_nonneg _))
          exact (hBΔ.trans (mul_le_mul (spectralNorm_B_le_gamma A B C Q R)
            (mul_le_mul (Matrix.spectralNorm_le_frobenius_norm Δ) hψ (norm_nonneg _)
              (norm_nonneg _))
            (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)) hΓ_pos.le)).trans_eq
            (by ring)
        have hinner := (norm_sub_le _ _).trans (add_le_add h1 h2)
        exact ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          (mul_le_mul hA hinner (norm_nonneg _) (by positivity))).trans_eq (by dsimp [S]; ring)
      have hsum_le : S * (ρ ^ (t + 1) / (ρ - ρ₁)) ≤ α * ρ ^ (t + 1) * ‖x₀‖ * ‖Δ‖ := by
        have hdiff_eq : ρ - ρ₁ = 1 - ρ := by dsimp [ρ]; ring
        have hratio : c₁ * c₂ * ℓ / (ρ - ρ₁) ≤ 1 / 2 := by
          rw [show ρ - ρ₁ = (1 - ρ₁) / 2 by dsimp [ρ]; ring, div_le_iff₀ (by linarith [hρ₁.2])]
          linarith
        have hp1 : (c₁ * c₂ * ℓ * α * ‖x₀‖ * ‖Δ‖) * (ρ ^ (t + 1) / (ρ - ρ₁)) ≤
            (1 / 2) * (α * ρ ^ (t + 1) * ‖x₀‖ * ‖Δ‖) := by
          rw [show (c₁ * c₂ * ℓ * α * ‖x₀‖ * ‖Δ‖) * (ρ ^ (t + 1) / (ρ - ρ₁)) =
            (c₁ * c₂ * ℓ / (ρ - ρ₁)) * (α * ρ ^ (t + 1) * ‖x₀‖ * ‖Δ‖) by ring]
          exact mul_le_mul_of_nonneg_right hratio (by positivity)
        have hp2 : (c₁ * Real.sqrt (1 + ℓ ^ 2) * Γ * c * ‖x₀‖ * ‖Δ‖) *
              (ρ ^ (t + 1) / (ρ - ρ₁)) =
            (1 / 2) * (α * ρ ^ (t + 1) * ‖x₀‖ * ‖Δ‖) := by
          rw [hdiff_eq]; dsimp [α, c]; field_simp [h1mρ.ne']
        dsimp [S]; rw [add_mul]; linarith
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_pow_convolution_le' hρ₁_pos.le hρ_gt t)
        (by positivity)).trans hsum_le

/-- Exponential norm bound on the policy directional derivative of the trajectory
(Lemma 6.9). -/
theorem norm_fderiv_traj_policy_le (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    ‖fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) K Δ‖ ≤
      (Real.sqrt 2 * (2 * c₁) ^ 2 * Gamma A B C Q R / (1 - (ρ₁ + 1) / 2)) *
        ((ρ₁ + 1) / 2) ^ t * ‖x₀‖ * ‖Δ‖ := by
  have hsqrt : Real.sqrt (1 + ℓ ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hφ.pos_lip.le, hℓ1])
  have h1mρ : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
  have hρ_nn : 0 ≤ (ρ₁ + 1) / 2 := by linarith [hρ₁.1]
  have hΓ_nn : 0 ≤ Gamma A B C Q R := zero_le_one.trans (one_le_gamma A B C Q R)
  refine (norm_fderiv_traj_policy_le_sqrt Q R hφ hc₁ hρ₁ hK hℓ x₀ t Δ).trans ?_
  gcongr

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- Operator-norm exponential decay bound on the policy Fréchet derivative of `traj`. -/
theorem opNorm_fderiv_traj_policy_le (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖fderiv ℝ (fun K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ↦ traj A B C φ K' x₀ t) K‖ ≤
      (Real.sqrt 2 * (2 * c₁) ^ 2 * Gamma A B C Q R / (1 - (ρ₁ + 1) / 2)) *
        ((ρ₁ + 1) / 2) ^ t * ‖x₀‖ := by
  have h1mρ : 0 < 1 - (ρ₁ + 1) / 2 := by linarith [hρ₁.2]
  have hρ_nn : 0 ≤ (ρ₁ + 1) / 2 := by linarith [hρ₁.1]
  have hc₁_nn : 0 ≤ c₁ := zero_le_one.trans hc₁
  have hΓ_nn : 0 ≤ Gamma A B C Q R := zero_le_one.trans (one_le_gamma A B C Q R)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δ ↦ ?_
  exact norm_fderiv_traj_policy_le Q R hφ hc₁ hρ₁ hK hℓ hℓ1 x₀ t Δ

/-- Policy-perturbation Lipschitz bound on trajectories over any convex subset `S ⊆ Omega`. -/
theorem norm_traj_policy_sub_le (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1)
    {S : Set (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)} (hS_conv : Convex ℝ S)
    (hK : K ∈ S) (hK' : K' ∈ S) (hS_om : ∀ M ∈ S, M ∈ Omega A B C c₁ ρ₁ c₂)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖traj A B C φ K' x₀ t - traj A B C φ K x₀ t‖ ≤
      (Real.sqrt 2 * (2 * c₁) ^ 2 * Gamma A B C Q R / (1 - (ρ₁ + 1) / 2)) *
        ((ρ₁ + 1) / 2) ^ t * ‖x₀‖ * ‖K' - K‖ :=
  hS_conv.norm_image_sub_le_of_norm_fderiv_le
    (fun M _ ↦ (differentiable_traj_policy A B C hφ x₀ t) M)
    (fun M hM ↦ opNorm_fderiv_traj_policy_le Q R hφ hc₁ hρ₁ (hS_om M hM) hℓ hℓ1 x₀ t)
    hK hK'

/-- Policy-perturbation Lipschitz bound on `Lambda (linK A B C Q R) δ` when `Lambda ⊆ Omega`. -/
theorem norm_traj_policy_sub_le_lambda (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1)
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hK' : K' ∈ Lambda (linK A B C Q R) δ)
    (hLam_om : ∀ M ∈ Lambda (linK A B C Q R) δ, M ∈ Omega A B C c₁ ρ₁ c₂)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖traj A B C φ K' x₀ t - traj A B C φ K x₀ t‖ ≤
      (Real.sqrt 2 * (2 * c₁) ^ 2 * Gamma A B C Q R / (1 - (ρ₁ + 1) / 2)) *
        ((ρ₁ + 1) / 2) ^ t * ‖x₀‖ * ‖K' - K‖ := by
  have hS_conv : Convex ℝ (Lambda (linK A B C Q R) δ) := by
    rw [lambda_def]; exact convex_closedBall (linK A B C Q R) δ
  exact norm_traj_policy_sub_le Q R hφ hc₁ hρ₁ hℓ hℓ1 hS_conv hK hK' hLam_om x₀ t

end

/-! ### 2. Discrete Lyapunov Perturbation Bound for `P_K1` -/

/-- The closed-loop Lyapunov solution at the LQR initializer `linK1 A B Q R` equals the unique
stabilizing DARE solution `dareP A B Q R`. -/
theorem dareP_eq_P_K1_linK1 (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    P_K1 A B Q R (linK1 A B Q R) = dareP A B Q R := by
  obtain ⟨hdare, _⟩ := dareP_isStabilizingDARE A B hQ hR hctrl
  obtain ⟨hP_psd, hricc, hstab⟩ := Matrix.isStabilizingDARE_iff.mp hdare
  have hstein := Matrix.steinLinearMap_of_dare hQ.posSemidef hR hP_psd hricc
  rw [← linK1_def] at hstein hstab
  rw [P_K1_def]
  exact (hstab.eq_steinSeries_of_steinLinearMap_eq hstein).symm

/-- Exact discrete Stein identity for `P_K1 A B Q R (k1 K) - dareP A B Q R` via the Joseph
completion-of-squares formula. -/
theorem steinLinearMap_P_K1_sub_dareP (hQ : Q.PosDef) (hR : R.PosDef)
    (hctrl : Matrix.IsControllable A B) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    Matrix.steinLinearMap (A - B * k1 K) (P_K1 A B Q R (k1 K) - dareP A B Q R) =
      (k1 K - linK1 A B Q R)ᵀ * (R + Bᵀ * dareP A B Q R * B) * (k1 K - linK1 A B Q R) := by
  obtain ⟨hdare, _⟩ := dareP_isStabilizingDARE A B hQ hR hctrl
  obtain ⟨hP₀_psd, hricc, _⟩ := Matrix.isStabilizingDARE_iff.mp hdare
  have hj := Matrix.lqr_matrix_joseph_completion_of_squares A B hQ.posSemidef hR hP₀_psd (k1 K)
  rw [hricc, ← linK1_def, Matrix.lqrControlHessian_def] at hj
  have hsteinP₀ : Matrix.steinLinearMap (A - B * k1 K) (dareP A B Q R) =
      Q + (k1 K)ᵀ * R * k1 K -
        (k1 K - linK1 A B Q R)ᵀ * (R + Bᵀ * dareP A B Q R * B) * (k1 K - linK1 A B Q R) := by
    rw [Matrix.steinLinearMap_apply, eq_sub_of_add_eq hj]; abel
  rw [map_sub, steinLinearMap_P_K1 Q R hρ₁ hK, hsteinP₀]; abel

private lemma spectralNorm_transpose_mul_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℝ) (S : Matrix ι ι ℝ) :
    Matrix.spectralNorm (Mᵀ * S * M) ≤ Matrix.spectralNorm M ^ 2 * Matrix.spectralNorm S :=
  ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))).trans_eq
    (by rw [Matrix.spectralNorm_transpose]; ring)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def toEuclideanApplyCLM' {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (z : EuclideanSpace ℝ κ) : Matrix ι κ ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.toEuclideanLin z
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

end

/-- Spectral-norm upper bound on `Matrix.steinSeries (A - B * k1 K) W` for `K ∈ Omega`. -/
theorem spectralNorm_steinSeries_le (W : Matrix (Fin n) (Fin n) ℝ) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    Matrix.spectralNorm (Matrix.steinSeries (A - B * k1 K) W) ≤
      c₁ ^ 2 / (1 - ρ₁ ^ 2) * Matrix.spectralNorm W := by
  let A_cl := A - B * k1 K
  have hρ_sq_lt : ρ₁ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2]
  have h1m : 0 < 1 - ρ₁ ^ 2 := sub_pos.mpr hρ_sq_lt
  refine (Matrix.spectralNorm_le_iff
    (mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg W))).mpr fun x ↦ ?_
  have hhasSum_x := ((isSchurStable_of_mem_omega hρ₁ hK).hasSum_steinSeries W).map
    (toEuclideanApplyCLM' x) (toEuclideanApplyCLM' x).continuous
  have hterm_le : ∀ k : ℕ, ‖((A_clᵀ ^ k) * W * (A_cl ^ k)).toEuclideanLin x‖ ≤
      (c₁ ^ 2 * Matrix.spectralNorm W * ‖x‖) * (ρ₁ ^ 2) ^ k := fun k ↦ by
    have hpow := spectralNorm_pow_le_of_mem_omega hc₁ hK k
    have hsn : Matrix.spectralNorm ((A_clᵀ ^ k) * W * (A_cl ^ k)) ≤
        c₁ ^ 2 * Matrix.spectralNorm W * (ρ₁ ^ 2) ^ k := by
      rw [← Matrix.transpose_pow]
      exact ((spectralNorm_transpose_mul_mul_le (A_cl ^ k) W).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hpow 2)
        (Matrix.spectralNorm_nonneg _))).trans_eq (by ring)
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ x).trans
      ((mul_le_mul_of_nonneg_right hsn (norm_nonneg x)).trans_eq (by ring))
  have hgeom := (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
    (c₁ ^ 2 * Matrix.spectralNorm W * ‖x‖)
  have hnsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  calc ‖(Matrix.steinSeries A_cl W).toEuclideanLin x‖
      = ‖∑' k : ℕ, ((A_clᵀ ^ k) * W * (A_cl ^ k)).toEuclideanLin x‖ :=
        congrArg norm hhasSum_x.tsum_eq.symm
    _ ≤ ∑' k : ℕ, (c₁ ^ 2 * Matrix.spectralNorm W * ‖x‖) * (ρ₁ ^ 2) ^ k :=
        (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hterm_le hgeom)
    _ = c₁ ^ 2 / (1 - ρ₁ ^ 2) * Matrix.spectralNorm W * ‖x‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring

/-- Perturbation bound on the discrete Lyapunov solution `P_K1 A B Q R (k1 K) - dareP A B Q R`
(`arxiv.tex:1196`). -/
theorem norm_P_K1_sub_dareP_le (hCost : CostAssump B Q R σ)
    (hctrl : Matrix.IsControllable A B) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK_lam : K ∈ Lambda (linK A B C Q R) δ)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁ ρ₁ c₂)
    (hδ : δ ≤ 1 / (c₁ * Gamma A B C Q R)) :
    Matrix.spectralNorm (P_K1 A B Q R (k1 K) - dareP A B Q R) ≤
      (2 * Gamma A B C Q R ^ 3 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) *
        ‖K - linK A B C Q R‖ := by
  let Γ := Gamma A B C Q R; let P₀ := dareP A B Q R; let Δ₁ := k1 K - linK1 A B Q R
  let W := Δ₁ᵀ * (R + Bᵀ * P₀ * B) * Δ₁
  obtain ⟨_, hQ, hR, _, hR_sn, _⟩ := costAssump_iff.mp hCost
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have h1m_sq : 1 - ρ₁ ≤ 1 - ρ₁ ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have hdiv : c₁ ^ 2 / (1 - ρ₁ ^ 2) ≤ c₁ ^ 2 / (1 - ρ₁) :=
    div_le_div_of_nonneg_left (by positivity) h1m h1m_sq
  have hstein_eq : P_K1 A B Q R (k1 K) - P₀ = Matrix.steinSeries (A - B * k1 K) W :=
    (isSchurStable_of_mem_omega hρ₁ hK).eq_steinSeries_of_steinLinearMap_eq
      (steinLinearMap_P_K1_sub_dareP hQ hR hctrl hρ₁ hK)
  have hP₀_sn : Matrix.spectralNorm P₀ ≤ 2 * c₁ ^ 2 * Γ ^ 2 / (1 - ρ₁) := by
    have hP₀_eq : P₀ = P_K1 A B Q R (k1 (linK A B C Q R)) := by
      rw [k1_linK, dareP_eq_P_K1_linK1 A B hQ hR hctrl]
    have hlinK1_sn : Matrix.spectralNorm (linK1 A B Q R) ≤ Γ := by
      rw [← k1_linK A B C Q R]
      exact (spectralNorm_k1_le _).trans
        ((Matrix.spectralNorm_le_frobenius_norm _).trans (norm_linK_le_gamma A B C Q R))
    have hKRK : Matrix.spectralNorm ((linK1 A B Q R)ᵀ * R * linK1 A B Q R) ≤ Γ ^ 2 :=
      ((spectralNorm_transpose_mul_mul_le _ R).trans (mul_le_mul
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hlinK1_sn 2) hR_sn
        (Matrix.spectralNorm_nonneg _) (sq_nonneg _))).trans_eq (mul_one _)
    have h1Γ : 1 ≤ Γ ^ 2 := by nlinarith
    have hW₀ : Matrix.spectralNorm (Q + (linK1 A B Q R)ᵀ * R * linK1 A B Q R) ≤ 2 * Γ ^ 2 :=
      (Matrix.spectralNorm_add_le _ _).trans (by linarith [hKRK, h1Γ,
        (costAssump_iff.mp hCost).2.2.2.1])
    calc Matrix.spectralNorm P₀
        = Matrix.spectralNorm (P_K1 A B Q R (k1 (linK A B C Q R))) := by rw [hP₀_eq]
      _ ≤ (c₁ ^ 2 / (1 - ρ₁)) * (2 * Γ ^ 2) := by
          refine (spectralNorm_P_K1_le_stein Q R hc₁ hρ₁ hlinK).trans ?_
          rw [k1_linK]; exact mul_le_mul hdiv hW₀ (Matrix.spectralNorm_nonneg _) (by positivity)
      _ = 2 * c₁ ^ 2 * Γ ^ 2 / (1 - ρ₁) := by ring
  have hH_sn : Matrix.spectralNorm (R + Bᵀ * P₀ * B) ≤ 3 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) := by
    have hBPB : Matrix.spectralNorm (Bᵀ * P₀ * B) ≤ Γ ^ 2 * Matrix.spectralNorm P₀ :=
      (spectralNorm_transpose_mul_mul_le B P₀).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) (spectralNorm_B_le_gamma A B C Q R) 2)
        (Matrix.spectralNorm_nonneg _))
    have hone : 1 ≤ c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) := by
      rw [le_div_iff₀ h1m]; have : 1 ≤ c₁ ^ 2 := by nlinarith
      have : 1 ≤ Γ ^ 4 := one_le_pow₀ hΓ; nlinarith
    have h2 := (hBPB.trans (mul_le_mul_of_nonneg_left hP₀_sn (sq_nonneg _))).trans_eq
      (by ring : Γ ^ 2 * (2 * c₁ ^ 2 * Γ ^ 2 / (1 - ρ₁)) = 2 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁))
    have hadd3 : c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) + 2 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) =
        3 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁) := by ring
    linarith [Matrix.spectralNorm_add_le R (Bᵀ * P₀ * B), hR_sn, h2, hone, hadd3]
  have hΔ₁_sn : Matrix.spectralNorm Δ₁ ≤ ‖K - linK A B C Q R‖ := by
    dsimp [Δ₁]; rw [← k1_linK A B C Q R, ← k1_sub]
    exact (spectralNorm_k1_le _).trans (Matrix.spectralNorm_le_frobenius_norm _)
  have hK_bd : ‖K - linK A B C Q R‖ ≤ 1 / (c₁ * Γ) := (mem_lambda_iff.mp hK_lam).trans hδ
  have hΔ_sq : Matrix.spectralNorm Δ₁ ^ 2 ≤ (1 / (c₁ * Γ)) * ‖K - linK A B C Q R‖ :=
    (sq (Matrix.spectralNorm Δ₁) ▸
      mul_le_mul hΔ₁_sn hΔ₁_sn (Matrix.spectralNorm_nonneg _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _))
  have hW_sn : Matrix.spectralNorm W ≤
      (1 / (c₁ * Γ)) * (3 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁)) * ‖K - linK A B C Q R‖ :=
    ((spectralNorm_transpose_mul_mul_le Δ₁ _).trans
      (mul_le_mul hΔ_sq hH_sn (Matrix.spectralNorm_nonneg _) (by positivity))).trans_eq (by ring)
  have hΓne : Γ ≠ 0 := (zero_lt_one.trans_le hΓ).ne'
  calc Matrix.spectralNorm (P_K1 A B Q R (k1 K) - dareP A B Q R)
      = Matrix.spectralNorm (Matrix.steinSeries (A - B * k1 K) W) := by rw [hstein_eq]
    _ ≤ (c₁ ^ 2 / (1 - ρ₁ ^ 2)) * Matrix.spectralNorm W :=
        spectralNorm_steinSeries_le W hc₁ hρ₁ hK
    _ ≤ (c₁ ^ 2 / (1 - ρ₁)) *
          ((1 / (c₁ * Γ)) * (3 * c₁ ^ 2 * Γ ^ 4 / (1 - ρ₁)) * ‖K - linK A B C Q R‖) :=
        mul_le_mul hdiv hW_sn (Matrix.spectralNorm_nonneg _) (by positivity)
    _ = (3 * Γ ^ 3 * c₁ ^ 3 / (1 - ρ₁) ^ 2) * ‖K - linK A B C Q R‖ := by
        field_simp [h1m.ne', hc₁_pos.ne', hΓne]
    _ ≤ (2 * Γ ^ 3 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2) * ‖K - linK A B C Q R‖ := by
        have hrhs : 2 * Γ ^ 3 * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) ^ 2 =
            64 * Γ ^ 3 * c₁ ^ 3 / (1 - ρ₁) ^ 2 := by
          rw [show 1 - (ρ₁ + 1) / 2 = (1 - ρ₁) / 2 by ring]; field_simp [h1m.ne']; ring
        rw [hrhs]
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
          (norm_nonneg _)
        calc 3 * Γ ^ 3 * c₁ ^ 3 = 3 * (Γ ^ 3 * c₁ ^ 3) := by ring
          _ ≤ 64 * (Γ ^ 3 * c₁ ^ 3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 64 * Γ ^ 3 * c₁ ^ 3 := by ring

end Papers.arxiv_2303_08431

end
end
