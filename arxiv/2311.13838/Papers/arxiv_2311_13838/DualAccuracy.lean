module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2311_13838.LagrangeMultipliers

/-!
# Accuracy Guarantees for the Dual Problem

Section 8 of Yurii Nesterov, *Primal subgradient methods with predefined stepsizes*
(`arXiv:2311.13838v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_13838.bestActiveObjVal`,
  `Papers.arxiv_2311_13838.methodSGM3_primal_dual_gap`,
  `Papers.arxiv_2311_13838.methodSGM4_primal_dual_gap`: best active objective value `f_0^*(N)`
  and primal-dual gap `(8.1)`.
- `Papers.arxiv_2311_13838.example4Domain`, `Papers.arxiv_2311_13838.example4Obj`,
  `Papers.arxiv_2311_13838.example4Const`, `Papers.arxiv_2311_13838.example4_noSlater`:
  Example 4 demonstrating zero duality gap without an optimal dual
  multiplier on the closed unit disk in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2311_13838.perturbation_obj_lower_bound`,
  `Papers.arxiv_2311_13838.perturbation_obj_lower_bound_max`,
  `Papers.arxiv_2311_13838.methodSGM3_dual_rate`,
  `methodSGM4_dual_rate`: perturbation lower bound `(8.2)` and Theorem 6 (`\label{th-QDual}`,
  `(8.3)` `\label{eq-DRate}`).
- `Papers.arxiv_2311_13838.slater_multiplier_bound`,
  `Papers.arxiv_2311_13838.slater_weighted_norm_bound`,
  `Papers.arxiv_2311_13838.methodSGM3_slater_dual_rate`,
  `Papers.arxiv_2311_13838.methodSGM4_slater_dual_rate`,
  `joint_methods_slater_witness`: Slater multiplier bounds `(8.4)`–`(8.5)`, Slater dual
  convergence rate `(8.6)`, and joint trajectory witness.

## Source correspondence

- `main.tex`, Section 8 (lines 1336–1445).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped InnerProductSpace Topology

/-! ### Section 8: Best active objective value, perturbation bounds `(8.2)`, and Slater `(8.5)` -/

section DualAccuracy

section BestActiveObj

variable {E : Type*}

/-- Best objective value `min_{k ∈ activeObjSet idx τ N} f0 (x k)` over active objective
iterations, returning `0` if `activeObjSet idx τ N` is empty. -/
noncomputable def bestActiveObjVal {m : ℕ} (f0 : E → ℝ) (x : ℕ → E) (idx : ℕ → Fin (m + 1))
    (τ : ℕ → ℝ) (N : ℕ) : ℝ :=
  if h : (activeObjSet idx τ N).Nonempty then
    (activeObjSet idx τ N).inf' h (fun k ↦ f0 (x k))
  else 0

/-- Definitional unfolding of `bestActiveObjVal`. -/
theorem bestActiveObjVal_def {m : ℕ} (f0 : E → ℝ) (x : ℕ → E) (idx : ℕ → Fin (m + 1))
    (τ : ℕ → ℝ) (N : ℕ) :
    bestActiveObjVal f0 x idx τ N =
      if h : (activeObjSet idx τ N).Nonempty then
        (activeObjSet idx τ N).inf' h (fun k ↦ f0 (x k))
      else 0 := by rfl

/-- Pointwise bound `bestActiveObjVal f0 x idx τ N ≤ f0 (x k)` for `k ∈ activeObjSet idx τ N`. -/
theorem bestActiveObjVal_le {m : ℕ} {f0 : E → ℝ} {x : ℕ → E} {idx : ℕ → Fin (m + 1)}
    {τ : ℕ → ℝ} {N k : ℕ} (hk : k ∈ activeObjSet idx τ N) :
    bestActiveObjVal f0 x idx τ N ≤ f0 (x k) := by
  have hne : (activeObjSet idx τ N).Nonempty := ⟨k, hk⟩
  simp only [bestActiveObjVal_def, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hk

/-- Attainment `∃ k ∈ activeObjSet idx τ N, f0 (x k) = bestActiveObjVal f0 x idx τ N` when
`activeObjSet idx τ N` is nonempty. -/
theorem exists_mem_activeObjSet_bestActiveObjVal_eq {m : ℕ} {f0 : E → ℝ} {x : ℕ → E}
    {idx : ℕ → Fin (m + 1)} {τ : ℕ → ℝ} {N : ℕ} (hne : (activeObjSet idx τ N).Nonempty) :
    ∃ k ∈ activeObjSet idx τ N, f0 (x k) = bestActiveObjVal f0 x idx τ N := by
  simp only [bestActiveObjVal_def, hne, ↓reduceDIte]
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ f0 (x k))
  exact ⟨k, hk, heq.symm⟩

private lemma bestActiveObjVal_le_weighted_avg {m : ℕ} {f0 : E → ℝ} {x : ℕ → E}
    {idx : ℕ → Fin (m + 1)} {lam : ℕ → ℝ} {τ : ℕ → ℝ} {N : ℕ}
    (hσ0 : 0 < accumWeight idx lam τ N 0)
    (hlam : ∀ k ∈ activeObjSet idx τ N, 0 ≤ lam k) :
    bestActiveObjVal f0 x idx τ N ≤
      (1 / accumWeight idx lam τ N 0) * ∑ k ∈ activeObjSet idx τ N, lam k * f0 (x k) := by
  have hsum : accumWeight idx lam τ N 0 * bestActiveObjVal f0 x idx τ N ≤
      ∑ k ∈ activeObjSet idx τ N, lam k * f0 (x k) := by
    have hw : accumWeight idx lam τ N 0 = ∑ k ∈ activeObjSet idx τ N, lam k := by
      rw [accumWeight_def, activeObjSet_def]
    rw [hw, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (bestActiveObjVal_le hk) (hlam k hk)
  have hdiv := (le_div_iff₀' hσ0).mpr hsum
  rwa [← one_div_mul_eq_div] at hdiv

/-- Perturbation objective lower bound: if `lamStar` attains `dualFunc Q f0 f lamStar = f0_star`,
then `f0_star - ∑ i, lamStar i * f i xk ≤ f0 xk` for all `xk ∈ Q`. -/
theorem perturbation_obj_lower_bound {m : ℕ} {Q : Set E} {f0 : E → ℝ} {f : Fin m → E → ℝ}
    {lamStar : Fin m → ℝ} {f0_star : ℝ} {xk : E} (hxk : xk ∈ Q)
    (hbdd : BddBelow ((fun x ↦ lagrangian f0 f x lamStar) '' Q))
    (hopt : dualFunc Q f0 f lamStar = f0_star) :
    f0_star - ∑ i : Fin m, lamStar i * f i xk ≤ f0 xk := by
  have hle := dualFunc_le_lagrangian hxk hbdd
  rw [hopt, lagrangian_def] at hle; linarith

/-- Normalized maximum-violation perturbation lower bound: for `[NeZero m]`,
`lamStar ∈ nonnegOrthant m`, and `0 < M i`,
`f0_star - (∑ i, lamStar i * M i) * max_i (f i xk / M i) ≤ f0 xk`. -/
theorem perturbation_obj_lower_bound_max {m : ℕ} [NeZero m] {Q : Set E} {f0 : E → ℝ}
    {f : Fin m → E → ℝ} {lamStar M : Fin m → ℝ} {f0_star : ℝ} {xk : E} (hxk : xk ∈ Q)
    (hlam : lamStar ∈ nonnegOrthant m) (hM_pos : ∀ i : Fin m, 0 < M i)
    (hbdd : BddBelow ((fun x ↦ lagrangian f0 f x lamStar) '' Q))
    (hopt : dualFunc Q f0 f lamStar = f0_star) :
    f0_star - (∑ i : Fin m, lamStar i * M i) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ f i xk / M i) ≤ f0 xk := by
  let μ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ f i xk / M i)
  have hbase := perturbation_obj_lower_bound hxk hbdd hopt
  have hsum : ∑ i : Fin m, lamStar i * f i xk ≤ (∑ i : Fin m, lamStar i * M i) * μ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : f i xk ≤ M i * μ := ((div_le_iff₀ (hM_pos i)).mp
      (Finset.le_sup' (fun j : Fin m ↦ f j xk / M j) (Finset.mem_univ i))).trans_eq (mul_comm _ _)
    exact (mul_le_mul_of_nonneg_left hi (mem_nonnegOrthant_iff.mp hlam i)).trans_eq
      (mul_assoc (lamStar i) (M i) μ).symm
  linarith

/-- Dual multiplier bound from a point `xHat ∈ Q`: if `dualFunc Q f0 f lamStar = f0_star`, then
`∑ i, lamStar i * (-f i xHat) ≤ f0 xHat - f0_star`. -/
theorem slater_multiplier_bound {m : ℕ} {Q : Set E} {f0 : E → ℝ} {f : Fin m → E → ℝ}
    {lamStar : Fin m → ℝ} {f0_star : ℝ} {xHat : E} (hxHat : xHat ∈ Q)
    (hbdd : BddBelow ((fun x ↦ lagrangian f0 f x lamStar) '' Q))
    (hopt : dualFunc Q f0 f lamStar = f0_star) :
    ∑ i : Fin m, lamStar i * (-f i xHat) ≤ f0 xHat - f0_star := by
  have hle := dualFunc_le_lagrangian hxHat hbdd
  rw [hopt, lagrangian_def] at hle
  have hneg : ∑ i : Fin m, lamStar i * (-f i xHat) = -∑ i : Fin m, lamStar i * f i xHat := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- Weighted dual multiplier norm bound under Slater's strict feasibility condition
`∀ i, f i xHat < 0`. -/
theorem slater_weighted_norm_bound {m : ℕ} [NeZero m] {Q : Set E} {f0 : E → ℝ}
    {f : Fin m → E → ℝ} {lamStar M : Fin m → ℝ} {f0_star : ℝ} {xHat : E}
    (hxHat : xHat ∈ Q) (hslater : ∀ i : Fin m, f i xHat < 0)
    (hlam : lamStar ∈ nonnegOrthant m) (hM_nn : ∀ i : Fin m, 0 ≤ M i)
    (hbdd : BddBelow ((fun x ↦ lagrangian f0 f x lamStar) '' Q))
    (hopt : dualFunc Q f0 f lamStar = f0_star) :
    ∑ i : Fin m, lamStar i * M i ≤ (f0 xHat - f0_star) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ M i / (-f i xHat)) := by
  let S := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ M i / (-f i xHat))
  have hS_nn : 0 ≤ S := (div_nonneg (hM_nn 0) (neg_pos.mpr (hslater 0)).le).trans
    (Finset.le_sup' (fun i : Fin m ↦ M i / (-f i xHat)) (Finset.mem_univ 0))
  have hterm : ∑ i : Fin m, lamStar i * M i ≤ (∑ i : Fin m, lamStar i * (-f i xHat)) * S := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hMi : M i ≤ (-f i xHat) * S := ((div_le_iff₀ (neg_pos.mpr (hslater i))).mp
      (Finset.le_sup' (fun j : Fin m ↦ M j / (-f j xHat)) (Finset.mem_univ i))).trans_eq
        (mul_comm _ _)
    exact (mul_le_mul_of_nonneg_left hMi (mem_nonnegOrthant_iff.mp hlam i)).trans_eq
      (mul_assoc (lamStar i) (-f i xHat) S).symm
  exact hterm.trans (mul_le_mul_of_nonneg_right (slater_multiplier_bound hxHat hbdd hopt) hS_nn)

end BestActiveObj

/-! ### Primal-dual gap `(8.1)`, Theorem 6, and Slater rate `(8.6)` -/

section NormedDualAccuracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {Q : Set E} {d f0 : E → ℝ} {f : Fin m → E → ℝ}
  {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {D M0 : ℝ} {M : Fin m → ℝ}
  {τ : ℕ → ℝ} {x : ℕ → E} {idx : ℕ → Fin (m + 1)} {lam : ℕ → ℝ} {N : ℕ}

/-- Primal-dual gap bound `bestActiveObjVal f0 x idx τ N - dualFunc Q f0 f (approxDualMult ...) ≤
M0 * stepBoundSeq D τ (windowStart τ N)` for `IsMethodSGM3Traj`. -/
theorem methodSGM3_primal_dual_gap (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM3Traj Q d f df0 df (stepBoundSeq D τ) x idx lam) :
    bestActiveObjVal f0 x idx τ N - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      M0 * stepBoundSeq D τ (windowStart τ N) := by
  have hm := methodSGM3_main hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj
  have hlam : ∀ k ∈ activeObjSet idx τ N, 0 ≤ lam k := fun k hk ↦ by
    have hs := (isMethodSGM3Traj_iff.mp htraj k).2
    rw [(mem_activeObjSet_iff.mp hk).2.2] at hs; exact hs.2.1
  have havg := bestActiveObjVal_le_weighted_avg (f0 := f0) (x := x) hm.2.1 hlam
  linarith [hm.2.2.2]

/-- Primal-dual gap bound `bestActiveObjVal f0 x idx τ N - dualFunc Q f0 f (approxDualMult ...) ≤
M0 * stepBoundSeq D τ (windowStart τ N)` for `IsMethodSGM4Traj`. -/
theorem methodSGM4_primal_dual_gap {lamCon : ℕ → Fin m → ℝ}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM4Traj Q d f df0 df (stepBoundSeq D τ) x idx lamCon lam) :
    bestActiveObjVal f0 x idx τ N - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      M0 * stepBoundSeq D τ (windowStart τ N) := by
  have hm := methodSGM4_main hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj
  have hlam : ∀ k ∈ activeObjSet idx τ N, 0 ≤ lam k := fun k hk ↦ by
    have hs := (isMethodSGM4Traj_iff.mp htraj k).2.2
    rw [(mem_activeObjSet_iff.mp hk).2.2] at hs; exact hs.2.1
  have havg := bestActiveObjVal_le_weighted_avg (f0 := f0) (x := x) hm.2.1 hlam
  linarith [hm.2.2.2]

private lemma dual_rate_from_gap_and_feas {lamStar : Fin m → ℝ} {f0_star : ℝ}
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hx : ∀ k : ℕ, x k ∈ Q) (hne : (activeObjSet idx τ N).Nonempty)
    (hgap : bestActiveObjVal f0 x idx τ N - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      M0 * stepBoundSeq D τ (windowStart τ N))
    (hviol : ∀ k ∈ activeObjSet idx τ N, ∀ i : Fin m,
      f i (x k) ≤ M i * stepBoundSeq D τ (windowStart τ N))
    (hlamStar : lamStar ∈ nonnegOrthant m) (hopt : dualFunc Q f0 f lamStar = f0_star) :
    f0_star - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      (M0 + ∑ i : Fin m, lamStar i * M i) * stepBoundSeq D τ (windowStart τ N) := by
  obtain ⟨k0, hk0, hval_k0⟩ := exists_mem_activeObjSet_bestActiveObjVal_eq (f0 := f0) (x := x) hne
  have hbdd := bddBelow_lagrangian_of_subgrad_bregman (hx 0) hd_sc (hd_diff _ (hx 0))
    (fun y hy ↦ hD (x 0) (hx 0) y hy) (hsub0 _ (hx 0)) (fun i ↦ hsub i _ (hx 0)) hlamStar
  have hpert := perturbation_obj_lower_bound (hx k0) hbdd hopt
  have hsum_le : ∑ i : Fin m, lamStar i * f i (x k0) ≤
      (∑ i : Fin m, lamStar i * M i) * stepBoundSeq D τ (windowStart τ N) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hviol k0 hk0 i) (mem_nonnegOrthant_iff.mp hlamStar i)).trans_eq
        (mul_assoc (lamStar i) (M i) (stepBoundSeq D τ (windowStart τ N))).symm
  rw [hval_k0] at hpert
  have hrhs := add_mul M0 (∑ i : Fin m, lamStar i * M i) (stepBoundSeq D τ (windowStart τ N))
  linarith

/-- Dual objective convergence rate for `IsMethodSGM3Traj` given an optimal dual multiplier
`lamStar`. -/
theorem methodSGM3_dual_rate {lamStar : Fin m → ℝ} {f0_star : ℝ}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM3Traj Q d f df0 df (stepBoundSeq D τ) x idx lam)
    (hlamStar : lamStar ∈ nonnegOrthant m) (hopt : dualFunc Q f0 f lamStar = f0_star) :
    f0_star - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      (M0 + ∑ i : Fin m, lamStar i * M i) * stepBoundSeq D τ (windowStart τ N) := by
  have hm := methodSGM3_main hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj
  exact dual_rate_from_gap_and_feas hd_sc hd_diff hD hsub0 hsub
    (fun k ↦ (isMethodSGM3Traj_iff.mp htraj k).1) hm.1
    (methodSGM3_primal_dual_gap hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj)
    (fun k hk i ↦ (hm.2.2.1 k hk i).1) hlamStar hopt

/-- Dual objective convergence rate for `IsMethodSGM4Traj` given an optimal dual multiplier
`lamStar`. -/
theorem methodSGM4_dual_rate {lamStar : Fin m → ℝ} {f0_star : ℝ} {lamCon : ℕ → Fin m → ℝ}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM4Traj Q d f df0 df (stepBoundSeq D τ) x idx lamCon lam)
    (hlamStar : lamStar ∈ nonnegOrthant m) (hopt : dualFunc Q f0 f lamStar = f0_star) :
    f0_star - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      (M0 + ∑ i : Fin m, lamStar i * M i) * stepBoundSeq D τ (windowStart τ N) := by
  have hm := methodSGM4_main hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj
  exact dual_rate_from_gap_and_feas hd_sc hd_diff hD hsub0 hsub
    (fun k ↦ (isMethodSGM4Traj_iff.mp htraj k).1) hm.1
    (methodSGM4_primal_dual_gap hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj)
    (fun k hk i ↦ (hm.2.2.1 k hk i).2) hlamStar hopt

private lemma slater_rate_of_dual_rate [NeZero m] {lamStar : Fin m → ℝ} {f0_star : ℝ} {xHat : E}
    (hτ : IsSecondOrderDivergent τ) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i) (hx0 : x 0 ∈ Q)
    (hlamStar : lamStar ∈ nonnegOrthant m) (hopt : dualFunc Q f0 f lamStar = f0_star)
    (hxHat : xHat ∈ Q) (hslater : ∀ i : Fin m, f i xHat < 0)
    (hrate : f0_star - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      (M0 + ∑ i : Fin m, lamStar i * M i) * stepBoundSeq D τ (windowStart τ N)) :
    f0_star - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      (M0 + (f0 xHat - f0_star) *
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ M i / (-f i xHat))) *
        stepBoundSeq D τ (windowStart τ N) := by
  have hbdd := bddBelow_lagrangian_of_subgrad_bregman hx0 hd_sc (hd_diff _ hx0)
    (fun y hy ↦ hD (x 0) hx0 y hy) (hsub0 _ hx0) (fun i ↦ hsub i _ hx0) hlamStar
  have hM_nn : ∀ i : Fin m, 0 ≤ M i := fun i ↦ (norm_nonneg _).trans (hM i (x 0) hx0)
  have hsl := slater_weighted_norm_bound hxHat hslater hlamStar hM_nn hbdd hopt
  have hh_nn : 0 ≤ stepBoundSeq D τ (windowStart τ N) := by
    rw [stepBoundSeq_def]; exact mul_nonneg (Real.sqrt_nonneg _) (hτ.pos _).le
  exact hrate.trans (mul_le_mul_of_nonneg_right (by linarith) hh_nn)

/-- Dual objective convergence rate under Slater's condition for `IsMethodSGM3Traj`. -/
theorem methodSGM3_slater_dual_rate [NeZero m] {lamStar : Fin m → ℝ} {f0_star : ℝ} {xHat : E}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM3Traj Q d f df0 df (stepBoundSeq D τ) x idx lam)
    (hlamStar : lamStar ∈ nonnegOrthant m) (hopt : dualFunc Q f0 f lamStar = f0_star)
    (hxHat : xHat ∈ Q) (hslater : ∀ i : Fin m, f i xHat < 0) :
    f0_star - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      (M0 + (f0 xHat - f0_star) *
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ M i / (-f i xHat))) *
        stepBoundSeq D τ (windowStart τ N) :=
  slater_rate_of_dual_rate hτ hd_sc hd_diff hD hsub0 hsub hM
    (isMethodSGM3Traj_iff.mp htraj 0).1 hlamStar hopt hxHat hslater
    (methodSGM3_dual_rate hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj hlamStar hopt)

/-- Dual objective convergence rate under Slater's condition for `IsMethodSGM4Traj`. -/
theorem methodSGM4_slater_dual_rate [NeZero m] {lamStar : Fin m → ℝ} {f0_star : ℝ} {xHat : E}
    {lamCon : ℕ → Fin m → ℝ}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM4Traj Q d f df0 df (stepBoundSeq D τ) x idx lamCon lam)
    (hlamStar : lamStar ∈ nonnegOrthant m) (hopt : dualFunc Q f0 f lamStar = f0_star)
    (hxHat : xHat ∈ Q) (hslater : ∀ i : Fin m, f i xHat < 0) :
    f0_star - dualFunc Q f0 f (approxDualMult idx lam τ N) ≤
      (M0 + (f0 xHat - f0_star) *
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ M i / (-f i xHat))) *
        stepBoundSeq D τ (windowStart τ N) :=
  slater_rate_of_dual_rate hτ hd_sc hd_diff hD hsub0 hsub hM
    (isMethodSGM4Traj_iff.mp htraj 0).1 hlamStar hopt hxHat hslater
    (methodSGM4_dual_rate hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj hlamStar hopt)

end NormedDualAccuracy

/-! ### Example 4: zero duality gap without optimal dual multiplier -/

section Example4

/-- Closed unit disk `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` for the planar
zero-duality-gap counterexample without Slater's condition. -/
noncomputable def example4Domain : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- Definitional unfolding of `example4Domain`. -/
theorem example4Domain_def :
    example4Domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- Second-coordinate linear objective `x ↦ x.ofLp 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def example4Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x.ofLp 1

/-- Pointwise evaluation of `example4Obj`. -/
@[simp, grind =]
theorem example4Obj_def (x : EuclideanSpace ℝ (Fin 2)) : example4Obj x = x.ofLp 1 := by rfl

/-- Single affine constraint `(_, x) ↦ 1 - x.ofLp 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def example4Const : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ 1 - x.ofLp 0

/-- Pointwise evaluation of `example4Const`. -/
@[simp, grind =]
theorem example4Const_def (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    example4Const i x = 1 - x.ofLp 0 := by rfl

private lemma mem_example4Domain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ example4Domain ↔ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ 1 := by
  rw [example4Domain_def, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (by positivity), one_pow] at hsq
  · intro h
    exact (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one

/-- Planar constrained optimization counterexample without Slater's condition:
(i) unique feasible point `(1, 0)` with optimal primal value `0`,
(ii) closed-form dual objective `dualFunc ... ![lam] = lam - √(1 + lam ^ 2)`,
(iii) zero duality gap `sSup = 0`,
(iv) strict negativity `lam - √(1 + lam ^ 2) < 0` for all `lam ≥ 0` (no optimal dual solution),
(v) perturbed feasible witness `xEps` (`0 < ε ≤ 2`) with `‖xEps‖ ≤ 1`, `1 - xEps.ofLp 0 ≤ ε`, and
`example4Obj xEps = -√(ε * (2 - ε))`. -/
theorem example4_noSlater :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    feasibleSet example4Domain example4Const = {xStar} ∧
      sInf (example4Obj '' feasibleSet example4Domain example4Const) = 0 ∧
      (∀ lam : ℝ, 0 ≤ lam →
        dualFunc example4Domain example4Obj example4Const ![lam] =
          lam - Real.sqrt (1 + lam ^ 2)) ∧
      sSup ((fun lam : ℝ ↦ lam - Real.sqrt (1 + lam ^ 2)) '' Set.Ici (0 : ℝ)) = 0 ∧
      (∀ lam : ℝ, 0 ≤ lam → lam - Real.sqrt (1 + lam ^ 2) < 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
        let xEps : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![1 - ε, -Real.sqrt (ε * (2 - ε))]
        ‖xEps‖ ≤ 1 ∧ 1 - xEps.ofLp 0 ≤ ε ∧
          example4Obj xEps = -Real.sqrt (ε * (2 - ε)) := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hfeas_eq : feasibleSet example4Domain example4Const = {xStar} := by
    ext x
    rw [mem_feasibleSet_iff, Set.mem_singleton_iff, mem_example4Domain_iff]
    constructor
    · rintro ⟨hball, hf⟩
      have hf0 := hf 0; rw [example4Const_def] at hf0
      have hx0_ge : 1 ≤ x.ofLp 0 := by linarith
      have hx0_sq : 1 ≤ (x.ofLp 0) ^ 2 := by nlinarith
      have hx1_eq : x.ofLp 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hx0_eq : x.ofLp 0 = 1 := by nlinarith [sq_nonneg (x.ofLp 0 - 1)]
      ext i; fin_cases i
      · simpa [xStar] using hx0_eq
      · simpa [xStar] using hx1_eq
    · rintro rfl
      refine ⟨by simp [xStar], fun i ↦ ?_⟩; fin_cases i; simp [xStar]
  have hprim : sInf (example4Obj '' feasibleSet example4Domain example4Const) = 0 := by
    rw [hfeas_eq, Set.image_singleton, csInf_singleton]; simp [xStar]
  have hdual : ∀ lam : ℝ, 0 ≤ lam →
      dualFunc example4Domain example4Obj example4Const ![lam] =
        lam - Real.sqrt (1 + lam ^ 2) := fun lam _ ↦ by
    let r : ℝ := Real.sqrt (1 + lam ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
    let xLam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![lam / r, -1 / r]
    have hxLam_mem : xLam ∈ example4Domain := by
      rw [mem_example4Domain_iff]
      simp only [xLam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have : (lam / r) ^ 2 + (-1 / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr_pos.ne'), hr_sq]; ring
      exact this.le
    have hxLam_val : lagrangian example4Obj example4Const xLam ![lam] = lam - r := by
      simp only [lagrangian_def, Fin.sum_univ_one, Matrix.cons_val_zero, example4Obj_def,
        example4Const_def, xLam, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hne : r ≠ 0 := hr_pos.ne'
      field_simp; linear_combination hr_sq
    have hlow : ∀ x ∈ example4Domain,
        lam - r ≤ lagrangian example4Obj example4Const x ![lam] := fun x hx ↦ by
      have hball := (mem_example4Domain_iff x).mp hx
      simp only [lagrangian_def, Fin.sum_univ_one, Matrix.cons_val_zero, example4Obj_def,
        example4Const_def]
      have hcs : (lam * x.ofLp 0 - x.ofLp 1) ^ 2 ≤ r ^ 2 := by
        rw [hr_sq]; nlinarith [sq_nonneg (x.ofLp 0 + lam * x.ofLp 1)]
      have habs := (abs_le_of_sq_le_sq' hcs hr_pos.le).2
      linarith
    rw [dualFunc_def]
    exact le_antisymm
      (csInf_le ⟨lam - r, by rintro _ ⟨x, hx, rfl⟩; exact hlow x hx⟩ ⟨xLam, hxLam_mem, hxLam_val⟩)
      (le_csInf ⟨lam - r, xLam, hxLam_mem, hxLam_val⟩ fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hlow x hx)
  have hlt0 : ∀ lam : ℝ, 0 ≤ lam → lam - Real.sqrt (1 + lam ^ 2) < 0 := fun lam hlam ↦ by
    have hlt : lam < Real.sqrt (1 + lam ^ 2) := by
      calc
        lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam).symm
        _ < Real.sqrt (1 + lam ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg lam) (by linarith)
    linarith
  have hsup : sSup ((fun lam : ℝ ↦ lam - Real.sqrt (1 + lam ^ 2)) '' Set.Ici (0 : ℝ)) = 0 := by
    refine le_antisymm
      (csSup_le ⟨0 - Real.sqrt (1 + 0 ^ 2), 0, le_rfl, rfl⟩
        fun _ ⟨lam, hlam, hEq⟩ ↦ hEq ▸ (hlt0 lam hlam).le) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let lam : ℝ := 1 / ε
    have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
    have hbdd : BddAbove ((fun μ : ℝ ↦ μ - Real.sqrt (1 + μ ^ 2)) '' Set.Ici (0 : ℝ)) :=
      ⟨0, fun _ ⟨μ, hμ, hEq⟩ ↦ hEq ▸ (hlt0 μ hμ).le⟩
    have hmem_le := le_csSup hbdd ⟨lam, hlam_pos.le, rfl⟩
    have hconj : (lam - Real.sqrt (1 + lam ^ 2)) * (lam + Real.sqrt (1 + lam ^ 2)) = -1 := by
      have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + lam ^ 2); nlinarith
    have hden_gt : 1 / ε < lam + Real.sqrt (1 + lam ^ 2) := by
      have hr : 0 < Real.sqrt (1 + lam ^ 2) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [lam]; linarith
    have hgt_neg : -ε < lam - Real.sqrt (1 + lam ^ 2) := by
      have hsum_pos : 0 < lam + Real.sqrt (1 + lam ^ 2) := by linarith [div_pos zero_lt_one hε]
      have hm := mul_lt_mul_of_pos_left hden_gt hε
      rw [mul_one_div_cancel hε.ne'] at hm; nlinarith
    linarith
  refine ⟨hfeas_eq, hprim, hdual, hsup, hlt0, fun ε hε hε2 ↦ ?_⟩
  let xEps : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - ε, -Real.sqrt (ε * (2 - ε))]
  have hxEps_ball : xEps ∈ example4Domain := by
    rw [mem_example4Domain_iff]
    simp only [xEps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [neg_sq, Real.sq_sqrt (mul_nonneg hε.le (by linarith))]; nlinarith
  rw [example4Domain_def, Metric.mem_closedBall, dist_zero_right] at hxEps_ball
  refine ⟨hxEps_ball, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero]; linarith
  · simp

end Example4

/-! ### Joint non-vacuity witness for switching trajectories and Slater dual rates -/

section JointWitness

/-- Joint witness inhabiting all hypotheses of `methodSGM3_main`, `methodSGM4_main`,
`methodSGM3_dual_rate`, `methodSGM4_dual_rate`, `methodSGM3_slater_dual_rate`, and
`methodSGM4_slater_dual_rate` simultaneously on a 2-periodic infinite trajectory over
`Set.Icc (-1 : ℝ) 1` with `d z = (1 / 2) * ‖z‖ ^ 2`, `D = 9 / 4`, `τ = constTauSeq 48`,
`f0 z = z`, `f 0 z = -z`, `lamStar = ![1]`, and Slater point `1 / 2`. -/
theorem joint_methods_slater_witness :
    let Q : Set ℝ := Set.Icc (-1 : ℝ) 1
    let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let f0 : ℝ → ℝ := fun z ↦ z
    let f : Fin 1 → ℝ → ℝ := fun _ z ↦ -z
    let df0 : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let df : Fin 1 → ℝ → StrongDual ℝ ℝ := fun _ _ ↦ -ContinuousLinearMap.id ℝ ℝ
    let D : ℝ := 9 / 4
    let τ : ℕ → ℝ := constTauSeq 48
    let h0 : ℝ := stepBoundSeq D τ 0
    let x : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 0 else -h0
    let idx : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
    let lamCon : ℕ → Fin 1 → ℝ := fun _ _ ↦ h0
    let lam : ℕ → ℝ := fun _ ↦ h0
    let lamStar : Fin 1 → ℝ := ![1]
    IsSecondOrderDivergent τ ∧
      1 + divDelay τ 0 ≤ 49 ∧
      StrongConvexOn Q 1 d ∧
      (∀ z ∈ Q, DifferentiableAt ℝ d z) ∧
      (∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) ∧
      (feasibleSet Q f).Nonempty ∧
      (∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z) ∧
      (∀ i : Fin 1, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z) ∧
      (∀ z ∈ Q, ‖df0 z‖ ≤ (1 : ℝ)) ∧
      (∀ i : Fin 1, ∀ z ∈ Q, ‖df i z‖ ≤ (![1] : Fin 1 → ℝ) i) ∧
      IsMethodSGM3Traj Q d f df0 df (stepBoundSeq D τ) x idx lam ∧
      IsMethodSGM4Traj Q d f df0 df (stepBoundSeq D τ) x idx lamCon lam ∧
      lamStar ∈ nonnegOrthant 1 ∧
      dualFunc Q f0 f lamStar = 0 ∧
      (1 / 2 : ℝ) ∈ Q ∧
      (∀ i : Fin 1, f i (1 / 2 : ℝ) < 0) := by
  let Q : Set ℝ := Set.Icc (-1 : ℝ) 1
  let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let f0 : ℝ → ℝ := fun z ↦ z
  let f : Fin 1 → ℝ → ℝ := fun _ z ↦ -z
  let df0 : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let df : Fin 1 → ℝ → StrongDual ℝ ℝ := fun _ _ ↦ -ContinuousLinearMap.id ℝ ℝ
  let D : ℝ := 9 / 4
  let τ : ℕ → ℝ := constTauSeq 48
  let h0 : ℝ := stepBoundSeq D τ 0
  let x : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 0 else -h0
  let idx : ℕ → Fin 2 := fun k ↦ if k % 2 = 0 then 0 else 1
  let lamCon : ℕ → Fin 1 → ℝ := fun _ _ ↦ h0
  let lam : ℕ → ℝ := fun _ ↦ h0
  let lamStar : Fin 1 → ℝ := ![1]
  have hh_const : ∀ k : ℕ, stepBoundSeq D τ k = h0 := fun k ↦ by
    simp only [h0, stepBoundSeq_def, τ, constTauSeq_apply]
  have hh0_pos : 0 < h0 := by
    simp only [h0, stepBoundSeq_def, D, τ, constTauSeq_apply]; positivity
  have hh0_sq : h0 ^ 2 = 9 / 98 := by
    simp only [h0, stepBoundSeq_def, D, τ, constTauSeq_apply]
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hh0_lt : h0 < 1 / 2 := by
    nlinarith [sq_nonneg (h0 - 1 / 2), hh0_sq, hh0_pos]
  have hd_sc : StrongConvexOn Q 1 d := strongConvexOn_half_norm_sq (convex_Icc (-1 : ℝ) 1)
  have hd_has : ∀ z : ℝ, HasFDerivAt d (z • ContinuousLinearMap.id ℝ ℝ) z := fun z ↦ by
    have heq : d = (SelfAdjointPosDefOp.ofHilbert ℝ).quadProx := by ext u; simp [d]
    rw [heq]
    have hclm : (SelfAdjointPosDefOp.ofHilbert ℝ).equiv z = z • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [mul_comm]
    simpa only [hclm] using (SelfAdjointPosDefOp.ofHilbert ℝ).hasFDerivAt_quadProx z
  have hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z := fun z _ ↦ (hd_has z).differentiableAt
  have hd_fderiv : ∀ z : ℝ, fderiv ℝ d z = z • ContinuousLinearMap.id ℝ ℝ :=
    fun z ↦ (hd_has z).fderiv
  have hbreg_eq : ∀ y z : ℝ, nesterovBregman d y z = (1 / 2 : ℝ) * (y - z) ^ 2 := fun y z ↦ by
    simpa [d, Real.norm_eq_abs, sq_abs] using nesterovBregman_half_norm_sq y z
  have hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D := fun y hy z hz ↦ by
    rw [hbreg_eq]
    have hsub : |y - z| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
    have hsq : (y - z) ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg (y - z)) hsub 2; rw [sq_abs] at h; linarith
    dsimp only [D]; linarith
  have hprox_lin : ∀ (c xBar s : ℝ), |c| = 1 → xBar - c * s ∈ Q →
      (∃ z ∈ Q, IsMinOn (bregmanProxObj d (s • (c • ContinuousLinearMap.id ℝ ℝ)) 1 xBar) Q z) ∧
        dualStepPoint Q d (c • ContinuousLinearMap.id ℝ ℝ) xBar s = xBar - c * s ∧
        dualStepVal Q d (c • ContinuousLinearMap.id ℝ ℝ) xBar s = (1 / 2 : ℝ) * s ^ 2 := by
    intro c xBar s hc hmem
    have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
    have hmin : IsMinOn (bregmanProxObj d (s • (c • ContinuousLinearMap.id ℝ ℝ)) 1 xBar) Q
        (xBar - c * s) := fun z _ ↦ by
      change bregmanProxObj d (s • (c • ContinuousLinearMap.id ℝ ℝ)) 1 xBar (xBar - c * s) ≤
        bregmanProxObj d (s • (c • ContinuousLinearMap.id ℝ ℝ)) 1 xBar z
      simp only [bregmanProxObj_def, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        one_mul, ← nesterovBregman_eq_bregmanDivergence, hbreg_eq]
      nlinarith [sq_nonneg (z - (xBar - c * s)), hc2]
    have hpt := dualStepPoint_eq_of_isMinOn hd_sc hmem hmin
    refine ⟨⟨xBar - c * s, hmem, hmin⟩, hpt, ?_⟩
    rw [dualStepVal_def, hpt, hbreg_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℝ) * s ^ 2 * hc2
  have hclm_pos : ContinuousLinearMap.id ℝ ℝ = (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [one_smul]
  have hclm_neg : -ContinuousLinearMap.id ℝ ℝ = (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [neg_one_smul]
  have hkkt_neg : ∀ (xBar : ℝ), xBar ≤ 0 →
      IsSingleConstKKT Q d (f 0) (df 0 xBar) xBar 0 (-xBar) := fun xBar hxBar ↦
    isSingleConstKKT_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by simp [f, df], by linarith,
      by simp [f, df], fun z _ ↦ by simp [df, hd_fderiv]⟩
  have hproj0 : singleConstProj Q d (f 0) (df 0 0) 0 = 0 :=
    (eq_singleConstProj_of_isSingleConstKKT hd_sc (hd_diff 0 ⟨by norm_num, by norm_num⟩)
      (hkkt_neg 0 le_rfl)).symm
  have hproj_neg : singleConstProj Q d (f 0) (df 0 (-h0)) (-h0) = 0 :=
    (eq_singleConstProj_of_isSingleConstKKT hd_sc (hd_diff 0 ⟨by norm_num, by norm_num⟩)
      (hkkt_neg (-h0) (by linarith))).symm
  have hx_mem : ∀ k : ℕ, x k ∈ Q := fun k ↦ by
    dsimp only [x]; split_ifs
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by linarith, by linarith⟩
  have hstep_pos := hprox_lin 1 0 h0 (by norm_num) ⟨by linarith, by linarith⟩
  rw [← hclm_pos, one_mul, zero_sub] at hstep_pos
  have hstep_neg : ∀ xBar : ℝ, xBar + h0 ∈ Q →
      (∃ z ∈ Q, IsMinOn (bregmanProxObj d (h0 • (-ContinuousLinearMap.id ℝ ℝ)) 1 xBar) Q z) ∧
        dualStepPoint Q d (-ContinuousLinearMap.id ℝ ℝ) xBar h0 = xBar + h0 ∧
        dualStepVal Q d (-ContinuousLinearMap.id ℝ ℝ) xBar h0 = (1 / 2 : ℝ) * h0 ^ 2 := by
    intro xBar hmem
    dsimp only [Q] at hmem
    have h := hprox_lin (-1) xBar h0 (by norm_num)
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [← hclm_neg] at h
    simpa only [neg_one_mul, sub_neg_eq_add] using h
  have hsgm3 : IsMethodSGM3Traj Q d f df0 df (stepBoundSeq D τ) x idx lam :=
    isMethodSGM3Traj_iff.mpr fun k ↦ ⟨hx_mem k, by
      by_cases hev : k % 2 = 0
      · have hidx : idx k = 0 := by simp [idx, hev]
        have hxk : x k = 0 := by simp [x, hev]
        have hxk1 : x (k + 1) = -h0 := by simp [x, show (k + 1) % 2 ≠ 0 by omega]
        rw [hidx, Fin.cases_zero, hxk, hh_const]
        refine ⟨fun i ↦ ?_, hh0_pos.le, hstep_pos.1, hstep_pos.2.2, by rw [hxk1, hstep_pos.2.1]⟩
        fin_cases i
        refine ⟨⟨by rw [hproj0]; exact ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
        · rw [mem_linHalfspace_iff, hproj0]; simp [f, df]
        · rw [hproj0, nesterovBregman_self]; positivity
      · have hidx : idx k = Fin.succ 0 := by simp [idx, hev]
        have hxk : x k = -h0 := by simp [x, hev]
        have hxk1 : x (k + 1) = 0 := by simp [x, show (k + 1) % 2 = 0 by omega]
        rw [hidx, Fin.cases_succ, hxk, hh_const]
        refine ⟨?_, ?_, by rw [hxk1, hproj_neg]⟩
        · rw [hproj_neg, hbreg_eq]; linarith [show (-h0 - 0) ^ 2 = h0 ^ 2 by ring]
        · rw [hproj_neg]; simpa [lam] using hkkt_neg (-h0) (by linarith)⟩
  have hsgm4 : IsMethodSGM4Traj Q d f df0 df (stepBoundSeq D τ) x idx lamCon lam :=
    isMethodSGM4Traj_iff.mpr fun k ↦ ⟨hx_mem k, fun i ↦ by
      fin_cases i; rw [hh_const]
      have hmem : x k + h0 ∈ Q := by
        dsimp only [x]; split_ifs
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by norm_num, by norm_num⟩
      exact ⟨hh0_pos.le, (hstep_neg (x k) hmem).1, (hstep_neg (x k) hmem).2.2⟩, by
      by_cases hev : k % 2 = 0
      · have hidx : idx k = 0 := by simp [idx, hev]
        have hxk : x k = 0 := by simp [x, hev]
        have hxk1 : x (k + 1) = -h0 := by simp [x, show (k + 1) % 2 ≠ 0 by omega]
        rw [hidx, Fin.cases_zero, hxk, hh_const]
        refine ⟨fun i ↦ ?_, hh0_pos.le, hstep_pos.1, hstep_pos.2.2, by rw [hxk1, hstep_pos.2.1]⟩
        fin_cases i; simp only [lamCon, f, neg_zero, mul_zero]; positivity
      · have hidx : idx k = Fin.succ 0 := by simp [idx, hev]
        have hxk : x k = -h0 := by simp [x, hev]
        have hxk1 : x (k + 1) = 0 := by simp [x, show (k + 1) % 2 = 0 by omega]
        rw [hidx, Fin.cases_succ, hxk, hh_const]
        have hsn := hstep_neg (-h0) ⟨by norm_num, by norm_num⟩
        refine ⟨?_, rfl, by rw [hxk1, hsn.2.1]; ring⟩
        simp only [lamCon, f, neg_neg]; linarith [sq h0]⟩
  have hdual0 : dualFunc Q f0 f lamStar = 0 := by
    have hconst : ∀ z : ℝ, lagrangian f0 f z lamStar = 0 := fun z ↦ by
      simp [lagrangian_def, f0, f, lamStar]
    have himg : (fun z ↦ lagrangian f0 f z lamStar) '' Q = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff, hconst]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨by norm_num, by norm_num⟩, h.symm⟩⟩
    rw [dualFunc_def, himg, csInf_singleton]
  refine ⟨isSecondOrderDivergent_constTauSeq 48, by simp, hd_sc, hd_diff, hD,
    ⟨0, mem_feasibleSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
      fun i ↦ by fin_cases i; norm_num⟩⟩,
    fun z _ ↦ isSubgradOn_iff.mpr fun y _ ↦ by
      simp only [ContinuousLinearMap.id_apply]; linarith,
    fun i z _ ↦ isSubgradOn_iff.mpr fun y _ ↦ by
      simp only [neg_apply, ContinuousLinearMap.id_apply]; linarith,
    fun _ _ ↦ ContinuousLinearMap.norm_id_le,
    fun i _ _ ↦ by
      fin_cases i
      change ‖-ContinuousLinearMap.id ℝ ℝ‖ ≤ 1
      rw [norm_neg]
      exact ContinuousLinearMap.norm_id_le,
    hsgm3, hsgm4,
    mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i; simp,
    hdual0, ⟨by norm_num, by norm_num⟩,
    fun i ↦ by fin_cases i; norm_num⟩

end JointWitness

end DualAccuracy

end Papers.arxiv_2311_13838
