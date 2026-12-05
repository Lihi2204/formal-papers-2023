module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Wei Jiang,
   Muwahida Liaquat, Alireza Aghasi, Houman Zarrabi, "Discretized Distributed Optimization over
   Dynamic Digraphs", arXiv:2311.07939, https://arxiv.org/abs/2311.07939. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_07939.Defs
public import Papers.arxiv_2311_07939.LaplacianSpectrum
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import Mathlib.Analysis.Convex.Strict

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Discrete-Time Gradient-Tracking Dynamics, Link Removal, and D-SVM Objectives

Formalizes the discrete-time gradient-tracking invariants, fixed-point characterization,
quadratic-cost matrix equivalence, link-removal weight-balance vs. bi-stochasticity example, and
smoothed logarithmic hinge loss convexity for Distributed Support Vector Machines (D-SVM) from
Doostmohammadian, Jiang, Liaquat, Aghasi, and Zarrabi, *Discretized Distributed Optimization over
Dynamic Digraphs* (`arXiv:2311.07939`).

## Main declarations

* `Papers.«arxiv-2311.07939».sum_dtGradientTrackingIter_y_sub_grad`,
  `Papers.«arxiv-2311.07939».sum_grad_eq_zero_of_dt_tendsto_of_exact_init`: discrete-time
  gradient-tracking conservation invariant and repaired equilibrium optimality.
* `Papers.«arxiv-2311.07939».dtGradientTrackingStep_eq_self_iff`,
  `Papers.«arxiv-2311.07939».dtGradientTrackingStepScaled_quadratic_eq_eulerSystemMatrix`,
  `Papers.«arxiv-2311.07939».dtGradientTrackingStep_quadratic_eq_eulerSystemMatrix`: fixed-point
  characterization and exact linear-algebraic bridge between the node-level discrete updates and
  `eulerSystemMatrix`.
* `Papers.«arxiv-2311.07939».zero_y_init_misses_optimizer_dt_counterexample`: counterexample showing
  that initializing `y(0) = 0` in the discrete-time algorithm prevents convergence to the optimizer
  whenever `∑ i, ∇ f_i(x_i(0)) ≠ 0`.
* `Papers.«arxiv-2311.07939».fiveNodeBeforeRemoval`,
  `Papers.«arxiv-2311.07939».fiveNodeAfterRemoval`,
  `Papers.«arxiv-2311.07939».fiveNodeLinkRemoval_properties`: `5`-node symmetric network
  demonstrating preservation of weight-balance and strong connectivity alongside loss of
  bi-stochasticity after link removal.
* `Papers.«arxiv-2311.07939».convexOn_dsvmLocalLoss`,
  `Papers.«arxiv-2311.07939».strictConvexOn_dsvmLocalLoss`: convexity and strict convexity of the
  smoothed D-SVM local loss `dsvmLocalLoss`.

## Source correspondence

* `main_dsvm2.tex` (`arXiv:2311.07939`):
  * Section IV.A Eqs. (25)–(27) (`\label{eq_xydot_d}`, `\label{eq_xdot_d}`, `\label{eq_ydot_d}`)
    & Algorithm 1 (`\label{alg_1}`): `sum_dtGradientTrackingIter_y_sub_grad`,
    `sum_grad_eq_zero_of_dt_tendsto_of_exact_init`, `dtGradientTrackingStep_eq_self_iff`,
    `dtGradientTrackingStepScaled_quadratic_eq_eulerSystemMatrix`,
    `dtGradientTrackingStep_quadratic_eq_eulerSystemMatrix`,
    `zero_y_init_misses_optimizer_dt_counterexample`.
  * Section IV.B Remark 3 & Fig. 2 (`\label{fig_remov}`): `fiveNodeBeforeRemoval`,
    `fiveNodeAfterRemoval`, `fiveNodeLinkRemoval_properties`.
  * Section V Eq. (36) (`\label{eq_svm_smooth}`): `convexOn_dsvmLocalLoss`,
    `strictConvexOn_dsvmLocalLoss`.
-/

@[expose] public section

open Matrix Filter Topology
open scoped Kronecker Matrix

namespace Papers.arxiv_2311_07939

/-! ### Discrete-Time Gradient-Tracking Conservation Laws and Fixed Points -/

section DiscreteTimeDynamics

variable {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]

/-- Exact discrete-time gradient-tracking conservation law: under weight-balanced `A k`,
`∑ i, y_i(k) - ∑ i, g_i(x_i(k)) = ∑ i, y_i(0) - ∑ i, g_i(x_i(0))` for every `k : ℕ`. -/
theorem sum_dtGradientTrackingIter_y_sub_grad {W A : ℕ → Matrix V V ℝ} {η α : ℝ} {g : V → E → E}
    (hbalA : ∀ k, (A k).IsWeightBalanced) (x₀ y₀ : V → E) (k : ℕ) :
    let st := dtGradientTrackingIter W A η α g x₀ y₀ k
    (∑ i, st.2 i) - (∑ i, g i (st.1 i)) = (∑ i, y₀ i) - (∑ i, g i (x₀ i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    set x := (dtGradientTrackingIter W A η α g x₀ y₀ k).1
    set y := (dtGradientTrackingIter W A η α g x₀ y₀ k).2
    set x' := (dtGradientTrackingStep (W k) (A k) η α g (x, y)).1
    have hbal_zero : ∑ i, ∑ j, A k i j • (y i - y j) = 0 := by
      have hsplit : ∑ i, ∑ j, A k i j • (y i - y j) =
          (∑ i, (A k).outWeight i • y i) - ∑ j, (A k).inWeight j • y j := by
        simp only [smul_sub, Finset.sum_sub_distrib, Matrix.outWeight_def, Matrix.inWeight_def,
          Finset.sum_smul]
        congr 1; exact Finset.sum_comm
      rw [hsplit]
      have heq : (∑ i, (A k).outWeight i • y i) = ∑ i, (A k).inWeight i • y i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hbalA k i]
      rw [heq, sub_self]
    have hsum_y' : ∑ i, (dtGradientTrackingStep (W k) (A k) η α g (x, y)).2 i =
        (∑ i, y i) + (∑ i, g i (x' i)) - (∑ i, g i (x i)) := by
      have hy'_eq : ∀ i, (dtGradientTrackingStep (W k) (A k) η α g (x, y)).2 i =
          (y i - η • ∑ j, A k i j • (y i - y j)) + (g i (x' i) - g i (x i)) := fun _ ↦ rfl
      simp_rw [hy'_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hbal_zero, smul_zero, sub_zero]
      abel
    rw [dtGradientTrackingIter_succ, hsum_y']
    have hsub : (∑ i, y i) + (∑ i, g i (x' i)) - (∑ i, g i (x i)) - (∑ i, g i (x' i)) =
        (∑ i, y i) - (∑ i, g i (x i)) := by abel
    exact hsub.trans ih

private lemma tendsto_nat_finset_sum_aux {ι F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset ι) {f : ι → ℕ → F} {a : ι → F} {Fl : Filter ℕ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Fl (nhds (a i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Fl (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Repaired discrete-time equilibrium optimality: if `(x_k, y_k)` generated over weight-balanced
`A k` is initialized with `∑ i, y₀ i = ∑ i, g i (x₀ i)` and converges to a consensus-zero limit
`(xbar, 0)` with continuous gradients `g i`, then `∑ i, g i xbar = 0`. -/
theorem sum_grad_eq_zero_of_dt_tendsto_of_exact_init
    [TopologicalSpace E] [ContinuousAdd E] [T2Space E]
    {W A : ℕ → Matrix V V ℝ} {η α : ℝ}
    {g : V → E → E} {x₀ y₀ : V → E} {xbar : E}
    (hbalA : ∀ k, (A k).IsWeightBalanced)
    (hinit : ∑ i, y₀ i = ∑ i, g i (x₀ i))
    (hg_cont : ∀ i, ContinuousAt (g i) xbar)
    (hx_lim : ∀ i, Filter.Tendsto
      (fun k ↦ (dtGradientTrackingIter W A η α g x₀ y₀ k).1 i) Filter.atTop (nhds xbar))
    (hy_lim : ∀ i, Filter.Tendsto
      (fun k ↦ (dtGradientTrackingIter W A η α g x₀ y₀ k).2 i) Filter.atTop (nhds 0)) :
    ∑ i, g i xbar = 0 := by
  have hinv : ∀ k, ∑ i, (dtGradientTrackingIter W A η α g x₀ y₀ k).2 i =
      ∑ i, g i ((dtGradientTrackingIter W A η α g x₀ y₀ k).1 i) := fun k ↦ by
    have h := sum_dtGradientTrackingIter_y_sub_grad (W := W) (A := A) (η := η) (α := α)
      (g := g) hbalA x₀ y₀ k
    dsimp only at h
    rw [hinit, sub_self, sub_eq_zero] at h
    exact h
  have hlim_y : Filter.Tendsto
      (fun k ↦ ∑ i, (dtGradientTrackingIter W A η α g x₀ y₀ k).2 i) Filter.atTop (nhds 0) := by
    simpa using tendsto_nat_finset_sum_aux Finset.univ fun i _ ↦ hy_lim i
  have hlim_g : Filter.Tendsto
      (fun k ↦ ∑ i, g i ((dtGradientTrackingIter W A η α g x₀ y₀ k).1 i))
      Filter.atTop (nhds (∑ i, g i xbar)) :=
    tendsto_nat_finset_sum_aux Finset.univ fun i _ ↦ (hg_cont i).tendsto.comp (hx_lim i)
  have hlim_g' : Filter.Tendsto
      (fun k ↦ ∑ i, g i ((dtGradientTrackingIter W A η α g x₀ y₀ k).1 i))
      Filter.atTop (nhds 0) := by
    simpa only [hinv] using hlim_y
  exact tendsto_nhds_unique hlim_g hlim_g'

/-- Exact fixed-point characterization of `dtGradientTrackingStep`: for strongly connected
nonnegative `W, A` with `W` weight-balanced and `η ≠ 0`, `α ≠ 0`, `(x, y)` is a fixed point of
`dtGradientTrackingStep W A η α g` if and only if `x` is a consensus state and `y = 0`. -/
theorem dtGradientTrackingStep_eq_self_iff [Nonempty V]
    {W A : Matrix V V ℝ} (hW_nn : W.IsNonnegWeightMatrix) (hW_bal : W.IsWeightBalanced)
    (hW_conn : W.IsStronglyConnected) (hA_nn : A.IsNonnegWeightMatrix)
    (hA_conn : A.IsStronglyConnected) {η α : ℝ} (hη : η ≠ 0) (hα : α ≠ 0)
    (g : V → ℝ → ℝ) (x y : V → ℝ) :
    dtGradientTrackingStep W A η α g (x, y) = (x, y) ↔ IsConsensusState x ∧ y = 0 := by
  classical
  constructor
  · intro hfix
    have hx' : (dtGradientTrackingStep W A η α g (x, y)).1 = x := congrArg Prod.fst hfix
    have hy' : (dtGradientTrackingStep W A η α g (x, y)).2 = y := congrArg Prod.snd hfix
    have hAy : A.outLaplacian *ᵥ y = 0 := by
      ext i
      have hi := congrFun hy' i
      rw [dtGradientTrackingStep_def] at hi
      dsimp only at hi
      simp only [smul_eq_mul] at hi
      have hxi : x i - η * ∑ j, W i j * (x i - x j) - α * y i = x i := by
        simpa [dtGradientTrackingStep_def, smul_eq_mul] using congrFun hx' i
      rw [hxi, sub_self, add_zero] at hi
      have hsub0 : η * ∑ j, A i j * (y i - y j) = 0 := by linarith
      have hsum0 : ∑ j, A i j * (y i - y j) = 0 := (mul_eq_zero.mp hsub0).resolve_left hη
      rw [Matrix.outLaplacian_mulVec_apply, Pi.zero_apply]
      exact hsum0
    obtain ⟨c, hc⟩ := Matrix.eq_const_of_outLaplacian_mulVec_eq_zero hA_nn hA_conn hAy
    have hbal_zero : ∑ i, ∑ j, W i j * (x i - x j) = 0 := by
      have hsplit : ∑ i, ∑ j, W i j * (x i - x j) =
          (∑ i, W.outWeight i * x i) - ∑ j, W.inWeight j * x j := by
        simp only [mul_sub, Finset.sum_sub_distrib, Matrix.outWeight_def, Matrix.inWeight_def,
          Finset.sum_mul]
        congr 1; exact Finset.sum_comm
      rw [hsplit]
      have heq : (∑ i, W.outWeight i * x i) = ∑ i, W.inWeight i * x i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hW_bal i]
      rw [heq, sub_self]
    have hsum_x : ∑ i, (x i - η * ∑ j, W i j * (x i - x j) - α * y i) = ∑ i, x i := by
      have h := congrArg (fun v : V → ℝ ↦ ∑ i, v i) hx'
      simpa [dtGradientTrackingStep_def, smul_eq_mul] using h
    have hy_sum0 : ∑ i, y i = 0 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hbal_zero, mul_zero, sub_zero] at hsum_x
      have h0 : α * ∑ i, y i = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hα
    have hc0 : c = 0 := by
      have hsum_c : (Fintype.card V : ℝ) * c = 0 := by
        simpa [hc, Finset.sum_const, nsmul_eq_mul] using hy_sum0
      exact (mul_eq_zero.mp hsum_c).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hy0 : y = 0 := funext fun i ↦ by rw [congrFun hc i, hc0, Pi.zero_apply]
    refine ⟨fun i j ↦ ?_, hy0⟩
    have hWx : W.outLaplacian *ᵥ x = 0 := by
      ext i
      have hi := congrFun hx' i
      rw [dtGradientTrackingStep_def] at hi
      dsimp only at hi
      rw [hy0, Pi.zero_apply, smul_zero, sub_zero] at hi
      simp only [smul_eq_mul] at hi
      have hsub0 : η * ∑ j, W i j * (x i - x j) = 0 := by linarith
      rw [Matrix.outLaplacian_mulVec_apply, Pi.zero_apply]
      exact (mul_eq_zero.mp hsub0).resolve_left hη
    exact (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW_nn hW_conn).mp hWx i j
  · rintro ⟨hx_cons, rfl⟩
    rw [dtGradientTrackingStep_def]
    ext i
    · have h0 : ∑ j, W i j * (x i - x j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hx_cons i j, sub_self, mul_zero]
      simp [h0]
    · have h0 : ∑ j, W i j * (x i - x j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hx_cons i j, sub_self, mul_zero]
      simp [h0]

/-- Exact linear-algebraic equivalence between the `η`-scaled discrete step
`dtGradientTrackingStepScaled` on quadratic gradients `g_i(x_i) = H_i *ᵥ x_i` and matrix-vector
multiplication by `eulerSystemMatrix W A H η α = 1 + η • systemMatrix W A H α`. -/
theorem dtGradientTrackingStepScaled_quadratic_eq_eulerSystemMatrix
    {M : Type*} [DecidableEq V] [Fintype M] [DecidableEq M]
    (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) (η α : ℝ) (x y : V → M → ℝ) :
    let st := dtGradientTrackingStepScaled W A η α (fun i v ↦ H i *ᵥ v) (x, y)
    Sum.elim (fun p : V × M ↦ st.1 p.1 p.2) (fun p : V × M ↦ st.2 p.1 p.2) =
      eulerSystemMatrix W A H η α *ᵥ
        Sum.elim (fun p : V × M ↦ x p.1 p.2) (fun p : V × M ↦ y p.1 p.2) := by
  dsimp only
  have hL : ∀ (L : Matrix V V ℝ) (z : V → M → ℝ) (i : V) (k : M),
      ((negOutLaplacian L ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ
        fun p : V × M ↦ z p.1 p.2) (i, k) = -∑ j, L i j * (z i k - z j k) := by
    intro L z i k
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hcollapse : ∀ j : V,
        (∑ b : M, negOutLaplacian L i j * (if k = b then (1 : ℝ) else 0) * z j b) =
          negOutLaplacian L i j * z j k := fun j ↦ by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hcollapse]
    change (negOutLaplacian L *ᵥ fun j ↦ z j k) i = -∑ j, L i j * (z i k - z j k)
    exact negOutLaplacian_mulVec_apply L (fun j ↦ z j k) i
  have hH_mul : ∀ (z : V → M → ℝ) (i : V) (k : M),
      (hessianBlockDiag H *ᵥ fun p : V × M ↦ z p.1 p.2) (i, k) = (H i *ᵥ z i) k := by
    intro z i k
    simp only [Matrix.mulVec, dotProduct, hessianBlockDiag_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  ext (⟨i, k⟩ | ⟨i, k⟩)
  · simp only [dtGradientTrackingStepScaled_def, dtGradientTrackingStep_def, Sum.elim_inl,
      eulerSystemMatrix_def, systemMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.neg_mulVec, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_apply, hL W x i k]
    ring
  · have htop_eq : ∀ j : V,
        (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).1 j =
          fun m : M ↦ x j m + η * (((negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ
            fun p : V × M ↦ x p.1 p.2) (j, m)) - (η * α) * y j m := fun j ↦ by
      ext m
      simp only [dtGradientTrackingStepScaled_def, dtGradientTrackingStep_def, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hL W x j m]
      ring
    have hdiff_H :
        (H i *ᵥ (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).1 i -
          H i *ᵥ x i) k =
          η * (H i *ᵥ fun m : M ↦ ((negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ
            fun p : V × M ↦ x p.1 p.2) (i, m)) k -
          (η * α) * (H i *ᵥ y i) k := by
      have hvec : H i *ᵥ (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).1 i -
          H i *ᵥ x i =
          η • (H i *ᵥ fun m : M ↦ ((negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ
            fun p : V × M ↦ x p.1 p.2) (i, m)) -
          (η * α) • (H i *ᵥ y i) := by
        rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        congr 1
        ext m
        rw [htop_eq i]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hvec k
    have h1 := hH_mul (fun j m ↦ ((negOutLaplacian W ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ
      fun p : V × M ↦ x p.1 p.2) (j, m)) i k
    have h2 := hH_mul y i k
    have h2nd : (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).2 i k =
        y i k + η * (((negOutLaplacian A ⊗ₖ (1 : Matrix M M ℝ)) *ᵥ
          fun p : V × M ↦ y p.1 p.2) (i, k)) +
        (H i *ᵥ (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).1 i -
          H i *ᵥ x i) k := by
      have hraw : (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).2 i k =
          y i k - η * (∑ j, A i j * (y i k - y j k)) +
          (H i *ᵥ (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).1 i -
            H i *ᵥ x i) k := by
        change (y i - η • (∑ j, A i j • (y i - y j)) +
          (H i *ᵥ (dtGradientTrackingStepScaled W A η α (fun u v ↦ H u *ᵥ v) (x, y)).1 i -
            H i *ᵥ x i)) k = _
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [hraw, hL A y i k]
      ring
    simp only [Sum.elim_inr]
    rw [h2nd, hdiff_H]
    simp only [eulerSystemMatrix_def, systemMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, h1, h2]
    ring

/-- The unscaled discrete step `dtGradientTrackingStep W A η α` on quadratic gradients equals
`eulerSystemMatrix W A H η (α / η)` whenever `η ≠ 0`. -/
theorem dtGradientTrackingStep_quadratic_eq_eulerSystemMatrix
    {M : Type*} [DecidableEq V] [Fintype M] [DecidableEq M]
    (W A : Matrix V V ℝ) (H : V → Matrix M M ℝ) {η : ℝ} (hη : η ≠ 0) (α : ℝ)
    (x y : V → M → ℝ) :
    let st := dtGradientTrackingStep W A η α (fun i v ↦ H i *ᵥ v) (x, y)
    Sum.elim (fun p : V × M ↦ st.1 p.1 p.2) (fun p : V × M ↦ st.2 p.1 p.2) =
      eulerSystemMatrix W A H η (α / η) *ᵥ
        Sum.elim (fun p : V × M ↦ x p.1 p.2) (fun p : V × M ↦ y p.1 p.2) := by
  have hmul : η * (α / η) = α := mul_div_cancel₀ α hη
  have hstep : dtGradientTrackingStep W A η α (fun i v ↦ H i *ᵥ v) (x, y) =
      dtGradientTrackingStepScaled W A η (α / η) (fun i v ↦ H i *ᵥ v) (x, y) := by
    rw [dtGradientTrackingStepScaled_def, hmul]
  dsimp only
  rw [hstep]
  exact dtGradientTrackingStepScaled_quadratic_eq_eulerSystemMatrix W A H η (α / η) x y

/-- Counterexample to `y(0) = 0` initialization in the discrete-time algorithm: for `n = 2`,
admissible symmetric graph `W` with edge weight `1/2`, `f_i(x) = x^2 / 2` (minimizer `x* = 0`),
and initialization `x(0) = (9, 11)`, `y(0) = (0, 0)`, every iterate satisfies
`∑_i (x_i(k) - y_i(k)) = 20`, so any consensus-zero limit must equal `10 ≠ 0`. -/
theorem zero_y_init_misses_optimizer_dt_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
    let g : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let x₀ : Fin 2 → ℝ := ![9, 11]
    let y₀ : Fin 2 → ℝ := ![0, 0]
    IsAdmissibleWeightMatrix W ∧
      (∀ (η α : ℝ) (k : ℕ),
        let st := dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k
        (∑ i, st.1 i) - (∑ i, st.2 i) = 20) ∧
      (∀ (η α : ℝ) (xbar : ℝ),
        (∀ i, Filter.Tendsto (fun k ↦ (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W)
          η α g x₀ y₀ k).1 i) Filter.atTop (nhds xbar)) →
        (∀ i, Filter.Tendsto (fun k ↦ (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W)
          η α g x₀ y₀ k).2 i) Filter.atTop (nhds 0)) →
        xbar = 10) := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
  set g : Fin 2 → ℝ → ℝ := fun _ x ↦ x
  set x₀ : Fin 2 → ℝ := ![9, 11]
  set y₀ : Fin 2 → ℝ := ![0, 0]
  have hW_adm : IsAdmissibleWeightMatrix W := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [W]
    · intro i; fin_cases i <;> simp [W]
    · intro i; rw [Matrix.outWeight_def, Fin.sum_univ_two]; fin_cases i <;> simp [W] <;> norm_num
    · intro i; rw [Matrix.outWeight_def, Matrix.inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> simp [W]
    · intro i j
      have h01 : W.supportDigraph.Adj 0 1 := by simp [W]
      have h10 : W.supportDigraph.Adj 1 0 := by simp [W]
      fin_cases i <;> fin_cases j
      exacts [.refl, .single h01, .single h10, .refl]
  have hinv : ∀ (η α : ℝ) (k : ℕ),
      let st := dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k
      (∑ i, st.1 i) - (∑ i, st.2 i) = 20 := by
    intro η α k
    have h := sum_dtGradientTrackingIter_y_sub_grad (W := fun _ ↦ W) (A := fun _ ↦ W)
      (η := η) (α := α) (g := g) (fun _ ↦ hW_adm.balanced) x₀ y₀ k
    dsimp only [g, x₀, y₀] at h ⊢
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
    norm_num at h
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    linarith
  refine ⟨hW_adm, hinv, fun η α xbar hx hy ↦ ?_⟩
  have hlim_diff : Filter.Tendsto (fun k ↦
      (∑ i, (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k).1 i) -
      (∑ i, (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k).2 i))
      Filter.atTop (nhds (2 * xbar)) := by
    have h1 : Filter.Tendsto (fun k ↦
        ∑ i, (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k).1 i)
        Filter.atTop (nhds (2 * xbar)) := by
      have hs := tendsto_nat_finset_sum_aux Finset.univ fun i _ ↦ hx i
      simpa [Fin.sum_univ_two, two_mul] using hs
    have h2 : Filter.Tendsto (fun k ↦
        ∑ i, (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k).2 i)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_nat_finset_sum_aux Finset.univ fun i _ ↦ hy i
    simpa using h1.sub h2
  have hlim_const : Filter.Tendsto (fun k ↦
      (∑ i, (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k).1 i) -
      (∑ i, (dtGradientTrackingIter (fun _ ↦ W) (fun _ ↦ W) η α g x₀ y₀ k).2 i))
      Filter.atTop (nhds (20 : ℝ)) := by
    simpa only [hinv η α] using tendsto_const_nhds (x := (20 : ℝ))
  have heq : 2 * xbar = 20 := tendsto_nhds_unique hlim_diff hlim_const
  linarith

end DiscreteTimeDynamics

/-! ### Link Removal Example and Smoothed D-SVM Objective -/

section LinkRemovalAndDSVM

/-- A `5`-node symmetric undirected network with positive link weights on the `5`-cycle plus
chord `{0, 2}`: the adjacency matrix `W` (with self-loops chosen to make every row and column sum
equal `1`) is both bi-stochastic and weight-balanced. -/
noncomputable def fiveNodeBeforeRemoval : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 4
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 4
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 / 4
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1 / 4
    else if (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4) then 1 / 4
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 4
    else if i = j then (if i = 0 ∨ i = 2 then 1 / 4 else 1 / 2)
    else 0

/-- The same `5`-node network after removing the bidirectional unreliable link `{0, 2}`: it
remains symmetric, strongly connected, and weight-balanced, yet loses row- and
column-stochasticity without weight redesign. -/
noncomputable def fiveNodeAfterRemoval : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else fiveNodeBeforeRemoval i j

/-- Removing a bidirectional symmetric link from a symmetric bi-stochastic strongly connected
`5`-node graph preserves symmetry, weight balance, and strong connectivity, while destroying
row/column stochasticity. -/
theorem fiveNodeLinkRemoval_properties :
    fiveNodeBeforeRemoval.IsSymm ∧
      fiveNodeBeforeRemoval.IsWeightBalanced ∧
      fiveNodeBeforeRemoval.IsStronglyConnected ∧
      fiveNodeBeforeRemoval ∈ Matrix.rowStochastic ℝ (Fin 5) ∧
      fiveNodeBeforeRemoval ∈ Matrix.colStochastic ℝ (Fin 5) ∧
      fiveNodeAfterRemoval.IsSymm ∧
      fiveNodeAfterRemoval.IsWeightBalanced ∧
      fiveNodeAfterRemoval.IsStronglyConnected ∧
      fiveNodeAfterRemoval ∉ Matrix.rowStochastic ℝ (Fin 5) := by
  have hsym1 : fiveNodeBeforeRemoval.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fiveNodeBeforeRemoval]
  have hsym2 : fiveNodeAfterRemoval.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fiveNodeAfterRemoval, fiveNodeBeforeRemoval]
  have hnn1 : fiveNodeBeforeRemoval.IsNonnegWeightMatrix := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [fiveNodeBeforeRemoval]
  have hrow1 : fiveNodeBeforeRemoval *ᵥ (1 : Fin 5 → ℝ) = 1 := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, fiveNodeBeforeRemoval] <;> norm_num
  have hcol1 : (1 : Fin 5 → ℝ) ᵥ* fiveNodeBeforeRemoval = 1 := by
    rw [← Matrix.mulVec_transpose, hsym1, hrow1]
  have hconn2 : fiveNodeAfterRemoval.IsStronglyConnected := by
    have h01 : fiveNodeAfterRemoval.supportDigraph.Adj 0 1 := by
      simp [fiveNodeAfterRemoval, fiveNodeBeforeRemoval]
    have h12 : fiveNodeAfterRemoval.supportDigraph.Adj 1 2 := by
      simp [fiveNodeAfterRemoval, fiveNodeBeforeRemoval]
    have h23 : fiveNodeAfterRemoval.supportDigraph.Adj 2 3 := by
      simp [fiveNodeAfterRemoval, fiveNodeBeforeRemoval]
    have h34 : fiveNodeAfterRemoval.supportDigraph.Adj 3 4 := by
      simp [fiveNodeAfterRemoval, fiveNodeBeforeRemoval]
    have h40 : fiveNodeAfterRemoval.supportDigraph.Adj 4 0 := by
      simp [fiveNodeAfterRemoval, fiveNodeBeforeRemoval]
    have h02 := (Relation.ReflTransGen.single h01).tail h12
    have h03 := h02.tail h23
    have h04 := h03.tail h34
    have h13 := (Relation.ReflTransGen.single h12).tail h23
    have h14 := h13.tail h34
    have h10 := h14.tail h40
    have h24 := (Relation.ReflTransGen.single h23).tail h34
    have h20 := h24.tail h40
    have h21 := h20.tail h01
    have h30 := (Relation.ReflTransGen.single h34).tail h40
    have h31 := h30.tail h01
    have h32 := h31.tail h12
    have h41 := (Relation.ReflTransGen.single h40).tail h01
    have h42 := h41.tail h12
    have h43 := h42.tail h23
    intro i j
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01, h02, h03, h04,
      h10, .refl, .single h12, h13, h14,
      h20, h21, .refl, .single h23, h24,
      h30, h31, h32, .refl, .single h34,
      .single h40, h41, h42, h43, .refl]
  have hconn1 : fiveNodeBeforeRemoval.IsStronglyConnected := by
    intro i j
    have hmono : ∀ a b : Fin 5,
        fiveNodeAfterRemoval.supportDigraph.Adj a b →
          fiveNodeBeforeRemoval.supportDigraph.Adj a b := by
      intro a b hab
      simp only [Matrix.supportDigraph_adj, fiveNodeAfterRemoval, Matrix.of_apply] at hab ⊢
      split_ifs at hab
      · linarith
      · exact hab
    induction (hconn2 i j) with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (hmono _ _ hbc)
  have hnot_row2 : fiveNodeAfterRemoval ∉ Matrix.rowStochastic ℝ (Fin 5) := by
    intro hmem
    have h0 := congrFun hmem.2 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, fiveNodeAfterRemoval,
      fiveNodeBeforeRemoval] at h0
    norm_num at h0
  exact ⟨hsym1, hsym1.isWeightBalanced, hconn1, ⟨hnn1, hrow1⟩, ⟨hnn1, hcol1⟩,
    hsym2, hsym2.isWeightBalanced, hconn2, hnot_row2⟩

private lemma hasDerivAt_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + Real.exp u)) (Real.exp t / (1 + Real.exp t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  exact h1.log hpos

private lemma deriv_log_one_add_exp :
    deriv (fun u : ℝ ↦ Real.log (1 + Real.exp u)) = fun t ↦ Real.exp t / (1 + Real.exp t) :=
  funext fun t ↦ (hasDerivAt_log_one_add_exp t).deriv

private lemma strictMono_deriv_log_one_add_exp :
    StrictMono (deriv (fun u : ℝ ↦ Real.log (1 + Real.exp u))) := by
  rw [deriv_log_one_add_exp]
  intro a b hab
  have ha : 0 < 1 + Real.exp a := by positivity
  have hb : 0 < 1 + Real.exp b := by positivity
  rw [div_lt_div_iff₀ ha hb]
  have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  linarith

private lemma strictConvexOn_log_one_add_exp :
    StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (1 + Real.exp u)) := by
  have hcont : Continuous fun u : ℝ ↦ Real.log (1 + Real.exp u) :=
    (continuous_const.add Real.continuous_exp).log fun u ↦ by dsimp; positivity
  exact StrictMono.strictConvexOn_univ_of_deriv hcont strictMono_deriv_log_one_add_exp

/-- The smoothed D-SVM local loss `dsvmLocalLoss C μ φ l` is convex on `(Fin d → ℝ) × ℝ`
whenever `C ≥ 0` and `μ > 0`. -/
theorem convexOn_dsvmLocalLoss {d N : ℕ} {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ)
    (φ : Fin N → Fin d → ℝ) (l : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (dsvmLocalLoss C μ φ l) := by
  have hquad : ConvexOn ℝ Set.univ (fun x : (Fin d → ℝ) × ℝ ↦ ∑ k : Fin d, (x.1 k) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiff : a * (x.1 k) ^ 2 + b * (y.1 k) ^ 2 - (a * x.1 k + b * y.1 k) ^ 2 =
        a * b * (x.1 k - y.1 k) ^ 2 := by
      have h1 : 1 - (a + b) = 0 := by linarith
      linear_combination (a * (x.1 k) ^ 2 + b * (y.1 k) ^ 2) * h1
    have hnn : 0 ≤ a * b * (x.1 k - y.1 k) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.1 k - y.1 k))
    simpa [smul_eq_mul] using sub_nonneg.mp (hdiff ▸ hnn)
  have hterm : ∀ j : Fin N, ConvexOn ℝ Set.univ
      (fun x : (Fin d → ℝ) × ℝ ↦
        μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))))) := by
    intro j
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : μ * (1 - l j * ((a • x + b • y).1 ⬝ᵥ φ j - (a • x + b • y).2)) =
        a * (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))) +
        b * (μ * (1 - l j * (y.1 ⬝ᵥ φ j - y.2))) := by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, add_dotProduct,
        smul_dotProduct, smul_eq_mul]
      have h1 : 1 - (a + b) = 0 := by linarith
      linear_combination μ * h1
    change μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * ((a • x + b • y).1 ⬝ᵥ φ j -
      (a • x + b • y).2)))) ≤
      a * (μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))))) +
      b * (μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (y.1 ⬝ᵥ φ j - y.2)))))
    rw [hlin]
    have hsp := strictConvexOn_log_one_add_exp.convexOn.2
      (x := μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))) trivial
      (y := μ * (1 - l j * (y.1 ⬝ᵥ φ j - y.2))) trivial ha hb hab
    simp only [smul_eq_mul] at hsp
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  have hsum : ConvexOn ℝ Set.univ
      (fun x : (Fin d → ℝ) × ℝ ↦
        C * ∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))))) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hs : (∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp
          (μ * (1 - l j * ((a • x + b • y).1 ⬝ᵥ φ j - (a • x + b • y).2))))) ≤
        a * (∑ j : Fin N,
          μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))))) +
        b * (∑ j : Fin N,
          μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (y.1 ⬝ᵥ φ j - y.2))))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa [smul_eq_mul] using (hterm j).2 (x := x) trivial (y := y) trivial ha hb hab
    nlinarith
  have heq : dsvmLocalLoss C μ φ l =
      (fun x : (Fin d → ℝ) × ℝ ↦ ∑ k : Fin d, (x.1 k) ^ 2) +
        (fun x : (Fin d → ℝ) × ℝ ↦
          C * ∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))))) :=
    funext fun x ↦ dsvmLocalLoss_def C μ φ l x
  rw [heq]
  exact hquad.add hsum

/-- The smoothed D-SVM local loss `dsvmLocalLoss C μ φ l` is strictly convex on `(Fin d → ℝ) × ℝ`
whenever `C > 0`, `μ > 0`, and at least one label `l j₀` is nonzero. -/
theorem strictConvexOn_dsvmLocalLoss {d N : ℕ} {C μ : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (φ : Fin N → Fin d → ℝ) {l : Fin N → ℝ} (hl : ∃ j₀ : Fin N, l j₀ ≠ 0) :
    StrictConvexOn ℝ Set.univ (dsvmLocalLoss C μ φ l) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set sx : Fin N → ℝ := fun j ↦ μ * (1 - l j * (x.1 ⬝ᵥ φ j - x.2))
  set sy : Fin N → ℝ := fun j ↦ μ * (1 - l j * (y.1 ⬝ᵥ φ j - y.2))
  have hlin : ∀ j : Fin N,
      μ * (1 - l j * ((a • x + b • y).1 ⬝ᵥ φ j - (a • x + b • y).2)) =
        a * sx j + b * sy j := fun j ↦ by
    simp only [sx, sy, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    have h1 : 1 - (a + b) = 0 := by linarith
    linear_combination μ * h1
  have hquad_le : (∑ k : Fin d, ((a • x + b • y).1 k) ^ 2) ≤
      a * (∑ k : Fin d, (x.1 k) ^ 2) + b * (∑ k : Fin d, (y.1 k) ^ 2) := by
    simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiff : a * (x.1 k) ^ 2 + b * (y.1 k) ^ 2 - (a * x.1 k + b * y.1 k) ^ 2 =
        a * b * (x.1 k - y.1 k) ^ 2 := by
      have h1 : 1 - (a + b) = 0 := by linarith
      linear_combination (a * (x.1 k) ^ 2 + b * (y.1 k) ^ 2) * h1
    have hnn : 0 ≤ a * b * (x.1 k - y.1 k) ^ 2 :=
      mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x.1 k - y.1 k))
    linarith
  have hsp_le : ∀ j : Fin N,
      Real.log (1 + Real.exp (a * sx j + b * sy j)) ≤
        a * Real.log (1 + Real.exp (sx j)) + b * Real.log (1 + Real.exp (sy j)) := fun j ↦ by
    simpa [smul_eq_mul] using strictConvexOn_log_one_add_exp.convexOn.2
      (x := sx j) trivial (y := sy j) trivial ha.le hb.le hab
  have hinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ
  by_cases hfst : x.1 = y.1
  · have hsnd : x.2 ≠ y.2 := fun h2 ↦ hxy (Prod.ext hfst h2)
    obtain ⟨j₀, hj₀⟩ := hl
    have hs_ne : sx j₀ ≠ sy j₀ := by
      intro heq
      have hdiff : sx j₀ - sy j₀ = 0 := sub_eq_zero.mpr heq
      have hfac : sx j₀ - sy j₀ = μ * l j₀ * (x.2 - y.2) := by
        dsimp [sx, sy]; rw [hfst]; ring
      rw [hfac] at hdiff
      have hne0 : μ * l j₀ ≠ 0 := mul_ne_zero hμ.ne' hj₀
      exact hsnd (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne0))
    have hsp_lt : Real.log (1 + Real.exp (a * sx j₀ + b * sy j₀)) <
        a * Real.log (1 + Real.exp (sx j₀)) + b * Real.log (1 + Real.exp (sy j₀)) := by
      simpa [smul_eq_mul] using strictConvexOn_log_one_add_exp.2
        (x := sx j₀) trivial (y := sy j₀) trivial hs_ne ha hb hab
    have hsum_lt : (∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (a * sx j + b * sy j))) <
        ∑ j : Fin N, (a * (μ⁻¹ * Real.log (1 + Real.exp (sx j))) +
          b * (μ⁻¹ * Real.log (1 + Real.exp (sy j)))) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · have h := mul_le_mul_of_nonneg_left (hsp_le j) hinv_pos.le
        linarith
      · have h := mul_lt_mul_of_pos_left hsp_lt hinv_pos
        linarith
    have hsum_mul : C * (∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (a * sx j + b * sy j))) <
        C * (∑ j : Fin N, (a * (μ⁻¹ * Real.log (1 + Real.exp (sx j))) +
          b * (μ⁻¹ * Real.log (1 + Real.exp (sy j))))) :=
      mul_lt_mul_of_pos_left hsum_lt hC
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sx, sy] at hsum_mul
    simp only [dsvmLocalLoss_def, hlin, smul_eq_mul, ← Finset.mul_sum, sx, sy]
    linarith
  · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hfst
    have hquad_lt : (∑ k : Fin d, ((a • x + b • y).1 k) ^ 2) <
        a * (∑ k : Fin d, (x.1 k) ^ 2) + b * (∑ k : Fin d, (y.1 k) ^ 2) := by
      simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · have hdiff : a * (x.1 k) ^ 2 + b * (y.1 k) ^ 2 - (a * x.1 k + b * y.1 k) ^ 2 =
            a * b * (x.1 k - y.1 k) ^ 2 := by
          have h1 : 1 - (a + b) = 0 := by linarith
          linear_combination (a * (x.1 k) ^ 2 + b * (y.1 k) ^ 2) * h1
        have hnn : 0 ≤ a * b * (x.1 k - y.1 k) ^ 2 :=
          mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x.1 k - y.1 k))
        linarith
      · have hdiff : a * (x.1 k₀) ^ 2 + b * (y.1 k₀) ^ 2 - (a * x.1 k₀ + b * y.1 k₀) ^ 2 =
            a * b * (x.1 k₀ - y.1 k₀) ^ 2 := by
          have h1 : 1 - (a + b) = 0 := by linarith
          linear_combination (a * (x.1 k₀) ^ 2 + b * (y.1 k₀) ^ 2) * h1
        have hpos : 0 < a * b * (x.1 k₀ - y.1 k₀) ^ 2 :=
          mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀))
        linarith
    have hsum_le : (∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (a * sx j + b * sy j))) ≤
        ∑ j : Fin N, (a * (μ⁻¹ * Real.log (1 + Real.exp (sx j))) +
          b * (μ⁻¹ * Real.log (1 + Real.exp (sy j)))) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h := mul_le_mul_of_nonneg_left (hsp_le j) hinv_pos.le
      linarith
    have hsum_mul : C * (∑ j : Fin N, μ⁻¹ * Real.log (1 + Real.exp (a * sx j + b * sy j))) ≤
        C * (∑ j : Fin N, (a * (μ⁻¹ * Real.log (1 + Real.exp (sx j))) +
          b * (μ⁻¹ * Real.log (1 + Real.exp (sy j))))) :=
      mul_le_mul_of_nonneg_left hsum_le hC.le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sx, sy] at hsum_mul
    simp only [dsvmLocalLoss_def, hlin, smul_eq_mul, ← Finset.mul_sum, sx, sy]
    linarith

end LinkRemovalAndDSVM

end Papers.arxiv_2311_07939
