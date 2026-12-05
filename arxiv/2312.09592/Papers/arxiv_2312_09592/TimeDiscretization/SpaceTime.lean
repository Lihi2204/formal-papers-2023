module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v1), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.PDE.PeriodicBurgers
public import Papers.arxiv_2312_09592.BSplineKernel
public import Papers.arxiv_2312_09592.DiscontinuousGalerkin.SpatialRK
public import Papers.arxiv_2312_09592.Superconvergence.Projection
public import Papers.arxiv_2312_09592.Superconvergence.PostProcessing
public import Papers.arxiv_2312_09592.TimeDiscretization.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Implicit SDG Remark, Per-Step Cost Parity, Space-Time DG Convergence, and Section 5 Benchmarks

Formalizes the space-time coupling theory, evaluation-count comparisons, and Section 5 benchmark
PDEs of Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial Superconvergence of
Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`), under standard Lean axioms:
1. **Remark 4.1 (`\label{eq:non1}`)**: `implicitSDGRadauQuadTerm`, `radauSubinterval`,
   `integral_radauSubinterval_piecewiseConst_eq`, `IsImplicitSDGSweep`, and
   `implicitSDGSweep_fixedPoint_iff_radauCollocation`.
2. **Remarks 4.3 & 5.1**: `exSDGRhsEvalCount`, `exSDCRhsEvalCount`,
   `exSDGRhsEvalCount_eq_exSDCRhsEvalCount`, and `exSDG_rk3_step_cost_ratio_invariant`.
3. **Coupled space-time DG convergence**: `exSDGDGTrajectory`, `exSDCDGTrajectory`,
   `exSDGDG_coupled_temporal_error_le`, `exSDCDG_coupled_temporal_error_le`,
   `coupled_postProcessed_error_le_of_semiDiscrete`, `exSDGDG_postProcessed_total_error_le`, and
   `exSDCDG_postProcessed_total_error_le`.
4. **Section 5 benchmarks**: `linearBenchmark_coupled_temporal_error_le`,
   `linearBenchmark_postProcessed_total_error_le`, `varAdvectionCoeff`, `varAdvectionExact`,
   `varAdvectionForcing`, `varAdvectionExact_satisfies_forced_pde`,
   `not_varAdvectionExact_homogeneous_pde`, `burgersBenchmark_isClassicalConservationSolution_iff`,
   `burgers_sin_characteristics_strictMono`, and `burgersBenchmark_sin_classicalSolution`.

## Formalization notes
* In `TimeDG_PP2023.tex` (`arXiv:2312.09592v1`, Section 5.2, line 684, `\label{eq:var}`), the
  displayed equation omits the source term $f(x, t)$ described on line 688; at $(0, 0)$,
  $u_t + (a u)_x = 2\pi \neq 0$ (`not_varAdvectionExact_homogeneous_pde`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Matrix Topology ContDiff

namespace Papers.arxiv_2312_09592

/-! ### 1. Implicit SDG Defect Quadrature and Collocation Fixed-Point Characterization -/

/-- The `(p + 1)`-point right Gauss–Radau quadrature approximation to the temporal DG nonlinear
defect integral on `[t_n, t_n + dt]` tested against the `i`-th Gauss–Radau Lagrange basis `ℓ_{n,i}`:
`(dt / 2) • ∑ j, (ω_j * ℓ_i(ξ_j)) • (f(t_{n,j}, U_next j) - f(t_{n,j}, U_prev j))`. -/
def implicitSDGRadauQuadTerm {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ) (f : ℝ → E → E)
    (t_n dt : ℝ) (U_prev U_next : Fin (p + 1) → E) (i : Fin (p + 1)) : E :=
  (dt / 2) • ∑ j : Fin (p + 1), (radauRefWeight p j * (radauLagrange p i).eval (radauRefNode p j)) •
    (f (radauNode t_n dt p j) (U_next j) - f (radauNode t_n dt p j) (U_prev j))

theorem implicitSDGRadauQuadTerm_def {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (f : ℝ → E → E) (t_n dt : ℝ) (U_prev U_next : Fin (p + 1) → E) (i : Fin (p + 1)) :
    implicitSDGRadauQuadTerm p f t_n dt U_prev U_next i = (dt / 2) • ∑ j : Fin (p + 1),
      (radauRefWeight p j * (radauLagrange p i).eval (radauRefNode p j)) •
        (f (radauNode t_n dt p j) (U_next j) - f (radauNode t_n dt p j) (U_prev j)) := rfl

/-- By the Kronecker delta property of `radauLagrange` at `radauRefNode`, `implicitSDGRadauQuadTerm`
collapses to `(dt / 2) • (sdgQuadVec p f t_n dt U_next i - sdgQuadVec p f t_n dt U_prev i)`. -/
theorem implicitSDGRadauQuadTerm_eq_diag {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (f : ℝ → E → E) (t_n dt : ℝ) (U_prev U_next : Fin (p + 1) → E) (i : Fin (p + 1)) :
    implicitSDGRadauQuadTerm p f t_n dt U_prev U_next i =
      (dt / 2) • (sdgQuadVec p f t_n dt U_next i - sdgQuadVec p f t_n dt U_prev i) := by
  rw [implicitSDGRadauQuadTerm_def, Finset.sum_eq_single i]
  · rw [eval_radauLagrange_node]; simp [smul_sub, sdgQuadVec_apply]
  · intro j _ hji; rw [eval_radauLagrange_node]; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem implicitSDGRadauQuadTerm_self {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (f : ℝ → E → E) (t_n dt : ℝ) (U : Fin (p + 1) → E) (i : Fin (p + 1)) :
    implicitSDGRadauQuadTerm p f t_n dt U U i = 0 := by
  rw [implicitSDGRadauQuadTerm_eq_diag, sub_self, smul_zero]

/-- Summing `implicitSDGRadauQuadTerm` across all `p + 1` Lagrange test functions recovers the full
`(p + 1)`-point right Gauss–Radau quadrature sum of the stage-value difference. -/
theorem sum_implicitSDGRadauQuadTerm {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (f : ℝ → E → E) (t_n dt : ℝ) (U_prev U_next : Fin (p + 1) → E) :
    ∑ i : Fin (p + 1), implicitSDGRadauQuadTerm p f t_n dt U_prev U_next i = (dt / 2) •
      ∑ j : Fin (p + 1), radauRefWeight p j •
        (f (radauNode t_n dt p j) (U_next j) - f (radauNode t_n dt p j) (U_prev j)) := by
  simp_rw [implicitSDGRadauQuadTerm_eq_diag, ← Finset.smul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [sdgQuadVec_apply, sdgQuadVec_apply, smul_sub]

/-- Exact mass-lumped Galerkin projection identity: integrating the nodal Lagrange interpolant of
the stage-derivative difference against `radauPhysLagrange t_n dt p i` over `[t_n, t_n + dt]`
(`0 < dt`) yields `implicitSDGRadauQuadTerm` via `integral_radauLagrange_mul`. -/
theorem integral_radauPhysLagrange_nodalDefect_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℕ) (f : ℝ → E → E) {t_n dt : ℝ} (hdt : 0 < dt)
    (U_prev U_next : Fin (p + 1) → E) (i : Fin (p + 1)) :
    ∫ t in t_n..(t_n + dt), ((radauPhysLagrange t_n dt p i).eval t) • radauNodalFun t_n dt p
        (fun j ↦ f (radauNode t_n dt p j) (U_next j) - f (radauNode t_n dt p j) (U_prev j)) t =
      implicitSDGRadauQuadTerm p f t_n dt U_prev U_next i := by
  let ΔF : Fin (p + 1) → E :=
    fun j ↦ f (radauNode t_n dt p j) (U_next j) - f (radauNode t_n dt p j) (U_prev j)
  have hdt2 : dt / 2 ≠ 0 := div_ne_zero hdt.ne' two_ne_zero
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ ((radauPhysLagrange t_n dt p i).eval t) • radauNodalFun t_n dt p ΔF t)
    hdt2 (t_n + dt / 2)
  rw [show (dt / 2) * (-1 : ℝ) + (t_n + dt / 2) = t_n by ring,
    show (dt / 2) * (1 : ℝ) + (t_n + dt / 2) = t_n + dt by ring] at hcomp
  have hfn : (fun τ ↦ ((radauPhysLagrange t_n dt p i).eval ((dt / 2) * τ + (t_n + dt / 2))) •
        radauNodalFun t_n dt p ΔF ((dt / 2) * τ + (t_n + dt / 2))) =
      fun τ ↦ ∑ j : Fin (p + 1), ((radauLagrange p i).eval τ * (radauLagrange p j).eval τ) • ΔF j :=
    funext fun τ ↦ by
      rw [show (dt / 2) * τ + (t_n + dt / 2) = t_n + (dt / 2) * (τ + 1) by ring,
        radauPhysLagrange_eval_affine hdt.ne', radauNodalFun_affine hdt.ne', Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hcongr : (∫ τ in (-1 : ℝ)..1,
      ((radauPhysLagrange t_n dt p i).eval ((dt / 2) * τ + (t_n + dt / 2))) •
        radauNodalFun t_n dt p ΔF ((dt / 2) * τ + (t_n + dt / 2))) = ∑ j : Fin (p + 1),
      (∫ τ in (-1 : ℝ)..1, (radauLagrange p i).eval τ * (radauLagrange p j).eval τ) • ΔF j := by
    rw [hfn, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_smul_const _ (ΔF j)
    · exact fun j _ ↦ (((radauLagrange p i).continuous.mul
        (radauLagrange p j).continuous).smul continuous_const).intervalIntegrable _ _
  have hcomp' := congrArg ((dt / 2) • ·) (hcongr ▸ hcomp)
  rw [smul_smul, mul_inv_cancel₀ hdt2, one_smul] at hcomp'
  rw [← hcomp', Finset.sum_eq_single i]
  · rw [integral_radauLagrange_mul]; simp only [↓reduceIte]
    rw [implicitSDGRadauQuadTerm_eq_diag, sdgQuadVec_apply, sdgQuadVec_apply, ← smul_sub]
  · intro j _ hji; rw [integral_radauLagrange_mul]; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Implicit SDG defect sweep relation obtained by replacing the subdiagonal explicit shift `F_Δ`
in the backward-difference temporal DG defect equation with `implicitSDGRadauQuadTerm`. -/
def IsImplicitSDGSweep {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ) (f : ℝ → E → E)
    (t_n dt : ℝ) (u_n : E) (U_prev U_next : Fin (p + 1) → E) : Prop :=
  ∀ i : Fin (p + 1), -(∑ j : Fin (p + 1), sdgMatrixLDelta p i j • U_next j) =
    implicitSDGRadauQuadTerm p f t_n dt U_prev U_next i +
    (dt / 2) • (∑ j : Fin (p + 1), sdgMatrixLWave p i j • sdgQuadVec p f t_n dt U_prev j) +
    (∑ j : Fin (p + 1), sdgMatrixLWave p i j * (radauLagrange p j).eval (-1)) • u_n

@[simp, grind =] theorem isImplicitSDGSweep_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} {f : ℝ → E → E} {t_n dt : ℝ} {u_n : E} {U_prev U_next : Fin (p + 1) → E} :
    IsImplicitSDGSweep p f t_n dt u_n U_prev U_next ↔
      ∀ i : Fin (p + 1), -(∑ j : Fin (p + 1), sdgMatrixLDelta p i j • U_next j) =
        implicitSDGRadauQuadTerm p f t_n dt U_prev U_next i +
        (dt / 2) • (∑ j : Fin (p + 1), sdgMatrixLWave p i j • sdgQuadVec p f t_n dt U_prev j) +
        (∑ j : Fin (p + 1), sdgMatrixLWave p i j * (radauLagrange p j).eval (-1)) • u_n := Iff.rfl

private lemma neg_sum_sdgMatrixLDelta_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (V : Fin (p + 1) → E) : -(∑ j : Fin (p + 1), sdgMatrixLDelta p 0 j • V j) = V 0 := by
  rw [Finset.sum_eq_single 0]
  · simp [sdgMatrixLDelta_apply]
  · intro j _ hj; simp only [sdgMatrixLDelta_apply]; split_ifs with h1 h2
    · exact absurd h1.symm hj
    · exact absurd h2 (Nat.zero_ne_add_one j.1)
    · exact zero_smul ℝ _
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma neg_sum_sdgMatrixLDelta_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ)
    (V : Fin (p + 1) → E) (m : Fin p) :
    -(∑ j : Fin (p + 1), sdgMatrixLDelta p m.succ j • V j) = V m.succ - V m.castSucc := by
  have hne : m.castSucc ≠ m.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m.succ⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase m.castSucc).erase m.succ,
      sdgMatrixLDelta p m.succ j • V j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hj_s : j ≠ m.succ := (Finset.mem_erase.mp hj).1
    have hj_c : j ≠ m.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [sdgMatrixLDelta_apply]; split_ifs with h1 h2
    · exact absurd h1.symm hj_s
    · exact absurd (Fin.ext (by rw [Fin.val_castSucc]; rw [Fin.val_succ] at h2; omega)) hj_c
    · exact zero_smul ℝ _
  have h1 : sdgMatrixLDelta p m.succ m.castSucc = 1 := by
    simp only [sdgMatrixLDelta_apply]; split_ifs with ha hb
    · exact absurd ha.symm hne
    · rfl
    · exfalso; exact hb (by rw [Fin.val_succ, Fin.val_castSucc])
  have h2 : sdgMatrixLDelta p m.succ m.succ = -1 := by simp [sdgMatrixLDelta_apply]
  rw [hrest, add_zero, h1, h2, one_smul, neg_one_smul]; abel

/-- Componentwise characterization of `IsImplicitSDGSweep`: each stage `U_next i` satisfies a
diagonally implicit backward-Euler update at node `radauNode t_n dt p i`. -/
theorem isImplicitSDGSweep_iff_stageEquations {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U_prev U_next : Fin (p + 1) → E) :
    IsImplicitSDGSweep p f t_n dt u_n U_prev U_next ↔
      U_next 0 = u_n + ((dt / 2) * radauRefWeight p 0) •
          (f (radauNode t_n dt p 0) (U_next 0) - f (radauNode t_n dt p 0) (U_prev 0)) +
        (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U_prev j) ∧
      ∀ m : Fin p, U_next m.succ = U_next m.castSucc + ((dt / 2) * radauRefWeight p m.succ) •
          (f (radauNode t_n dt p m.succ) (U_next m.succ) -
            f (radauNode t_n dt p m.succ) (U_prev m.succ)) +
        (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p m.succ j * radauRefWeight p j) •
            f (radauNode t_n dt p j) (U_prev j) := by
  have hB : ∀ i : Fin (p + 1), (∑ j, sdgMatrixLWave p i j * (radauLagrange p j).eval (-1)) =
      if i.1 = 0 then 1 else 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (sdgMatrixLWave_mulVec_eval_neg_one p) i
  have hF : ∀ i : Fin (p + 1), (∑ j, sdgMatrixLWave p i j • sdgQuadVec p f t_n dt U_prev j) =
      ∑ j, (sdgMatrixLWave p i j * radauRefWeight p j) • f (radauNode t_n dt p j) (U_prev j) :=
    fun i ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sdgQuadVec_apply, smul_smul]
  have hQ : ∀ i : Fin (p + 1), implicitSDGRadauQuadTerm p f t_n dt U_prev U_next i =
      ((dt / 2) * radauRefWeight p i) •
        (f (radauNode t_n dt p i) (U_next i) - f (radauNode t_n dt p i) (U_prev i)) := fun i ↦ by
    rw [implicitSDGRadauQuadTerm_eq_diag, sdgQuadVec_apply, sdgQuadVec_apply, ← smul_sub, smul_smul]
  rw [isImplicitSDGSweep_iff]; constructor
  · intro h; refine ⟨?_, fun m ↦ ?_⟩
    · have h0 := h 0; rw [neg_sum_sdgMatrixLDelta_zero, hQ 0, hF 0, hB 0] at h0
      simp only [Fin.val_zero, ↓reduceIte, one_smul] at h0; exact h0.trans (by abel)
    · have hm := h m.succ; rw [neg_sum_sdgMatrixLDelta_succ, hQ m.succ, hF m.succ, hB m.succ] at hm
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_smul, add_zero] at hm
      rw [add_assoc]; exact eq_add_of_sub_eq' hm
  · rintro ⟨h0, hsucc⟩ i; refine Fin.cases ?_ (fun m ↦ ?_) i
    · conv_lhs => rw [neg_sum_sdgMatrixLDelta_zero, h0]
      rw [hQ 0, hF 0, hB 0]; simp only [Fin.val_zero, ↓reduceIte, one_smul]; abel
    · conv_lhs => rw [neg_sum_sdgMatrixLDelta_succ, hsucc m]
      rw [hQ m.succ, hF m.succ, hB m.succ]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_smul, add_zero]; abel

/-- Fixed points `U_next = U_prev` of the implicit SDG defect sweep (replacing `F_Δ` by
`implicitSDGRadauQuadTerm`) coincide with `(p + 1)`-stage right Gauss–Radau collocation stages. -/
theorem implicitSDGSweep_fixedPoint_iff_radauCollocation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U_prev : Fin (p + 1) → E) :
    IsImplicitSDGSweep p f t_n dt u_n U_prev U_prev ↔
      (radauCollocationTableau p).IsStageSolutionNonauto f t_n dt u_n U_prev := by
  rw [isImplicitSDGSweep_iff_stageEquations,
    radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave]; simp [sub_self]

/-- Left endpoint $t_{n,m-1}$ of the $m$-th Gauss–Radau defect subinterval (`t_{n,-1} = t_n` at
`m = 0` and `radauNode t_n dt p k.castSucc` at `m = k.succ`). -/
def radauLeftSubnode (t_n dt : ℝ) (p : ℕ) (m : Fin (p + 1)) : ℝ :=
  Fin.cases t_n (fun k ↦ radauNode t_n dt p k.castSucc) m

/-- Half-open Gauss–Radau defect subinterval `[t_{n,m-1}, t_{n,m})` partitioning
`[t_n, t_n + dt)`. -/
def radauSubinterval (t_n dt : ℝ) (p : ℕ) (m : Fin (p + 1)) : Set ℝ :=
  Set.Ico (radauLeftSubnode t_n dt p m) (radauNode t_n dt p m)

private lemma radauLeftSubnode_lt_radauNode (t_n : ℝ) {dt : ℝ} (hdt : 0 < dt) (p : ℕ)
    (m : Fin (p + 1)) : radauLeftSubnode t_n dt p m < radauNode t_n dt p m := by
  refine Fin.cases ?_ (fun k ↦ ?_) m
  · dsimp only [radauLeftSubnode, Fin.cases_zero]
    rw [radauNode_apply]
    exact lt_add_of_pos_right t_n (mul_pos hdt (radauUnitNode_mem_Ioc p 0).1)
  · dsimp only [radauLeftSubnode, Fin.cases_succ]
    rw [radauNode_apply, radauNode_apply]
    exact add_lt_add_right
      (mul_lt_mul_of_pos_left (strictMono_radauUnitNode p Fin.castSucc_lt_succ) hdt) _

private lemma pairwiseDisjoint_radauSubinterval (t_n : ℝ) {dt : ℝ} (hdt : 0 < dt) (p : ℕ) :
    (Set.univ : Set (Fin (p + 1))).PairwiseDisjoint (radauSubinterval t_n dt p) := by
  have hbound : ∀ {i j : Fin (p + 1)}, i < j →
      radauNode t_n dt p i ≤ radauLeftSubnode t_n dt p j := by
    intro i j hij
    refine Fin.cases (fun h0 ↦ absurd h0 (Fin.not_lt_zero i)) (fun k hk ↦ ?_) j hij
    dsimp only [radauLeftSubnode, Fin.cases_succ]
    have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hk
    rcases eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · rw [radauNode_apply, radauNode_apply]
      have hle := mul_le_mul_of_nonneg_left (strictMono_radauUnitNode p hlt).le hdt.le
      linarith
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro s hi hj
  simp only [radauSubinterval, Set.mem_Ico] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hi.2, hbound hlt, hj.1]
  · exact hij rfl
  · linarith [hj.2, hbound hgt, hi.1]

/-- **Piecewise-constant defect basis representation**: testing the piecewise-constant defect
approximation $\sum_{m=0}^p \Delta F_m \chi_{[t_{n,m-1}, t_{n,m})}$ against the `i`-th
characteristic test function $\chi_{[t_{n,i-1}, t_{n,i})}$ over `[t_n, t_n + dt]` (`0 < dt`) yields
the diagonal implicit stage increment `(radauNode t_n dt p i - radauLeftSubnode t_n dt p i) • ΔF_i`,
which vanishes when `U_next = U_prev`. -/
theorem integral_radauSubinterval_piecewiseConst_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℕ) (t_n : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (ΔF : Fin (p + 1) → E) (i : Fin (p + 1)) :
    ∫ t in t_n..(t_n + dt), (radauSubinterval t_n dt p i).indicator (fun _ ↦ (1 : ℝ)) t •
        (∑ m : Fin (p + 1), (radauSubinterval t_n dt p m).indicator (fun _ ↦ ΔF m) t) =
      (radauNode t_n dt p i - radauLeftSubnode t_n dt p i) • ΔF i := by
  have hpt : (fun t ↦ (radauSubinterval t_n dt p i).indicator (fun _ ↦ (1 : ℝ)) t •
        ∑ m : Fin (p + 1), (radauSubinterval t_n dt p m).indicator (fun _ ↦ ΔF m) t) =
      (radauSubinterval t_n dt p i).indicator (fun _ ↦ ΔF i) := funext fun t ↦ by
    by_cases ht : t ∈ radauSubinterval t_n dt p i
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, one_smul, Finset.sum_eq_single i]
      · exact Set.indicator_of_mem ht _
      · intro m _ hmi
        have hdisj := pairwiseDisjoint_radauSubinterval t_n hdt p (Set.mem_univ i) (Set.mem_univ m)
          hmi.symm
        exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj ht) _
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_smul]
  have hleft : t_n ≤ radauLeftSubnode t_n dt p i := by
    refine Fin.cases le_rfl (fun k ↦ ?_) i
    dsimp only [radauLeftSubnode, Fin.cases_succ]; rw [radauNode_apply]
    exact le_add_of_nonneg_right (mul_nonneg hdt.le (radauUnitNode_mem_Ioc p k.castSucc).1.le)
  have hright : radauNode t_n dt p i ≤ t_n + dt := by
    rw [radauNode_apply]
    have hle := mul_le_of_le_one_right hdt.le (radauUnitNode_mem_Ioc p i).2
    linarith
  have hlt := radauLeftSubnode_lt_radauNode t_n hdt p i
  let a₀ : ℝ := radauLeftSubnode t_n dt p i
  let b₀ : ℝ := radauNode t_n dt p i
  have hae_fn : ∀ᵐ t ∂volume, t ∈ Set.uIoc t_n (t_n + dt) →
      (radauSubinterval t_n dt p i).indicator (fun _ ↦ ΔF i) t =
        (Set.Ioc a₀ b₀).indicator (fun _ ↦ ΔF i) t := by
    have hnull : volume ({a₀, b₀} : Set ℝ) = 0 :=
      ((Set.countable_singleton b₀).insert a₀).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht _
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    have hmem_iff : t ∈ radauSubinterval t_n dt p i ↔ t ∈ Set.Ioc a₀ b₀ := by
      simp only [radauSubinterval, Set.mem_Ico, Set.mem_Ioc, a₀, b₀]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm ht.1), h2.le⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1.le, lt_of_le_of_ne h2 ht.2⟩⟩
    by_cases hm : t ∈ Set.Ioc a₀ b₀
    · rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), Set.indicator_of_notMem hm]
  rw [hpt, intervalIntegral.integral_congr_ae hae_fn,
    intervalIntegral.integral_of_le (by linarith : t_n ≤ t_n + dt),
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc hleft hright),
    ← intervalIntegral.integral_of_le hlt.le,
    intervalIntegral.integral_const]

/-! ### 2. Per-Step Right-Hand Side Evaluation Counts and RK3 Cost Ratio Invariance -/

/-- Exact number of syntactic right-hand side evaluations `f(t, u)` per time step in `ExSDG_p^K`
(`K` correction sweeps after `exSDGInit`): `1 + p` predictor evaluations plus `(p + 1) + p` stage
evaluations in each of the `K` sweeps, totaling `p + 1 + K * (2 * p + 1)`. -/
def exSDGRhsEvalCount (p K : ℕ) : ℕ := (1 + p) + ∑ _k ∈ Finset.range K, ((p + 1) + p)

/-- Exact number of syntactic right-hand side evaluations `f(t, u)` per time step in repaired
`ExSDC_p^K` (`K` correction sweeps after `exSDGInit`): `1 + p` predictor evaluations plus
`2 * p + 1` stage evaluations in each of the `K` sweeps. -/
def exSDCRhsEvalCount (p K : ℕ) : ℕ := (1 + p) + K * (2 * p + 1)

@[simp] theorem exSDGRhsEvalCount_eq (p K : ℕ) :
    exSDGRhsEvalCount p K = p + 1 + K * (2 * p + 1) := by
  simp only [exSDGRhsEvalCount, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

@[simp] theorem exSDCRhsEvalCount_eq (p K : ℕ) :
    exSDCRhsEvalCount p K = p + 1 + K * (2 * p + 1) := by
  rw [exSDCRhsEvalCount, add_comm 1 p]

theorem exSDGRhsEvalCount_zero (p : ℕ) : exSDGRhsEvalCount p 0 = p + 1 := by simp
theorem exSDCRhsEvalCount_zero (p : ℕ) : exSDCRhsEvalCount p 0 = p + 1 := by simp

/-- **Per-step computational cost parity**: for identical polynomial degree `p` and iteration
count `K`, `ExSDG_p^K` and repaired `ExSDC_p^K` perform the exact same number of right-hand side
evaluations per time step. -/
theorem exSDGRhsEvalCount_eq_exSDCRhsEvalCount (p K : ℕ) :
    exSDGRhsEvalCount p K = exSDCRhsEvalCount p K := by
  rw [exSDGRhsEvalCount_eq, exSDCRhsEvalCount_eq]

/-- Ordered list of `p + 1` state-time pairs `(t, u)` queried by `exSDGInit p f t_n dt u_n`. -/
def exSDGInitEvalPoints {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ) (f : ℝ → E → E)
    (t_n dt : ℝ) (u_n : E) : List (ℝ × E) :=
  (t_n, u_n) :: List.ofFn fun m : Fin p ↦
    (radauNode t_n dt p m.castSucc, exSDGInit p f t_n dt u_n m.castSucc)

/-- Cumulative list of `(t, u)` right-hand side queries across `exSDGInit` and `s` `exSDGSweep`s. -/
def exSDGIterateEvalPoints {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ) :
    ℕ → (ℝ → E → E) → ℝ → ℝ → E → List (ℝ × E)
  | 0, f, t_n, dt, u_n => exSDGInitEvalPoints p f t_n dt u_n
  | s + 1, f, t_n, dt, u_n =>
    let U := exSDGIterate p s f t_n dt u_n
    exSDGIterateEvalPoints p s f t_n dt u_n ++
      ((List.ofFn fun j : Fin (p + 1) ↦ (radauNode t_n dt p j, U j)) ++
        List.ofFn fun m : Fin p ↦
          (radauNode t_n dt p m.castSucc, exSDGSweep p f t_n dt u_n U m.castSucc))

/-- Cumulative list of `(t, u)` right-hand side queries across `exSDGInit` and `s` `exSDCSweep`s. -/
def exSDCIterateEvalPoints {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ) :
    ℕ → (ℝ → E → E) → ℝ → ℝ → E → List (ℝ × E)
  | 0, f, t_n, dt, u_n => exSDGInitEvalPoints p f t_n dt u_n
  | s + 1, f, t_n, dt, u_n =>
    let U := exSDCIterate p s f t_n dt u_n
    exSDCIterateEvalPoints p s f t_n dt u_n ++
      ((List.ofFn fun j : Fin (p + 1) ↦ (radauNode t_n dt p j, U j)) ++
        List.ofFn fun m : Fin p ↦
          (radauNode t_n dt p m.castSucc, exSDCSweep p f t_n dt u_n U m.castSucc))

/-- Ordered list of the `3` stage state-time pairs queried by `tvdRK3Step`. -/
def tvdRK3EvalPoints {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E → E) (t_n dt : ℝ)
    (u_n : E) : List (ℝ × E) :=
  [(t_n, u_n), (t_n + dt, tvdRK3Stage1 f t_n dt u_n),
   (t_n + (1 / 2 : ℝ) * dt, tvdRK3Stage2 f t_n dt u_n)]

@[simp] theorem length_exSDGIterateEvalPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p s : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    (exSDGIterateEvalPoints p s f t_n dt u_n).length = p + 1 + s * (2 * p + 1) := by
  induction s with
  | zero => simp [exSDGIterateEvalPoints, exSDGInitEvalPoints, add_comm]
  | succ s ih => simp only [exSDGIterateEvalPoints, List.length_append, ih, List.length_ofFn]; ring

@[simp] theorem length_exSDCIterateEvalPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p s : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) :
    (exSDCIterateEvalPoints p s f t_n dt u_n).length = p + 1 + s * (2 * p + 1) := by
  induction s with
  | zero => simp [exSDCIterateEvalPoints, exSDGInitEvalPoints, add_comm]
  | succ s ih => simp only [exSDCIterateEvalPoints, List.length_append, ih, List.length_ofFn]; ring

@[simp] theorem length_tvdRK3EvalPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) : (tvdRK3EvalPoints f t_n dt u_n).length = 3 := rfl

private lemma exSDGInit_congr_evalPoints {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ℕ)
    {f g : ℝ → E → E} {t_n dt : ℝ} {u_n : E}
    (hfg : ∀ q ∈ exSDGInitEvalPoints p f t_n dt u_n, g q.1 q.2 = f q.1 q.2) :
    exSDGInit p g t_n dt u_n = exSDGInit p f t_n dt u_n := by
  ext i; refine Fin.induction
    (by rw [exSDGInit_zero, exSDGInit_zero, hfg (t_n, u_n) List.mem_cons_self]) (fun m ih ↦ ?_) i
  rw [exSDGInit_succ, exSDGInit_succ, ih,
    hfg _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨m, rfl⟩))]

/-- `exSDGIterate p s f t_n dt u_n` depends on `f` solely through `exSDGIterateEvalPoints`. -/
theorem exSDGIterate_congr_evalPoints {E : Type*} [AddCommGroup E] [Module ℝ E] (p s : ℕ)
    {f g : ℝ → E → E} {t_n dt : ℝ} {u_n : E}
    (hfg : ∀ q ∈ exSDGIterateEvalPoints p s f t_n dt u_n, g q.1 q.2 = f q.1 q.2) :
    exSDGIterate p s g t_n dt u_n = exSDGIterate p s f t_n dt u_n := by
  induction s with
  | zero => rw [exSDGIterate_zero, exSDGIterate_zero]; exact exSDGInit_congr_evalPoints p hfg
  | succ s ih =>
    rw [exSDGIterate_succ, exSDGIterate_succ, ih fun q hq ↦ hfg q (List.mem_append_left _ hq)]
    let U := exSDGIterate p s f t_n dt u_n
    have hq : ∀ j : Fin (p + 1), g (radauNode t_n dt p j) (U j) = f (radauNode t_n dt p j) (U j) :=
      fun j ↦ hfg _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    ext i; refine Fin.induction ?_ (fun m ihm ↦ ?_) i
    · rw [exSDGSweep_zero, exSDGSweep_zero]; congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hq j]
    · have hc : g (radauNode t_n dt p m.castSucc) (exSDGSweep p f t_n dt u_n U m.castSucc) =
          f (radauNode t_n dt p m.castSucc) (exSDGSweep p f t_n dt u_n U m.castSucc) :=
        hfg _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨m, rfl⟩)))
      rw [exSDGSweep_succ, exSDGSweep_succ, ihm, hc, hq m.castSucc]; congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hq j]

/-- `exSDCIterate p s f t_n dt u_n` depends on `f` solely through `exSDCIterateEvalPoints`. -/
theorem exSDCIterate_congr_evalPoints {E : Type*} [AddCommGroup E] [Module ℝ E] (p s : ℕ)
    {f g : ℝ → E → E} {t_n dt : ℝ} {u_n : E}
    (hfg : ∀ q ∈ exSDCIterateEvalPoints p s f t_n dt u_n, g q.1 q.2 = f q.1 q.2) :
    exSDCIterate p s g t_n dt u_n = exSDCIterate p s f t_n dt u_n := by
  induction s with
  | zero => rw [exSDCIterate_zero, exSDCIterate_zero]; exact exSDGInit_congr_evalPoints p hfg
  | succ s ih =>
    rw [exSDCIterate_succ, exSDCIterate_succ, ih fun q hq ↦ hfg q (List.mem_append_left _ hq)]
    let U := exSDCIterate p s f t_n dt u_n
    have hq : ∀ j : Fin (p + 1), g (radauNode t_n dt p j) (U j) = f (radauNode t_n dt p j) (U j) :=
      fun j ↦ hfg _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    ext i; refine Fin.induction ?_ (fun m ihm ↦ ?_) i
    · rw [exSDCSweep_zero, exSDCSweep_zero]; congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hq j]
    · have hc : g (radauNode t_n dt p m.castSucc) (exSDCSweep p f t_n dt u_n U m.castSucc) =
          f (radauNode t_n dt p m.castSucc) (exSDCSweep p f t_n dt u_n U m.castSucc) :=
        hfg _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨m, rfl⟩)))
      rw [exSDCSweep_succ, exSDCSweep_succ, ihm, hc, hq m.castSucc]; congr 2
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hq j]

/-- `tvdRK3Step` depends on `f` solely through the `3` stage queries in `tvdRK3EvalPoints`. -/
theorem tvdRK3Step_congr_evalPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : ℝ → E → E} {t_n dt : ℝ} {u_n : E}
    (hfg : ∀ q ∈ tvdRK3EvalPoints f t_n dt u_n, g q.1 q.2 = f q.1 q.2) :
    tvdRK3Step g t_n dt u_n = tvdRK3Step f t_n dt u_n := by
  have hs1 : tvdRK3Stage1 g t_n dt u_n = tvdRK3Stage1 f t_n dt u_n := by
    rw [tvdRK3Stage1_def, tvdRK3Stage1_def, hfg (t_n, u_n) (by simp [tvdRK3EvalPoints])]
  have hs2 : tvdRK3Stage2 g t_n dt u_n = tvdRK3Stage2 f t_n dt u_n := by
    rw [tvdRK3Stage2_def, tvdRK3Stage2_def, hs1,
      hfg (t_n + dt, tvdRK3Stage1 f t_n dt u_n) (by simp [tvdRK3EvalPoints])]
  rw [tvdRK3Step_def, tvdRK3Step_def, hs2,
    hfg (t_n + (1 / 2 : ℝ) * dt, tvdRK3Stage2 f t_n dt u_n) (by simp [tvdRK3EvalPoints])]

/-- Per-step right-hand side evaluation count ratio invariance between `ExSDG_p^{2p}` /
`ExSDC_p^{2p}` and `TVD-RK3` on `dgSpatialOp`: across arbitrary spatial domains, mesh counts
`N₁, N₂ > 0`, time steps `dt₁, dt₂`, and modal states `u₁, u₂`, the per-step operator evaluation
ratio equals `(exSDGRhsEvalCount p (2 * p) : ℝ) / 3`, independent of `N` and `dt`. -/
theorem exSDG_rk3_step_cost_ratio_invariant (p : ℕ) (flux : ℝ → ℝ) (α : ℝ)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (t₁ dt₁ t₂ dt₂ : ℝ) (u₁ : EuclideanSpace ℝ (Fin (N₁ * (p + 1))))
    (u₂ : EuclideanSpace ℝ (Fin (N₂ * (p + 1)))) :
    let L₁ := fun _ : ℝ ↦ dgSpatialOp flux α a₁ b₁ hab₁ N₁ hN₁ p
    let L₂ := fun _ : ℝ ↦ dgSpatialOp flux α a₂ b₂ hab₂ N₂ hN₂ p
    ((exSDGIterateEvalPoints p (2 * p) L₁ t₁ dt₁ u₁).length : ℝ) /
        ((tvdRK3EvalPoints L₁ t₁ dt₁ u₁).length : ℝ) = (exSDGRhsEvalCount p (2 * p) : ℝ) / 3 ∧
    ((exSDGIterateEvalPoints p (2 * p) L₁ t₁ dt₁ u₁).length : ℝ) /
        ((tvdRK3EvalPoints L₁ t₁ dt₁ u₁).length : ℝ) =
      ((exSDGIterateEvalPoints p (2 * p) L₂ t₂ dt₂ u₂).length : ℝ) /
        ((tvdRK3EvalPoints L₂ t₂ dt₂ u₂).length : ℝ) ∧
    ((exSDCIterateEvalPoints p (2 * p) L₁ t₁ dt₁ u₁).length : ℝ) /
        ((tvdRK3EvalPoints L₁ t₁ dt₁ u₁).length : ℝ) = (exSDCRhsEvalCount p (2 * p) : ℝ) / 3 := by
  intro L₁ L₂
  simp [length_exSDGIterateEvalPoints, length_exSDCIterateEvalPoints, length_tvdRK3EvalPoints,
    exSDGRhsEvalCount_eq, exSDCRhsEvalCount_eq]

/-! ### 3. Coupled Space-Time DG + `ExSDG_p^{2p}` / `ExSDC_p^{2p}` Post-Processed Convergence -/

/-- Fully discrete modal DG trajectory advancing `u₀_h` by `ExSDG_p^{2p}` on `dgSpatialOp`. -/
def exSDGDGTrajectory (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) (p : ℕ) (dt : ℝ)
    (u₀_h : EuclideanSpace ℝ (Fin (N * (p + 1)))) : ℕ → EuclideanSpace ℝ (Fin (N * (p + 1))) :=
  exSDGTrajectory p (2 * p) (fun _ y ↦ dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p y) 0 dt u₀_h

/-- Fully discrete modal DG trajectory advancing `u₀_h` by repaired `ExSDC_p^{2p}` on
`dgSpatialOp`. -/
def exSDCDGTrajectory (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) (p : ℕ) (dt : ℝ)
    (u₀_h : EuclideanSpace ℝ (Fin (N * (p + 1)))) : ℕ → EuclideanSpace ℝ (Fin (N * (p + 1))) :=
  exSDCTrajectory p (2 * p) (fun _ y ↦ dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p y) 0 dt u₀_h

@[simp, grind =] theorem exSDGDGTrajectory_zero (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (p : ℕ) (dt : ℝ) (u₀_h : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    exSDGDGTrajectory c a b hab N hN p dt u₀_h 0 = u₀_h := rfl

@[simp, grind =] theorem exSDCDGTrajectory_zero (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N)
    (p : ℕ) (dt : ℝ) (u₀_h : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    exSDCDGTrajectory c a b hab N hN p dt u₀_h 0 = u₀_h := rfl

private lemma measurable_and_bdd_of_mem_periodicDGSpace {a b : ℝ} (hab : a < b) {N p : ℕ}
    (hN : 0 < N) {w : ℝ → ℝ} (hw : w ∈ periodicDGSpace a b N p) :
    AEStronglyMeasurable w volume ∧ ∃ M : ℝ, ∀ x : ℝ, |w x| ≤ M := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let w₀ : ℝ → ℝ := fun y ↦
    ∑ j : Fin N, (meshCellIco a b N j).indicator (fun z ↦ (cellPoly hw.2 j).eval z) y
  have hw_eq : w = fun x ↦ w₀ (a + Int.fract ((x - a) / L) * L) := funext fun x ↦ by
    let k : ℤ := ⌊(x - a) / L⌋
    let x₀ : ℝ := a + Int.fract ((x - a) / L) * L
    have hx_shift : x = x₀ + k • L := by
      have hmul : Int.fract ((x - a) / L) * L + (k : ℝ) * L = x - a := by
        rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ hL.ne']
      rw [zsmul_eq_mul]; linarith
    have hw_x : w x = w x₀ := by rw [hx_shift]; simpa [zsmul_eq_mul, L] using hw.1.int_mul k x₀
    have hm := Int.fract_div_mul_self_mem_Ico L (x - a) hL
    have hx₀_mem : x₀ ∈ Set.Ico a b :=
      ⟨by dsimp [x₀]; linarith [hm.1], by dsimp [x₀]; linarith [hm.2]⟩
    rw [← iUnion_meshCellIco hab hN] at hx₀_mem
    rcases Set.mem_iUnion.mp hx₀_mem with ⟨j, hj⟩
    rw [hw_x, eqOn_cellPoly_meshCellIco hw.2 j hj]
    dsimp only [w₀]; rw [Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem hj]
    · intro i _ hij
      have hdisj := pairwiseDisjoint_meshCellIco hab hN (Set.mem_univ i) (Set.mem_univ j) hij
      rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj.symm hj)]
    · intro hjm; exact absurd (Finset.mem_univ j) hjm
  have hw₀_meas : Measurable w₀ := Finset.measurable_sum _ fun j _ ↦ by
    rw [meshCellIco_def]
    exact (cellPoly hw.2 j).continuous.measurable.indicator measurableSet_Ico
  have hmeas : Measurable w := hw_eq ▸ hw₀_meas.comp (measurable_const.add
    ((measurable_fract.comp ((measurable_id.sub_const a).div_const L)).mul_const L))
  have hcell_bdd : ∀ j : Fin N, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Set.Icc a b,
      |(cellPoly hw.2 j).eval y| ≤ B := fun j ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (cellPoly hw.2 j).continuous.abs.continuousOn
    exact ⟨max B 0, le_max_right B 0, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_left B 0)⟩
  choose B hB_nn hB using hcell_bdd
  refine ⟨hmeas.aestronglyMeasurable, ∑ j : Fin N, B j, fun x ↦ ?_⟩
  let x₀ : ℝ := a + Int.fract ((x - a) / L) * L
  have hm := Int.fract_div_mul_self_mem_Ico L (x - a) hL
  have hx₀_icc : x₀ ∈ Set.Icc a b :=
    ⟨by dsimp [x₀]; linarith [hm.1], by dsimp [x₀, L] at *; linarith [hm.2]⟩
  rw [congrFun hw_eq x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : x₀ ∈ meshCellIco a b N j
  · rw [Set.indicator_of_mem hj]; exact hB j x₀ hx₀_icc
  · rw [Set.indicator_of_notMem hj, abs_zero]; exact hB_nn j

private lemma integrable_abs_scaledSIACKernel_sub (r m : ℕ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    Integrable (fun y : ℝ ↦ |scaledSIACKernel r (m + 1) h (x - y)|) := by
  have h1 := (integrable_scaledSIACKernel r m hh).abs.comp_sub_right x
  have hev : (fun y : ℝ ↦ |scaledSIACKernel r (m + 1) h (y - x)|) =
      fun y ↦ |scaledSIACKernel r (m + 1) h (x - y)| :=
    funext fun y ↦ by rw [show x - y = -(y - x) by ring, scaledSIACKernel_neg r (Nat.succ_pos m)]
  exact hev ▸ h1

private lemma integrable_scaledSIACKernel_sub_mul_of_bdd (r m : ℕ) {h : ℝ} (hh : h ≠ 0)
    {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hM : ∀ y : ℝ, |w y| ≤ M)
    (x : ℝ) : Integrable (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y) * w y) := by
  refine ((integrable_abs_scaledSIACKernel_sub r m hh x).mul_const M).mono'
    (((((measurable_siacKernel r (m + 1)).comp
      ((measurable_const.sub measurable_id).div_const h)).const_mul
        (1 / |h|)).aestronglyMeasurable).mul hw_meas) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)

private lemma aestronglyMeasurable_and_bdd_postProcess (r m : ℕ) {h : ℝ} (hh : h ≠ 0)
    {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w volume) {M : ℝ} (hM : ∀ y : ℝ, |w y| ≤ M) :
    AEStronglyMeasurable (postProcess r (m + 1) h w) volume ∧
      ∀ x : ℝ, |postProcess r (m + 1) h w x| ≤ M * siacKernelL1Norm r m := by
  refine ⟨((((measurable_siacKernel r (m + 1)).comp
      ((measurable_fst.sub measurable_snd).div_const h)).const_mul
        (1 / |h|)).aestronglyMeasurable.mul hw_meas.comp_snd).integral_prod_right', fun x ↦ ?_⟩
  rw [postProcess_apply]
  have h1 := integrable_scaledSIACKernel_sub_mul_of_bdd r m hh hw_meas hM x
  have hmono := integral_mono h1.abs ((integrable_abs_scaledSIACKernel_sub r m hh x).mul_const M)
    fun y ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
  have hneg : (∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)|) =
      ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x + y)| := by
    simpa [sub_eq_add_neg] using Measure.integral_comp_mul_left
      (fun t : ℝ ↦ |scaledSIACKernel r (m + 1) h (x + t)|) (-1)
  have heval : ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| * M = M * siacKernelL1Norm r m := by
    rw [integral_mul_const, hneg, integral_add_left_eq_self (μ := volume)
      (fun z ↦ |scaledSIACKernel r (m + 1) h z|) x, integral_abs_scaledSIACKernel r m hh, mul_comm]
  exact abs_integral_le_integral_abs.trans (hmono.trans heval.le)

private lemma intervalIntegral_postProcess_sub_dgModalEquiv_sq_le {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (p : ℕ) {h : ℝ} (hh : h ≠ 0)
    (c₁ c₂ : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    ∫ x in a..b, (postProcess (2 * p) (p + 1) h (dgModalEquiv hab hN p c₁ : ℝ → ℝ) x -
        postProcess (2 * p) (p + 1) h (dgModalEquiv hab hN p c₂ : ℝ → ℝ) x) ^ 2 ≤
      (siacKernelL1Norm (2 * p) p) ^ 2 * ‖c₁ - c₂‖ ^ 2 := by
  let d : ℝ → ℝ := (dgModalEquiv hab hN p (c₁ - c₂) : ℝ → ℝ)
  have hd_mem : d ∈ periodicDGSpace a b N p := (dgModalEquiv hab hN p (c₁ - c₂)).2
  obtain ⟨hm₁, M₁, hM₁⟩ := measurable_and_bdd_of_mem_periodicDGSpace hab hN
    (dgModalEquiv hab hN p c₁).2
  obtain ⟨hm₂, M₂, hM₂⟩ := measurable_and_bdd_of_mem_periodicDGSpace hab hN
    (dgModalEquiv hab hN p c₂).2
  have hsub_pt : ∀ x : ℝ, postProcess (2 * p) (p + 1) h (dgModalEquiv hab hN p c₁ : ℝ → ℝ) x -
      postProcess (2 * p) (p + 1) h (dgModalEquiv hab hN p c₂ : ℝ → ℝ) x =
      postProcess (2 * p) (p + 1) h d x := fun x ↦ by
    rw [postProcess_apply, postProcess_apply, postProcess_apply,
      ← integral_sub (integrable_scaledSIACKernel_sub_mul_of_bdd (2 * p) p hh hm₁ hM₁ x)
        (integrable_scaledSIACKernel_sub_mul_of_bdd (2 * p) p hh hm₂ hM₂ x)]
    have hd_eq : (dgModalEquiv hab hN p c₁ : ℝ → ℝ) - (dgModalEquiv hab hN p c₂ : ℝ → ℝ) = d := by
      dsimp [d]; rw [map_sub]; rfl
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← mul_sub, ← Pi.sub_apply, hd_eq]
  simp_rw [hsub_pt]
  have hL : 0 < b - a := sub_pos.mpr hab
  have hd_per : Function.Periodic d (b - a) := hd_mem.1
  have hpost_per := periodic_postProcess (2 * p) (p + 1) h hd_per
  have hshift1 : ∫ x in a..b, (postProcess (2 * p) (p + 1) h d x) ^ 2 =
      ∫ x in (0 : ℝ)..(b - a), (postProcess (2 * p) (p + 1) h d x) ^ 2 := by
    have hp : Function.Periodic (fun x ↦ (postProcess (2 * p) (p + 1) h d x) ^ 2) (b - a) :=
      fun x ↦ by dsimp only; rw [hpost_per x]
    simpa [show a + (b - a) = b by ring] using hp.intervalIntegral_add_eq a 0
  have hshift2 : ∫ x in (0 : ℝ)..(b - a), (d x) ^ 2 = ∫ x in a..b, (d x) ^ 2 := by
    have hp : Function.Periodic (fun x ↦ (d x) ^ 2) (b - a) := fun x ↦ by dsimp only; rw [hd_per x]
    simpa [show a + (b - a) = b by ring] using hp.intervalIntegral_add_eq 0 a
  obtain ⟨hd_meas, hd_bdd⟩ := measurable_and_bdd_of_mem_periodicDGSpace hab hN hd_mem
  rw [hshift1]
  refine (intervalIntegral_postProcess_sq_le (2 * p) p hh hL hd_per hd_meas hd_bdd).trans ?_
  rw [hshift2, integral_dgModalEquiv_sq hab hN p (c₁ - c₂)]

private lemma contDiff_dgLinearRHS (c a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) (p : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry
      (fun _ : ℝ ↦ dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p)) := by
  rw [show Function.uncurry (fun _ : ℝ ↦ dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p) =
    (dgLinearSpatialCLM c a b hab N hN p) ∘ Prod.snd from
    funext fun ⟨_, y⟩ ↦ (dgLinearSpatialCLM_apply c a b hab N hN p y).symm]
  exact (dgLinearSpatialCLM c a b hab N hN p).contDiff.comp contDiff_snd

private lemma coupled_temporal_error_le_aux {c a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    {T : ℝ} (hT : 0 < T) {u₀ : ℝ → ℝ} {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h)
    (traj : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1))) → ℕ → EuclideanSpace ℝ (Fin (N * (p + 1))))
    (hconv : ∀ {v₀ : EuclideanSpace ℝ (Fin (N * (p + 1)))}
      {cm : ℝ → EuclideanSpace ℝ (Fin (N * (p + 1)))},
      IsODESolution (fun _ y ↦ dgSpatialOp (fun w ↦ c * w) |c| a b hab N hN p y) T v₀ cm →
      ∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ ∀ M : ℕ, 1 ≤ M → T / (M : ℝ) ≤ h₀ → ∀ n ≤ M,
        ‖traj (T / (M : ℝ)) v₀ n - cm ((n : ℝ) * (T / (M : ℝ)))‖ ≤
          C * (T / (M : ℝ)) ^ (2 * p + 1)) :
    let u₀_h := dgModalAnalysis hN p (dgL2Proj hab hN p u₀)
    ∃ (C_t h₀ : ℝ), 0 ≤ C_t ∧ 0 < h₀ ∧ ∀ {h : ℝ}, h ≠ 0 → ∀ (M : ℕ), 1 ≤ M →
      let dt := T / (M : ℝ)
      dt ≤ h₀ →
      (∀ n ≤ M, ∫ x in a..b, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y ((n : ℝ) * dt)) x -
          postProcess (2 * p) (p + 1) h
            (fun y ↦ (dgModalEquiv hab hN p (traj dt u₀_h n) : ℝ → ℝ) y) x) ^ 2 ≤
        C_t * dt ^ (2 * (2 * p + 1))) ∧
      (∫ x in a..b, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T) x -
          postProcess (2 * p) (p + 1) h
            (fun y ↦ (dgModalEquiv hab hN p (traj dt u₀_h M) : ℝ → ℝ) y) x) ^ 2 ≤
        C_t * dt ^ (2 * (2 * p + 1))) := by
  intro u₀_h
  obtain ⟨cm, hcm0, hu_eq, hcm_ode⟩ :=
    exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  obtain ⟨C, h₀, _, hh₀, herr⟩ := hconv ⟨hT, hcm0, hcm_ode⟩
  let Knorm := siacKernelL1Norm (2 * p) p
  refine ⟨Knorm ^ 2 * C ^ 2, h₀, by positivity, hh₀, ?_⟩
  intro h hh M hM dt hdt_le
  have hstep : ∀ n ≤ M, ∫ x in a..b,
      (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y ((n : ℝ) * dt)) x -
        postProcess (2 * p) (p + 1) h
          (fun y ↦ (dgModalEquiv hab hN p (traj dt u₀_h n) : ℝ → ℝ) y) x) ^ 2 ≤
      (Knorm ^ 2 * C ^ 2) * dt ^ (2 * (2 * p + 1)) := fun n hnM ↦ by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hdt_pos : 0 < dt := div_pos hT hM_pos
    have htn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hdt_pos.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnM) hdt_pos.le).trans_eq
        (mul_div_cancel₀ T hM_pos.ne')⟩
    rw [show (fun y ↦ u_h y ((n : ℝ) * dt)) = (dgModalEquiv hab hN p (cm ((n : ℝ) * dt)) : ℝ → ℝ)
      from funext fun y ↦ hu_eq ((n : ℝ) * dt) htn_mem y]
    have h1 := intervalIntegral_postProcess_sub_dgModalEquiv_sq_le hab hN p hh
      (cm ((n : ℝ) * dt)) (traj dt u₀_h n)
    have h2 : ‖cm ((n : ℝ) * dt) - traj dt u₀_h n‖ ≤ C * dt ^ (2 * p + 1) := by
      rw [norm_sub_rev]; exact herr M hM hdt_le n hnM
    have h2_sq : ‖cm ((n : ℝ) * dt) - traj dt u₀_h n‖ ^ 2 ≤ C ^ 2 * dt ^ (2 * (2 * p + 1)) :=
      (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq
        (by rw [mul_pow, ← pow_mul, mul_comm (2 * p + 1) 2])
    exact h1.trans ((mul_le_mul_of_nonneg_left h2_sq (sq_nonneg Knorm)).trans_eq (by ring))
  have hMT : (M : ℝ) * dt = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (by omega))
  exact ⟨hstep, by simpa [hMT] using hstep M le_rfl⟩

/-- Coupled temporal superconvergence for `ExSDG_p^{2p}` + SIAC post-processing: bounds the
$L^2([a, b])$ squared difference between the post-processed semi-discrete solution and the
post-processed `exSDGDGTrajectory` by `C_t * dt ^ (2 * (2 * p + 1))`. -/
theorem exSDGDG_coupled_temporal_error_le {c a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    {T : ℝ} (hT : 0 < T) {u₀ : ℝ → ℝ} {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    let u₀_h := dgModalAnalysis hN p (dgL2Proj hab hN p u₀)
    ∃ (C_t h₀ : ℝ), 0 ≤ C_t ∧ 0 < h₀ ∧ ∀ {h : ℝ}, h ≠ 0 → ∀ (M : ℕ), 1 ≤ M →
      let dt := T / (M : ℝ)
      dt ≤ h₀ →
      (∀ n ≤ M, ∫ x in a..b, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y ((n : ℝ) * dt)) x -
          postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv hab hN p
            (exSDGDGTrajectory c a b hab N hN p dt u₀_h n) : ℝ → ℝ) y) x) ^ 2 ≤
        C_t * dt ^ (2 * (2 * p + 1))) ∧
      (∫ x in a..b, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T) x -
          postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv hab hN p
            (exSDGDGTrajectory c a b hab N hN p dt u₀_h M) : ℝ → ℝ) y) x) ^ 2 ≤
        C_t * dt ^ (2 * (2 * p + 1))) :=
  coupled_temporal_error_le_aux hab hN p hT hsol (exSDGDGTrajectory c a b hab N hN p)
    fun hu ↦ exSDG_two_mul_global_error_le p (contDiff_dgLinearRHS c a b hab N hN p) hu

/-- Coupled temporal superconvergence for repaired `ExSDC_p^{2p}` + SIAC post-processing: bounds
the $L^2([a, b])$ squared difference between the post-processed semi-discrete solution and the
post-processed `exSDCDGTrajectory` by `C_t * dt ^ (2 * (2 * p + 1))`. -/
theorem exSDCDG_coupled_temporal_error_le {c a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    {T : ℝ} (hT : 0 < T) {u₀ : ℝ → ℝ} {u_h : ℝ → ℝ → ℝ}
    (hsol : IsSemiDiscreteLinearDGSolution c a b hab N hN p T u₀ u_h) :
    let u₀_h := dgModalAnalysis hN p (dgL2Proj hab hN p u₀)
    ∃ (C_t h₀ : ℝ), 0 ≤ C_t ∧ 0 < h₀ ∧ ∀ {h : ℝ}, h ≠ 0 → ∀ (M : ℕ), 1 ≤ M →
      let dt := T / (M : ℝ)
      dt ≤ h₀ →
      (∀ n ≤ M, ∫ x in a..b, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y ((n : ℝ) * dt)) x -
          postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv hab hN p
            (exSDCDGTrajectory c a b hab N hN p dt u₀_h n) : ℝ → ℝ) y) x) ^ 2 ≤
        C_t * dt ^ (2 * (2 * p + 1))) ∧
      (∫ x in a..b, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T) x -
          postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv hab hN p
            (exSDCDGTrajectory c a b hab N hN p dt u₀_h M) : ℝ → ℝ) y) x) ^ 2 ≤
        C_t * dt ^ (2 * (2 * p + 1))) :=
  coupled_temporal_error_le_aux hab hN p hT hsol (exSDCDGTrajectory c a b hab N hN p)
    fun hu ↦ exSDC_two_mul_global_error_le p (contDiff_dgLinearRHS c a b hab N hN p) hu

private lemma intervalIntegrable_sub_sq_of_bdd_on {a b : ℝ} (hab : a ≤ b)
    {g₁ g₂ : ℝ → ℝ} (hm₁ : AEStronglyMeasurable g₁ volume) (hm₂ : AEStronglyMeasurable g₂ volume)
    {B₁ B₂ : ℝ} (hB₁ : ∀ x ∈ Set.Icc a b, |g₁ x| ≤ B₁) (hB₂ : ∀ x ∈ Set.Icc a b, |g₂ x| ≤ B₂) :
    IntervalIntegrable (fun x ↦ (g₁ x - g₂ x) ^ 2) volume a b := by
  refine (intervalIntegrable_const (c := (B₁ + B₂) ^ 2)).mono_fun'
    ((hm₁.sub hm₂).pow 2).restrict ?_
  rw [Set.uIoc_of_le hab]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ ?_)
  have hx_icc : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
  dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans (add_le_add (hB₁ x hx_icc) (hB₂ x hx_icc))) 2

/-- Space-time $L^2([a, b])$ error combiner for SIAC post-processed linear advection: combining a
semi-discrete spatial bound `C_x * h ^ (2 * (2 * p + 1))` and a fully discrete temporal bound
`C_t * dt ^ (2 * (2 * p + 1))` yields
`2 * C_x * h ^ (2 * (2 * p + 1)) + 2 * C_t * dt ^ (2 * (2 * p + 1))`. -/
theorem coupled_postProcessed_error_le_of_semiDiscrete {c a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 0 < N) {p : ℕ} {T h dt C_x C_t : ℝ} (hh : h ≠ 0) {u₀ : ℝ → ℝ} (hu₀ : Continuous u₀)
    {u_h : ℝ → ℝ → ℝ} (hu_h : (fun y ↦ u_h y T) ∈ periodicDGSpace a b N p)
    {u_h_full : ℝ → ℝ} (hu_full : u_h_full ∈ periodicDGSpace a b N p)
    (hspace : ∫ x in a..b, (linearAdvectionSol c u₀ x T -
        postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T) x) ^ 2 ≤ C_x * h ^ (2 * (2 * p + 1)))
    (htime : ∫ x in a..b, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T) x -
        postProcess (2 * p) (p + 1) h (fun y ↦ u_h_full y) x) ^ 2 ≤ C_t * dt ^ (2 * (2 * p + 1))) :
    ∫ x in a..b, (linearAdvectionSol c u₀ x T -
        postProcess (2 * p) (p + 1) h (fun y ↦ u_h_full y) x) ^ 2 ≤
      2 * C_x * h ^ (2 * (2 * p + 1)) + 2 * C_t * dt ^ (2 * (2 * p + 1)) := by
  let g₀ : ℝ → ℝ := fun x ↦ linearAdvectionSol c u₀ x T
  let g₁ : ℝ → ℝ := postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T)
  let g₂ : ℝ → ℝ := postProcess (2 * p) (p + 1) h (fun y ↦ u_h_full y)
  have hg₀_cont : Continuous g₀ := hu₀.comp (continuous_id.sub continuous_const)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hg₀_cont.abs.continuousOn
  have hg₀_bdd : ∀ x ∈ Set.Icc a b, |g₀ x| ≤ max B₀ 0 :=
    fun x hx ↦ (hB₀ ⟨x, hx, rfl⟩).trans (le_max_left B₀ 0)
  obtain ⟨hm_uh, M₁, hM₁⟩ := measurable_and_bdd_of_mem_periodicDGSpace hab hN hu_h
  obtain ⟨hm_uf, M₂, hM₂⟩ := measurable_and_bdd_of_mem_periodicDGSpace hab hN hu_full
  obtain ⟨hg₁_meas, hg₁_bdd⟩ := aestronglyMeasurable_and_bdd_postProcess (2 * p) p hh hm_uh hM₁
  obtain ⟨hg₂_meas, hg₂_bdd⟩ := aestronglyMeasurable_and_bdd_postProcess (2 * p) p hh hm_uf hM₂
  have hint_lhs := intervalIntegrable_sub_sq_of_bdd_on hab.le
    hg₀_cont.measurable.aestronglyMeasurable hg₂_meas hg₀_bdd (fun x _ ↦ hg₂_bdd x)
  have hint_s := intervalIntegrable_sub_sq_of_bdd_on hab.le
    hg₀_cont.measurable.aestronglyMeasurable hg₁_meas hg₀_bdd (fun x _ ↦ hg₁_bdd x)
  have hint_t := intervalIntegrable_sub_sq_of_bdd_on hab.le hg₁_meas hg₂_meas
    (fun x _ ↦ hg₁_bdd x) (fun x _ ↦ hg₂_bdd x)
  have hmono := intervalIntegral.integral_mono_on hab.le hint_lhs
    ((hint_s.const_mul 2).add (hint_t.const_mul 2)) fun x _ ↦ by
      linarith [sq_nonneg ((g₀ x - g₁ x) - (g₁ x - g₂ x))]
  rw [intervalIntegral.integral_add (hint_s.const_mul 2) (hint_t.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  calc ∫ x in a..b, (g₀ x - g₂ x) ^ 2
      ≤ 2 * (∫ x in a..b, (g₀ x - g₁ x) ^ 2) + 2 * ∫ x in a..b, (g₁ x - g₂ x) ^ 2 := hmono
    _ ≤ 2 * (C_x * h ^ (2 * (2 * p + 1))) + 2 * (C_t * dt ^ (2 * (2 * p + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left hspace zero_le_two)
          (mul_le_mul_of_nonneg_left htime zero_le_two)
    _ = 2 * C_x * h ^ (2 * (2 * p + 1)) + 2 * C_t * dt ^ (2 * (2 * p + 1)) := by ring

/-- **End-to-end space-time $O(h^{2p+1} + \Delta t^{2p+1})$ superconvergence for `ExSDG_p^{2p}` +
SIAC post-processing**: for any $(b - a)$-periodic initial profile $u_0 \in C^{2p+3}(\mathbb{R})$ on
`[a, b] × [0, T]` (`a < b`, `0 < N`, `0 < T`), the SIAC post-processed fully discrete
`exSDGDGTrajectory` satisfies an unconditional $O(h^{2(2p+1)} + \Delta t^{2(2p+1)})$ squared
$L^2([a, b])$ error bound against the exact solution `linearAdvectionSol c u₀ · T`. -/
theorem exSDGDG_postProcessed_total_error_le (c : ℝ) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {T : ℝ} (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀_per : Function.Periodic u₀ (b - a))
    (hu₀ : ContDiff ℝ ((2 * p + 3 : ℕ)) u₀) :
    let h := meshWidth a b N
    let u₀_h := dgModalAnalysis hN p (dgL2Proj hab hN p u₀)
    let C_x := dgPostProcessErrorConst p (b - a) c T *
      ((∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
        c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2)
    ∃ (C_t h₀ : ℝ), 0 ≤ C_t ∧ 0 < h₀ ∧ ∀ (M : ℕ), 1 ≤ M →
      let dt := T / (M : ℝ)
      dt ≤ h₀ →
      ∫ x in a..b, (linearAdvectionSol c u₀ x T -
          postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv hab hN p
            (exSDGDGTrajectory c a b hab N hN p dt u₀_h M) : ℝ → ℝ) y) x) ^ 2 ≤
        2 * C_x * h ^ (2 * (2 * p + 1)) + 2 * C_t * dt ^ (2 * (2 * p + 1)) := by
  intro h u₀_h C_x
  obtain ⟨u_h, hsol⟩ := exists_isSemiDiscreteLinearDGSolution c hab hN p hT.le u₀
  obtain ⟨cm, _, hu_eq, _⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  have huh_mem : (fun y ↦ u_h y T) ∈ periodicDGSpace a b N p := by
    have : (fun y ↦ u_h y T) = (dgModalEquiv hab hN p (cm T) : ℝ → ℝ) :=
      funext fun y ↦ hu_eq T ⟨hT.le, le_rfl⟩ y
    exact this ▸ (dgModalEquiv hab hN p (cm T)).2
  have hspace : ∫ x in a..b, (linearAdvectionSol c u₀ x T -
      postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T) x) ^ 2 ≤ C_x * h ^ (2 * (2 * p + 1)) := by
    refine (linearAdvection_postProcessed_l2_sq_error_le c hab hN p hu₀_per hu₀ hsol).trans_eq ?_
    dsimp only [C_x, h]; ring
  obtain ⟨C_t, h₀, hCt, hh₀, htime⟩ := exSDGDG_coupled_temporal_error_le hab hN p hT hsol
  have hh_ne : h ≠ 0 := (meshWidth_pos hab hN).ne'
  refine ⟨C_t, h₀, hCt, hh₀, ?_⟩
  intro M hM dt hdt
  exact coupled_postProcessed_error_le_of_semiDiscrete hab hN hh_ne hu₀.continuous huh_mem
    (dgModalEquiv hab hN p (exSDGDGTrajectory c a b hab N hN p dt u₀_h M)).2
    hspace (htime hh_ne M hM hdt).2

/-- **End-to-end space-time $O(h^{2p+1} + \Delta t^{2p+1})$ superconvergence for repaired
`ExSDC_p^{2p}` + SIAC post-processing**: for any $(b - a)$-periodic initial profile
$u_0 \in C^{2p+3}(\mathbb{R})$ on `[a, b] × [0, T]` (`a < b`, `0 < N`, `0 < T`), the SIAC
post-processed fully discrete `exSDCDGTrajectory` satisfies an unconditional
$O(h^{2(2p+1)} + \Delta t^{2(2p+1)})$ squared $L^2([a, b])$ error bound against the exact solution
`linearAdvectionSol c u₀ · T`. -/
theorem exSDCDG_postProcessed_total_error_le (c : ℝ) {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (p : ℕ) {T : ℝ} (hT : 0 < T) {u₀ : ℝ → ℝ} (hu₀_per : Function.Periodic u₀ (b - a))
    (hu₀ : ContDiff ℝ ((2 * p + 3 : ℕ)) u₀) :
    let h := meshWidth a b N
    let u₀_h := dgModalAnalysis hN p (dgL2Proj hab hN p u₀)
    let C_x := dgPostProcessErrorConst p (b - a) c T *
      ((∫ x in a..b, (iteratedDeriv (2 * p + 2) u₀ x) ^ 2) +
        c ^ 2 * T ^ 2 * ∫ x in a..b, (iteratedDeriv (2 * p + 3) u₀ x) ^ 2)
    ∃ (C_t h₀ : ℝ), 0 ≤ C_t ∧ 0 < h₀ ∧ ∀ (M : ℕ), 1 ≤ M →
      let dt := T / (M : ℝ)
      dt ≤ h₀ →
      ∫ x in a..b, (linearAdvectionSol c u₀ x T -
          postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv hab hN p
            (exSDCDGTrajectory c a b hab N hN p dt u₀_h M) : ℝ → ℝ) y) x) ^ 2 ≤
        2 * C_x * h ^ (2 * (2 * p + 1)) + 2 * C_t * dt ^ (2 * (2 * p + 1)) := by
  intro h u₀_h C_x
  obtain ⟨u_h, hsol⟩ := exists_isSemiDiscreteLinearDGSolution c hab hN p hT.le u₀
  obtain ⟨cm, _, hu_eq, _⟩ := exists_modal_trajectory_of_isSemiDiscreteLinearDGSolution hsol
  have huh_mem : (fun y ↦ u_h y T) ∈ periodicDGSpace a b N p := by
    have : (fun y ↦ u_h y T) = (dgModalEquiv hab hN p (cm T) : ℝ → ℝ) :=
      funext fun y ↦ hu_eq T ⟨hT.le, le_rfl⟩ y
    exact this ▸ (dgModalEquiv hab hN p (cm T)).2
  have hspace : ∫ x in a..b, (linearAdvectionSol c u₀ x T -
      postProcess (2 * p) (p + 1) h (fun y ↦ u_h y T) x) ^ 2 ≤ C_x * h ^ (2 * (2 * p + 1)) := by
    refine (linearAdvection_postProcessed_l2_sq_error_le c hab hN p hu₀_per hu₀ hsol).trans_eq ?_
    dsimp only [C_x, h]; ring
  obtain ⟨C_t, h₀, hCt, hh₀, htime⟩ := exSDCDG_coupled_temporal_error_le hab hN p hT hsol
  have hh_ne : h ≠ 0 := (meshWidth_pos hab hN).ne'
  refine ⟨C_t, h₀, hCt, hh₀, ?_⟩
  intro M hM dt hdt
  exact coupled_postProcessed_error_le_of_semiDiscrete hab hN hh_ne hu₀.continuous huh_mem
    (dgModalEquiv hab hN p (exSDCDGTrajectory c a b hab N hN p dt u₀_h M)).2
    hspace (htime hh_ne M hM hdt).2

/-! ### 4. Section 5 Numerical Benchmark Equations -/

/-- Coupled temporal superconvergence on the unit-interval constant-coefficient linear advection
benchmark `[0, 1] × [0, 1]` with `c = 1`, `sinAdvectionInit`, and CFL step
`dt_cfl = 0.1 * meshWidth 0 1 N` (`10 * N` steps to `T = 1`): establishes the exact PDE solution,
semi-discrete DG existence, uniform `O(dt ^ (2 * (2 * p + 1)))` temporal bounds across all integer
sub-steps `dt = dt_cfl / k ≤ h₀`, and the `k = 1` CFL bound at `dt = 0.1 * meshWidth 0 1 N`. -/
theorem linearBenchmark_coupled_temporal_error_le {N : ℕ} (hN : 0 < N) (p : ℕ) :
    let h := meshWidth 0 1 N
    let dt_cfl := 0.1 * h
    let u₀_h := dgModalAnalysis hN p (dgL2Proj zero_lt_one hN p sinAdvectionInit)
    IsConservationLawSolution id 0 1 1 (linearAdvectionSol 1 sinAdvectionInit) ∧
    (∃ u_h : ℝ → ℝ → ℝ,
      IsSemiDiscreteLinearDGSolution 1 0 1 zero_lt_one N hN p 1 sinAdvectionInit u_h ∧
      ∃ (C_t h₀ : ℝ), 0 ≤ C_t ∧ 0 < h₀ ∧
        (∀ (k : ℕ), 1 ≤ k →
          let dt := dt_cfl / (k : ℝ)
          dt ≤ h₀ →
          ∫ x in (0 : ℝ)..1, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y 1) x -
              postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv zero_lt_one hN p
                (exSDGDGTrajectory 1 0 1 zero_lt_one N hN p dt u₀_h (k * (10 * N))) : ℝ → ℝ)
                y) x) ^ 2 ≤ C_t * dt ^ (2 * (2 * p + 1)) ∧
          ∫ x in (0 : ℝ)..1, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y 1) x -
              postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv zero_lt_one hN p
                (exSDCDGTrajectory 1 0 1 zero_lt_one N hN p dt u₀_h (k * (10 * N))) : ℝ → ℝ)
                y) x) ^ 2 ≤ C_t * dt ^ (2 * (2 * p + 1))) ∧
        (dt_cfl ≤ h₀ →
          ∫ x in (0 : ℝ)..1, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y 1) x -
              postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv zero_lt_one hN p
                (exSDGDGTrajectory 1 0 1 zero_lt_one N hN p dt_cfl u₀_h (10 * N)) : ℝ → ℝ)
                y) x) ^ 2 ≤ C_t * dt_cfl ^ (2 * (2 * p + 1)) ∧
          ∫ x in (0 : ℝ)..1, (postProcess (2 * p) (p + 1) h (fun y ↦ u_h y 1) x -
              postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv zero_lt_one hN p
                (exSDCDGTrajectory 1 0 1 zero_lt_one N hN p dt_cfl u₀_h (10 * N)) : ℝ → ℝ)
                y) x) ^ 2 ≤ C_t * dt_cfl ^ (2 * (2 * p + 1)))) := by
  intro h dt_cfl u₀_h
  have hpde := (isConservationLawSolution_sinAdvection (T := 1) zero_le_one).1
  obtain ⟨u_h, hsol⟩ :=
    exists_isSemiDiscreteLinearDGSolution 1 zero_lt_one hN p zero_le_one sinAdvectionInit
  obtain ⟨C₁, h₁, hC₁, hh₁, hSDG⟩ :=
    exSDGDG_coupled_temporal_error_le zero_lt_one hN p zero_lt_one hsol
  obtain ⟨C₂, h₂, hC₂, hh₂, hSDC⟩ :=
    exSDCDG_coupled_temporal_error_le zero_lt_one hN p zero_lt_one hsol
  have hh_pos : 0 < h := meshWidth_pos zero_lt_one hN
  refine ⟨hpde, u_h, hsol, max C₁ C₂, min h₁ h₂, le_max_of_le_left hC₁, lt_min hh₁ hh₂, ?_⟩
  refine (and_iff_left_of_imp fun hsub hcfl ↦ by
    simpa using hsub 1 le_rfl (by simpa using hcfl)).mpr ?_
  intro k hk dt hdt_le
  let M : ℕ := k * (10 * N)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hdt_eq : dt = (1 : ℝ) / (M : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [dt, dt_cfl, h, M]; rw [meshWidth_def]; push_cast; field_simp [hk0, hN0]; norm_num
  have hdt_nn : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
  rw [hdt_eq] at hdt_le ⊢
  exact ⟨((hSDG hh_pos.ne' M hM1 (hdt_le.trans (min_le_left _ _))).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hdt_nn _)),
    ((hSDC hh_pos.ne' M hM1 (hdt_le.trans (min_le_right _ _))).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hdt_nn _))⟩

/-- **Unit-interval linear advection benchmark end-to-end post-processed space-time
superconvergence**: on `[0, 1] × [0, 1]` with `c = 1`, `sinAdvectionInit`
(`∫_0^1 sin^2(2π x) dx = 1/2`), and CFL step `dt_cfl = 0.1 * meshWidth 0 1 N`, both
`exSDGDGTrajectory` and `exSDCDGTrajectory` achieve $O(h^{2(2p+1)} + \Delta t^{2(2p+1)})$ total
squared $L^2([0, 1])$ error against the exact solution `linearAdvectionSol 1 sinAdvectionInit · 1`
across all sub-steps `dt = dt_cfl / k ≤ h₀`. -/
theorem linearBenchmark_postProcessed_total_error_le {N : ℕ} (hN : 0 < N) (p : ℕ) :
    let h := meshWidth 0 1 N
    let dt_cfl := 0.1 * h
    let u₀_h := dgModalAnalysis hN p (dgL2Proj zero_lt_one hN p sinAdvectionInit)
    let C_x := dgPostProcessErrorConst p 1 1 1 *
      ((∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * p + 2) sinAdvectionInit x) ^ 2) +
        ∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * p + 3) sinAdvectionInit x) ^ 2)
    IsConservationLawSolution id 0 1 1 (linearAdvectionSol 1 sinAdvectionInit) ∧
    (∫ x in (0 : ℝ)..1, (sinAdvectionInit x) ^ 2) = 1 / 2 ∧
    ∃ (C_t h₀ : ℝ), 0 ≤ C_t ∧ 0 < h₀ ∧
      ∀ (k : ℕ), 1 ≤ k →
        let dt := dt_cfl / (k : ℝ)
        dt ≤ h₀ →
        ∫ x in (0 : ℝ)..1, (linearAdvectionSol 1 sinAdvectionInit x 1 -
            postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv zero_lt_one hN p
              (exSDGDGTrajectory 1 0 1 zero_lt_one N hN p dt u₀_h (k * (10 * N))) : ℝ → ℝ)
              y) x) ^ 2 ≤
          2 * C_x * h ^ (2 * (2 * p + 1)) + 2 * C_t * dt ^ (2 * (2 * p + 1)) ∧
        ∫ x in (0 : ℝ)..1, (linearAdvectionSol 1 sinAdvectionInit x 1 -
            postProcess (2 * p) (p + 1) h (fun y ↦ (dgModalEquiv zero_lt_one hN p
              (exSDCDGTrajectory 1 0 1 zero_lt_one N hN p dt u₀_h (k * (10 * N))) : ℝ → ℝ)
              y) x) ^ 2 ≤
          2 * C_x * h ^ (2 * (2 * p + 1)) + 2 * C_t * dt ^ (2 * (2 * p + 1)) := by
  intro h dt_cfl u₀_h C_x
  have hpde := (isConservationLawSolution_sinAdvection (T := 1) zero_le_one).1
  have hcd : ContDiff ℝ ((2 * p + 3 : ℕ)) sinAdvectionInit :=
    contDiff_sinAdvectionInit.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * p + 3 : ℕ) : ℕ∞) ≤ ⊤))
  obtain ⟨C₁, h₁, hC₁, hh₁, hSDG⟩ :=
    exSDGDG_postProcessed_total_error_le 1 zero_lt_one hN p zero_lt_one
      periodic_sinAdvectionInit hcd
  obtain ⟨C₂, h₂, hC₂, hh₂, hSDC⟩ :=
    exSDCDG_postProcessed_total_error_le 1 zero_lt_one hN p zero_lt_one
      periodic_sinAdvectionInit hcd
  refine ⟨hpde, integral_sinAdvectionInit_sq, max C₁ C₂, min h₁ h₂, le_max_of_le_left hC₁,
    lt_min hh₁ hh₂, ?_⟩
  intro k hk dt hdt_le
  let M : ℕ := k * (10 * N)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hdt_eq : dt = (1 : ℝ) / (M : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [dt, dt_cfl, h, M]; rw [meshWidth_def]; push_cast; field_simp [hk0, hN0]; norm_num
  have hdt_nn : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
  rw [hdt_eq] at hdt_le ⊢
  have hCx_eq : dgPostProcessErrorConst p (1 - 0) 1 1 *
      ((∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * p + 2) sinAdvectionInit x) ^ 2) +
        1 ^ 2 * 1 ^ 2 * ∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * p + 3) sinAdvectionInit x) ^ 2) =
      C_x := by dsimp only [C_x]; rw [sub_zero]; ring
  have h1 := hSDG M hM1 (hdt_le.trans (min_le_left _ _))
  have h2 := hSDC M hM1 (hdt_le.trans (min_le_right _ _))
  rw [hCx_eq] at h1 h2
  exact ⟨h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two) (pow_nonneg hdt_nn _))),
    h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two) (pow_nonneg hdt_nn _)))⟩

/-- Variable advection speed `a(x, t) = 2 + sin(2π(x + t))`. -/
def varAdvectionCoeff (x t : ℝ) : ℝ := 2 + Real.sin (2 * Real.pi * (x + t))

/-- Exact manufactured solution `u(x, t) = sin(2π(x - t))` for variable-coefficient advection. -/
def varAdvectionExact (x t : ℝ) : ℝ := Real.sin (2 * Real.pi * (x - t))

/-- Nonhomogeneous source term `f(x, t) = u_t(x, t) + (a(·, t) u(·, t))_x(x)`. -/
def varAdvectionForcing (x t : ℝ) : ℝ :=
  deriv (fun s ↦ varAdvectionExact x s) t +
    deriv (fun y ↦ varAdvectionCoeff y t * varAdvectionExact y t) x

@[simp] theorem varAdvectionCoeff_apply (x t : ℝ) :
    varAdvectionCoeff x t = 2 + Real.sin (2 * Real.pi * (x + t)) := rfl

@[simp] theorem varAdvectionExact_apply (x t : ℝ) :
    varAdvectionExact x t = Real.sin (2 * Real.pi * (x - t)) := rfl

theorem varAdvectionForcing_def (x t : ℝ) :
    varAdvectionForcing x t = deriv (fun s ↦ varAdvectionExact x s) t +
      deriv (fun y ↦ varAdvectionCoeff y t * varAdvectionExact y t) x := rfl

private lemma hasDerivAt_varAdvectionExact_time (x t : ℝ) :
    HasDerivAt (fun s ↦ varAdvectionExact x s)
      (-(2 * Real.pi) * Real.cos (2 * Real.pi * (x - t))) t :=
  ((((hasDerivAt_id t).const_sub x).const_mul (2 * Real.pi)).sin).congr_deriv (by
    dsimp only [id]; ring_nf)

private lemma hasDerivAt_varAdvectionFlux_space (x t : ℝ) :
    HasDerivAt (fun y ↦ varAdvectionCoeff y t * varAdvectionExact y t)
      (2 * Real.pi * Real.cos (2 * Real.pi * (x + t)) * Real.sin (2 * Real.pi * (x - t)) +
        (2 + Real.sin (2 * Real.pi * (x + t))) *
          (2 * Real.pi * Real.cos (2 * Real.pi * (x - t)))) x := by
  have ha : HasDerivAt (fun y ↦ varAdvectionCoeff y t)
      (2 * Real.pi * Real.cos (2 * Real.pi * (x + t))) x :=
    (((((hasDerivAt_id x).add_const t).const_mul (2 * Real.pi)).sin).const_add 2).congr_deriv
      (by dsimp only [id]; ring_nf)
  have hu : HasDerivAt (fun y ↦ varAdvectionExact y t)
      (2 * Real.pi * Real.cos (2 * Real.pi * (x - t))) x :=
    ((((hasDerivAt_id x).sub_const t).const_mul (2 * Real.pi)).sin).congr_deriv (by
      dsimp only [id]; ring_nf)
  exact ha.mul hu

/-- Explicit closed-form evaluation of `varAdvectionForcing` and verification that
`varAdvectionExact` solves `u_t + (a u)_x = f` with `u(x, 0) = sin(2π x)`. -/
theorem varAdvectionExact_satisfies_forced_pde (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ varAdvectionExact x s) t ∧
    DifferentiableAt ℝ (fun y ↦ varAdvectionCoeff y t * varAdvectionExact y t) x ∧
    varAdvectionForcing x t =
      2 * Real.pi * Real.cos (2 * Real.pi * (x - t)) * (1 + Real.sin (2 * Real.pi * (x + t))) +
        2 * Real.pi * Real.cos (2 * Real.pi * (x + t)) * Real.sin (2 * Real.pi * (x - t)) ∧
    deriv (fun s ↦ varAdvectionExact x s) t +
      deriv (fun y ↦ varAdvectionCoeff y t * varAdvectionExact y t) x = varAdvectionForcing x t ∧
    varAdvectionExact x 0 = Real.sin (2 * Real.pi * x) := by
  have ht := hasDerivAt_varAdvectionExact_time x t
  have hx := hasDerivAt_varAdvectionFlux_space x t
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_, rfl, by simp [varAdvectionExact_apply]⟩
  rw [varAdvectionForcing_def, ht.deriv, hx.deriv]; ring

/-- Disproof of the literal homogeneous PDE `u_t + (a u)_x = 0` for `varAdvectionExact` and
`varAdvectionCoeff`: at `(x, t) = (0, 0)`, `u_t(0, 0) + (a u)_x(0, 0) = 2π ≠ 0`. -/
theorem not_varAdvectionExact_homogeneous_pde :
    deriv (fun s ↦ varAdvectionExact 0 s) 0 +
        deriv (fun y ↦ varAdvectionCoeff y 0 * varAdvectionExact y 0) 0 = 2 * Real.pi ∧
    2 * Real.pi ≠ 0 ∧
    ∀ {T : ℝ}, 0 ≤ T → ¬ (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv (fun s ↦ varAdvectionExact x s) t +
        deriv (fun y ↦ varAdvectionCoeff y t * varAdvectionExact y t) x = 0) := by
  have hval : deriv (fun s ↦ varAdvectionExact 0 s) 0 +
      deriv (fun y ↦ varAdvectionCoeff y 0 * varAdvectionExact y 0) 0 = 2 * Real.pi := by
    rw [← varAdvectionForcing_def, (varAdvectionExact_satisfies_forced_pde 0 0).2.2.1]; simp
  have hne : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact ⟨hval, hne, fun {T} hT hall ↦ hne (hval ▸ hall 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, hT⟩)⟩

/-- Unconditional equivalence between `IsConservationLawSolution (fun v ↦ v ^ 2 / 2) 0 (2 * π) T u`
and `TauCeti.PDE.IsQuasilinearTransportSolution TauCeti.PDE.burgersFlux` on `[0, T] × [0, 2π]`. -/
theorem burgersBenchmark_isQuasilinearTransportSolution_iff
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ → ℝ} :
    IsConservationLawSolution (fun v ↦ v ^ 2 / 2) 0 (2 * Real.pi) T u ↔
      TauCeti.PDE.IsQuasilinearTransportSolution TauCeti.PDE.burgersFlux
        (Set.Icc 0 T) (Set.Icc 0 (2 * Real.pi)) (fun p ↦ u p.2 p.1) := by
  have hflux : (fun v : ℝ ↦ v ^ 2 / 2) = TauCeti.PDE.burgersFlux := by
    ext v; rw [TauCeti.PDE.burgersFlux_apply]; ring
  rw [hflux, isConservationLawSolution_iff, TauCeti.PDE.isQuasilinearTransportSolution_iff]
  constructor
  · rintro ⟨_, _, h⟩ t ht x hx
    obtain ⟨hux, hut⟩ := h x hx t ht
    have hf := TauCeti.PDE.differentiable_burgersFlux (u x t)
    have hcomp : HasDerivAt (fun y ↦ TauCeti.PDE.burgersFlux (u y t))
        (deriv TauCeti.PDE.burgersFlux (u x t) * deriv (fun y ↦ u y t) x) x :=
      hf.hasDerivAt.comp x hux.hasDerivAt
    refine ⟨hut.differentiableAt, hux, hf, ?_⟩
    dsimp only; rw [hut.deriv, hcomp.deriv]; ring
  · intro h; refine ⟨mul_pos two_pos Real.pi_pos, hT, fun x hx t ht ↦ ?_⟩
    obtain ⟨hut, hux, hf, heq⟩ := h t ht x hx
    dsimp only at hut hux heq
    have hcomp : HasDerivAt (fun y ↦ TauCeti.PDE.burgersFlux (u y t))
        (deriv TauCeti.PDE.burgersFlux (u x t) * deriv (fun y ↦ u y t) x) x :=
      hf.hasDerivAt.comp x hux.hasDerivAt
    exact ⟨hux, hcomp.deriv ▸ hut.hasDerivAt.congr_deriv (by linarith)⟩

/-- Equivalence between `IsConservationLawSolution (fun v ↦ v ^ 2 / 2) 0 (2 * π) T u` and
`TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux` on `[0, T] × [0, 2π]`
(`0 ≤ T`) for spatially differentiable `u`, in `(t, x)` argument order `(fun p ↦ u p.2 p.1)`. -/
theorem burgersBenchmark_isClassicalConservationSolution_iff {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → ℝ → ℝ} (hux : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ u y t) x) :
    IsConservationLawSolution (fun v ↦ v ^ 2 / 2) 0 (2 * Real.pi) T u ↔
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
        (Set.Icc 0 T) (Set.Icc 0 (2 * Real.pi)) (fun p ↦ u p.2 p.1) := by
  rw [burgersBenchmark_isQuasilinearTransportSolution_iff hT,
    ← TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution
      TauCeti.PDE.differentiable_burgersFlux (fun t ht x hx ↦ hux x hx t ht)]

/-- For every `t` with `|t| < 1`, the Burgers characteristic map `x ↦ x + t * sin x` is strictly
monotone and injective on `ℝ`. -/
theorem burgers_sin_characteristics_strictMono_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    StrictMono (fun x : ℝ ↦ x + t * Real.sin x) ∧
      Function.Injective (fun x : ℝ ↦ x + t * Real.sin x) := by
  have hmono : StrictMono (fun x : ℝ ↦ x + t * Real.sin x) := fun a b hab ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hsin : |Real.sin b - Real.sin a| ≤ b - a := by
      simpa [abs_of_pos hba] using Real.abs_sin_sub_sin_le b a
    have hmul : |t * (Real.sin b - Real.sin a)| < b - a :=
      calc |t * (Real.sin b - Real.sin a)| = |t| * |Real.sin b - Real.sin a| := abs_mul _ _
        _ ≤ |t| * (b - a) := mul_le_mul_of_nonneg_left hsin (abs_nonneg t)
        _ < 1 * (b - a) := mul_lt_mul_of_pos_right ht hba
        _ = b - a := one_mul _
    dsimp only; linarith [(abs_lt.mp hmul).1]
  exact ⟨hmono, hmono.injective⟩

/-- On the benchmark pre-shock interval `t ∈ [0, 1 / 2]`, the Burgers characteristic map
`x ↦ x + t * sin x` is strictly monotone and injective on `ℝ`, with spatial derivative `≥ 1 / 2`. -/
theorem burgers_sin_characteristics_strictMono {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    StrictMono (fun x : ℝ ↦ x + t * Real.sin x) ∧
      Function.Injective (fun x : ℝ ↦ x + t * Real.sin x) ∧
      ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv (fun y : ℝ ↦ y + t * Real.sin y) x := by
  obtain ⟨hmono, hinj⟩ := burgers_sin_characteristics_strictMono_of_abs_lt_one
    (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨hmono, hinj, fun x ↦ ?_⟩
  have hd : HasDerivAt (fun y : ℝ ↦ y + t * Real.sin y) (1 + t * Real.cos x) x :=
    (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul t)
  rw [hd.deriv]; nlinarith [Real.neg_one_le_cos x, ht.1, ht.2]

/-- **Classical pre-shock solution of the Section 5.3 periodic inviscid Burgers benchmark
(`\label{eq:burgers}`)**: `u(x, t) = TauCeti.PDE.burgersClassicalSol Real.sin t x` solves
`u_t + (u^2 / 2)_x = 0` classically on `[0, 2π] × [0, 1 / 2]` with `u(x, 0) = sin x` and spatial
period `2π`, whereas for `t > 1` characteristics cross (`x ↦ x + t * sin x` is non-injective). -/
theorem burgersBenchmark_sin_classicalSolution :
    let u : ℝ → ℝ → ℝ := fun x t ↦ TauCeti.PDE.burgersClassicalSol Real.sin t x
    IsConservationLawSolution (fun v ↦ v ^ 2 / 2) 0 (2 * Real.pi) (1 / 2) u ∧
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Icc 0 (1 / 2)) (Set.Icc 0 (2 * Real.pi)) (fun p ↦ u p.2 p.1) ∧
    (∀ x : ℝ, u x 0 = Real.sin x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), Function.Periodic (fun x ↦ u x t) (2 * Real.pi)) ∧
    (∀ t : ℝ, 1 < t → ¬ Function.Injective (fun x : ℝ ↦ x + t * Real.sin x)) := by
  intro u
  have hsin0 : (fun θ : ℝ ↦ Real.sin θ + 0) = Real.sin := funext fun θ ↦ add_zero _
  have hhigh : BddAbove (Set.range Real.cos) := ⟨1, by rintro _ ⟨ξ, rfl⟩; exact Real.cos_le_one ξ⟩
  have hclass : TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Icc 0 (1 / 2)) (Set.Icc 0 (2 * Real.pi)) (fun p ↦ u p.2 p.1) :=
    (TauCeti.PDE.isClassicalConservationSolution_burgersClassicalSol Real.hasDerivAt_sin
      zero_lt_one Real.neg_one_le_cos hhigh).mono
      (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) (Set.subset_univ _)
  have hux : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun y ↦ u y t) x := fun x _ t ht ↦
    (TauCeti.PDE.hasDerivAt_burgersClassicalSol_space Real.hasDerivAt_sin zero_lt_one
      Real.neg_one_le_cos ht.1 (by linarith [ht.2]) x).differentiableAt
  refine ⟨(burgersBenchmark_isClassicalConservationSolution_iff (by norm_num) hux).mpr hclass,
    hclass, TauCeti.PDE.burgersClassicalSol_zero Real.sin, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hp := TauCeti.PDE.burgersClassicalSol_sin_add_const_periodic 0 ht.1 (by linarith [ht.2])
    rwa [hsin0] at hp
  · have hni := TauCeti.PDE.not_injective_charMap_sin_add_const 0 ht
    have hcm : TauCeti.PDE.charMap (fun θ ↦ Real.sin θ + 0) t = fun x ↦ x + t * Real.sin x :=
      funext fun x ↦ by rw [TauCeti.PDE.charMap_apply, add_zero]
    rwa [hcm] at hni

end Papers.arxiv_2312_09592
