module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Basic

/-!
# Spatial Discontinuous Galerkin Spaces, Traces, and Legendre Modal Isometry

This module formalizes under standard Lean axioms the scalar conservation law benchmark, uniform
spatial mesh, broken polynomial DG spaces `dgSpace` and `periodicDGSpace`, one-sided topological
interface traces (`leftTrace` / `rightTrace`), and the $L^2$-orthonormal cellwise Legendre modal
isometry `dgModalEquiv` from Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial
Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v2`).

## Main declarations

- **Scalar conservation laws and linear advection benchmark**: `IsConservationLawSolution`,
  `linearAdvectionSol`, `isConservationLawSolution_linearAdvectionSol`, `sinAdvectionInit`,
  `isConservationLawSolution_sinAdvection`, `integral_sinAdvectionInit_sq`.
- **Uniform mesh, broken polynomial spaces, and topological traces**: `meshWidth`, `meshNode`,
  `meshCell`, `meshCellIco`, `meshCellOpen`, `dgSpace`, `periodicDGSpace`, `cellPoly`,
  `leftTrace`, `rightTrace`, `leftTrace_meshNode_succ_eq_cellPoly`,
  `rightTrace_meshNode_eq_cellPoly`, `discontinuousDGStep`.
- **Orthonormal Legendre modal basis isometry**: `dgModalBasisFun`,
  `integral_dgModalBasisFun_mul`, `dgModalEquiv`, `finrank_periodicDGSpace`,
  `integral_dgModalEquiv_mul`, `integral_dgModalEquiv_sq`.

## Source correspondence

- Section 2 (`\label{eq:hyperbolic}`, `\label{eq:space-s}`): `IsConservationLawSolution`,
  `meshWidth`, `meshNode`, `dgSpace`, `periodicDGSpace`, `leftTrace`, `rightTrace`,
  `dgModalEquiv`.
- Sections 3.1–3.2 and 5.1 (`\label{eq:ex1}`, `\label{eq:linear}`): `linearAdvectionSol`,
  `sinAdvectionInit`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Topology ContDiff Function

namespace Papers.arxiv_2312_09592

/-! ### 1. One-Dimensional Scalar Hyperbolic Conservation Law and Linear Advection Benchmark -/

/-- Classical solution predicate for the one-dimensional scalar conservation law
$u_t + f(u)_x = 0$ on $[a, b] \times [0, T]$ with guarded spatial differentiability. -/
def IsConservationLawSolution (f : ℝ → ℝ) (a b T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  a < b ∧ 0 ≤ T ∧ ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      HasDerivAt (fun s ↦ u x s) (-deriv (fun y ↦ f (u y t)) x) t

/-- Definitional unfolding of `IsConservationLawSolution`. -/
lemma isConservationLawSolution_def (f : ℝ → ℝ) (a b T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsConservationLawSolution f a b T u =
      (a < b ∧ 0 ≤ T ∧ ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          HasDerivAt (fun s ↦ u x s) (-deriv (fun y ↦ f (u y t)) x) t) := rfl

/-- Characterization of `IsConservationLawSolution` on $[a, b] \times [0, T]$. -/
@[simp, grind =]
lemma isConservationLawSolution_iff {f : ℝ → ℝ} {a b T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsConservationLawSolution f a b T u ↔
      a < b ∧ 0 ≤ T ∧ ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          HasDerivAt (fun s ↦ u x s) (-deriv (fun y ↦ f (u y t)) x) t := Iff.rfl

/-- Exact traveling-wave solution $u(x, t) = u_0(x - c t)$ of the linear advection equation
$u_t + (c u)_x = 0$ with wave speed $c$ and initial profile $u_0$. -/
def linearAdvectionSol (c : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  u₀ (x - c * t)

/-- Definitional unfolding of `linearAdvectionSol`. -/
lemma linearAdvectionSol_def (c : ℝ) (u₀ : ℝ → ℝ) :
    linearAdvectionSol c u₀ = fun x t ↦ u₀ (x - c * t) := rfl

/-- Pointwise evaluation of `linearAdvectionSol`. -/
@[simp, grind =]
lemma linearAdvectionSol_apply (c : ℝ) (u₀ : ℝ → ℝ) (x t : ℝ) :
    linearAdvectionSol c u₀ x t = u₀ (x - c * t) := rfl

/-- At initial time $t = 0$, `linearAdvectionSol c u₀` recovers $u_0$. -/
@[grind =]
lemma linearAdvectionSol_zero_time (c : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    linearAdvectionSol c u₀ x 0 = u₀ x := by
  simp [linearAdvectionSol]

/-- For any differentiable profile $u_0$, `linearAdvectionSol c u₀` solves the scalar conservation
law $u_t + (c u)_x = 0$ on $[a, b] \times [0, T]$ whenever $a < b$ and $0 \le T$. -/
theorem isConservationLawSolution_linearAdvectionSol {a b T c : ℝ} {u₀ : ℝ → ℝ}
    (hab : a < b) (hT : 0 ≤ T) (hu₀ : Differentiable ℝ u₀) :
    IsConservationLawSolution (fun w ↦ c * w) a b T (linearAdvectionSol c u₀) := by
  refine ⟨hab, hT, fun x _ t _ ↦ ?_⟩
  have hspatial : HasDerivAt (fun y ↦ u₀ (y - c * t)) (deriv u₀ (x - c * t)) x := by
    have h1 := (hu₀ (x - c * t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))
    simpa [Function.comp_def] using h1
  have hflux : deriv (fun y ↦ c * u₀ (y - c * t)) x = c * deriv u₀ (x - c * t) :=
    (hspatial.const_mul c).deriv
  have htime : HasDerivAt (fun s ↦ u₀ (x - c * s)) (-(c * deriv u₀ (x - c * t))) t := by
    have hsub : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    exact ((hu₀ (x - c * t)).hasDerivAt.comp t hsub).congr_deriv (by ring)
  exact ⟨hspatial.differentiableAt, hflux ▸ htime⟩

/-- Unit-speed specialization: `linearAdvectionSol 1 u₀` solves $u_t + u_x = 0$ (`f = id`). -/
theorem isConservationLawSolution_linearAdvectionSol_one {a b T : ℝ} {u₀ : ℝ → ℝ}
    (hab : a < b) (hT : 0 ≤ T) (hu₀ : Differentiable ℝ u₀) :
    IsConservationLawSolution id a b T (linearAdvectionSol 1 u₀) := by
  have h := isConservationLawSolution_linearAdvectionSol (c := 1) hab hT hu₀
  have hid : (fun w : ℝ ↦ (1 : ℝ) * w) = id := by ext w; simp
  rwa [hid] at h

/-- Spatial periodicity of $u_0$ with period $b - a$ is preserved by `linearAdvectionSol c u₀`
at every time $t \in \mathbb{R}$. -/
theorem periodic_linearAdvectionSol {a b c : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : Function.Periodic u₀ (b - a)) (t : ℝ) :
    Function.Periodic (fun x ↦ linearAdvectionSol c u₀ x t) (b - a) := by
  intro x
  calc
    u₀ (x + (b - a) - c * t) = u₀ (x - c * t + (b - a)) := by ring_nf
    _ = u₀ (x - c * t) := hu₀ (x - c * t)

/-- Sinusoidal initial condition $u_0(x) = \sin(2 \pi x)$ for the unit-interval linear advection
benchmark. -/
def sinAdvectionInit (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x)

/-- Definitional unfolding of `sinAdvectionInit`. -/
lemma sinAdvectionInit_def :
    sinAdvectionInit = fun x ↦ Real.sin (2 * Real.pi * x) := rfl

/-- Pointwise evaluation of `sinAdvectionInit`. -/
@[simp, grind =]
lemma sinAdvectionInit_apply (x : ℝ) :
    sinAdvectionInit x = Real.sin (2 * Real.pi * x) := rfl

/-- Spatial $1$-periodicity of `sinAdvectionInit`. -/
theorem periodic_sinAdvectionInit : Function.Periodic sinAdvectionInit (1 - 0) := by
  intro x
  simp [sinAdvectionInit, mul_add, Real.sin_add_two_pi]

/-- Exact smoothness ($C^\infty$) of `sinAdvectionInit`. -/
theorem contDiff_sinAdvectionInit : ContDiff ℝ ∞ sinAdvectionInit :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Benchmark witness: `linearAdvectionSol 1 sinAdvectionInit` solves $u_t + u_x = 0$ on
$[0, 1] \times [0, T]$ for every $T \ge 0$, with spatial $1$-periodicity and
$u(x, 0) = \sin(2\pi x)$. -/
theorem isConservationLawSolution_sinAdvection {T : ℝ} (hT : 0 ≤ T) :
    IsConservationLawSolution id 0 1 T (linearAdvectionSol 1 sinAdvectionInit) ∧
      ∀ t : ℝ, Function.Periodic (fun x ↦ linearAdvectionSol 1 sinAdvectionInit x t) 1 := by
  refine ⟨isConservationLawSolution_linearAdvectionSol_one zero_lt_one hT
    (contDiff_sinAdvectionInit.differentiable (by simp)) , fun t ↦ ?_⟩
  simpa using periodic_linearAdvectionSol (a := 0) (b := 1) (c := 1) periodic_sinAdvectionInit t

/-- Exact $L^2([0, 1])$ squared energy of `sinAdvectionInit`:
$\int_0^1 \sin^2(2 \pi x)\,dx = \frac{1}{2}$. -/
theorem integral_sinAdvectionInit_sq :
    (∫ x in (0 : ℝ)..1, (sinAdvectionInit x) ^ 2) = 1 / 2 := by
  have heq : (fun x : ℝ ↦ (sinAdvectionInit x) ^ 2) =
      fun x ↦ (1 - Real.cos (4 * Real.pi * x)) / 2 := by
    ext x
    simp only [sinAdvectionInit]
    have hcos : Real.cos (4 * Real.pi * x) = 1 - 2 * (Real.sin (2 * Real.pi * x)) ^ 2 := by
      have h2 := Real.cos_two_mul (2 * Real.pi * x)
      have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
      rw [show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring, h2]
      linarith
    linarith
  rw [heq]
  have hpi : (4 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y / 2 - Real.sin (4 * Real.pi * y) / (8 * Real.pi))
        ((1 - Real.cos (4 * Real.pi * x)) / 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.sin (4 * Real.pi * y))
        (4 * Real.pi * Real.cos (4 * Real.pi * x)) x := by
      have hmul : HasDerivAt (fun y : ℝ ↦ 4 * Real.pi * y) (4 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (4 * Real.pi)
      have hc := (Real.hasDerivAt_sin (4 * Real.pi * x)).comp x hmul
      simpa [Function.comp_def, mul_comm] using hc
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.sin (4 * Real.pi * y) / (8 * Real.pi))
        (Real.cos (4 * Real.pi * x) / 2) x := by
      convert h2.div_const (8 * Real.pi) using 1
      field_simp [hpi]
      ring
    convert h1.sub h3 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - Real.cos (4 * Real.pi * x)) / 2)
      volume (0 : ℝ) 1 := by
    refine (((continuous_const.sub
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div_const 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
  simp [hsin4]

/-! ### 2. Uniform Mesh, Broken Polynomial Spaces, and Topological Interface Traces -/

/-- Uniform mesh width $\Delta x = (b - a) / N$ on $[a, b]$ with $N$ cells. -/
def meshWidth (a b : ℝ) (N : ℕ) : ℝ :=
  (b - a) / N

/-- Definitional unfolding of `meshWidth`. -/
lemma meshWidth_def (a b : ℝ) (N : ℕ) :
    meshWidth a b N = (b - a) / N := rfl

/-- Positivity of `meshWidth a b N` when $a < b$ and $0 < N$. -/
theorem meshWidth_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    0 < meshWidth a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- Uniform mesh node $x_j = a + j \Delta x$ for $j \in \mathbb{N}$. -/
def meshNode (a b : ℝ) (N j : ℕ) : ℝ :=
  a + (j : ℝ) * meshWidth a b N

/-- Definitional unfolding of `meshNode`. -/
lemma meshNode_def (a b : ℝ) (N j : ℕ) :
    meshNode a b N j = a + (j : ℝ) * meshWidth a b N := rfl

/-- Left boundary node $x_0 = a$. -/
@[simp, grind =]
theorem meshNode_zero (a b : ℝ) (N : ℕ) :
    meshNode a b N 0 = a := by
  simp [meshNode]

/-- Right boundary node $x_N = b$ whenever $0 < N$. -/
@[simp, grind =]
theorem meshNode_self (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    meshNode a b N N = b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [meshNode, meshWidth, mul_div_cancel₀ _ hN0]

/-- Recurrence $x_{j+1} = x_j + \Delta x$. -/
theorem meshNode_succ (a b : ℝ) (N j : ℕ) :
    meshNode a b N (j + 1) = meshNode a b N j + meshWidth a b N := by
  simp only [meshNode, Nat.cast_add, Nat.cast_one]
  ring

/-- Strict monotonicity of mesh nodes $j \mapsto x_j$ when $a < b$ and $0 < N$. -/
theorem strictMono_meshNode {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    StrictMono (meshNode a b N) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [meshNode_succ]
  linarith [meshWidth_pos hab hN]

/-- Adjacent node inequality $x_j < x_{j+1}$ for $a < b$ and $0 < N$. -/
theorem meshNode_lt_succ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (j : ℕ) :
    meshNode a b N j < meshNode a b N (j + 1) :=
  strictMono_meshNode hab hN (Nat.lt_succ_self j)

/-- Closed cell $I_j = [x_j, x_{j+1}]$ for $j \in \mathrm{Fin}\ N$. -/
def meshCell (a b : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Icc (meshNode a b N j.1) (meshNode a b N (j.1 + 1))

/-- Definitional unfolding of `meshCell`. -/
lemma meshCell_def (a b : ℝ) (N : ℕ) (j : Fin N) :
    meshCell a b N j = Set.Icc (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := rfl

/-- Half-open cell $[x_j, x_{j+1})$ for $j \in \mathrm{Fin}\ N$. -/
def meshCellIco (a b : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ico (meshNode a b N j.1) (meshNode a b N (j.1 + 1))

/-- Definitional unfolding of `meshCellIco`. -/
lemma meshCellIco_def (a b : ℝ) (N : ℕ) (j : Fin N) :
    meshCellIco a b N j = Set.Ico (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := rfl

/-- Open cell interior $I_j^\circ = (x_j, x_{j+1})$ for $j \in \mathrm{Fin}\ N$. -/
def meshCellOpen (a b : ℝ) (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ioo (meshNode a b N j.1) (meshNode a b N (j.1 + 1))

/-- Definitional unfolding of `meshCellOpen`. -/
lemma meshCellOpen_def (a b : ℝ) (N : ℕ) (j : Fin N) :
    meshCellOpen a b N j = Set.Ioo (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := rfl

/-- Inclusion `meshCellOpen a b N j ⊆ meshCellIco a b N j`. -/
theorem meshCellOpen_subset_meshCellIco (a b : ℝ) (N : ℕ) (j : Fin N) :
    meshCellOpen a b N j ⊆ meshCellIco a b N j :=
  Set.Ioo_subset_Ico_self

/-- Inclusion `meshCellIco a b N j ⊆ meshCell a b N j`. -/
theorem meshCellIco_subset_meshCell (a b : ℝ) (N : ℕ) (j : Fin N) :
    meshCellIco a b N j ⊆ meshCell a b N j :=
  Set.Ico_subset_Icc_self

/-- Pairwise disjointness of half-open cells `meshCellIco a b N j` for $a < b$ and $0 < N$. -/
theorem pairwiseDisjoint_meshCellIco {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint (meshCellIco a b N) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rw [meshCellIco_def, Set.mem_Ico] at hxi hxj
  have hmono := (strictMono_meshNode hab hN).monotone
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have hle : meshNode a b N (i.1 + 1) ≤ meshNode a b N j.1 := hmono hlt
    linarith [hxi.2, hxj.1]
  · have hle : meshNode a b N (j.1 + 1) ≤ meshNode a b N i.1 := hmono hlt
    linarith [hxi.1, hxj.2]

/-- Partition identity $\bigcup_{j=0}^{N-1} [x_j, x_{j+1}) = [a, b)$ when $a < b$ and $0 < N$. -/
theorem iUnion_meshCellIco {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    (⋃ j : Fin N, meshCellIco a b N j) = Set.Ico a b := by
  ext x
  simp only [Set.mem_iUnion, meshCellIco_def, Set.mem_Ico]
  constructor
  · rintro ⟨j, h1, h2⟩
    have hmono := (strictMono_meshNode hab hN).monotone
    have ha : a ≤ meshNode a b N j.1 := by
      simpa [meshNode_zero] using hmono (Nat.zero_le j.1)
    have hb : meshNode a b N (j.1 + 1) ≤ b := by
      simpa [meshNode_self a b hN] using hmono (Nat.succ_le_of_lt j.2)
    exact ⟨ha.trans h1, h2.trans_le hb⟩
  · rintro ⟨hxa, hxb⟩
    have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
    let k : ℕ := ⌊(x - a) / meshWidth a b N⌋₊
    have hq_nn : 0 ≤ (x - a) / meshWidth a b N := div_nonneg (sub_nonneg.mpr hxa) hdx.le
    have hq_ltN : (x - a) / meshWidth a b N < N := by
      rw [div_lt_iff₀ hdx]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hNdx : (N : ℝ) * meshWidth a b N = b - a := by
        simp [meshWidth, mul_div_cancel₀ _ hN0]
      linarith
    have hk_lt : k < N := (Nat.floor_lt hq_nn).mpr hq_ltN
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have hk_le : (k : ℝ) ≤ (x - a) / meshWidth a b N := Nat.floor_le hq_nn
      rw [le_div_iff₀ hdx] at hk_le
      simp only [meshNode]
      linarith
    · have hlt_k : (x - a) / meshWidth a b N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hdx] at hlt_k
      simp only [meshNode, Nat.cast_add, Nat.cast_one]
      linarith

/-- Nonempty half-open cell covering is closed: $\bigcup_{j=0}^{N-1} [x_j, x_{j+1}] = [a, b]$. -/
theorem iUnion_meshCell {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    (⋃ j : Fin N, meshCell a b N j) = Set.Icc a b := by
  ext x
  simp only [Set.mem_iUnion, meshCell_def, Set.mem_Icc]
  constructor
  · rintro ⟨j, h1, h2⟩
    have hmono := (strictMono_meshNode hab hN).monotone
    have ha : a ≤ meshNode a b N j.1 := by
      simpa [meshNode_zero] using hmono (Nat.zero_le j.1)
    have hb : meshNode a b N (j.1 + 1) ≤ b := by
      simpa [meshNode_self a b hN] using hmono (Nat.succ_le_of_lt j.2)
    exact ⟨ha.trans h1, h2.trans hb⟩
  · rintro ⟨hxa, hxb⟩
    rcases eq_or_lt_of_le hxb with hxb_eq | hxlt
    · subst hxb_eq
      refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_, ?_⟩
      · have hmono := (strictMono_meshNode hab hN).monotone
        have hb : meshNode a x N (N - 1) ≤ meshNode a x N N := hmono (Nat.sub_le N 1)
        simpa [meshNode_self a x hN] using hb
      · rw [Nat.sub_add_cancel hN, meshNode_self a x hN]
    · have hxmem : x ∈ ⋃ j : Fin N, meshCellIco a b N j := by
        rw [iUnion_meshCellIco hab hN]
        exact ⟨hxa, hxlt⟩
      rcases Set.mem_iUnion.mp hxmem with ⟨j, hj⟩
      exact ⟨j, Set.Ico_subset_Icc_self hj⟩

/-- Discontinuous Galerkin broken polynomial space $V_h^p = \{v : \mathbb{R} \to \mathbb{R} \mid
\forall j \in \mathrm{Fin}\ N,\, \exists P \in \mathbb{P}_p,\,
v|_{[x_j, x_{j+1})} = P|_{[x_j, x_{j+1})}\}$ on the mesh $[a, b]$ with $N$ cells. -/
def dgSpace (a b : ℝ) (N p : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {v | ∀ j : Fin N, ∃ P ∈ Polynomial.degreeLE ℝ p,
    Set.EqOn v (fun x ↦ P.eval x) (meshCellIco a b N j)}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, fun _ _ ↦ by simp⟩
  add_mem' {u v} hu hv j := by
    obtain ⟨Pu, hPu, hEu⟩ := hu j
    obtain ⟨Pv, hPv, hEv⟩ := hv j
    exact ⟨Pu + Pv, Submodule.add_mem _ hPu hPv, fun x hx ↦ by
      simp [hEu hx, hEv hx]⟩
  smul_mem' c {u} hu j := by
    obtain ⟨Pu, hPu, hEu⟩ := hu j
    exact ⟨Polynomial.C c * Pu,
      Polynomial.mem_degreeLE.mpr ((Polynomial.degree_mul_le _ _).trans
        (by simpa [Polynomial.degree_C_le] using
          add_le_add Polynomial.degree_C_le (Polynomial.mem_degreeLE.mp hPu))),
      fun x hx ↦ by simp [hEu hx]⟩

/-- Periodic discontinuous Galerkin space on $[a, b]$: elements of `dgSpace a b N p` satisfying
$v(x + (b - a)) = v(x)$ for all $x \in \mathbb{R}$. -/
def periodicDGSpace (a b : ℝ) (N p : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {v | Function.Periodic v (b - a) ∧ v ∈ dgSpace a b N p}
  zero_mem' := ⟨fun _ ↦ rfl, Submodule.zero_mem _⟩
  add_mem' {u v} hu hv := ⟨hu.1.add hv.1, Submodule.add_mem _ hu.2 hv.2⟩
  smul_mem' c {u} hu := ⟨fun x ↦ by simp [hu.1 x], Submodule.smul_mem _ c hu.2⟩

/-- Canonical inclusion of `periodicDGSpace a b N p` into `dgSpace a b N p`. -/
theorem periodicDGSpace_le_dgSpace (a b : ℝ) (N p : ℕ) :
    periodicDGSpace a b N p ≤ dgSpace a b N p :=
  fun _ hv ↦ hv.2

/-- Polynomial representative of `u ∈ dgSpace a b N p` on cell $j \in \mathrm{Fin}\ N$. -/
def cellPoly {a b : ℝ} {N p : ℕ} {u : ℝ → ℝ} (hu : u ∈ dgSpace a b N p)
    (j : Fin N) : ℝ[X] :=
  (hu j).choose

/-- `cellPoly hu j` has degree at most $p$. -/
theorem cellPoly_mem_degreeLE {a b : ℝ} {N p : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ dgSpace a b N p) (j : Fin N) :
    cellPoly hu j ∈ Polynomial.degreeLE ℝ p :=
  (hu j).choose_spec.1

/-- `u` agrees with `(cellPoly hu j).eval` on the half-open cell `meshCellIco a b N j`. -/
theorem eqOn_cellPoly_meshCellIco {a b : ℝ} {N p : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ dgSpace a b N p) (j : Fin N) :
    Set.EqOn u (fun x ↦ (cellPoly hu j).eval x) (meshCellIco a b N j) :=
  (hu j).choose_spec.2

/-- `u` agrees with `(cellPoly hu j).eval` on the open cell `meshCellOpen a b N j`. -/
theorem eqOn_cellPoly {a b : ℝ} {N p : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ dgSpace a b N p) (j : Fin N) :
    Set.EqOn u (fun x ↦ (cellPoly hu j).eval x) (meshCellOpen a b N j) :=
  (eqOn_cellPoly_meshCellIco hu j).mono (meshCellOpen_subset_meshCellIco a b N j)

/-- Uniqueness of the polynomial representative on any open cell `(x_j, x_{j+1})` when $a < b$. -/
theorem cellPoly_unique {a b : ℝ} (hab : a < b) {N p : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ dgSpace a b N p) (j : Fin N) {Q : ℝ[X]}
    (hQ : Set.EqOn u (fun x ↦ Q.eval x) (meshCellOpen a b N j)) :
    cellPoly hu j = Q := by
  have hN : 0 < N := j.pos
  have hlt : meshNode a b N j.1 < meshNode a b N (j.1 + 1) := meshNode_lt_succ hab hN j.1
  have hdiff : ∀ x ∈ meshCellOpen a b N j, (cellPoly hu j - Q).eval x = 0 := fun x hx ↦ by
    rw [Polynomial.eval_sub, show (cellPoly hu j).eval x = u x from
      (eqOn_cellPoly hu j hx).symm, hQ hx, sub_self]
  by_contra hne
  have hnz : cellPoly hu j - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (meshCellOpen a b N j).Infinite := Set.Ioo_infinite hlt
  have hsub : meshCellOpen a b N j ⊆ (cellPoly hu j - Q).roots.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr (hdiff x hx))
  exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)

/-- Left-hand topological trace $u(x^-) = \lim_{y \to x^-} u(y)$ on $\mathbb{R}$. -/
def leftTrace (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limUnder (𝓝[<] x) u

/-- Definitional unfolding of `leftTrace`. -/
lemma leftTrace_def (u : ℝ → ℝ) (x : ℝ) :
    leftTrace u x = Filter.limUnder (𝓝[<] x) u := rfl

/-- Right-hand topological trace $u(x^+) = \lim_{y \to x^+} u(y)$ on $\mathbb{R}$. -/
def rightTrace (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] x) u

/-- Definitional unfolding of `rightTrace`. -/
lemma rightTrace_def (u : ℝ → ℝ) (x : ℝ) :
    rightTrace u x = Filter.limUnder (𝓝[>] x) u := rfl

/-- Left-hand trace of a continuous function at $x$ equals $u(x)$. -/
theorem leftTrace_of_continuousAt {u : ℝ → ℝ} {x : ℝ} (hu : ContinuousAt u x) :
    leftTrace u x = u x :=
  (hu.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- Right-hand trace of a continuous function at $x$ equals $u(x)$. -/
theorem rightTrace_of_continuousAt {u : ℝ → ℝ} {x : ℝ} (hu : ContinuousAt u x) :
    rightTrace u x = u x :=
  (hu.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- Left-hand trace of a constant function is constant. -/
theorem leftTrace_const (c x : ℝ) : leftTrace (fun _ ↦ c) x = c :=
  leftTrace_of_continuousAt continuousAt_const

/-- Right-hand trace of a constant function is constant. -/
theorem rightTrace_const (c x : ℝ) : rightTrace (fun _ ↦ c) x = c :=
  rightTrace_of_continuousAt continuousAt_const

/-- Left-hand trace of a polynomial equals its evaluation at $x$. -/
theorem leftTrace_poly (P : ℝ[X]) (x : ℝ) : leftTrace (fun y ↦ P.eval y) x = P.eval x :=
  leftTrace_of_continuousAt P.continuous.continuousAt

/-- Right-hand trace of a polynomial equals its evaluation at $x$. -/
theorem rightTrace_poly (P : ℝ[X]) (x : ℝ) : rightTrace (fun y ↦ P.eval y) x = P.eval x :=
  rightTrace_of_continuousAt P.continuous.continuousAt

/-- Linearity of `leftTrace` when both limits exist. -/
theorem leftTrace_add {u v : ℝ → ℝ} {x a b : ℝ}
    (hu : Filter.Tendsto u (𝓝[<] x) (𝓝 a)) (hv : Filter.Tendsto v (𝓝[<] x) (𝓝 b)) :
    leftTrace (u + v) x = leftTrace u x + leftTrace v x := by
  have h1 : leftTrace u x = a := hu.limUnder_eq
  have h2 : leftTrace v x = b := hv.limUnder_eq
  have h3 : leftTrace (u + v) x = a + b := (hu.add hv).limUnder_eq
  linarith

/-- Homogeneity of `leftTrace`. -/
theorem leftTrace_smul {u : ℝ → ℝ} {x a : ℝ} (c : ℝ)
    (hu : Filter.Tendsto u (𝓝[<] x) (𝓝 a)) :
    leftTrace (c • u) x = c * leftTrace u x := by
  have h1 : leftTrace u x = a := hu.limUnder_eq
  have h2 : leftTrace (c • u) x = c * a := (hu.const_smul c).limUnder_eq
  rw [h1, h2]

/-- Linearity of `rightTrace` when both limits exist. -/
theorem rightTrace_add {u v : ℝ → ℝ} {x a b : ℝ}
    (hu : Filter.Tendsto u (𝓝[>] x) (𝓝 a)) (hv : Filter.Tendsto v (𝓝[>] x) (𝓝 b)) :
    rightTrace (u + v) x = rightTrace u x + rightTrace v x := by
  have h1 : rightTrace u x = a := hu.limUnder_eq
  have h2 : rightTrace v x = b := hv.limUnder_eq
  have h3 : rightTrace (u + v) x = a + b := (hu.add hv).limUnder_eq
  linarith

/-- Homogeneity of `rightTrace`. -/
theorem rightTrace_smul {u : ℝ → ℝ} {x a : ℝ} (c : ℝ)
    (hu : Filter.Tendsto u (𝓝[>] x) (𝓝 a)) :
    rightTrace (c • u) x = c * rightTrace u x := by
  have h1 : rightTrace u x = a := hu.limUnder_eq
  have h2 : rightTrace (c • u) x = c * a := (hu.const_smul c).limUnder_eq
  rw [h1, h2]

/-- If $u$ and $v$ agree on an open interval $(c, d)$, then `leftTrace u d = leftTrace v d`. -/
theorem leftTrace_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (huv : Set.EqOn u v (Set.Ioo c d)) :
    leftTrace u d = leftTrace v d := by
  have hmem : Set.Ioo c d ∈ 𝓝[<] d := by
    have h := Filter.inter_mem (self_mem_nhdsWithin (a := d) (s := Set.Iio d))
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcd))
    simpa [Set.Iio_inter_Ioi] using h
  have hev : u =ᶠ[𝓝[<] d] v := Filter.eventuallyEq_of_mem hmem huv
  dsimp only [leftTrace, Filter.limUnder]
  rw [Filter.map_congr hev]

/-- If $u$ and $v$ agree on an open interval $(c, d)$, then `rightTrace u c = rightTrace v c`. -/
theorem rightTrace_congr_Ioo {u v : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (huv : Set.EqOn u v (Set.Ioo c d)) :
    rightTrace u c = rightTrace v c := by
  have hmem : Set.Ioo c d ∈ 𝓝[>] c := by
    have h := Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hcd))
      (self_mem_nhdsWithin (a := c) (s := Set.Ioi c))
    simpa [Set.Iio_inter_Ioi] using h
  have hev : u =ᶠ[𝓝[>] c] v := Filter.eventuallyEq_of_mem hmem huv
  dsimp only [rightTrace, Filter.limUnder]
  rw [Filter.map_congr hev]

/-- Left-hand trace of `u ∈ dgSpace a b N p` at the right cell endpoint $x_{j+1}^-$ equals the
evaluation of its polynomial representative `cellPoly hu j`. -/
theorem leftTrace_meshNode_succ_eq_cellPoly {a b : ℝ} (hab : a < b) {N p : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ dgSpace a b N p) (j : Fin N) :
    leftTrace u (meshNode a b N (j.1 + 1)) =
      (cellPoly hu j).eval (meshNode a b N (j.1 + 1)) := by
  have hlt := meshNode_lt_succ hab j.pos j.1
  rw [leftTrace_congr_Ioo hlt (eqOn_cellPoly hu j), leftTrace_poly]

/-- Right-hand trace of `u ∈ dgSpace a b N p` at the left cell endpoint $x_j^+$ equals the
evaluation of its polynomial representative `cellPoly hu j`. -/
theorem rightTrace_meshNode_eq_cellPoly {a b : ℝ} (hab : a < b) {N p : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ dgSpace a b N p) (j : Fin N) :
    rightTrace u (meshNode a b N j.1) =
      (cellPoly hu j).eval (meshNode a b N j.1) := by
  have hlt := meshNode_lt_succ hab j.pos j.1
  rw [rightTrace_congr_Ioo hlt (eqOn_cellPoly hu j), rightTrace_poly]

/-- Periodicity of `leftTrace` under $L$-periodic functions. -/
theorem leftTrace_periodic {v : ℝ → ℝ} {L : ℝ} (hv : Function.Periodic v L) (x : ℝ) :
    leftTrace v (x + L) = leftTrace v x := by
  have hmap : Filter.map (fun y : ℝ ↦ y + L) (𝓝[<] x) = 𝓝[<] (x + L) := by
    have hpre : (Homeomorph.addRight L) '' Set.Iio x = Set.Iio (x + L) := by
      ext z
      simp only [Set.mem_image, Homeomorph.coe_addRight, Set.mem_Iio]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by linarith, fun hz ↦ ⟨z - L, by linarith, sub_add_cancel z L⟩⟩
    have hm := (Homeomorph.addRight L).isEmbedding.map_nhdsWithin_eq (Set.Iio x) x
    rwa [hpre] at hm
  have hcomp : v ∘ (fun y ↦ y + L) = v := funext hv
  dsimp only [leftTrace, Filter.limUnder]
  rw [← hmap, Filter.map_map, hcomp]

/-- Periodicity of `rightTrace` under $L$-periodic functions. -/
theorem rightTrace_periodic {v : ℝ → ℝ} {L : ℝ} (hv : Function.Periodic v L) (x : ℝ) :
    rightTrace v (x + L) = rightTrace v x := by
  have hmap : Filter.map (fun y : ℝ ↦ y + L) (𝓝[>] x) = 𝓝[>] (x + L) := by
    have hpre : (Homeomorph.addRight L) '' Set.Ioi x = Set.Ioi (x + L) := by
      ext z
      simp only [Set.mem_image, Homeomorph.coe_addRight, Set.mem_Ioi]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by linarith, fun hz ↦ ⟨z - L, by linarith, sub_add_cancel z L⟩⟩
    have hm := (Homeomorph.addRight L).isEmbedding.map_nhdsWithin_eq (Set.Ioi x) x
    rwa [hpre] at hm
  have hcomp : v ∘ (fun y ↦ y + L) = v := funext hv
  dsimp only [rightTrace, Filter.limUnder]
  rw [← hmap, Filter.map_map, hcomp]

/-- Endpoint left-trace periodicity for `v ∈ periodicDGSpace a b N p`: $v(b^-) = v(a^-)$. -/
theorem leftTrace_periodicDGSpace_endpoints {a b : ℝ} {N p : ℕ} {v : ℝ → ℝ}
    (hv : v ∈ periodicDGSpace a b N p) :
    leftTrace v b = leftTrace v a := by
  have hb : b = a + (b - a) := by ring
  rw [hb, leftTrace_periodic hv.1 a]

/-- Endpoint right-trace periodicity for `v ∈ periodicDGSpace a b N p`: $v(b^+) = v(a^+)$. -/
theorem rightTrace_periodicDGSpace_endpoints {a b : ℝ} {N p : ℕ} {v : ℝ → ℝ}
    (hv : v ∈ periodicDGSpace a b N p) :
    rightTrace v b = rightTrace v a := by
  have hb : b = a + (b - a) := by ring
  rw [hb, rightTrace_periodic hv.1 a]

/-- Concrete $1$-periodic piecewise-constant step function equal to $1$ on $[0, 1/2)$ and $0$ on
$[1/2, 1)$, witnessing interface jumps in `periodicDGSpace 0 1 2 0`. -/
def discontinuousDGStep (x : ℝ) : ℝ :=
  if Int.fract x < 1 / 2 then 1 else 0

/-- `discontinuousDGStep` belongs to `periodicDGSpace 0 1 2 0` and has a strict jump
`leftTrace discontinuousDGStep (1 / 2) ≠ rightTrace discontinuousDGStep (1 / 2)` at $x = 1/2$. -/
theorem discontinuousDGStep_mem_and_jump :
    discontinuousDGStep ∈ periodicDGSpace 0 1 2 0 ∧
      leftTrace discontinuousDGStep (1 / 2) = 1 ∧
      rightTrace discontinuousDGStep (1 / 2) = 0 ∧
      leftTrace discontinuousDGStep (1 / 2) ≠ rightTrace discontinuousDGStep (1 / 2) := by
  have hmem : discontinuousDGStep ∈ periodicDGSpace 0 1 2 0 := by
    refine ⟨fun x ↦ ?_, fun j ↦ ?_⟩
    · simp [discontinuousDGStep, sub_zero, Int.fract_add_one]
    · fin_cases j
      · refine ⟨1, Polynomial.mem_degreeLE.mpr (degree_one_le.trans (by simp)), fun x hx ↦ ?_⟩
        simp only [meshCellIco_def, zero_add, meshNode, meshWidth, sub_zero,
          Nat.cast_ofNat, Nat.cast_one, one_mul, Set.mem_Ico] at hx
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have hx12 : x < 1 / 2 := by linarith [hx.2]
        have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, by linarith⟩
        simp [discontinuousDGStep, hfr, show x < (2 : ℝ)⁻¹ by norm_num; exact hx12]
      · refine ⟨0, Submodule.zero_mem _, fun x hx ↦ ?_⟩
        simp only [meshCellIco_def, meshNode, meshWidth, sub_zero, Nat.cast_ofNat,
          Nat.cast_one, one_mul, Set.mem_Ico] at hx
        have hx12 : 1 / 2 ≤ x := by linarith [hx.1]
        have hx1 : x < 1 := by linarith [hx.2]
        have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, hx1⟩
        have hnot : ¬ x < (2 : ℝ)⁻¹ := not_lt.mpr (by norm_num; exact hx12)
        simp [discontinuousDGStep, hfr, hnot]
  have hnode1 : meshNode 0 1 2 1 = 1 / 2 := by norm_num [meshNode, meshWidth]
  have hcell0 : cellPoly hmem.2 (0 : Fin 2) = 1 :=
    cellPoly_unique zero_lt_one hmem.2 (0 : Fin 2) fun x hx ↦ by
      simp only [meshCellOpen_def, Fin.val_zero, zero_add, hnode1, meshNode_zero, Set.mem_Ioo] at hx
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, by linarith [hx.2]⟩
      simp [discontinuousDGStep, hfr, show x < (2 : ℝ)⁻¹ by norm_num; exact hx.2]
  have hcell1 : cellPoly hmem.2 (1 : Fin 2) = 0 :=
    cellPoly_unique zero_lt_one hmem.2 (1 : Fin 2) fun x hx ↦ by
      have hnode2 : meshNode 0 1 2 2 = 1 := meshNode_self 0 1 (by decide)
      simp only [meshCellOpen_def, Fin.val_one, hnode1, hnode2, Set.mem_Ioo] at hx
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith [hx.1], hx.2⟩
      have hnot : ¬ x < (2 : ℝ)⁻¹ := not_lt.mpr (by norm_num; exact hx.1.le)
      simp [discontinuousDGStep, hfr, hnot]
  have hL : leftTrace discontinuousDGStep (1 / 2) = 1 := by
    have h := leftTrace_meshNode_succ_eq_cellPoly zero_lt_one hmem.2 (0 : Fin 2)
    simpa [hnode1, hcell0] using h
  have hR : rightTrace discontinuousDGStep (1 / 2) = 0 := by
    have h := rightTrace_meshNode_eq_cellPoly zero_lt_one hmem.2 (1 : Fin 2)
    simpa [hnode1, hcell1] using h
  exact ⟨hmem, hL, hR, by rw [hL, hR]; exact one_ne_zero⟩

/-! ### 3. Orthonormal Legendre Modal Basis Isometry on `periodicDGSpace` -/

/-- Canonical $(b - a)$-periodic broken-polynomial extension of cellwise polynomials
$P : \mathrm{Fin}\ N \to \mathbb{R}[X]$ obtained by mapping $x \in \mathbb{R}$ into $[a, b)$
via $x_0 = a + \mathrm{Int.fract}((x - a) / (b - a)) \cdot (b - a)$ and evaluating $P_j(x_0)$
on the unique cell $j$ containing $x_0 \in [x_j, x_{j+1})$. -/
def periodicCellFun (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (P : Fin N → ℝ[X]) (x : ℝ) : ℝ :=
  let L : ℝ := b - a
  let x₀ : ℝ := a + Int.fract ((x - a) / L) * L
  let idx : ℕ := min (N - 1) ⌊(x₀ - a) / meshWidth a b N⌋₊
  (P ⟨idx, by omega⟩).eval x₀

/-- Periodicity of `periodicCellFun a b hN P` with period $b - a$. -/
theorem periodic_periodicCellFun {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (P : Fin N → ℝ[X]) :
    Function.Periodic (periodicCellFun a b hN P) (b - a) := by
  intro x
  have hL : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [periodicCellFun]
  have hfr : Int.fract ((x + (b - a) - a) / (b - a)) = Int.fract ((x - a) / (b - a)) := by
    rw [show x + (b - a) - a = (x - a) + (b - a) by ring, add_div, div_self hL,
      Int.fract_add_one]
  simp only [hfr]

/-- On each half-open cell `meshCellIco a b N j`, `periodicCellFun a b hN P` coincides with
`(P j).eval`. -/
theorem eqOn_periodicCellFun_meshCellIco {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (P : Fin N → ℝ[X]) (j : Fin N) :
    Set.EqOn (periodicCellFun a b hN P) (fun x ↦ (P j).eval x) (meshCellIco a b N j) := by
  intro x hx
  rw [meshCellIco_def, Set.mem_Ico] at hx
  have hmono := (strictMono_meshNode hab hN).monotone
  have hxa : a ≤ x := by
    have h0 : a ≤ meshNode a b N j.1 := by simpa [meshNode_zero] using hmono (Nat.zero_le j.1)
    exact h0.trans hx.1
  have hxb : x < b := by
    have hNle : meshNode a b N (j.1 + 1) ≤ b := by
      simpa [meshNode_self a b hN] using hmono (Nat.succ_le_of_lt j.2)
    exact hx.2.trans_le hNle
  have hL : 0 < b - a := sub_pos.mpr hab
  have hq0 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hxa) hL.le
  have hq1 : (x - a) / (b - a) < 1 := (div_lt_one hL).mpr (by linarith)
  have hfr : Int.fract ((x - a) / (b - a)) = (x - a) / (b - a) :=
    Int.fract_eq_self.mpr ⟨hq0, hq1⟩
  have hx₀ : a + Int.fract ((x - a) / (b - a)) * (b - a) = x := by
    rw [hfr, div_mul_cancel₀ _ hL.ne', add_sub_cancel]
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  have hj_le : (j.1 : ℝ) ≤ (x - a) / meshWidth a b N := by
    rw [le_div_iff₀ hdx]
    have hx1 : a + (j.1 : ℝ) * meshWidth a b N ≤ x := hx.1
    linarith
  have hj_lt : (x - a) / meshWidth a b N < (j.1 : ℝ) + 1 := by
    rw [div_lt_iff₀ hdx]
    have hx2 : x < a + ((j.1 + 1 : ℕ) : ℝ) * meshWidth a b N := hx.2
    push_cast at hx2
    linarith
  have hfl : ⌊(x - a) / meshWidth a b N⌋₊ = j.1 :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hj_le)).mpr ⟨hj_le, hj_lt⟩
  have hmin : min (N - 1) ⌊(x - a) / meshWidth a b N⌋₊ = j.1 := by
    rw [hfl]
    exact min_eq_right (Nat.le_pred_of_lt j.2)
  dsimp only [periodicCellFun]
  simp_rw [hx₀, hmin]

/-- Membership of `periodicCellFun a b hN P` in `periodicDGSpace a b N p` whenever each
`P j ∈ Polynomial.degreeLE ℝ p`. -/
theorem periodicCellFun_mem_periodicDGSpace {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {P : Fin N → ℝ[X]} (hP : ∀ j : Fin N, P j ∈ Polynomial.degreeLE ℝ p) :
    periodicCellFun a b hN P ∈ periodicDGSpace a b N p :=
  ⟨periodic_periodicCellFun hab hN P, fun j ↦
    ⟨P j, hP j, eqOn_periodicCellFun_meshCellIco hab hN P j⟩⟩

/-- Every element of `periodicDGSpace a b N p` is uniquely determined everywhere on $\mathbb{R}$
by its cell polynomials `cellPoly hv.2`. -/
theorem eq_periodicCellFun_of_mem_periodicDGSpace {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {v : ℝ → ℝ} (hv : v ∈ periodicDGSpace a b N p) :
    v = periodicCellFun a b hN (cellPoly hv.2) := by
  ext x
  have hL : 0 < b - a := sub_pos.mpr hab
  let k : ℤ := ⌊(x - a) / (b - a)⌋
  let x₀ : ℝ := a + Int.fract ((x - a) / (b - a)) * (b - a)
  have hx_shift : x = x₀ + k • (b - a) := by
    have hfr := Int.fract_add_floor ((x - a) / (b - a))
    have hmul : Int.fract ((x - a) / (b - a)) * (b - a) + (k : ℝ) * (b - a) = x - a := by
      rw [← add_mul, hfr, div_mul_cancel₀ _ hL.ne']
    rw [zsmul_eq_mul]
    linarith
  have hx₀_mem : x₀ ∈ Set.Ico a b := by
    have hmem := Int.fract_div_mul_self_mem_Ico (b - a) (x - a) hL
    dsimp only [x₀]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [← iUnion_meshCellIco hab hN] at hx₀_mem
  rcases Set.mem_iUnion.mp hx₀_mem with ⟨j, hj⟩
  have hv_per : v x = v x₀ := by
    calc
      v x = v (x₀ + k • (b - a)) := by rw [hx_shift]
      _ = v x₀ := by simpa [zsmul_eq_mul] using hv.1.int_mul k x₀
  have hp_per : periodicCellFun a b hN (cellPoly hv.2) x =
      periodicCellFun a b hN (cellPoly hv.2) x₀ := by
    have hper := periodic_periodicCellFun hab hN (cellPoly hv.2)
    calc
      periodicCellFun a b hN (cellPoly hv.2) x =
          periodicCellFun a b hN (cellPoly hv.2) (x₀ + k • (b - a)) := by rw [hx_shift]
      _ = periodicCellFun a b hN (cellPoly hv.2) x₀ := by
          simpa [zsmul_eq_mul] using hper.int_mul k x₀
  rw [hv_per, hp_per, eqOn_cellPoly_meshCellIco hv.2 j hj,
    eqOn_periodicCellFun_meshCellIco hab hN (cellPoly hv.2) j hj]

/-- Affine-mapped $k$-th Legendre polynomial on cell $j$:
$\phi_{j, k}(X) = \sqrt{\frac{2k + 1}{\Delta x}} \,
P_k^{(0, 0)}\!\left(\frac{2(X - x_j)}{\Delta x} - 1\right)$. -/
def dgCellLegendrePoly (a b : ℝ) (N : ℕ) (j : Fin N) (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / meshWidth a b N)) *
    (Polynomial.jacobiPoly ℝ 0 0 k).comp
      (Polynomial.C (2 / meshWidth a b N) * (Polynomial.X - Polynomial.C (meshNode a b N j.1)) - 1)

private lemma dgCellLegendrePoly_mem_degreeLE (a b : ℝ) (N p : ℕ) (j : Fin N) {k : ℕ}
    (hk : k ≤ p) :
    dgCellLegendrePoly a b N j k ∈ Polynomial.degreeLE ℝ p := by
  rw [Polynomial.mem_degreeLE]
  have h1 : (Polynomial.C (2 / meshWidth a b N) *
      (Polynomial.X - Polynomial.C (meshNode a b N j.1)) - 1).natDegree ≤ 1 := by
    have hm : (Polynomial.C (2 / meshWidth a b N) *
        (Polynomial.X - Polynomial.C (meshNode a b N j.1))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_C]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hm (by simp))
  have hcomp : ((Polynomial.jacobiPoly ℝ 0 0 k).comp
      (Polynomial.C (2 / meshWidth a b N) * (Polynomial.X - Polynomial.C (meshNode a b N j.1)) -
        1)).natDegree ≤ k := by
    refine Polynomial.natDegree_comp_le.trans ?_
    calc
      (Polynomial.jacobiPoly ℝ 0 0 k).natDegree *
          (Polynomial.C (2 / meshWidth a b N) *
            (Polynomial.X - Polynomial.C (meshNode a b N j.1)) - 1).natDegree
          ≤ k * 1 := Nat.mul_le_mul (Polynomial.natDegree_jacobiPoly_le ℝ 0 0 k) h1
      _ = k := mul_one k
  have hnd : (dgCellLegendrePoly a b N j k).natDegree ≤ k :=
    (Polynomial.natDegree_C_mul_le _ _).trans hcomp
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (hnd.trans hk))

/-- Orthonormal Legendre modal basis function on `periodicDGSpace a b N p` indexed by
`idx : Fin (N * (p + 1))` via `finProdFinEquiv.symm idx = (j, k)`: supported (modulo $(b - a)$) on
cell $j$ with scaled Legendre polynomial of degree $k$. -/
def dgModalBasisFun (a b : ℝ) (N p : ℕ) (hN : 0 < N)
    (idx : Fin (N * (p + 1))) : ℝ → ℝ :=
  let jk := finProdFinEquiv.symm idx
  periodicCellFun a b hN fun i ↦ if i = jk.1 then dgCellLegendrePoly a b N jk.1 jk.2.1 else 0

/-- Every modal basis function `dgModalBasisFun` belongs to `periodicDGSpace a b N p`. -/
theorem dgModalBasisFun_mem_periodicDGSpace {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    (idx : Fin (N * (p + 1))) :
    dgModalBasisFun a b N p hN idx ∈ periodicDGSpace a b N p := by
  dsimp only [dgModalBasisFun]
  refine periodicCellFun_mem_periodicDGSpace hab hN fun i ↦ ?_
  by_cases hi : i = (finProdFinEquiv.symm idx).1
  · simp only [hi, ↓reduceIte]
    exact dgCellLegendrePoly_mem_degreeLE a b N p _
      (Nat.le_of_lt_succ (finProdFinEquiv.symm idx).2.2)
  · simp only [hi, ↓reduceIte]
    exact Submodule.zero_mem _

/-- Cell polynomial representative of `dgModalBasisFun` on cell $j$: `dgCellLegendrePoly` on
`j = jk.1` and `0` otherwise. -/
theorem cellPoly_dgModalBasisFun {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    (idx : Fin (N * (p + 1))) (j : Fin N) :
    cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j =
      if j = (finProdFinEquiv.symm idx).1 then
        dgCellLegendrePoly a b N (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2.1
      else 0 := by
  refine cellPoly_unique hab
    (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j fun _ hx ↦ ?_
  dsimp only [dgModalBasisFun]
  rw [eqOn_periodicCellFun_meshCellIco hab hN _ j (meshCellOpen_subset_meshCellIco a b N j hx)]

private lemma intervalIntegral_jacobiPoly_Legendre {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin N) (k m : ℕ) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
      (dgCellLegendrePoly a b N j k).eval x * (dgCellLegendrePoly a b N j m).eval x) =
      if k = m then 1 else 0 := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  have hdx2 : (2 / meshWidth a b N) ≠ 0 := div_ne_zero two_ne_zero hdx.ne'
  let α : ℝ := 2 / meshWidth a b N
  let β : ℝ := -(2 * meshNode a b N j.1 / meshWidth a b N + 1)
  have heq : (fun x ↦ (dgCellLegendrePoly a b N j k).eval x *
      (dgCellLegendrePoly a b N j m).eval x) =
      fun x ↦ (Real.sqrt ((2 * (k : ℝ) + 1) / meshWidth a b N) *
          Real.sqrt ((2 * (m : ℝ) + 1) / meshWidth a b N)) *
        ((Polynomial.jacobiPoly ℝ 0 0 k).eval (α * x + β) *
          (Polynomial.jacobiPoly ℝ 0 0 m).eval (α * x + β)) := by
    ext x
    simp only [dgCellLegendrePoly, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one]
    have harg : 2 / meshWidth a b N * (x - meshNode a b N j.1) - 1 = α * x + β := by
      dsimp only [α, β]; ring
    rw [harg]
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun y ↦ (Polynomial.jacobiPoly ℝ 0 0 k).eval y * (Polynomial.jacobiPoly ℝ 0 0 m).eval y)
    (a := meshNode a b N j.1) (b := meshNode a b N (j.1 + 1)) (hc := hdx2) (d := β)
  have ha_map : α * meshNode a b N j.1 + β = -1 := by
    dsimp only [α, β]; field_simp [hdx.ne']; ring
  have hb_map : α * meshNode a b N (j.1 + 1) + β = 1 := by
    dsimp only [α, β]
    rw [meshNode_succ]
    field_simp [hdx.ne']
    ring
  rw [ha_map, hb_map, smul_eq_mul] at hsub
  rw [hsub]
  have horth : (∫ y in (-1 : ℝ)..1,
      (Polynomial.jacobiPoly ℝ 0 0 k).eval y * (Polynomial.jacobiPoly ℝ 0 0 m).eval y) =
      if k = m then 2 / (2 * (k : ℝ) + 1) else 0 := by
    split_ifs with hkm
    · subst hkm
      have hsq := Polynomial.jacobiNormSq_zero_zero k
      rw [Polynomial.jacobiNormSq_def] at hsq
      simpa [Polynomial.jacobiWeight_def, sq] using hsq
    · have h0 := Polynomial.integral_jacobiPoly_mul_eq_zero (α := (0 : ℝ)) (β := 0)
        (by norm_num) (by norm_num) hkm
      simpa using h0
  rw [horth]
  split_ifs with hkm
  · subst hkm
    have hk_pos : 0 < (2 * (k : ℝ) + 1) / meshWidth a b N := by positivity
    rw [Real.mul_self_sqrt hk_pos.le]
    field_simp [hdx.ne', (by positivity : (2 * (k : ℝ) + 1) ≠ 0)]
  · simp

lemma intervalIntegral_eq_eval_cellPoly {a b : ℝ} (hab : a < b) {N p : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ dgSpace a b N p) (j : Fin N) (F : ℝ → ℝ → ℝ) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), F x (u x)) =
      ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        F x ((cellPoly hu j).eval x) := by
  have hlt := meshNode_lt_succ hab j.pos j.1
  have hae : ∀ᵐ x ∂volume, x ∈ Set.Ioc (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) →
      F x (u x) = F x ((cellPoly hu j).eval x) := by
    have hne : ∀ᵐ x ∂volume, x ≠ meshNode a b N (j.1 + 1) :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx_ne hx
    have hx_ico : x ∈ meshCellIco a b N j := ⟨hx.1.le, lt_of_le_of_ne hx.2 hx_ne⟩
    rw [eqOn_cellPoly_meshCellIco hu j hx_ico]
  exact intervalIntegral.integral_congr_ae (by
    filter_upwards [hae] with x hx_impl hx_uIoc
    rw [Set.uIoc_of_le hlt.le] at hx_uIoc
    exact hx_impl hx_uIoc)

lemma intervalIntegral_deriv_eq_cellPoly {a b : ℝ} (hab : a < b) {N p : ℕ} {v : ℝ → ℝ}
    (hv : v ∈ dgSpace a b N p) (j : Fin N) (F : ℝ → ℝ → ℝ) :
    (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), F x (deriv v x)) =
      ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        F x ((cellPoly hv j).derivative.eval x) := by
  have hlt := meshNode_lt_succ hab j.pos j.1
  have hae : ∀ᵐ x ∂volume, x ∈ Set.Ioc (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) →
      F x (deriv v x) = F x ((cellPoly hv j).derivative.eval x) := by
    have hne : ∀ᵐ x ∂volume, x ≠ meshNode a b N (j.1 + 1) :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with x hx_ne hx
    have hx_open : x ∈ meshCellOpen a b N j := ⟨hx.1, lt_of_le_of_ne hx.2 hx_ne⟩
    have hmem : meshCellOpen a b N j ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx_open
    have hev : v =ᶠ[𝓝 x] fun y ↦ (cellPoly hv j).eval y :=
      Filter.eventuallyEq_of_mem hmem (eqOn_cellPoly hv j)
    rw [hev.deriv_eq, Polynomial.deriv]
  exact intervalIntegral.integral_congr_ae (by
    filter_upwards [hae] with x hx_impl hx_uIoc
    rw [Set.uIoc_of_le hlt.le] at hx_uIoc
    exact hx_impl hx_uIoc)

lemma intervalIntegrable_dgSpace_mul_on_cell {a b : ℝ} (hab : a < b) {N p₁ p₂ : ℕ}
    {u v : ℝ → ℝ} (hu : u ∈ dgSpace a b N p₁) (hv : v ∈ dgSpace a b N p₂) (j : Fin N) :
    IntervalIntegrable (fun x ↦ u x * v x) volume
      (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) := by
  have hcont : Continuous (fun x ↦ (cellPoly hu j).eval x * (cellPoly hv j).eval x) :=
    (cellPoly hu j).continuous.mul (cellPoly hv j).continuous
  have hint : IntervalIntegrable
      (fun x ↦ (cellPoly hu j).eval x * (cellPoly hv j).eval x)
      volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1)) :=
    hcont.intervalIntegrable (meshNode a b N j.1) (meshNode a b N (j.1 + 1))
  have hlt := meshNode_lt_succ hab j.pos j.1
  refine hint.congr_uIoo fun x hx ↦ ?_
  rw [Set.uIoo_of_le hlt.le] at hx
  rw [eqOn_cellPoly hu j hx, eqOn_cellPoly hv j hx]

lemma intervalIntegrable_dgSpace_mul {a b : ℝ} (hab : a < b) {N p₁ p₂ : ℕ}
    (hN : 0 < N) {u v : ℝ → ℝ} (hu : u ∈ dgSpace a b N p₁) (hv : v ∈ dgSpace a b N p₂) :
    IntervalIntegrable (fun x ↦ u x * v x) volume a b := by
  have hcell : ∀ k < N, IntervalIntegrable (fun x ↦ u x * v x) volume
      (meshNode a b N k) (meshNode a b N (k + 1)) := fun k hk ↦
    intervalIntegrable_dgSpace_mul_on_cell hab hu hv ⟨k, hk⟩
  have h := IntervalIntegrable.trans_iterate_Ico (Nat.zero_le N) fun k hk ↦
    hcell k hk.2
  simpa [meshNode_zero, meshNode_self a b hN] using h

lemma intervalIntegral_add_cells (a b : ℝ) {N : ℕ} (hN : 0 < N)
    {g : ℝ → ℝ} (hg : ∀ j : Fin N,
      IntervalIntegrable g volume (meshNode a b N j.1) (meshNode a b N (j.1 + 1))) :
    (∫ x in a..b, g x) =
      ∑ j : Fin N, ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)), g x := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := meshNode a b N) (n := N) fun k hk ↦ hg ⟨k, hk⟩
  rw [meshNode_zero, meshNode_self a b hN] at hsum
  rw [← hsum, Fin.sum_univ_eq_sum_range (fun k ↦
    ∫ x in (meshNode a b N k)..(meshNode a b N (k + 1)), g x) N]

/-- Cellwise inner product of `u, v ∈ dgSpace a b N p` equals the cellwise polynomial integral. -/
theorem intervalIntegral_dgSpace_mul_eq_sum_cellPoly {a b : ℝ} (hab : a < b) {N p : ℕ}
    (hN : 0 < N) {u v : ℝ → ℝ} (hu : u ∈ dgSpace a b N p) (hv : v ∈ dgSpace a b N p) :
    (∫ x in a..b, u x * v x) =
      ∑ j : Fin N, ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        (cellPoly hu j).eval x * (cellPoly hv j).eval x := by
  rw [intervalIntegral_add_cells a b hN fun j ↦
    intervalIntegrable_dgSpace_mul_on_cell hab hu hv j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := intervalIntegral_eq_eval_cellPoly hab hu j (fun x y ↦ y * v x)
  have h2 := intervalIntegral_eq_eval_cellPoly hab hv j (fun x y ↦ (cellPoly hu j).eval x * y)
  exact h1.trans h2

/-- Orthonormality of the modal Legendre DG basis on $[a, b]$:
$\int_a^b \phi_{j, k}(x) \phi_{j', k'}(x)\,dx = \delta_{(j, k), (j', k')}$. -/
theorem integral_dgModalBasisFun_mul {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    (i₁ i₂ : Fin (N * (p + 1))) :
    (∫ x in a..b, dgModalBasisFun a b N p hN i₁ x * dgModalBasisFun a b N p hN i₂ x) =
      if i₁ = i₂ then 1 else 0 := by
  rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN
    (dgModalBasisFun_mem_periodicDGSpace hab hN i₁).2
    (dgModalBasisFun_mem_periodicDGSpace hab hN i₂).2]
  simp_rw [cellPoly_dgModalBasisFun hab]
  let jk₁ := finProdFinEquiv.symm i₁
  let jk₂ := finProdFinEquiv.symm i₂
  change (∑ j : Fin N, ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
    (if j = jk₁.1 then dgCellLegendrePoly a b N jk₁.1 jk₁.2.1 else 0).eval x *
    (if j = jk₂.1 then dgCellLegendrePoly a b N jk₂.1 jk₂.2.1 else 0).eval x) =
      if i₁ = i₂ then 1 else 0
  by_cases hj : jk₁.1 = jk₂.1
  · rw [Finset.sum_eq_single jk₁.1]
    · simp only [↓reduceIte, hj]
      rw [intervalIntegral_jacobiPoly_Legendre hab hN jk₂.1 jk₁.2.1 jk₂.2.1]
      by_cases hidx : i₁ = i₂
      · subst hidx
        simp [jk₁, jk₂]
      · have hk : jk₁.2.1 ≠ jk₂.2.1 := fun heq ↦
          hidx (finProdFinEquiv.symm.injective (Prod.ext hj (Fin.ext heq)))
        simp [hidx, hk]
    · intro j _ hj1
      simp [hj1]
    · intro hmem; exact absurd (Finset.mem_univ jk₁.1) hmem
  · have hi_ne : i₁ ≠ i₂ := fun h ↦ hj (by subst h; rfl)
    simp only [hi_ne, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : j = jk₁.1
    · have h2 : j ≠ jk₂.1 := h1 ▸ hj
      simp [h2]
    · simp [h1]

private lemma cellPoly_dgModalBasisFun_expand {a b : ℝ} (hab : a < b) {N p : ℕ} (hN : 0 < N)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ p) (j : Fin N) :
    P = ∑ k : Fin (p + 1),
      Polynomial.C (∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        P.eval x * (dgCellLegendrePoly a b N j k.1).eval x) *
      dgCellLegendrePoly a b N j k.1 := by
  have hdx : 0 < meshWidth a b N := meshWidth_pos hab hN
  have hdx2 : (2 / meshWidth a b N) ≠ 0 := div_ne_zero two_ne_zero hdx.ne'
  let α : ℝ := 2 / meshWidth a b N
  let β : ℝ := -(2 * meshNode a b N j.1 / meshWidth a b N + 1)
  let Q : ℝ[X] := P.comp (Polynomial.C (meshWidth a b N / 2) * (Polynomial.X + 1) +
    Polynomial.C (meshNode a b N j.1))
  have hQ_deg : Q.degree < ((p + 1 : ℕ) : WithBot ℕ) := by
    have hlin : (Polynomial.C (meshWidth a b N / 2) * (Polynomial.X + 1) +
        Polynomial.C (meshNode a b N j.1)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp [Polynomial.natDegree_C]
    have hnd : Q.natDegree ≤ p := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hPnd : P.natDegree ≤ p :=
        Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP)
      calc
        P.natDegree * (Polynomial.C (meshWidth a b N / 2) * (Polynomial.X + 1) +
            Polynomial.C (meshNode a b N j.1)).natDegree ≤ p * 1 := Nat.mul_le_mul hPnd hlin
        _ = p := mul_one p
    exact (Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnd))
  have hQ_exp := Polynomial.poly_eq_sum_jacobiPoly (α := (0 : ℝ)) (β := 0)
    (by norm_num) (by norm_num) (p + 1) hQ_deg
  have hcomp_id : (Polynomial.C (meshWidth a b N / 2) * (Polynomial.X + 1) +
      Polynomial.C (meshNode a b N j.1)).comp (Polynomial.C α * Polynomial.X + Polynomial.C β) =
      Polynomial.X := by
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    have hadd1 : Polynomial.C α * Polynomial.X + Polynomial.C β + 1 =
        Polynomial.C α * Polynomial.X + Polynomial.C (β + 1) := by
      rw [← Polynomial.C_1, add_assoc, Polynomial.C_add]
    rw [hadd1, mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, add_assoc,
      ← Polynomial.C_add]
    have h1 : meshWidth a b N / 2 * α = 1 := by
      dsimp only [α]; field_simp [hdx.ne']
    have h2 : meshWidth a b N / 2 * (β + 1) + meshNode a b N j.1 = 0 := by
      dsimp only [β]; field_simp [hdx.ne']; ring
    rw [h1, h2, Polynomial.C_1, Polynomial.C_0, one_mul, add_zero]
  have hP_eq : P = Q.comp (Polynomial.C α * Polynomial.X + Polynomial.C β) := by
    dsimp only [Q]
    rw [Polynomial.comp_assoc, hcomp_id, Polynomial.comp_X]
  conv_lhs => rw [hP_eq, hQ_exp, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  have hnorm : Polynomial.jacobiNormSq 0 0 k.1 = 2 / (2 * (k.1 : ℝ) + 1) :=
    Polynomial.jacobiNormSq_zero_zero k.1
  have hL_eq : (Polynomial.jacobiPoly ℝ 0 0 k.1).comp
      (Polynomial.C α * Polynomial.X + Polynomial.C β) =
      Polynomial.C (Real.sqrt (meshWidth a b N / (2 * (k.1 : ℝ) + 1))) *
        dgCellLegendrePoly a b N j k.1 := by
    rw [dgCellLegendrePoly, ← mul_assoc, ← Polynomial.C_mul]
    have hsqrt : Real.sqrt (meshWidth a b N / (2 * (k.1 : ℝ) + 1)) *
        Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul1 : (meshWidth a b N / (2 * (k.1 : ℝ) + 1)) *
          ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) = 1 := by
        field_simp [hdx.ne', (by positivity : (2 * (k.1 : ℝ) + 1) ≠ 0)]
      rw [hmul1, Real.sqrt_one]
    rw [hsqrt, Polynomial.C_1, one_mul]
    congr 1
    dsimp only [α, β]
    simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_1]
    rw [mul_sub, ← Polynomial.C_mul]
    have hmul_div : 2 / meshWidth a b N * meshNode a b N j.1 =
        2 * meshNode a b N j.1 / meshWidth a b N := by ring
    rw [hmul_div]
    ring
  have hint_sub : (∫ y in (-1 : ℝ)..1,
      Polynomial.jacobiWeight 0 0 y * Q.eval y * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval y) =
      (2 / meshWidth a b N) * ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
        P.eval x * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval (α * x + β) := by
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun y ↦ Q.eval y * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval y)
      (a := meshNode a b N j.1) (b := meshNode a b N (j.1 + 1)) (hc := hdx2) (d := β)
    have ha_map : α * meshNode a b N j.1 + β = -1 := by
      dsimp only [α, β]; field_simp [hdx.ne']; ring
    have hb_map : α * meshNode a b N (j.1 + 1) + β = 1 := by
      dsimp only [α, β]; rw [meshNode_succ]; field_simp [hdx.ne']; ring
    rw [ha_map, hb_map, smul_eq_mul] at hsub
    have hQ_eval : ∀ x : ℝ, Q.eval (α * x + β) = P.eval x := fun x ↦ by
      have hx := congrArg (Polynomial.eval x) hP_eq
      simpa [Polynomial.eval_comp] using hx.symm
    have hfun : (fun x ↦ Q.eval (α * x + β) * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval (α * x + β)) =
        fun x ↦ P.eval x * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval (α * x + β) := by
      ext x; rw [hQ_eval x]
    rw [hfun] at hsub
    have hdiv : ((2 / meshWidth a b N) : ℝ)⁻¹ *
        ∫ y in (-1 : ℝ)..1, Q.eval y * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval y =
        ∫ x in (meshNode a b N j.1)..(meshNode a b N (j.1 + 1)),
          P.eval x * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval (α * x + β) := hsub.symm
    have hinv := congrArg ((2 / meshWidth a b N) * ·) hdiv
    rw [← mul_assoc, mul_inv_cancel₀ hdx2, one_mul] at hinv
    simpa [Polynomial.jacobiWeight_def] using hinv
  rw [hL_eq, ← mul_assoc, ← Polynomial.C_mul, hnorm, hint_sub]
  congr 1
  have hcoeff_eq : (2 / (2 * (k.1 : ℝ) + 1))⁻¹ * (2 / meshWidth a b N) *
      Real.sqrt (meshWidth a b N / (2 * (k.1 : ℝ) + 1)) =
      Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) := by
    have hk_pos : 0 < 2 * (k.1 : ℝ) + 1 := by positivity
    have hsq1 : Real.sqrt (meshWidth a b N / (2 * (k.1 : ℝ) + 1)) =
        Real.sqrt (meshWidth a b N) / Real.sqrt (2 * (k.1 : ℝ) + 1) :=
      Real.sqrt_div hdx.le _
    have hsq2 : Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) =
        Real.sqrt (2 * (k.1 : ℝ) + 1) / Real.sqrt (meshWidth a b N) :=
      Real.sqrt_div hk_pos.le _
    rw [hsq1, hsq2, inv_div]
    have hs1 : Real.sqrt (meshWidth a b N) ≠ 0 := (Real.sqrt_pos.mpr hdx).ne'
    have hs2 : Real.sqrt (2 * (k.1 : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
    have hsq_dx : Real.sqrt (meshWidth a b N) ^ 2 = meshWidth a b N := Real.sq_sqrt hdx.le
    have hsq_k : Real.sqrt (2 * (k.1 : ℝ) + 1) ^ 2 = 2 * (k.1 : ℝ) + 1 := Real.sq_sqrt hk_pos.le
    field_simp [hdx.ne', hk_pos.ne', hs1, hs2]
    calc
      (2 * (k.1 : ℝ) + 1) * Real.sqrt (meshWidth a b N) ^ 2 =
          (2 * (k.1 : ℝ) + 1) * meshWidth a b N := by rw [hsq_dx]
      _ = meshWidth a b N * (2 * (k.1 : ℝ) + 1) := by ring
      _ = meshWidth a b N * Real.sqrt (2 * (k.1 : ℝ) + 1) ^ 2 := by rw [hsq_k]
  have harg_eval : ∀ x : ℝ, (dgCellLegendrePoly a b N j k.1).eval x =
      Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) *
        (Polynomial.jacobiPoly ℝ 0 0 k.1).eval (α * x + β) := fun x ↦ by
    have harg : α * x + β = 2 / meshWidth a b N * (x - meshNode a b N j.1) - 1 := by
      dsimp only [α, β]; ring
    simp only [dgCellLegendrePoly, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one,
      ← harg]
  simp_rw [harg_eval]
  have hmul_c : ∀ x : ℝ, P.eval x * (Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) *
      (Polynomial.jacobiPoly ℝ 0 0 k.1).eval (α * x + β)) =
      Real.sqrt ((2 * (k.1 : ℝ) + 1) / meshWidth a b N) *
        (P.eval x * (Polynomial.jacobiPoly ℝ 0 0 k.1).eval (α * x + β)) := fun x ↦ by ring
  simp_rw [hmul_c, intervalIntegral.integral_const_mul]
  rw [← hcoeff_eq]
  congr 1
  ring

/-- Synthesis map from modal coordinates `EuclideanSpace ℝ (Fin (N * (p + 1)))` to
`periodicDGSpace a b N p`. -/
def dgModalSynthesis {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (c : EuclideanSpace ℝ (Fin (N * (p + 1)))) : periodicDGSpace a b N p :=
  ⟨∑ idx : Fin (N * (p + 1)), c idx • dgModalBasisFun a b N p hN idx,
    Submodule.sum_mem _ fun idx _ ↦
      Submodule.smul_mem _ _ (dgModalBasisFun_mem_periodicDGSpace hab hN idx)⟩

/-- Analysis map from `v ∈ periodicDGSpace a b N p` to its $L^2([a, b])$ Legendre modal
coefficients in `EuclideanSpace ℝ (Fin (N * (p + 1)))`. -/
def dgModalAnalysis {a b : ℝ} {N : ℕ} (hN : 0 < N) (p : ℕ)
    (v : periodicDGSpace a b N p) : EuclideanSpace ℝ (Fin (N * (p + 1))) :=
  WithLp.toLp 2 fun idx ↦ ∫ x in a..b, (v : ℝ → ℝ) x * dgModalBasisFun a b N p hN idx x

/-- Linear equivalence and exact $L^2([a, b])$ modal isometry
`EuclideanSpace ℝ (Fin (N * (p + 1))) ≃ₗ[ℝ] periodicDGSpace a b N p` using the orthonormal
cellwise Legendre basis. -/
def dgModalEquiv {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) :
    EuclideanSpace ℝ (Fin (N * (p + 1))) ≃ₗ[ℝ] periodicDGSpace a b N p where
  toFun := dgModalSynthesis hab hN p
  invFun := dgModalAnalysis hN p
  map_add' c d := by
    ext x
    simp [dgModalSynthesis, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext x
    simp [dgModalSynthesis, Finset.smul_sum, smul_smul]
  left_inv c := by
    ext idx
    simp only [dgModalAnalysis, dgModalSynthesis, WithLp.ofLp_toLp, Submodule.coe_mk]
    have hsum_fn : (fun x ↦ (∑ i : Fin (N * (p + 1)),
          (c i • dgModalBasisFun a b N p hN i) x) *
          dgModalBasisFun a b N p hN idx x) =
        fun x ↦ ∑ i : Fin (N * (p + 1)), c i *
          (dgModalBasisFun a b N p hN i x * dgModalBasisFun a b N p hN idx x) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_eq : (∑ i : Fin (N * (p + 1)), c i • dgModalBasisFun a b N p hN i) =
        fun x ↦ ∑ i : Fin (N * (p + 1)), (c i • dgModalBasisFun a b N p hN i) x := by
      ext x; simp [Finset.sum_apply]
    rw [hsum_eq, hsum_fn, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_dgModalBasisFun_mul hab hN]
      simp
    · intro i _
      exact (intervalIntegrable_dgSpace_mul hab hN
        (dgModalBasisFun_mem_periodicDGSpace hab hN i).2
        (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2).const_mul (c i)
  right_inv v := by
    apply Subtype.ext
    have hsum_mem : (∑ idx : Fin (N * (p + 1)),
        (dgModalAnalysis hN p v) idx • dgModalBasisFun a b N p hN idx) ∈
        periodicDGSpace a b N p :=
      Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (dgModalBasisFun_mem_periodicDGSpace hab hN idx)
    change (∑ idx : Fin (N * (p + 1)),
        (dgModalAnalysis hN p v) idx • dgModalBasisFun a b N p hN idx) = (v : ℝ → ℝ)
    symm
    rw [eq_periodicCellFun_of_mem_periodicDGSpace hab hN v.2,
      eq_periodicCellFun_of_mem_periodicDGSpace hab hN hsum_mem]
    congr 1
    funext j
    have hv_cell : cellPoly v.2.2 j = ∑ k : Fin (p + 1),
        Polynomial.C ((dgModalAnalysis hN p v) (finProdFinEquiv (j, k))) *
          dgCellLegendrePoly a b N j k.1 := by
      have hexp := cellPoly_dgModalBasisFun_expand hab hN (cellPoly_mem_degreeLE v.2.2 j) j
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      simp only [dgModalAnalysis, WithLp.ofLp_toLp]
      let idx := finProdFinEquiv (j, k)
      rw [intervalIntegral_dgSpace_mul_eq_sum_cellPoly hab hN v.2.2
        (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2]
      rw [Finset.sum_eq_single j]
      · simp [idx, cellPoly_dgModalBasisFun hab]
      · intro j' _ hj'
        have hj'_ne : j' ≠ (finProdFinEquiv.symm idx).1 := by simpa [idx] using hj'
        have hcp := cellPoly_dgModalBasisFun hab hN idx j'
        simp only [hj'_ne, ↓reduceIte] at hcp
        rw [hcp]
        simp
      · intro hjmem; exact absurd (Finset.mem_univ j) hjmem
    have hsum_cell : cellPoly hsum_mem.2 j = ∑ idx : Fin (N * (p + 1)),
        (dgModalAnalysis hN p v) idx •
          cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j := by
      refine cellPoly_unique hab hsum_mem.2 j fun x hx ↦ ?_
      dsimp only
      rw [Polynomial.eval_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Polynomial.eval_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        eqOn_cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j hx]
    rw [hsum_cell, hv_cell]
    rw [← Equiv.sum_comp finProdFinEquiv
      (fun idx : Fin (N * (p + 1)) ↦ (dgModalAnalysis hN p v) idx •
        cellPoly (dgModalBasisFun_mem_periodicDGSpace hab hN idx).2 j)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [cellPoly_dgModalBasisFun hab, Polynomial.smul_eq_C_mul]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hcp := cellPoly_dgModalBasisFun hab hN (finProdFinEquiv (j', k)) j
      simp only [finProdFinEquiv.symm_apply_apply, hj'.symm, ↓reduceIte] at hcp
      rw [hcp, smul_zero]
    · intro hjmem; exact absurd (Finset.mem_univ j) hjmem

/-- Pointwise evaluation of `dgModalEquiv hab hN p c` as a linear combination of the modal basis
functions. -/
@[simp, grind =]
theorem dgModalEquiv_apply {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (c : EuclideanSpace ℝ (Fin (N * (p + 1)))) (x : ℝ) :
    (dgModalEquiv hab hN p c : ℝ → ℝ) x =
      ∑ idx : Fin (N * (p + 1)), c idx * dgModalBasisFun a b N p hN idx x := by
  have hsum : (dgModalEquiv hab hN p c : ℝ → ℝ) =
      ∑ idx : Fin (N * (p + 1)), c idx • dgModalBasisFun a b N p hN idx := rfl
  rw [hsum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ rfl

/-- Exact finite dimension $\dim_{\mathbb{R}}(\mathrm{periodicDGSpace}(a, b, N, p)) = N (p + 1)$
for $a < b$ and $0 < N$. -/
theorem finrank_periodicDGSpace {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ) :
    Module.finrank ℝ (periodicDGSpace a b N p) = N * (p + 1) := by
  rw [← (dgModalEquiv hab hN p).finrank_eq, finrank_euclideanSpace_fin]

/-- Exact $L^2([a, b])$ inner-product isometry of `dgModalEquiv`:
$\int_a^b (\Phi c)(x) (\Phi d)(x)\,dx = \langle c, d \rangle$. -/
theorem integral_dgModalEquiv_mul {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (c d : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    (∫ x in a..b, (dgModalEquiv hab hN p c : ℝ → ℝ) x *
        (dgModalEquiv hab hN p d : ℝ → ℝ) x) =
      inner ℝ c d := by
  have hfun : (fun x ↦ (dgModalEquiv hab hN p c : ℝ → ℝ) x *
        (dgModalEquiv hab hN p d : ℝ → ℝ) x) =
      fun x ↦ ∑ i₁ : Fin (N * (p + 1)), ∑ i₂ : Fin (N * (p + 1)),
        (c i₁ * d i₂) *
          (dgModalBasisFun a b N p hN i₁ x * dgModalBasisFun a b N p hN i₂ x) := by
    ext x
    rw [dgModalEquiv_apply, dgModalEquiv_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · have hsum2 : (∑ i₁ : Fin (N * (p + 1)),
        ∫ x in a..b, ∑ i₂ : Fin (N * (p + 1)), (c i₁ * d i₂) *
          (dgModalBasisFun a b N p hN i₁ x * dgModalBasisFun a b N p hN i₂ x)) =
        ∑ i₁ : Fin (N * (p + 1)), ∑ i₂ : Fin (N * (p + 1)),
          (c i₁ * d i₂) *
            (∫ x in a..b, dgModalBasisFun a b N p hN i₁ x *
              dgModalBasisFun a b N p hN i₂ x) := by
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i₂ _ ↦ intervalIntegral.integral_const_mul _ _
      · intro i₂ _
        exact (intervalIntegrable_dgSpace_mul hab hN
          (dgModalBasisFun_mem_periodicDGSpace hab hN i₁).2
          (dgModalBasisFun_mem_periodicDGSpace hab hN i₂).2).const_mul _
    rw [hsum2]
    simp_rw [integral_dgModalBasisFun_mul hab hN]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  · intro i₁ _
    have hi : IntervalIntegrable (fun x ↦ ∑ i₂ : Fin (N * (p + 1)), (c i₁ * d i₂) *
        (dgModalBasisFun a b N p hN i₁ x * dgModalBasisFun a b N p hN i₂ x))
        volume a b := by
      have hfn_eq : (fun x ↦ ∑ i₂ : Fin (N * (p + 1)), (c i₁ * d i₂) *
          (dgModalBasisFun a b N p hN i₁ x * dgModalBasisFun a b N p hN i₂ x)) =
          ∑ i₂ : Fin (N * (p + 1)), fun x ↦ (c i₁ * d i₂) *
            (dgModalBasisFun a b N p hN i₁ x * dgModalBasisFun a b N p hN i₂ x) := by
        ext x; simp
      rw [hfn_eq]
      exact IntervalIntegrable.sum Finset.univ fun i₂ _ ↦
        (intervalIntegrable_dgSpace_mul hab hN
          (dgModalBasisFun_mem_periodicDGSpace hab hN i₁).2
          (dgModalBasisFun_mem_periodicDGSpace hab hN i₂).2).const_mul _
    exact hi

/-- Exact $L^2([a, b])$ norm-squared isometry of `dgModalEquiv`:
$\int_a^b ((\Phi c)(x))^2\,dx = \|c\|^2$. -/
theorem integral_dgModalEquiv_sq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (p : ℕ)
    (c : EuclideanSpace ℝ (Fin (N * (p + 1)))) :
    (∫ x in a..b, ((dgModalEquiv hab hN p c : ℝ → ℝ) x) ^ 2) = ‖c‖ ^ 2 := by
  simp_rw [sq, integral_dgModalEquiv_mul hab hN p c c, real_inner_self_eq_norm_sq, sq]

end Papers.arxiv_2312_09592
