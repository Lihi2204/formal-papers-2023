module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2307_13781.BigMReformulation
public import Papers.arxiv_2307_13781.InnerApproxKKT

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Facility Location Reduction, Benchmark Cost Families, and Illustrative Example

Formalizes the application model, benchmark inverse S-shaped cost functions, and worked numerical
example from Sections 3, 4.1, and Appendix B of Arka Das, Ankur Sinha, and Sachin Jayaswal,
*An Exact Algorithm for Optimization Problems with Inverse S-shaped Function* (`arXiv:2307.13781`),
under standard Lean axioms:

1. **Facility location problem with economies and diseconomies of scale (`eq:origObj6`–
   `eq:origConstt7`)**: defines `FacilityLocationProblem`, `FLPPoint`, `flpFeasible`, `flpObj`,
   and `IsFLPOptimal`, constructs the exact embedding `toInverseSProblem` into the general model
   `InverseSProblem`, proves convexity of the embedded objective `f` and every constraint `g_m`,
   and establishes an objective-preserving bijection `flp_reduction_equiv` between feasible sets.
2. **Benchmark inverse S-shaped cost functions (Section 4.1, `eq:fundef4`, `eq:fundef5`, cubic,
   Table 1)**: proves `isInverseSShaped_costType1` (square-root / quadratic piecewise family,
   explicitly witnessing non-differentiability at the deflection point `z₀`),
   `isInverseSShaped_costType2` (square-root / congestion rational piecewise family on compact
   subintervals `[0, K']` with `K' < K`, with exact one-sided derivatives and non-differentiability
   when slopes mismatch as well as `C¹` matching under Table 1 parameters), and
   `isInverseSShaped_costType3` (cubic family `a * (z - z₀)^3 + ε * (z - z₀) + w`).
3. **Appendix B illustrative example (`eq:exorigObj`–`eq:excons24`)**: verifies
   `IsInverseSShaped exPhi 1 5 7 0 0`, the tangent extensions `exPhiCap_eq` and `exPhiCup_eq`,
   the tight Big-$M$ constants `M^0 = 125` and `M^1 = 133`, global optimality and uniqueness of
   `(x₁, x₂) = (3/2, 9/2)` with optimal value `-423 / 8 = -52.875`, and exact Iteration-1 inner
   approximation values over `{1, 7}` (`-206 / 3`) and `{0, 7}` (`-1515 / 14`).

## Main declarations

- **Facility location reduction**: `FacilityLocationProblem`, `FLPPoint`, `FLPConsIdx`,
  `FacilityLocationProblem.flpFeasible`, `FacilityLocationProblem.flpObj`,
  `FacilityLocationProblem.IsFLPOptimal`, `FacilityLocationProblem.toInverseSProblem`,
  `flp_f_convexOn`, `flp_g_convexOn`, `flpToOrig`, `origToFlp`, `flp_reduction_equiv`,
  `flp_isFLPOptimal_iff`.
- **Benchmark cost families**: `costType1`, `isInverseSShaped_costType1`,
  `costType1_not_differentiableAt`, `costType2`, `isInverseSShaped_costType2`,
  `costType2_not_differentiableAt`, `costType2_differentiableAt_of_slope_eq`, `costType3`,
  `isInverseSShaped_costType3`.
- **Illustrative example**: `exPhi`, `exPhi_eq_costType3`, `isInverseSShaped_exPhi`,
  `exPhiCap_eq`, `exPhiCup_eq`, `exProblem`, `exProblem_f_convexOn`, `exProblem_g_convexOn`,
  `exProblem_isInverseSShaped`, `exProblem_bigM0_eq`, `exProblem_bigM1_eq`, `exOptPoint`,
  `exProblem_opt_value`, `exProblem_isOrigOptimal`, `exProblem_unique_opt`, `exPhi_at_one`,
  `exProblem_iter1_exact_S17`, `exProblem_iter1_S07`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.13781`):
- Section 3 (`\label{eq:origObj6}`–`\label{eq:origConstt7}`): facility location model and
  reduction to `(1)–(5)`.
- Section 4.1 (`\label{eq:fundef4}`, cubic, Table 1): benchmark inverse
  S-shaped cost functions.
- Appendix B (`\label{eq:exorigObj}`–`\label{eq:excons24}`): illustrative numerical example.
-/

public section

namespace Papers.arxiv_2307_13781

private lemma convexOn_univ_of_affine {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → ℝ} (haff : ∀ u v (a b : ℝ), a + b = 1 → h (a • u + b • v) = a * h u + b * h v) :
    ConvexOn ℝ Set.univ h :=
  ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ by
    rw [smul_eq_mul, smul_eq_mul, haff u v a b hab]⟩

/-! ### 1. Facility Location Problem with Economies and Diseconomies of Scale -/

section FacilityLocation

/-- Capacitated facility location problem with economies and diseconomies of scale, indexed by
customer locations `ιM` and facility locations `ιN`. -/
structure FacilityLocationProblem (ιM ιN : Type*) where
  /-- Fixed opening cost `F_j` for facility `j`. -/
  F : ιN → ℝ
  /-- Unit transportation cost `c_{ij}` from facility `j` to customer `i`. -/
  c : Matrix ιM ιN ℝ
  /-- Demand `d_i` of customer `i`. -/
  d : ιM → ℝ
  /-- Production capacity `K_j` of facility `j`. -/
  K : ιN → ℝ
  /-- Economic (deflection) point `z_j^0` of facility `j`. -/
  z₀ : ιN → ℝ
  /-- Inverse S-shaped production cost function `φ_j(z_j)` of facility `j`. -/
  φ : ιN → ℝ → ℝ
  /-- Left-hand derivative of `φ_j` at `z_j^0`. -/
  dMinus : ιN → ℝ
  /-- Right-hand derivative of `φ_j` at `z_j^0`. -/
  dPlus : ιN → ℝ

/-- Decision point `(x, z, l₀, l₁, λ)` for the facility location problem. -/
@[ext]
structure FLPPoint (ιM ιN : Type*) where
  /-- Transportation quantities `x_{ij}` from facility `j` to customer `i`. -/
  x : Matrix ιM ιN ℝ
  /-- Production quantities `z_j` at facility `j`. -/
  z : ιN → ℝ
  /-- Binary indicator `l_{j0}` for operating at or below `z_j^0`. -/
  l₀ : ιN → ℝ
  /-- Binary indicator `l_{j1}` for operating above `z_j^0`. -/
  l₁ : ιN → ℝ
  /-- Binary indicator `λ_j = l_{j0} + l_{j1}` for opening facility `j`. -/
  lam : ιN → ℝ

variable {ιM ιN : Type*}

/-- Feasible set of the facility location problem. -/
def FacilityLocationProblem.flpFeasible [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) : Set (FLPPoint ιM ιN) :=
  {q | (∀ i, P.d i ≤ ∑ j, q.x i j) ∧
    (∀ j, q.lam j = q.l₀ j + q.l₁ j) ∧
    (∀ j, q.lam j ≤ 1) ∧
    (∀ j, P.z₀ j * q.l₁ j ≤ q.z j ∧ q.z j ≤ P.K j * q.l₁ j + P.z₀ j * q.l₀ j) ∧
    (∀ j, ∑ i, q.x i j ≤ q.z j) ∧
    (∀ j, Optimization.IsBinary (q.l₀ j) ∧ Optimization.IsBinary (q.l₁ j)) ∧
    (∀ i j, 0 ≤ q.x i j)}

/-- Definitional expansion of `FacilityLocationProblem.flpFeasible`. -/
lemma FacilityLocationProblem.flpFeasible_def [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) :
    P.flpFeasible =
      {q | (∀ i, P.d i ≤ ∑ j, q.x i j) ∧
        (∀ j, q.lam j = q.l₀ j + q.l₁ j) ∧
        (∀ j, q.lam j ≤ 1) ∧
        (∀ j, P.z₀ j * q.l₁ j ≤ q.z j ∧ q.z j ≤ P.K j * q.l₁ j + P.z₀ j * q.l₀ j) ∧
        (∀ j, ∑ i, q.x i j ≤ q.z j) ∧
        (∀ j, Optimization.IsBinary (q.l₀ j) ∧ Optimization.IsBinary (q.l₁ j)) ∧
        (∀ i j, 0 ≤ q.x i j)} := by rfl

/-- Membership characterization for `FacilityLocationProblem.flpFeasible`. -/
@[simp]
lemma FacilityLocationProblem.mem_flpFeasible_iff [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) {q : FLPPoint ιM ιN} :
    q ∈ P.flpFeasible ↔
      (∀ i, P.d i ≤ ∑ j, q.x i j) ∧
      (∀ j, q.lam j = q.l₀ j + q.l₁ j) ∧
      (∀ j, q.lam j ≤ 1) ∧
      (∀ j, P.z₀ j * q.l₁ j ≤ q.z j ∧ q.z j ≤ P.K j * q.l₁ j + P.z₀ j * q.l₀ j) ∧
      (∀ j, ∑ i, q.x i j ≤ q.z j) ∧
      (∀ j, Optimization.IsBinary (q.l₀ j) ∧ Optimization.IsBinary (q.l₁ j)) ∧
      (∀ i j, 0 ≤ q.x i j) := by rfl

/-- Total cost objective of the facility location problem: fixed opening costs, transportation
costs, and inverse S-shaped production costs. -/
def FacilityLocationProblem.flpObj [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (q : FLPPoint ιM ιN) : ℝ :=
  ∑ j, P.F j * q.lam j + ∑ i, ∑ j, P.c i j * q.x i j + ∑ j, P.φ j (q.z j)

/-- Definitional expansion of `FacilityLocationProblem.flpObj`. -/
lemma FacilityLocationProblem.flpObj_def [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (q : FLPPoint ιM ιN) :
    P.flpObj q =
      ∑ j, P.F j * q.lam j + ∑ i, ∑ j, P.c i j * q.x i j + ∑ j, P.φ j (q.z j) := by rfl

/-- Global optimality for the facility location problem. -/
def FacilityLocationProblem.IsFLPOptimal [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (q : FLPPoint ιM ιN) : Prop :=
  q ∈ P.flpFeasible ∧ IsMinOn P.flpObj P.flpFeasible q

/-- Definitional expansion of `FacilityLocationProblem.IsFLPOptimal`. -/
lemma FacilityLocationProblem.isFLPOptimal_def [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (q : FLPPoint ιM ιN) :
    P.IsFLPOptimal q = (q ∈ P.flpFeasible ∧ IsMinOn P.flpObj P.flpFeasible q) := by rfl

/-- Characterization of `FacilityLocationProblem.IsFLPOptimal`. -/
@[simp]
lemma FacilityLocationProblem.isFLPOptimal_iff [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (q : FLPPoint ιM ιN) :
    P.IsFLPOptimal q ↔ q ∈ P.flpFeasible ∧ ∀ q' ∈ P.flpFeasible, P.flpObj q ≤ P.flpObj q' := by
  rfl

/-- At every FLP-feasible point, the facility-opening indicator `λ_j = l_{j0} + l_{j1}` is
automatically binary. -/
theorem flpFeasible_lam_isBinary [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) {q : FLPPoint ιM ιN} (hq : q ∈ P.flpFeasible) (j : ιN) :
    Optimization.IsBinary (q.lam j) := by
  have hmem := P.mem_flpFeasible_iff.mp hq
  rw [hmem.2.1 j]
  have hle : q.l₀ j + q.l₁ j ≤ 1 := by linarith [hmem.2.1 j, hmem.2.2.1 j]
  rcases (Optimization.isBinary_iff (q.l₀ j)).mp (hmem.2.2.2.2.2.1 j).1 with h0 | h0 <;>
  rcases (Optimization.isBinary_iff (q.l₁ j)).mp (hmem.2.2.2.2.2.1 j).2 with h1 | h1 <;>
  simp [h0, h1] at hle ⊢
  linarith

/-- Index type for the linear inequality constraints arising when embedding a facility location
problem into the general model `InverseSProblem`. -/
inductive FLPConsIdx (ιM ιN : Type*)
  /-- Customer demand satisfaction `d_i - ∑_j x_{ij} ≤ 0`. -/
  | demand (i : ιM)
  /-- Mutual exclusion `l_{j0} + l_{j1} - 1 ≤ 0`. -/
  | openCap (j : ιN)
  /-- Lower linking bound `z_j^0 l_{j1} - z_j ≤ 0`. -/
  | zLower (j : ιN)
  /-- Upper linking bound `z_j - (K_j l_{j1} + z_j^0 l_{j0}) ≤ 0`. -/
  | zUpper (j : ιN)
  /-- Flow-capacity bound `∑_i x_{ij} - z_j ≤ 0`. -/
  | flowCap (j : ιN)
  /-- Nonnegativity bound `-l_{j0} ≤ 0` for the integer variable encoding `l_{j0}`. -/
  | l0Lower (j : ιN)
  /-- Upper binary bound `l_{j0} - 1 ≤ 0` for the integer variable encoding `l_{j0}`. -/
  | l0Upper (j : ιN)
  /-- Nonnegativity bound `-l_{j1} ≤ 0` for the integer variable encoding `l_{j1}`. -/
  | l1Lower (j : ιN)
  /-- Upper binary bound `l_{j1} - 1 ≤ 0` for the integer variable encoding `l_{j1}`. -/
  | l1Upper (j : ιN)
  /-- Nonnegativity bound `-x_{ij} ≤ 0`. -/
  | xNonneg (i : ιM) (j : ιN)

/-- Embedding of the facility location problem as an instance of the general mixed-integer
non-convex problem `InverseSProblem`, encoding the binary region indicators `(l₀, l₁)` as bounded
integer variables `ιN ⊕ ιN → ℤ`. -/
def FacilityLocationProblem.toInverseSProblem [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) :
    InverseSProblem ιM ιN (FLPConsIdx ιM ιN) (ιN ⊕ ιN) where
  f p := ∑ j, P.F j * (p.2 (Sum.inl j) + p.2 (Sum.inr j)) + ∑ i, ∑ j, P.c i j * p.1 i j
  g m p :=
    match m with
    | .demand i => P.d i - ∑ j, p.1 i j
    | .openCap j => p.2.1 (Sum.inl j) + p.2.1 (Sum.inr j) - 1
    | .zLower j => P.z₀ j * p.2.1 (Sum.inr j) - p.2.2 j
    | .zUpper j => p.2.2 j - (P.K j * p.2.1 (Sum.inr j) + P.z₀ j * p.2.1 (Sum.inl j))
    | .flowCap j => (∑ i, p.1 i j) - p.2.2 j
    | .l0Lower j => -p.2.1 (Sum.inl j)
    | .l0Upper j => p.2.1 (Sum.inl j) - 1
    | .l1Lower j => -p.2.1 (Sum.inr j)
    | .l1Upper j => p.2.1 (Sum.inr j) - 1
    | .xNonneg i j => -p.1 i j
  φ := P.φ
  e _ := 0
  z₀ := P.z₀
  K := P.K
  dMinus := P.dMinus
  dPlus := P.dPlus

@[simp]
lemma FacilityLocationProblem.toInverseSProblem_f [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (p : Matrix ιM ιN ℝ × (ιN ⊕ ιN → ℝ)) :
    P.toInverseSProblem.f p =
      ∑ j, P.F j * (p.2 (Sum.inl j) + p.2 (Sum.inr j)) + ∑ i, ∑ j, P.c i j * p.1 i j := by rfl

@[simp]
lemma FacilityLocationProblem.toInverseSProblem_φ [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (j : ιN) :
    P.toInverseSProblem.φ j = P.φ j := by rfl

@[simp]
lemma FacilityLocationProblem.toInverseSProblem_e [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (j : ιN) :
    P.toInverseSProblem.e j = 0 := by rfl

@[simp]
lemma FacilityLocationProblem.toInverseSProblem_z₀ [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (j : ιN) :
    P.toInverseSProblem.z₀ j = P.z₀ j := by rfl

@[simp]
lemma FacilityLocationProblem.toInverseSProblem_K [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (j : ιN) :
    P.toInverseSProblem.K j = P.K j := by rfl

@[simp]
lemma FacilityLocationProblem.toInverseSProblem_dMinus [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (j : ιN) :
    P.toInverseSProblem.dMinus j = P.dMinus j := by rfl

@[simp]
lemma FacilityLocationProblem.toInverseSProblem_dPlus [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (j : ιN) :
    P.toInverseSProblem.dPlus j = P.dPlus j := by rfl

/-- The embedded objective component `f` of a facility location problem is convex on `Set.univ`. -/
theorem flp_f_convexOn [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN) :
    ConvexOn ℝ Set.univ P.toInverseSProblem.f := by
  refine convexOn_univ_of_affine fun u v a b _ ↦ ?_
  dsimp only [FacilityLocationProblem.toInverseSProblem, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h1 : ∑ j, P.F j * ((a * u.2 (Sum.inl j) + b * v.2 (Sum.inl j)) +
        (a * u.2 (Sum.inr j) + b * v.2 (Sum.inr j))) =
      a * ∑ j, P.F j * (u.2 (Sum.inl j) + u.2 (Sum.inr j)) +
      b * ∑ j, P.F j * (v.2 (Sum.inl j) + v.2 (Sum.inr j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i, ∑ j, P.c i j * (a * u.1 i j + b * v.1 i j) =
      a * ∑ i, ∑ j, P.c i j * u.1 i j + b * ∑ i, ∑ j, P.c i j * v.1 i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Every embedded constraint `g_m` of a facility location problem is convex on `Set.univ`. -/
theorem flp_g_convexOn [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN) :
    ∀ m, ConvexOn ℝ Set.univ (P.toInverseSProblem.g m) := by
  intro m
  refine convexOn_univ_of_affine fun u v a b hab ↦ ?_
  cases m with
  | demand i =>
    dsimp only [FacilityLocationProblem.toInverseSProblem, Prod.smul_fst, Prod.fst_add,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hd : P.d i = a * P.d i + b * P.d i := by rw [← add_mul, hab, one_mul]
    linarith
  | flowCap j =>
    dsimp only [FacilityLocationProblem.toInverseSProblem, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  | openCap j | l0Upper j | l1Upper j =>
    dsimp only [FacilityLocationProblem.toInverseSProblem, Prod.smul_snd, Prod.snd_add,
      Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  | zLower j | zUpper j | l0Lower j | l1Lower j | xNonneg i j =>
    dsimp only [FacilityLocationProblem.toInverseSProblem, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

/-- Forward map from FLP decision points to decision points of the embedded `InverseSProblem`,
encoding binary real indicators `l₀, l₁` as integer coordinates `Sum.inl j ↦ l₀ j`,
`Sum.inr j ↦ l₁ j`. -/
noncomputable def flpToOrig (q : FLPPoint ιM ιN) :
    Matrix ιM ιN ℝ × (ιN ⊕ ιN → ℤ) × (ιN → ℝ) := by
  classical
  exact (q.x,
    fun s ↦ match s with
      | Sum.inl j => if q.l₀ j = 0 then 0 else 1
      | Sum.inr j => if q.l₁ j = 0 then 0 else 1,
    q.z)

/-- Reverse map from decision points of the embedded `InverseSProblem` back to `FLPPoint`. -/
def origToFlp (p : Matrix ιM ιN ℝ × (ιN ⊕ ιN → ℤ) × (ιN → ℝ)) : FLPPoint ιM ιN :=
  ⟨p.1, p.2.2,
    fun j ↦ (p.2.1 (Sum.inl j) : ℝ),
    fun j ↦ (p.2.1 (Sum.inr j) : ℝ),
    fun j ↦ (p.2.1 (Sum.inl j) : ℝ) + (p.2.1 (Sum.inr j) : ℝ)⟩

/-- Definitional expansion of `origToFlp`. -/
lemma origToFlp_def (p : Matrix ιM ιN ℝ × (ιN ⊕ ιN → ℤ) × (ιN → ℝ)) :
    origToFlp p = ⟨p.1, p.2.2,
      fun j ↦ (p.2.1 (Sum.inl j) : ℝ),
      fun j ↦ (p.2.1 (Sum.inr j) : ℝ),
      fun j ↦ (p.2.1 (Sum.inl j) : ℝ) + (p.2.1 (Sum.inr j) : ℝ)⟩ := by rfl

private lemma flpToOrig_cast_inl (q : FLPPoint ιM ιN) {j : ιN}
    (hb : Optimization.IsBinary (q.l₀ j)) :
    ((flpToOrig q).2.1 (Sum.inl j) : ℝ) = q.l₀ j := by
  classical
  dsimp only [flpToOrig]
  rcases (Optimization.isBinary_iff (q.l₀ j)).mp hb with h | h <;> simp [h]

private lemma flpToOrig_cast_inr (q : FLPPoint ιM ιN) {j : ιN}
    (hb : Optimization.IsBinary (q.l₁ j)) :
    ((flpToOrig q).2.1 (Sum.inr j) : ℝ) = q.l₁ j := by
  classical
  dsimp only [flpToOrig]
  rcases (Optimization.isBinary_iff (q.l₁ j)).mp hb with h | h <;> simp [h]

private lemma int_eq_zero_or_one_of_Icc {k : ℤ} (h0 : (0 : ℝ) ≤ (k : ℝ))
    (h1 : (k : ℝ) ≤ 1) : k = 0 ∨ k = 1 := by
  have hk0 : 0 ≤ k := by exact_mod_cast h0
  have hk1 : k ≤ 1 := by exact_mod_cast h1
  omega

/-- `flpToOrig` maps `P.flpFeasible` into `P.toInverseSProblem.origFeasible` whenever
`0 ≤ z_j^0 ≤ K_j` for every facility `j`. -/
theorem flpToOrig_mem [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN)
    (hdom : ∀ j, 0 ≤ P.z₀ j ∧ P.z₀ j ≤ P.K j) {q : FLPPoint ιM ιN} (hq : q ∈ P.flpFeasible) :
    flpToOrig q ∈ P.toInverseSProblem.origFeasible := by
  have hmem := P.mem_flpFeasible_iff.mp hq
  rw [InverseSProblem.mem_origFeasible_iff]
  have hx : (flpToOrig q).1 = q.x := rfl
  have hz : (flpToOrig q).2.2 = q.z := rfl
  have hinl : ∀ j, intVecCast (flpToOrig q).2.1 (Sum.inl j) = q.l₀ j := fun j ↦ by
    rw [intVecCast_apply]; exact flpToOrig_cast_inl q (hmem.2.2.2.2.2.1 j).1
  have hinr : ∀ j, intVecCast (flpToOrig q).2.1 (Sum.inr j) = q.l₁ j := fun j ↦ by
    rw [intVecCast_apply]; exact flpToOrig_cast_inr q (hmem.2.2.2.2.2.1 j).2
  refine ⟨fun m ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [FacilityLocationProblem.toInverseSProblem]
    cases m with
    | demand i => dsimp only; rw [hx]; linarith [hmem.1 i]
    | openCap j => dsimp only; rw [hinl, hinr]; linarith [hmem.2.1 j, hmem.2.2.1 j]
    | zLower j => dsimp only; rw [hinr, hz]; linarith [(hmem.2.2.2.1 j).1]
    | zUpper j => dsimp only; rw [hinl, hinr, hz]; linarith [(hmem.2.2.2.1 j).2]
    | flowCap j => dsimp only; rw [hx, hz]; linarith [hmem.2.2.2.2.1 j]
    | l0Lower j => dsimp only; rw [hinl]; linarith [(hmem.2.2.2.2.2.1 j).1.nonneg]
    | l0Upper j => dsimp only; rw [hinl]; linarith [(hmem.2.2.2.2.2.1 j).1.le_one]
    | l1Lower j => dsimp only; rw [hinr]; linarith [(hmem.2.2.2.2.2.1 j).2.nonneg]
    | l1Upper j => dsimp only; rw [hinr]; linarith [(hmem.2.2.2.2.2.1 j).2.le_one]
    | xNonneg i j => dsimp only; rw [hx]; linarith [hmem.2.2.2.2.2.2 i j]
  · rw [hz]
    have hb0 := (hmem.2.2.2.2.2.1 j).1
    have hb1 := (hmem.2.2.2.2.2.1 j).2
    have hsum : q.l₀ j + q.l₁ j ≤ 1 := by linarith [hmem.2.1 j, hmem.2.2.1 j]
    have hlo : 0 ≤ q.z j := (mul_nonneg (hdom j).1 hb1.nonneg).trans (hmem.2.2.2.1 j).1
    have hhi : q.z j ≤ P.K j := by
      have hub := (hmem.2.2.2.1 j).2
      rcases (Optimization.isBinary_iff (q.l₀ j)).mp hb0 with h0 | h0 <;>
      rcases (Optimization.isBinary_iff (q.l₁ j)).mp hb1 with h1 | h1
      · rw [h0, h1] at hub; linarith [(hdom j).1, (hdom j).2]
      · rw [h0, h1] at hub; linarith
      · rw [h0, h1] at hub; linarith [(hdom j).2]
      · linarith
    exact ⟨hlo, hhi⟩

/-- `origToFlp` maps `P.toInverseSProblem.origFeasible` into `P.flpFeasible`. -/
theorem origToFlp_mem [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN)
    {p : Matrix ιM ιN ℝ × (ιN ⊕ ιN → ℤ) × (ιN → ℝ)}
    (hp : p ∈ P.toInverseSProblem.origFeasible) :
    origToFlp p ∈ P.flpFeasible := by
  have hg := (P.toInverseSProblem.mem_origFeasible_iff.mp hp).1
  rw [P.mem_flpFeasible_iff]
  refine ⟨fun i ↦ sub_nonpos.mp (hg (.demand i)), fun _ ↦ rfl, fun j ↦ ?_, fun j ↦ ⟨?_, ?_⟩,
    fun j ↦ sub_nonpos.mp (hg (.flowCap j)), fun j ↦ ⟨?_, ?_⟩,
    fun i j ↦ neg_nonpos.mp (hg (.xNonneg i j))⟩
  · have h := hg (.openCap j); dsimp only [FacilityLocationProblem.toInverseSProblem] at h
    rw [intVecCast_apply, intVecCast_apply] at h; dsimp only [origToFlp]; linarith
  · have h := hg (.zLower j); dsimp only [FacilityLocationProblem.toInverseSProblem] at h
    rw [intVecCast_apply] at h; dsimp only [origToFlp]; linarith
  · have h := hg (.zUpper j); dsimp only [FacilityLocationProblem.toInverseSProblem] at h
    rw [intVecCast_apply, intVecCast_apply] at h; dsimp only [origToFlp]; linarith
  · have h0 := hg (.l0Lower j); have h1 := hg (.l0Upper j)
    dsimp only [FacilityLocationProblem.toInverseSProblem] at h0 h1
    rw [intVecCast_apply] at h0 h1
    rcases int_eq_zero_or_one_of_Icc (by linarith) (by linarith) with hk | hk <;>
      simp [origToFlp, hk]
  · have h0 := hg (.l1Lower j); have h1 := hg (.l1Upper j)
    dsimp only [FacilityLocationProblem.toInverseSProblem] at h0 h1
    rw [intVecCast_apply] at h0 h1
    rcases int_eq_zero_or_one_of_Icc (by linarith) (by linarith) with hk | hk <;>
      simp [origToFlp, hk]

/-- Left-inverse identity `origToFlp (flpToOrig q) = q` on `P.flpFeasible`. -/
theorem origToFlp_flpToOrig [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN)
    {q : FLPPoint ιM ιN} (hq : q ∈ P.flpFeasible) :
    origToFlp (flpToOrig q) = q := by
  have hmem := P.mem_flpFeasible_iff.mp hq
  ext i j
  · rfl
  · rfl
  · exact flpToOrig_cast_inl q (hmem.2.2.2.2.2.1 i).1
  · exact flpToOrig_cast_inr q (hmem.2.2.2.2.2.1 i).2
  · dsimp only [origToFlp]
    rw [flpToOrig_cast_inl q (hmem.2.2.2.2.2.1 i).1,
      flpToOrig_cast_inr q (hmem.2.2.2.2.2.1 i).2, hmem.2.1 i]

/-- Right-inverse identity `flpToOrig (origToFlp p) = p` on `P.toInverseSProblem.origFeasible`. -/
theorem flpToOrig_origToFlp [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN)
    {p : Matrix ιM ιN ℝ × (ιN ⊕ ιN → ℤ) × (ιN → ℝ)}
    (hp : p ∈ P.toInverseSProblem.origFeasible) :
    flpToOrig (origToFlp p) = p := by
  classical
  have hg := (P.toInverseSProblem.mem_origFeasible_iff.mp hp).1
  refine Prod.ext rfl (Prod.ext (funext fun s ↦ ?_) rfl)
  cases s with
  | inl j =>
    have h0 := hg (.l0Lower j); have h1 := hg (.l0Upper j)
    dsimp only [FacilityLocationProblem.toInverseSProblem] at h0 h1
    rw [intVecCast_apply] at h0 h1
    dsimp only [flpToOrig, origToFlp]
    rcases int_eq_zero_or_one_of_Icc (by linarith) (by linarith) with hk | hk <;> simp [hk]
  | inr j =>
    have h0 := hg (.l1Lower j); have h1 := hg (.l1Upper j)
    dsimp only [FacilityLocationProblem.toInverseSProblem] at h0 h1
    rw [intVecCast_apply] at h0 h1
    dsimp only [flpToOrig, origToFlp]
    rcases int_eq_zero_or_one_of_Icc (by linarith) (by linarith) with hk | hk <;> simp [hk]

/-- Objective preservation under `flpToOrig` on `P.flpFeasible`. -/
theorem origObj_flpToOrig [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN)
    {q : FLPPoint ιM ιN} (hq : q ∈ P.flpFeasible) :
    P.toInverseSProblem.origObj (flpToOrig q) = P.flpObj q := by
  have hmem := P.mem_flpFeasible_iff.mp hq
  rw [InverseSProblem.origObj_def, P.flpObj_def]
  dsimp only [FacilityLocationProblem.toInverseSProblem]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intVecCast_apply, intVecCast_apply, flpToOrig_cast_inl q (hmem.2.2.2.2.2.1 j).1,
    flpToOrig_cast_inr q (hmem.2.2.2.2.2.1 j).2, ← hmem.2.1 j]

/-- Objective preservation under `origToFlp`. -/
theorem flpObj_origToFlp [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN)
    (p : Matrix ιM ιN ℝ × (ιN ⊕ ιN → ℤ) × (ιN → ℝ)) :
    P.flpObj (origToFlp p) = P.toInverseSProblem.origObj p := by
  rw [P.flpObj_def, InverseSProblem.origObj_def]
  simp only [FacilityLocationProblem.toInverseSProblem, origToFlp, intVecCast_apply]

/-- Exact bijection between the feasible set of the facility location problem and that of its
embedded `InverseSProblem`. -/
noncomputable def flp_reduction_equiv [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN) (hdom : ∀ j, 0 ≤ P.z₀ j ∧ P.z₀ j ≤ P.K j) :
    P.flpFeasible ≃ P.toInverseSProblem.origFeasible where
  toFun q := ⟨flpToOrig q.1, flpToOrig_mem P hdom q.2⟩
  invFun p := ⟨origToFlp p.1, origToFlp_mem P p.2⟩
  left_inv q := Subtype.ext (origToFlp_flpToOrig P q.2)
  right_inv p := Subtype.ext (flpToOrig_origToFlp P p.2)

/-- Exact equivalence of global optima between the facility location problem and its embedded
`InverseSProblem`. -/
theorem flp_isFLPOptimal_iff [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN)
    (hdom : ∀ j, 0 ≤ P.z₀ j ∧ P.z₀ j ≤ P.K j) {q : FLPPoint ιM ιN} (hq : q ∈ P.flpFeasible) :
    P.IsFLPOptimal q ↔ P.toInverseSProblem.IsOrigOptimal (flpToOrig q) := by
  rw [P.isFLPOptimal_iff, InverseSProblem.isOrigOptimal_iff]
  constructor
  · rintro ⟨_, hmin⟩
    refine ⟨flpToOrig_mem P hdom hq, fun p hp ↦ ?_⟩
    rw [origObj_flpToOrig P hq, ← flpObj_origToFlp P p]
    exact hmin (origToFlp p) (origToFlp_mem P hp)
  · rintro ⟨_, hmin⟩
    refine ⟨hq, fun q' hq' ↦ ?_⟩
    rw [← origObj_flpToOrig P hq, ← origObj_flpToOrig P hq']
    exact hmin (flpToOrig q') (flpToOrig_mem P hdom hq')

end FacilityLocation

/-! ### 2. Benchmark Inverse S-Shaped Cost Functions (Section 4.1) -/

section BenchmarkCostFunctions

/-- Piecewise square-root / quadratic benchmark cost function: concave economy-of-scale branch
`α₁ √z` on `[0, z₀]` joined continuously to a quadratic convex diseconomy-of-scale branch
`α₁ √z₀ + α₂ (z - z₀)²` on `[z₀, K]`. -/
noncomputable def costType1 (α₁ α₂ z₀ z : ℝ) : ℝ :=
  if z ≤ z₀ then α₁ * Real.sqrt z else α₁ * Real.sqrt z₀ + α₂ * (z - z₀) ^ 2

/-- Definitional expansion of `costType1`. -/
lemma costType1_def (α₁ α₂ z₀ z : ℝ) :
    costType1 α₁ α₂ z₀ z =
      if z ≤ z₀ then α₁ * Real.sqrt z else α₁ * Real.sqrt z₀ + α₂ * (z - z₀) ^ 2 := by rfl

/-- Evaluation of `costType1` on the concave half `z ≤ z₀`. -/
lemma costType1_of_le (α₁ α₂ z₀ : ℝ) {z : ℝ} (hz : z ≤ z₀) :
    costType1 α₁ α₂ z₀ z = α₁ * Real.sqrt z := by
  rw [costType1_def]; simp [hz]

/-- Evaluation of `costType1` on the convex half `z₀ ≤ z`. -/
lemma costType1_of_ge (α₁ α₂ z₀ : ℝ) {z : ℝ} (hz : z₀ ≤ z) :
    costType1 α₁ α₂ z₀ z = α₁ * Real.sqrt z₀ + α₂ * (z - z₀) ^ 2 := by
  rw [costType1_def]
  split_ifs with h
  · have heq : z = z₀ := le_antisymm h hz
    subst heq; ring
  · rfl

private lemma strictConcaveOn_sqrt_Icc (z₀ : ℝ) :
    StrictConcaveOn ℝ (Set.Icc 0 z₀) Real.sqrt := by
  refine ⟨convex_Icc 0 z₀, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb_nn : 0 ≤ a * x + b * y :=
    add_nonneg (mul_nonneg (le_of_lt ha) hx.1) (mul_nonneg (le_of_lt hb) hy.1)
  have hne : Real.sqrt x ≠ Real.sqrt y := fun heq ↦ hxy ((Real.sqrt_inj hx.1 hy.1).mp heq)
  have hdiff_pos : 0 < (Real.sqrt x - Real.sqrt y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hid : (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
      a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have hax : a * x = a * Real.sqrt x ^ 2 := by rw [Real.sq_sqrt hx.1]
    have hby : b * y = b * Real.sqrt y ^ 2 := by rw [Real.sq_sqrt hy.1]
    nlinarith
  have hlt_sq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 < Real.sqrt (a * x + b * y) ^ 2 := by
    rw [Real.sq_sqrt hcomb_nn]
    nlinarith [mul_pos (mul_pos ha hb) hdiff_pos]
  nlinarith [Real.sqrt_nonneg (a * x + b * y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- `costType1 α₁ α₂ z₀` is inverse S-shaped on `[0, K]` with deflection point `z₀`, left
derivative `α₁ / (2 √z₀)`, and right derivative `0`. -/
theorem isInverseSShaped_costType1 {α₁ α₂ z₀ K : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hz₀ : 0 < z₀) (hz₀K : z₀ ≤ K) :
    IsInverseSShaped (costType1 α₁ α₂ z₀) 0 z₀ K (α₁ / (2 * Real.sqrt z₀)) 0 where
  e_nonneg := le_rfl
  e_le_z₀ := le_of_lt hz₀
  z₀_le_K := hz₀K
  strictConcaveOn_left := by
    refine ⟨convex_Icc 0 z₀, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hxy_le : a * x + b * y ≤ z₀ := by
      nlinarith [mul_le_mul_of_nonneg_left hx.2 (le_of_lt ha),
        mul_le_mul_of_nonneg_left hy.2 (le_of_lt hb)]
    simp only [smul_eq_mul]
    rw [costType1_of_le α₁ α₂ z₀ hx.2, costType1_of_le α₁ α₂ z₀ hy.2,
      costType1_of_le α₁ α₂ z₀ hxy_le]
    have hsqrt := (strictConcaveOn_sqrt_Icc z₀).2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hsqrt
    nlinarith
  strictConvexOn_right := by
    refine ⟨convex_Icc z₀ K, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hxy_ge : z₀ ≤ a * x + b * y := by
      nlinarith [mul_le_mul_of_nonneg_left hx.1 (le_of_lt ha),
        mul_le_mul_of_nonneg_left hy.1 (le_of_lt hb)]
    simp only [smul_eq_mul]
    rw [costType1_of_ge α₁ α₂ z₀ hx.1, costType1_of_ge α₁ α₂ z₀ hy.1,
      costType1_of_ge α₁ α₂ z₀ hxy_ge]
    have hdiff_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hlin : a * x + b * y - z₀ = a * (x - z₀) + b * (y - z₀) := by
      calc a * x + b * y - z₀ = a * x + b * y - (a + b) * z₀ := by rw [hab, one_mul]
        _ = a * (x - z₀) + b * (y - z₀) := by ring
    have hid : (a * (x - z₀) ^ 2 + b * (y - z₀) ^ 2) - (a * x + b * y - z₀) ^ 2 =
        a * b * (x - y) ^ 2 := by
      rw [hlin]
      have h1 : a * (x - z₀) ^ 2 + b * (y - z₀) ^ 2 =
          (a + b) * (a * (x - z₀) ^ 2 + b * (y - z₀) ^ 2) := by rw [hab, one_mul]
      linarith [show (a + b) * (a * (x - z₀) ^ 2 + b * (y - z₀) ^ 2) -
          (a * (x - z₀) + b * (y - z₀)) ^ 2 = a * b * (x - y) ^ 2 by ring]
    have hconst : a * (α₁ * Real.sqrt z₀) + b * (α₁ * Real.sqrt z₀) = α₁ * Real.sqrt z₀ := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_pos hα₂ (mul_pos (mul_pos ha hb) hdiff_pos)]
  continuousOn := by
    have h1 : ContinuousOn (costType1 α₁ α₂ z₀) (Set.Icc 0 K ∩ Set.Iic z₀) :=
      (show Continuous (fun z : ℝ ↦ α₁ * Real.sqrt z) by fun_prop).continuousOn.congr
        fun z hz ↦ costType1_of_le α₁ α₂ z₀ hz.2
    have h2 : ContinuousOn (costType1 α₁ α₂ z₀) (Set.Icc 0 K ∩ Set.Ici z₀) :=
      (show Continuous (fun z : ℝ ↦ α₁ * Real.sqrt z₀ + α₂ * (z - z₀) ^ 2) by
        fun_prop).continuousOn.congr fun z hz ↦ costType1_of_ge α₁ α₂ z₀ hz.2
    have hunion : Set.Icc 0 K = (Set.Icc 0 K ∩ Set.Iic z₀) ∪ (Set.Icc 0 K ∩ Set.Ici z₀) := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
      exact ⟨fun hz ↦ (le_total z z₀).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [hunion]
    exact h1.union_of_isClosed h2
      (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)
  monotoneOn := by
    intro u _ v _ huv
    by_cases hv : v ≤ z₀
    · rw [costType1_of_le α₁ α₂ z₀ (huv.trans hv), costType1_of_le α₁ α₂ z₀ hv]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (le_of_lt hα₁)
    · by_cases hu : z₀ ≤ u
      · rw [costType1_of_ge α₁ α₂ z₀ hu, costType1_of_ge α₁ α₂ z₀ (hu.trans huv)]
        have hsq : (u - z₀) ^ 2 ≤ (v - z₀) ^ 2 := by nlinarith
        nlinarith
      · rw [costType1_of_le α₁ α₂ z₀ (le_of_not_ge hu),
          costType1_of_ge α₁ α₂ z₀ (le_of_not_ge hv)]
        nlinarith [Real.sqrt_le_sqrt (le_of_not_ge hu), sq_nonneg (v - z₀)]
  nonnegOn := by
    intro z _
    by_cases hz : z ≤ z₀
    · rw [costType1_of_le α₁ α₂ z₀ hz]; positivity
    · rw [costType1_of_ge α₁ α₂ z₀ (le_of_not_ge hz)]; positivity
  zero_of_e_eq_zero := fun _ ↦ by
    rw [costType1_of_le α₁ α₂ z₀ (le_of_lt hz₀), Real.sqrt_zero, mul_zero]
  hasDerivWithinAt_left := by
    have hmul : HasDerivAt (fun z : ℝ ↦ α₁ * Real.sqrt z) (α₁ / (2 * Real.sqrt z₀)) z₀ := by
      convert (Real.hasDerivAt_sqrt (ne_of_gt hz₀)).const_mul α₁ using 1; ring
    exact hmul.hasDerivWithinAt.congr (fun _ hz ↦ costType1_of_le α₁ α₂ z₀ (le_of_lt hz))
      (costType1_of_le α₁ α₂ z₀ le_rfl)
  hasDerivWithinAt_right := by
    have hsub : HasDerivAt (fun z : ℝ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    have hquad : HasDerivAt (fun z : ℝ ↦ α₁ * Real.sqrt z₀ + α₂ * (z - z₀) ^ 2) 0 z₀ := by
      convert ((hsub.pow 2).const_mul α₂).const_add (α₁ * Real.sqrt z₀) using 1; ring
    exact hquad.hasDerivWithinAt.congr (fun _ hz ↦ costType1_of_ge α₁ α₂ z₀ (le_of_lt hz))
      (costType1_of_ge α₁ α₂ z₀ le_rfl)
  dMinus_nonneg := by positivity
  dPlus_nonneg := le_rfl

/-- Witness of non-differentiability at the deflection point `z₀`: whenever `α₁ > 0` and `z₀ > 0`,
`costType1 α₁ α₂ z₀` has strictly positive left derivative `α₁ / (2 √z₀)` and zero right
derivative at `z₀`, so it is not differentiable at `z₀`. -/
theorem costType1_not_differentiableAt {α₁ α₂ z₀ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hz₀ : 0 < z₀) : ¬ DifferentiableAt ℝ (costType1 α₁ α₂ z₀) z₀ := by
  intro hdiff
  have hS := isInverseSShaped_costType1 hα₁ hα₂ hz₀ le_rfl
  have hd := hdiff.hasDerivAt
  have hd_left : deriv (costType1 α₁ α₂ z₀) z₀ = α₁ / (2 * Real.sqrt z₀) :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iio z₀) hd.hasDerivWithinAt
      hS.hasDerivWithinAt_left
  have hd_right : deriv (costType1 α₁ α₂ z₀) z₀ = 0 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi z₀) hd.hasDerivWithinAt
      hS.hasDerivWithinAt_right
  have hpos : 0 < α₁ / (2 * Real.sqrt z₀) := by positivity
  linarith

/-- Piecewise square-root and congestion rational benchmark cost function (`eq:fundef5`):
`α₁ * √z` on `[0, z₀]` and `α₁ * √z₀ + α₂ * (z - z₀) / (K - z)` on `[z₀, K)`. -/
noncomputable def costType2 (α₁ α₂ z₀ K z : ℝ) : ℝ :=
  if z ≤ z₀ then α₁ * Real.sqrt z else α₁ * Real.sqrt z₀ + α₂ * (z - z₀) / (K - z)

/-- Definitional expansion of `costType2`. -/
lemma costType2_def (α₁ α₂ z₀ K z : ℝ) :
    costType2 α₁ α₂ z₀ K z =
      if z ≤ z₀ then α₁ * Real.sqrt z else α₁ * Real.sqrt z₀ + α₂ * (z - z₀) / (K - z) := by rfl

/-- Evaluation of `costType2` on the concave half `z ≤ z₀`. -/
@[simp]
lemma costType2_of_le (α₁ α₂ z₀ K : ℝ) {z : ℝ} (hz : z ≤ z₀) :
    costType2 α₁ α₂ z₀ K z = α₁ * Real.sqrt z := by
  rw [costType2_def]
  simp [hz]

/-- Evaluation of `costType2` on the convex half `z₀ ≤ z`. -/
lemma costType2_of_ge (α₁ α₂ z₀ K : ℝ) {z : ℝ} (hz : z₀ ≤ z) :
    costType2 α₁ α₂ z₀ K z = α₁ * Real.sqrt z₀ + α₂ * (z - z₀) / (K - z) := by
  rw [costType2_def]
  split_ifs with h
  · have heq : z = z₀ := le_antisymm h hz
    subst heq
    simp
  · rfl

private lemma rational_convex_comb_lt {z₀ K u v a b : ℝ} (hz₀K : z₀ < K)
    (hu : u < K) (hv : v < K) (huv : u ≠ v) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a * u + b * v - z₀) / (K - (a * u + b * v)) <
      a * ((u - z₀) / (K - u)) + b * ((v - z₀) / (K - v)) := by
  have hKu : 0 < K - u := sub_pos.mpr hu
  have hKv : 0 < K - v := sub_pos.mpr hv
  have hKw : 0 < K - (a * u + b * v) := by
    have : K - (a * u + b * v) = a * (K - u) + b * (K - v) := by
      have : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
      linarith
    rw [this]
    positivity
  have hdiff : a * ((u - z₀) / (K - u)) + b * ((v - z₀) / (K - v)) -
      (a * u + b * v - z₀) / (K - (a * u + b * v)) =
      (K - z₀) * (a * b * (u - v) ^ 2) / ((K - u) * (K - v) * (K - (a * u + b * v))) := by
    have hKu0 : K - u ≠ 0 := ne_of_gt hKu
    have hKv0 : K - v ≠ 0 := ne_of_gt hKv
    have hKw0 : K - (a * u + b * v) ≠ 0 := ne_of_gt hKw
    have hb_eq : b = 1 - a := by linarith
    field_simp [hKu0, hKv0, hKw0]
    rw [hb_eq]
    ring
  have hnum : 0 < (K - z₀) * (a * b * (u - v) ^ 2) :=
    mul_pos (sub_pos.mpr hz₀K)
      (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv)))
  have hden : 0 < (K - u) * (K - v) * (K - (a * u + b * v)) :=
    mul_pos (mul_pos hKu hKv) hKw
  have hpos : 0 < a * ((u - z₀) / (K - u)) + b * ((v - z₀) / (K - v)) -
      (a * u + b * v - z₀) / (K - (a * u + b * v)) := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

private lemma hasDerivAt_costType2_right {α₁ α₂ z₀ K : ℝ} (hz₀K : z₀ < K) :
    HasDerivAt (fun z : ℝ ↦ α₁ * Real.sqrt z₀ + α₂ * (z - z₀) / (K - z))
      (α₂ / (K - z₀)) z₀ := by
  have hnum : HasDerivAt (fun z : ℝ ↦ α₂ * (z - z₀)) α₂ z₀ := by
    simpa using ((hasDerivAt_id z₀).sub_const z₀).const_mul α₂
  have hden : HasDerivAt (fun z : ℝ ↦ K - z) (-1) z₀ := by
    simpa using (hasDerivAt_id z₀).const_sub K
  have hdiv : HasDerivAt (fun z : ℝ ↦ α₂ * (z - z₀) / (K - z))
      ((α₂ * (K - z₀) - α₂ * (z₀ - z₀) * (-1)) / (K - z₀) ^ 2) z₀ :=
    hnum.div hden (ne_of_gt (sub_pos.mpr hz₀K))
  have hslope : (α₂ * (K - z₀) - α₂ * (z₀ - z₀) * (-1)) / (K - z₀) ^ 2 = α₂ / (K - z₀) := by
    have hne : K - z₀ ≠ 0 := ne_of_gt (sub_pos.mpr hz₀K)
    field_simp [hne]
    ring
  rw [hslope] at hdiv
  simpa using hdiv.const_add (α₁ * Real.sqrt z₀)

/-- `costType2 α₁ α₂ z₀ K` is inverse S-shaped on any compact subinterval `[0, K']` with
`0 < z₀ ≤ K' < K`, having deflection point `z₀`, left derivative `α₁ / (2 √z₀)`, and right
derivative `α₂ / (K - z₀)` at `z₀`. -/
theorem isInverseSShaped_costType2 {α₁ α₂ z₀ K K' : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hz₀ : 0 < z₀) (hz₀K' : z₀ ≤ K') (hK'K : K' < K) :
    IsInverseSShaped (costType2 α₁ α₂ z₀ K) 0 z₀ K'
      (α₁ / (2 * Real.sqrt z₀)) (α₂ / (K - z₀)) where
  e_nonneg := le_rfl
  e_le_z₀ := le_of_lt hz₀
  z₀_le_K := hz₀K'
  strictConcaveOn_left := by
    refine ⟨convex_Icc 0 z₀, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    have hw : a * u + b * v ≤ z₀ := by
      have h1 : a * u ≤ a * z₀ := mul_le_mul_of_nonneg_left hu.2 (le_of_lt ha)
      have h2 : b * v ≤ b * z₀ := mul_le_mul_of_nonneg_left hv.2 (le_of_lt hb)
      have h3 : a * z₀ + b * z₀ = z₀ := by rw [← add_mul, hab, one_mul]
      linarith
    simp only [smul_eq_mul, costType2_of_le α₁ α₂ z₀ K hu.2, costType2_of_le α₁ α₂ z₀ K hv.2,
      costType2_of_le α₁ α₂ z₀ K hw]
    have hsqrt := (strictConcaveOn_sqrt_Icc z₀).2 hu hv huv ha hb hab
    simp only [smul_eq_mul] at hsqrt
    nlinarith
  strictConvexOn_right := by
    refine ⟨convex_Icc z₀ K', fun u hu v hv huv a b ha hb hab ↦ ?_⟩
    have hw : z₀ ≤ a * u + b * v := by
      have h1 : a * z₀ ≤ a * u := mul_le_mul_of_nonneg_left hu.1 (le_of_lt ha)
      have h2 : b * z₀ ≤ b * v := mul_le_mul_of_nonneg_left hv.1 (le_of_lt hb)
      have h3 : a * z₀ + b * z₀ = z₀ := by rw [← add_mul, hab, one_mul]
      linarith
    simp only [smul_eq_mul, costType2_of_ge α₁ α₂ z₀ K hu.1, costType2_of_ge α₁ α₂ z₀ K hv.1,
      costType2_of_ge α₁ α₂ z₀ K hw]
    have hlt := rational_convex_comb_lt (lt_of_le_of_lt hz₀K' hK'K)
      (lt_of_le_of_lt hu.2 hK'K) (lt_of_le_of_lt hv.2 hK'K) huv ha hb hab
    have hmul : α₂ * ((a * u + b * v - z₀) / (K - (a * u + b * v))) <
        α₂ * (a * ((u - z₀) / (K - u)) + b * ((v - z₀) / (K - v))) :=
      mul_lt_mul_of_pos_left hlt hα₂
    have hconst : a * (α₁ * Real.sqrt z₀) + b * (α₁ * Real.sqrt z₀) = α₁ * Real.sqrt z₀ := by
      rw [← add_mul, hab, one_mul]
    have hlin : α₂ * (a * ((u - z₀) / (K - u)) + b * ((v - z₀) / (K - v))) =
        a * (α₂ * (u - z₀) / (K - u)) + b * (α₂ * (v - z₀) / (K - v)) := by ring
    have hlhs : α₂ * ((a * u + b * v - z₀) / (K - (a * u + b * v))) =
        α₂ * (a * u + b * v - z₀) / (K - (a * u + b * v)) := by ring
    linarith
  continuousOn := by
    have h1 : ContinuousOn (costType2 α₁ α₂ z₀ K) (Set.Icc 0 K' ∩ Set.Iic z₀) :=
      (continuous_const.mul Real.continuous_sqrt).continuousOn.congr fun z hz ↦
        costType2_of_le α₁ α₂ z₀ K hz.2
    have h2 : ContinuousOn (costType2 α₁ α₂ z₀ K) (Set.Icc 0 K' ∩ Set.Ici z₀) := by
      have hdiv : ContinuousOn (fun z : ℝ ↦ α₁ * Real.sqrt z₀ + α₂ * (z - z₀) / (K - z))
          (Set.Icc 0 K' ∩ Set.Ici z₀) := by
        refine continuousOn_const.add ?_
        refine (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
          (continuousOn_const.sub continuousOn_id) ?_
        intro z hz
        exact ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hz.1.2 hK'K))
      exact hdiv.congr fun z hz ↦ costType2_of_ge α₁ α₂ z₀ K hz.2
    have hunion : Set.Icc 0 K' = (Set.Icc 0 K' ∩ Set.Iic z₀) ∪ (Set.Icc 0 K' ∩ Set.Ici z₀) := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
      exact ⟨fun hz ↦ (le_total z z₀).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [hunion]
    exact h1.union_of_isClosed h2
      (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)
  monotoneOn := by
    intro u hu v hv huv
    have hKv : 0 < K - v := sub_pos.mpr (lt_of_le_of_lt hv.2 hK'K)
    have hKu : 0 < K - u := sub_pos.mpr (lt_of_le_of_lt hu.2 hK'K)
    by_cases hvle : v ≤ z₀
    · rw [costType2_of_le α₁ α₂ z₀ K (huv.trans hvle), costType2_of_le α₁ α₂ z₀ K hvle]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (le_of_lt hα₁)
    · by_cases huge : z₀ ≤ u
      · rw [costType2_of_ge α₁ α₂ z₀ K huge, costType2_of_ge α₁ α₂ z₀ K (huge.trans huv)]
        have hdiff : (v - z₀) / (K - v) - (u - z₀) / (K - u) =
            (K - z₀) * (v - u) / ((K - v) * (K - u)) := by
          field_simp [ne_of_gt hKv, ne_of_gt hKu]
          ring
        have hnn : 0 ≤ (v - z₀) / (K - v) - (u - z₀) / (K - u) := by
          rw [hdiff]
          have hz₀K : 0 ≤ K - z₀ := sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt hz₀K' hK'K))
          have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
          positivity
        have hmul : α₂ * ((u - z₀) / (K - u)) ≤ α₂ * ((v - z₀) / (K - v)) :=
          mul_le_mul_of_nonneg_left (sub_nonneg.mp hnn) (le_of_lt hα₂)
        have h1 : α₂ * (u - z₀) / (K - u) = α₂ * ((u - z₀) / (K - u)) := by ring
        have h2 : α₂ * (v - z₀) / (K - v) = α₂ * ((v - z₀) / (K - v)) := by ring
        linarith
      · rw [costType2_of_le α₁ α₂ z₀ K (le_of_not_ge huge),
          costType2_of_ge α₁ α₂ z₀ K (le_of_not_ge hvle)]
        have hterm : 0 ≤ α₂ * (v - z₀) / (K - v) := by
          have hvz : 0 ≤ v - z₀ := sub_nonneg.mpr (le_of_not_ge hvle)
          positivity
        nlinarith [Real.sqrt_le_sqrt (le_of_not_ge huge)]
  nonnegOn := by
    intro z hz
    by_cases hle : z ≤ z₀
    · rw [costType2_of_le α₁ α₂ z₀ K hle]; positivity
    · rw [costType2_of_ge α₁ α₂ z₀ K (le_of_not_ge hle)]
      have h1 : 0 ≤ z - z₀ := sub_nonneg.mpr (le_of_not_ge hle)
      have h2 : 0 < K - z := sub_pos.mpr (lt_of_le_of_lt hz.2 hK'K)
      positivity
  zero_of_e_eq_zero := fun _ ↦ by
    rw [costType2_of_le α₁ α₂ z₀ K (le_of_lt hz₀), Real.sqrt_zero, mul_zero]
  hasDerivWithinAt_left := by
    have hmul : HasDerivAt (fun z : ℝ ↦ α₁ * Real.sqrt z) (α₁ / (2 * Real.sqrt z₀)) z₀ := by
      convert (Real.hasDerivAt_sqrt (ne_of_gt hz₀)).const_mul α₁ using 1; ring
    exact hmul.hasDerivWithinAt.congr (fun _ hz ↦ costType2_of_le α₁ α₂ z₀ K (le_of_lt hz))
      (costType2_of_le α₁ α₂ z₀ K le_rfl)
  hasDerivWithinAt_right :=
    (hasDerivAt_costType2_right (lt_of_le_of_lt hz₀K' hK'K)).hasDerivWithinAt.congr
      (fun _ hz ↦ costType2_of_ge α₁ α₂ z₀ K (le_of_lt hz))
      (costType2_of_ge α₁ α₂ z₀ K le_rfl)
  dMinus_nonneg := by positivity
  dPlus_nonneg := by
    have hpos : 0 < K - z₀ := sub_pos.mpr (lt_of_le_of_lt hz₀K' hK'K)
    positivity

/-- Whenever the one-sided slopes `α₁ / (2 √z₀)` and `α₂ / (K - z₀)` disagree,
`costType2 α₁ α₂ z₀ K` is not differentiable at the deflection point `z₀`. -/
theorem costType2_not_differentiableAt {α₁ α₂ z₀ K : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hz₀ : 0 < z₀) (hz₀K : z₀ < K) (hne : α₁ / (2 * Real.sqrt z₀) ≠ α₂ / (K - z₀)) :
    ¬ DifferentiableAt ℝ (costType2 α₁ α₂ z₀ K) z₀ := by
  intro hdiff
  have hS := isInverseSShaped_costType2 hα₁ hα₂ hz₀ le_rfl hz₀K
  have hd := hdiff.hasDerivAt
  have hd_left : deriv (costType2 α₁ α₂ z₀ K) z₀ = α₁ / (2 * Real.sqrt z₀) :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iio z₀) hd.hasDerivWithinAt
      hS.hasDerivWithinAt_left
  have hd_right : deriv (costType2 α₁ α₂ z₀ K) z₀ = α₂ / (K - z₀) :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi z₀) hd.hasDerivWithinAt
      hS.hasDerivWithinAt_right
  exact hne (hd_left.symm.trans hd_right)

/-- When the one-sided slopes match (`α₁ / (2 √z₀) = α₂ / (K - z₀)`, as in the parameter choice
`K = 2 z₀` and `α₂ = (α₁ / 2) √z₀`), `costType2 α₁ α₂ z₀ K` is differentiable at `z₀` with
derivative `α₁ / (2 √z₀)`. -/
theorem costType2_differentiableAt_of_slope_eq {α₁ α₂ z₀ K : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hz₀ : 0 < z₀) (hz₀K : z₀ < K) (heq : α₁ / (2 * Real.sqrt z₀) = α₂ / (K - z₀)) :
    HasDerivAt (costType2 α₁ α₂ z₀ K) (α₁ / (2 * Real.sqrt z₀)) z₀ := by
  have hS := isInverseSShaped_costType2 hα₁ hα₂ hz₀ le_rfl hz₀K
  have hleft :
      HasDerivWithinAt (costType2 α₁ α₂ z₀ K) (α₁ / (2 * Real.sqrt z₀)) (Set.Iic z₀) z₀ :=
    (hasDerivWithinAt_Iio_iff_Iic (f := costType2 α₁ α₂ z₀ K)).mp hS.hasDerivWithinAt_left
  have hright :
      HasDerivWithinAt (costType2 α₁ α₂ z₀ K) (α₁ / (2 * Real.sqrt z₀)) (Set.Ici z₀) z₀ := by
    rw [heq]
    exact (hasDerivWithinAt_Ioi_iff_Ici (f := costType2 α₁ α₂ z₀ K)).mp hS.hasDerivWithinAt_right
  have huniv : HasDerivWithinAt (costType2 α₁ α₂ z₀ K) (α₁ / (2 * Real.sqrt z₀)) Set.univ z₀ := by
    rw [← Set.Iic_union_Ici]
    exact hleft.union hright
  exact hasDerivWithinAt_univ.mp huniv

/-- Cubic benchmark cost family `a * (z - z₀)^3 + ε * (z - z₀) + w`. -/
def costType3 (a ε z₀ w z : ℝ) : ℝ :=
  a * (z - z₀) ^ 3 + ε * (z - z₀) + w

/-- Definitional expansion of `costType3`. -/
lemma costType3_def (a ε z₀ w z : ℝ) :
    costType3 a ε z₀ w z = a * (z - z₀) ^ 3 + ε * (z - z₀) + w := by rfl

private lemma cubic_jensen_identity {u v a b : ℝ} (hab : a + b = 1) :
    a * u ^ 3 + b * v ^ 3 - (a * u + b * v) ^ 3 =
      a * b * (u - v) ^ 2 * ((1 + a) * u + (1 + b) * v) := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma monotone_costType3 {a ε z₀ w : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) :
    Monotone (costType3 a ε z₀ w) := by
  intro x y hxy
  rw [costType3_def, costType3_def]
  set u := x - z₀
  set v := y - z₀
  have huv : 0 ≤ v - u := by dsimp [u, v]; linarith
  have hquad : 0 ≤ v ^ 2 + u * v + u ^ 2 := by
    nlinarith [sq_nonneg (v + u / 2), sq_nonneg u]
  have hcube : u ^ 3 ≤ v ^ 3 := by
    have : v ^ 3 - u ^ 3 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by ring
    nlinarith [mul_nonneg huv hquad]
  nlinarith

private lemma hasDerivAt_costType3 (a ε z₀ w : ℝ) :
    HasDerivAt (costType3 a ε z₀ w) ε z₀ := by
  have hsub : HasDerivAt (fun z : ℝ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
  have h1 : HasDerivAt (fun z : ℝ ↦ a * (z - z₀) ^ 3) 0 z₀ := by
    convert (hsub.pow 3).const_mul a using 1; ring
  have h2 : HasDerivAt (fun z : ℝ ↦ ε * (z - z₀)) ε z₀ := by
    convert hsub.const_mul ε using 1; ring
  have h3 : HasDerivAt (fun z : ℝ ↦ a * (z - z₀) ^ 3 + ε * (z - z₀) + w) ε z₀ := by
    convert (h1.add h2).add_const w using 1; ring
  exact h3

/-- The cubic benchmark `costType3 a ε z₀ w` is inverse S-shaped on `[e, K]` with deflection point
`z₀` and derivative `ε` on both sides at `z₀`. -/
theorem isInverseSShaped_costType3 {a ε z₀ w e K : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (he : 0 ≤ e) (hez₀ : e ≤ z₀) (hz₀K : z₀ ≤ K) (hnn : 0 ≤ costType3 a ε z₀ w e)
    (hzero : e = 0 → costType3 a ε z₀ w 0 = 0) :
    IsInverseSShaped (costType3 a ε z₀ w) e z₀ K ε ε where
  e_nonneg := he
  e_le_z₀ := hez₀
  z₀_le_K := hz₀K
  strictConcaveOn_left := by
    refine ⟨convex_Icc e z₀, fun x hx y hy hxy t s ht hs hts ↦ ?_⟩
    simp only [smul_eq_mul, costType3_def]
    set u := x - z₀
    set v := y - z₀
    have huv_pos : 0 < (u - v) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hxy (by dsimp [u, v] at h; linarith))
    have hcomb_neg : (1 + t) * u + (1 + s) * v < 0 := by
      have hu : u ≤ 0 := sub_nonpos.mpr hx.2
      have hv : v ≤ 0 := sub_nonpos.mpr hy.2
      rcases eq_or_lt_of_le hu with hu0 | hult
      · have hvlt : v < 0 := lt_of_le_of_ne hv fun hv0 ↦ hxy (by dsimp [u, v] at hu0 hv0; linarith)
        nlinarith
      · nlinarith
    have hid := cubic_jensen_identity (u := u) (v := v) hts
    have hcube : t * u ^ 3 + s * v ^ 3 < (t * u + s * v) ^ 3 := by
      nlinarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos ht hs) huv_pos) hcomb_neg]
    have hlin : t * x + s * y - z₀ = t * u + s * v := by
      dsimp [u, v]
      calc t * x + s * y - z₀ = t * x + s * y - (t + s) * z₀ := by rw [hts, one_mul]
        _ = t * (x - z₀) + s * (y - z₀) := by ring
    rw [hlin]
    have hw : t * w + s * w = w := by rw [← add_mul, hts, one_mul]
    nlinarith
  strictConvexOn_right := by
    refine ⟨convex_Icc z₀ K, fun x hx y hy hxy t s ht hs hts ↦ ?_⟩
    simp only [smul_eq_mul, costType3_def]
    set u := x - z₀
    set v := y - z₀
    have huv_pos : 0 < (u - v) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ hxy (by dsimp [u, v] at h; linarith))
    have hcomb_pos : 0 < (1 + t) * u + (1 + s) * v := by
      have hu : 0 ≤ u := sub_nonneg.mpr hx.1
      have hv : 0 ≤ v := sub_nonneg.mpr hy.1
      rcases eq_or_lt_of_le hu with hu0 | hugt
      · have hvgt : 0 < v := lt_of_le_of_ne hv fun hv0 ↦ hxy (by dsimp [u, v] at hu0 hv0; linarith)
        nlinarith
      · nlinarith
    have hid := cubic_jensen_identity (u := u) (v := v) hts
    have hcube : (t * u + s * v) ^ 3 < t * u ^ 3 + s * v ^ 3 := by
      nlinarith [mul_pos (mul_pos (mul_pos ht hs) huv_pos) hcomb_pos]
    have hlin : t * x + s * y - z₀ = t * u + s * v := by
      dsimp [u, v]
      calc t * x + s * y - z₀ = t * x + s * y - (t + s) * z₀ := by rw [hts, one_mul]
        _ = t * (x - z₀) + s * (y - z₀) := by ring
    rw [hlin]
    have hw : t * w + s * w = w := by rw [← add_mul, hts, one_mul]
    nlinarith
  continuousOn :=
    (show Continuous (fun z : ℝ ↦ a * (z - z₀) ^ 3 + ε * (z - z₀) + w) by fun_prop).continuousOn
  monotoneOn := (monotone_costType3 ha hε).monotoneOn _
  nonnegOn := fun _ hz ↦ hnn.trans (monotone_costType3 ha hε hz.1)
  zero_of_e_eq_zero := hzero
  hasDerivWithinAt_left := (hasDerivAt_costType3 a ε z₀ w).hasDerivWithinAt
  hasDerivWithinAt_right := (hasDerivAt_costType3 a ε z₀ w).hasDerivWithinAt
  dMinus_nonneg := hε
  dPlus_nonneg := hε

end BenchmarkCostFunctions

/-! ### 3. Appendix B: Illustrative Example (`eq:exorigObj`–`eq:excons24`) -/

section IllustrativeExample

/-- Inverse S-shaped cubic objective term `φ(x₁) = x₁³ - 15 x₁² + 75 x₁` of the worked
two-variable numerical example. -/
def exPhi (x₁ : ℝ) : ℝ :=
  x₁ ^ 3 - 15 * x₁ ^ 2 + 75 * x₁

/-- Definitional expansion of `exPhi`. -/
lemma exPhi_def (x₁ : ℝ) : exPhi x₁ = x₁ ^ 3 - 15 * x₁ ^ 2 + 75 * x₁ := by rfl

/-- `exPhi` is the cubic benchmark `costType3 1 0 5 125`. -/
theorem exPhi_eq_costType3 (x₁ : ℝ) : exPhi x₁ = costType3 1 0 5 125 x₁ := by
  rw [exPhi_def, costType3_def]; ring

/-- `exPhi` is inverse S-shaped on `[1, 7]` with deflection point `5` and zero derivatives at `5`.
-/
theorem isInverseSShaped_exPhi : IsInverseSShaped exPhi 1 5 7 0 0 := by
  rw [show exPhi = costType3 1 0 5 125 from funext exPhi_eq_costType3]
  exact isInverseSShaped_costType3 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by rw [costType3_def]; norm_num) (by norm_num)

/-- Concave tangent extension `φ^∩` of `exPhi`. -/
theorem exPhiCap_eq (x₁ : ℝ) :
    concaveExt exPhi 5 0 x₁ = if x₁ ≤ 5 then exPhi x₁ else 125 := by
  rw [concaveExt_def]
  split_ifs with h
  · rfl
  · rw [exPhi_def]; norm_num

/-- Convex tangent extension `φ^∪` of `exPhi`. -/
theorem exPhiCup_eq (x₁ : ℝ) :
    convexExt exPhi 5 0 x₁ = if x₁ ≤ 5 then 125 else exPhi x₁ := by
  rw [convexExt_def]
  split_ifs with h
  · rw [exPhi_def]; norm_num
  · rfl

/-- Worked two-variable illustrative optimization problem cast as an `InverseSProblem` with
`x₂ = x 0 0` and `x₁ = z 0`. -/
def exProblem : InverseSProblem (Fin 1) (Fin 1) (Fin 5) (Fin 0) where
  f p := -30 * p.1 0 0
  g m p :=
    match m with
    | ⟨0, _⟩ => -9 * p.2.2 0 + 5 * p.1 0 0 - 9
    | ⟨1, _⟩ => p.2.2 0 - 6 * p.1 0 0 - 6
    | ⟨2, _⟩ => 3 * p.2.2 0 + p.1 0 0 - 9
    | ⟨3, _⟩ => 1 - p.1 0 0
    | ⟨4, _⟩ => p.1 0 0 - 7
  φ _ := exPhi
  e _ := 1
  z₀ _ := 5
  K _ := 7
  dMinus _ := 0
  dPlus _ := 0

@[simp]
lemma exProblem_f (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ)) :
    exProblem.f p = -30 * p.1 0 0 := by rfl

@[simp]
lemma exProblem_g_zero (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    exProblem.g 0 p = -9 * p.2.2 0 + 5 * p.1 0 0 - 9 := by rfl

@[simp]
lemma exProblem_g_one (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    exProblem.g 1 p = p.2.2 0 - 6 * p.1 0 0 - 6 := by rfl

@[simp]
lemma exProblem_g_two (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    exProblem.g 2 p = 3 * p.2.2 0 + p.1 0 0 - 9 := by rfl

@[simp]
lemma exProblem_g_three (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    exProblem.g 3 p = 1 - p.1 0 0 := by rfl

@[simp]
lemma exProblem_g_four (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    exProblem.g 4 p = p.1 0 0 - 7 := by rfl

@[simp]
lemma exProblem_φ (j : Fin 1) : exProblem.φ j = exPhi := by rfl

@[simp]
lemma exProblem_e (j : Fin 1) : exProblem.e j = 1 := by rfl

@[simp]
lemma exProblem_z₀ (j : Fin 1) : exProblem.z₀ j = 5 := by rfl

@[simp]
lemma exProblem_K (j : Fin 1) : exProblem.K j = 7 := by rfl

@[simp]
lemma exProblem_dMinus (j : Fin 1) : exProblem.dMinus j = 0 := by rfl

@[simp]
lemma exProblem_dPlus (j : Fin 1) : exProblem.dPlus j = 0 := by rfl

/-- The linear objective component `f(x₂) = -30 x₂` of `exProblem` is convex on `Set.univ`. -/
theorem exProblem_f_convexOn : ConvexOn ℝ Set.univ exProblem.f := by
  refine convexOn_univ_of_affine fun u v a b _ ↦ ?_
  dsimp only [exProblem, Prod.smul_fst, Prod.fst_add, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Every constraint `g_m` of `exProblem` is convex (affine) on `Set.univ`. -/
theorem exProblem_g_convexOn : ∀ m, ConvexOn ℝ Set.univ (exProblem.g m) := by
  intro m
  refine convexOn_univ_of_affine fun u v a b hab ↦ ?_
  fin_cases m <;>
    dsimp only [exProblem, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
    linarith

/-- Every separable component of `exProblem` satisfies `IsInverseSShaped`. -/
theorem exProblem_isInverseSShaped (j : Fin 1) :
    IsInverseSShaped (exProblem.φ j) (exProblem.e j) (exProblem.z₀ j) (exProblem.K j)
      (exProblem.dMinus j) (exProblem.dPlus j) :=
  isInverseSShaped_exPhi

private lemma exProblem_phiCap_eq : exProblem.phiCap 0 = concaveExt exPhi 5 0 :=
  funext fun z ↦ exProblem.phiCap_def 0 z

/-- Tight Big-$M$ constant `M^0 = 125` for `exProblem`. -/
theorem exProblem_bigM0_eq : exProblem.bigM0 0 = 125 := by
  rw [InverseSProblem.bigM0_def, exProblem_phiCap_eq, show exProblem.K 0 = 7 from rfl, exPhiCap_eq]
  norm_num

/-- Tight Big-$M$ constant `M^1 = 133` for `exProblem`. -/
theorem exProblem_bigM1_eq : exProblem.bigM1 0 = 133 := by
  rw [InverseSProblem.bigM1_def, InverseSProblem.phiCup_def]
  change convexExt exPhi 5 0 7 = 133
  rw [exPhiCup_eq, exPhi_def]
  norm_num

/-- Unique global optimum `(x₁, x₂) = (3/2, 9/2)` of `exProblem`. -/
noncomputable def exOptPoint : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℤ) × (Fin 1 → ℝ) :=
  (Matrix.of (fun _ _ ↦ (9 / 2 : ℝ)), Fin.elim0, fun _ ↦ (3 / 2 : ℝ))

/-- Definitional expansion of `exOptPoint`. -/
lemma exOptPoint_def :
    exOptPoint = (Matrix.of (fun _ _ ↦ (9 / 2 : ℝ)), Fin.elim0, fun _ ↦ (3 / 2 : ℝ)) := by rfl

/-- Feasibility of `exOptPoint` for `exProblem`. -/
theorem exOptPoint_mem_origFeasible : exOptPoint ∈ exProblem.origFeasible := by
  rw [InverseSProblem.mem_origFeasible_iff]
  refine ⟨fun m ↦ ?_, fun j ↦ ?_⟩
  · fin_cases m <;> simp only [exProblem, exOptPoint, Matrix.of_apply] <;> norm_num
  · fin_cases j; simp only [exProblem, exOptPoint, Set.mem_Icc]; norm_num

/-- Optimal objective value `-423 / 8 = -52.875` at `exOptPoint`. -/
theorem exProblem_opt_value : exProblem.origObj exOptPoint = -423 / 8 := by
  rw [InverseSProblem.origObj_def]
  simp only [exProblem, exOptPoint, Fin.sum_univ_one, Matrix.of_apply, exPhi_def]
  norm_num

private lemma exProblem_obj_ge {p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℤ) × (Fin 1 → ℝ)}
    (hp : p ∈ exProblem.origFeasible) :
    -423 / 8 ≤ exProblem.origObj p ∧
      (exProblem.origObj p ≤ -423 / 8 → p.2.2 0 = 3 / 2 ∧ p.1 0 0 = 9 / 2) := by
  have hmem := exProblem.mem_origFeasible_iff.mp hp
  have hc0 : -9 * p.2.2 0 + 5 * p.1 0 0 - 9 ≤ 0 := hmem.1 0
  have hc2 : 3 * p.2.2 0 + p.1 0 0 - 9 ≤ 0 := hmem.1 2
  have hz : p.2.2 0 ∈ Set.Icc (1 : ℝ) 7 := hmem.2 0
  set x₁ := p.2.2 0
  set x₂ := p.1 0 0
  have hobj : exProblem.origObj p = -30 * x₂ + (x₁ ^ 3 - 15 * x₁ ^ 2 + 75 * x₁) := by
    rw [InverseSProblem.origObj_def]
    simp only [exProblem, Fin.sum_univ_one, exPhi_def, x₁, x₂]
  rw [hobj]
  rcases le_total x₁ (3 / 2) with hle | hge
  · have hbound : -54 - 54 * x₁ ≤ -30 * x₂ := by linarith
    have hfac : x₁ ^ 3 - 15 * x₁ ^ 2 + 21 * x₁ - 9 / 8 =
        (x₁ - 3 / 2) * (x₁ ^ 2 - 27 / 2 * x₁ + 3 / 4) := by ring
    have hq_neg : x₁ ^ 2 - 27 / 2 * x₁ + 3 / 4 ≤ -47 / 4 := by
      have hid : x₁ ^ 2 - 27 / 2 * x₁ + 3 / 4 = (x₁ - 1) * (x₁ - 25 / 2) - 47 / 4 := by ring
      nlinarith [show 0 ≤ x₁ - 1 by linarith [hz.1], show x₁ - 25 / 2 ≤ 0 by linarith]
    have hprod_nn : 0 ≤ (x₁ - 3 / 2) * (x₁ ^ 2 - 27 / 2 * x₁ + 3 / 4) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    refine ⟨by linarith, fun hle_opt ↦ ?_⟩
    have hprod_eq : (x₁ - 3 / 2) * (x₁ ^ 2 - 27 / 2 * x₁ + 3 / 4) = 0 := by linarith
    have hx₁ : x₁ = 3 / 2 := by
      rcases mul_eq_zero.mp hprod_eq with h1 | h2 <;> linarith
    have hx₂ : x₂ = 9 / 2 := by rw [hx₁] at hle_opt hbound; linarith
    exact ⟨hx₁, hx₂⟩
  · have hbound : -270 + 90 * x₁ ≤ -30 * x₂ := by linarith
    have hfac : x₁ ^ 3 - 15 * x₁ ^ 2 + 165 * x₁ - 1737 / 8 =
        (x₁ - 3 / 2) * ((x₁ - 27 / 4) ^ 2 + 1587 / 16) := by ring
    have hq_pos : 0 < (x₁ - 27 / 4) ^ 2 + 1587 / 16 := by positivity
    have hprod_nn : 0 ≤ (x₁ - 3 / 2) * ((x₁ - 27 / 4) ^ 2 + 1587 / 16) :=
      mul_nonneg (by linarith) (le_of_lt hq_pos)
    refine ⟨by linarith, fun hle_opt ↦ ?_⟩
    have hprod_eq : (x₁ - 3 / 2) * ((x₁ - 27 / 4) ^ 2 + 1587 / 16) = 0 := by linarith
    have hx₁ : x₁ = 3 / 2 := by
      rcases mul_eq_zero.mp hprod_eq with h1 | h2 <;> linarith
    have hx₂ : x₂ = 9 / 2 := by rw [hx₁] at hle_opt hbound; linarith
    exact ⟨hx₁, hx₂⟩

/-- `exOptPoint` is a global optimum of `exProblem`. -/
theorem exProblem_isOrigOptimal : exProblem.IsOrigOptimal exOptPoint := by
  rw [InverseSProblem.isOrigOptimal_iff]
  refine ⟨exOptPoint_mem_origFeasible, fun q hq ↦ ?_⟩
  rw [exProblem_opt_value]
  exact (exProblem_obj_ge hq).1

/-- Uniqueness of the global optimum of `exProblem`: any feasible point attaining value at most
`-423 / 8` equals `exOptPoint`. -/
theorem exProblem_unique_opt (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℤ) × (Fin 1 → ℝ))
    (hp : p ∈ exProblem.origFeasible) (hobj : exProblem.origObj p ≤ -423 / 8) :
    p = exOptPoint := by
  obtain ⟨hx₁, hx₂⟩ := (exProblem_obj_ge hp).2 hobj
  refine Prod.ext ?_ (Prod.ext (funext fun i ↦ Fin.elim0 i) ?_)
  · ext i j; fin_cases i; fin_cases j; simpa [exOptPoint] using hx₂
  · funext j; fin_cases j; simpa [exOptPoint] using hx₁

/-- Exact value of `exPhi` at `x₁ = 1` is `61` (and in particular not `1`). -/
theorem exPhi_at_one : exPhi 1 = 61 ∧ exPhi 1 ≠ 1 := by
  rw [exPhi_def]; norm_num

private lemma exProblem_phiCap_iter1_pair {a : ℝ} (ha : a < 7)
    (hconc : ConcaveOn ℝ (Set.Icc a 7) (exProblem.phiCap 0)) {z : ℝ} (hz : z ∈ Set.Icc a 7) :
    innerApproxVal (exProblem.phiCap 0) {a, 7} z =
      ((7 - z) / (7 - a)) * exProblem.phiCap 0 a +
        ((z - a) / (7 - a)) * exProblem.phiCap 0 7 := by
  have hS : (({a, 7} : Finset ℝ) : Set ℝ) ⊆ Set.Icc a 7 := by
    intro q hq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> constructor <;> linarith
  have hgap : ∀ q ∈ ({a, 7} : Finset ℝ), q ≤ a ∨ 7 ≤ q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> [exact Or.inl le_rfl; exact Or.inr le_rfl]
  exact innerApproxVal_eq_linear_interp hconc hS (by simp) (by simp) ha hgap hz

/-- Exact first-iteration inner-approximation relaxation over `S = {1, 7}`:
`innerApproxVal (exProblem.phiCap 0) {1, 7} (3/2) = 199 / 3`, and the relaxed objective attains
exact global minimum `-206 / 3` over `exProblem.origFeasible` at `exOptPoint`. -/
theorem exProblem_iter1_exact_S17 :
    innerApproxVal (exProblem.phiCap 0) {1, 7} (3 / 2) = 199 / 3 ∧
    exProblem.f (exOptPoint.1, intVecCast exOptPoint.2.1) +
      innerApproxVal (exProblem.phiCap 0) {1, 7} (exOptPoint.2.2 0) = -206 / 3 ∧
    ∀ p ∈ exProblem.origFeasible,
      -206 / 3 ≤ exProblem.f (p.1, intVecCast p.2.1) +
        innerApproxVal (exProblem.phiCap 0) {1, 7} (p.2.2 0) := by
  have hconc : ConcaveOn ℝ (Set.Icc (1 : ℝ) 7) (exProblem.phiCap 0) := by
    rw [exProblem_phiCap_eq]; exact isInverseSShaped_exPhi.concaveOn_concaveExt
  have h1 : exProblem.phiCap 0 1 = 61 := by
    rw [exProblem_phiCap_eq, exPhiCap_eq, exPhi_def]; norm_num
  have h7 : exProblem.phiCap 0 7 = 125 := by
    rw [exProblem_phiCap_eq, exPhiCap_eq]; norm_num
  have hval : ∀ z ∈ Set.Icc (1 : ℝ) 7,
      innerApproxVal (exProblem.phiCap 0) {1, 7} z = (32 / 3) * z + 151 / 3 := fun z hz ↦ by
    rw [exProblem_phiCap_iter1_pair (by norm_num) hconc hz, h1, h7]; ring
  have h32 : innerApproxVal (exProblem.phiCap 0) {1, 7} (3 / 2) = 199 / 3 := by
    rw [hval (3 / 2) (by norm_num)]; norm_num
  refine ⟨h32, ?_, fun p hp ↦ ?_⟩
  · change -30 * (9 / 2 : ℝ) + innerApproxVal (exProblem.phiCap 0) {1, 7} (3 / 2) = -206 / 3
    rw [h32]; norm_num
  · have hmem := exProblem.mem_origFeasible_iff.mp hp
    have hc0 : -9 * p.2.2 0 + 5 * p.1 0 0 - 9 ≤ 0 := hmem.1 0
    have hc2 : 3 * p.2.2 0 + p.1 0 0 - 9 ≤ 0 := hmem.1 2
    have hz : p.2.2 0 ∈ Set.Icc (1 : ℝ) 7 := hmem.2 0
    change -206 / 3 ≤ -30 * p.1 0 0 + innerApproxVal (exProblem.phiCap 0) {1, 7} (p.2.2 0)
    rw [hval (p.2.2 0) hz]
    rcases le_total (p.2.2 0) (3 / 2) with hle | hge <;> linarith

/-- First-iteration inner-approximation relaxation over `S = {0, 7}`:
`innerApproxVal (exProblem.phiCap 0) {0, 7} (3/2) = 375 / 14`, and the relaxed objective attains
exact global minimum `-1515 / 14` over `exProblem.origFeasible` at `exOptPoint`. -/
theorem exProblem_iter1_S07 :
    innerApproxVal (exProblem.phiCap 0) {0, 7} (3 / 2) = 375 / 14 ∧
    exProblem.f (exOptPoint.1, intVecCast exOptPoint.2.1) +
      innerApproxVal (exProblem.phiCap 0) {0, 7} (exOptPoint.2.2 0) = -1515 / 14 ∧
    ∀ p ∈ exProblem.origFeasible,
      -1515 / 14 ≤ exProblem.f (p.1, intVecCast p.2.1) +
        innerApproxVal (exProblem.phiCap 0) {0, 7} (p.2.2 0) := by
  have hS0 : IsInverseSShaped exPhi 0 5 7 0 0 := by
    rw [show exPhi = costType3 1 0 5 125 from funext exPhi_eq_costType3]
    exact isInverseSShaped_costType3 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
      (by rw [costType3_def]; norm_num) (fun _ ↦ by rw [costType3_def]; norm_num)
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 7) (exProblem.phiCap 0) := by
    rw [exProblem_phiCap_eq]; exact hS0.concaveOn_concaveExt
  have h0 : exProblem.phiCap 0 0 = 0 := by
    rw [exProblem_phiCap_eq, exPhiCap_eq, exPhi_def]; norm_num
  have h7 : exProblem.phiCap 0 7 = 125 := by
    rw [exProblem_phiCap_eq, exPhiCap_eq]; norm_num
  have hval : ∀ z ∈ Set.Icc (0 : ℝ) 7,
      innerApproxVal (exProblem.phiCap 0) {0, 7} z = (125 / 7) * z := fun z hz ↦ by
    rw [exProblem_phiCap_iter1_pair (by norm_num) hconc hz, h0, h7]; ring
  have h32 : innerApproxVal (exProblem.phiCap 0) {0, 7} (3 / 2) = 375 / 14 := by
    rw [hval (3 / 2) (by norm_num)]; norm_num
  refine ⟨h32, ?_, fun p hp ↦ ?_⟩
  · change -30 * (9 / 2 : ℝ) + innerApproxVal (exProblem.phiCap 0) {0, 7} (3 / 2) = -1515 / 14
    rw [h32]; norm_num
  · have hmem := exProblem.mem_origFeasible_iff.mp hp
    have hc0 : -9 * p.2.2 0 + 5 * p.1 0 0 - 9 ≤ 0 := hmem.1 0
    have hc2 : 3 * p.2.2 0 + p.1 0 0 - 9 ≤ 0 := hmem.1 2
    have h1le : (1 : ℝ) ≤ p.2.2 0 := (hmem.2 0).1
    have hz : p.2.2 0 ∈ Set.Icc (0 : ℝ) 7 := ⟨by linarith, (hmem.2 0).2⟩
    change -1515 / 14 ≤ -30 * p.1 0 0 + innerApproxVal (exProblem.phiCap 0) {0, 7} (p.2.2 0)
    rw [hval (p.2.2 0) hz]
    rcases le_total (p.2.2 0) (3 / 2) with hle | hge <;> linarith

end IllustrativeExample

end Papers.arxiv_2307_13781

end
