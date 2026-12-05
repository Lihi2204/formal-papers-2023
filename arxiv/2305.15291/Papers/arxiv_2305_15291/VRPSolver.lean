module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.Defs
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Walk
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# VRPSolver Framework: RCSP, Generic Master Formulation, and Packing Sets

Formalization of Section 4.1 (`tex/exp.tex`, lines 5–76) of Yulle G. F. Borges, Rafael C. S.
Schouery, and Flávio K. Miyazawa, *"Mathematical Models and Exact Algorithms for the Colored Bin
Packing Problem"* (`arXiv:2305.15291`, 2023), under standard Lean axioms.

## Source correspondence

Compiled `tex/exp.tex`:
- Lines 10–34: `RCSPProblem`, accumulated resource consumption, resource
  feasibility, path cost, and arc-usage counts `pathArcCount`.
- Lines 35–76: `VRPSolverMaster` (GMF), `invMapping`, `VRPSolverSolution`,
  `IsOptimal`, `IsPackingSetSatisfied`, `IsValidPackingSets`, and shared CBPP master scaffolding
  `cbppVRPMaster`.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

theorem arrowWalk_cons_eq {V : Type*} {Q : V → V → Type*} {s t x : V}
    (p : TauCeti.ArrowWalk Q s t) (e : Q t x) :
    @Quiver.Path.cons V ⟨Q⟩ s t x p e = TauCeti.ArrowWalk.cons p e := rfl

/-! ### Section 4.1.1: Resource Constrained Shortest Path Problem (`RCSP`) -/

/-- An instance of the Resource Constrained Shortest Path Problem (RCSP) on a directed multigraph
with vertex type `V`, arrow family `Q : V → V → Type v`, resource set `R : Type w`, source vertex
`source : V`, and sink vertex `sink : V`. -/
@[ext]
structure RCSPProblem (V : Type*) (Q : V → V → Type*) (R : Type*) (source sink : V) where
  /-- Arc costs `c_a`. -/
  cost : TauCeti.Assignment Q ℝ
  /-- Resource consumption `q_{a,r}` along each arc. -/
  consumption : R → TauCeti.Assignment Q ℝ
  /-- Lower endpoint `l_{a,r}` of the accumulated resource interval on each arc. -/
  lo : R → TauCeti.Assignment Q ℝ
  /-- Upper endpoint `u_{a,r}` of the accumulated resource interval on each arc. -/
  hi : R → TauCeti.Assignment Q ℝ
  /-- Interval lower bounds do not exceed upper bounds. -/
  lo_le_hi : ∀ (r : R) {x y : V} (e : Q x y), lo r e ≤ hi r e

namespace RCSPProblem

variable {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}

/-- Accumulated resource consumption of resource `r` starting from initial value `s₀` along an
explicit sequence of arcs `as`, computed by `S_j = max {l_{a_j,r}, S_{j-1} + q_{a_j,r}}`. -/
def rcspAccumFrom (P : RCSPProblem V Q R source sink) (r : R) (s₀ : ℝ) :
    List (Σ x y, Q x y) → ℝ
  | [] => s₀
  | a :: rest => rcspAccumFrom P r (max (P.lo r a.2.2) (s₀ + P.consumption r a.2.2)) rest

variable (P : RCSPProblem V Q R source sink)

@[simp] theorem rcspAccumFrom_nil (r : R) (s₀ : ℝ) : P.rcspAccumFrom r s₀ [] = s₀ := by rfl
@[simp] theorem rcspAccumFrom_cons (r : R) (s₀ : ℝ) (a : Σ x y, Q x y)
    (rest : List (Σ x y, Q x y)) : P.rcspAccumFrom r s₀ (a :: rest) =
      P.rcspAccumFrom r (max (P.lo r a.2.2) (s₀ + P.consumption r a.2.2)) rest := by rfl
theorem rcspAccumFrom_append (r : R) (s₀ : ℝ) (as bs : List (Σ x y, Q x y)) :
    P.rcspAccumFrom r s₀ (as ++ bs) = P.rcspAccumFrom r (P.rcspAccumFrom r s₀ as) bs := by
  induction as generalizing s₀ with
  | nil => rfl
  | cons a as ih => simp [rcspAccumFrom_cons, ih]

/-- Accumulated consumption of resource `r` at the end of walk `p`, starting from `0`. -/
def rcspAccum (r : R) {s t : V} (p : TauCeti.ArrowWalk Q s t) : ℝ := P.rcspAccumFrom r 0 p.arrows

theorem rcspAccum_def (r : R) {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    P.rcspAccum r p = P.rcspAccumFrom r 0 p.arrows := by rfl
@[simp] theorem rcspAccum_nil (r : R) (s : V) :
    P.rcspAccum r (TauCeti.ArrowWalk.nil (Q := Q) s) = 0 := by
  rw [rcspAccum_def, TauCeti.ArrowWalk.arrows_nil, rcspAccumFrom_nil]
@[simp] theorem rcspAccum_cons (r : R) {s t x : V} (p : TauCeti.ArrowWalk Q s t) (e : Q t x) :
    P.rcspAccum r (p.cons e) = max (P.lo r e) (P.rcspAccum r p + P.consumption r e) := by
  rw [rcspAccum_def, TauCeti.ArrowWalk.arrows_cons, rcspAccumFrom_append, rcspAccum_def]; simp

/-- Stepwise upper-bound feasibility of resource `r` starting from `s₀` along an arc list `as`. -/
def IsResourceFeasibleFrom (P : RCSPProblem V Q R source sink) (r : R) (s₀ : ℝ) :
    List (Σ x y, Q x y) → Prop
  | [] => True
  | a :: rest =>
      let s₁ := max (P.lo r a.2.2) (s₀ + P.consumption r a.2.2)
      s₁ ≤ P.hi r a.2.2 ∧ IsResourceFeasibleFrom P r s₁ rest

@[simp] theorem isResourceFeasibleFrom_nil (r : R) (s₀ : ℝ) :
    P.IsResourceFeasibleFrom r s₀ [] ↔ True := by rfl
@[simp] theorem isResourceFeasibleFrom_cons (r : R) (s₀ : ℝ) (a : Σ x y, Q x y)
    (rest : List (Σ x y, Q x y)) : P.IsResourceFeasibleFrom r s₀ (a :: rest) ↔
      max (P.lo r a.2.2) (s₀ + P.consumption r a.2.2) ≤ P.hi r a.2.2 ∧
      P.IsResourceFeasibleFrom r (max (P.lo r a.2.2) (s₀ + P.consumption r a.2.2)) rest := by rfl
theorem isResourceFeasibleFrom_append (r : R) (s₀ : ℝ) (as bs : List (Σ x y, Q x y)) :
    P.IsResourceFeasibleFrom r s₀ (as ++ bs) ↔
      P.IsResourceFeasibleFrom r s₀ as ∧
        P.IsResourceFeasibleFrom r (P.rcspAccumFrom r s₀ as) bs := by
  induction as generalizing s₀ with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, isResourceFeasibleFrom_cons, rcspAccumFrom_cons, ih, and_assoc]
theorem isResourceFeasibleFrom_cons_walk (r : R) {s t x : V} (p : TauCeti.ArrowWalk Q s t)
    (e : Q t x) : P.IsResourceFeasibleFrom r 0 (p.cons e).arrows ↔
      P.IsResourceFeasibleFrom r 0 p.arrows ∧
        max (P.lo r e) (P.rcspAccum r p + P.consumption r e) ≤ P.hi r e := by
  rw [TauCeti.ArrowWalk.arrows_cons, isResourceFeasibleFrom_append, rcspAccum_def]; simp

/-- A source-to-sink walk is a resource-constrained path (`p ∈ P`) if it traverses at least one
arc (`n ≥ 1`) and satisfies every resource's interval upper bound at every step. -/
def IsResourceConstrainedPath (p : TauCeti.ArrowWalk Q source sink) : Prop :=
  p.arrows ≠ [] ∧ ∀ r : R, P.IsResourceFeasibleFrom r 0 p.arrows

theorem isResourceConstrainedPath_def (p : TauCeti.ArrowWalk Q source sink) :
    P.IsResourceConstrainedPath p ↔
      p.arrows ≠ [] ∧ ∀ r : R, P.IsResourceFeasibleFrom r 0 p.arrows := by rfl

/-- Total arc cost of a walk `p`. -/
def pathCost {s t : V} (p : TauCeti.ArrowWalk Q s t) : ℝ :=
  (p.arrows.map fun a ↦ P.cost a.2.2).sum

theorem pathCost_def {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    P.pathCost p = (p.arrows.map fun a ↦ P.cost a.2.2).sum := by rfl
@[simp] theorem pathCost_nil (s : V) :
    P.pathCost (TauCeti.ArrowWalk.nil (Q := Q) s) = 0 := by simp [pathCost_def]
@[simp] theorem pathCost_cons {s t x : V} (p : TauCeti.ArrowWalk Q s t) (e : Q t x) :
    P.pathCost (p.cons e) = P.pathCost p + P.cost e := by simp [pathCost_def]

end RCSPProblem

/-- Arc usage multiplicity `h^p_a`: the number of times walk `p` traverses arc `a`. -/
def pathArcCount {V : Type*} {Q : V → V → Type*} [DecidableEq (Σ x y, Q x y)]
    {s t : V} (p : TauCeti.ArrowWalk Q s t) : TauCeti.Assignment Q ℕ :=
  fun x y e ↦ p.arrows.count ⟨x, y, e⟩

theorem pathArcCount_def {V : Type*} {Q : V → V → Type*} [DecidableEq (Σ x y, Q x y)]
    {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    pathArcCount p = fun x y e ↦ p.arrows.count ⟨x, y, e⟩ := by rfl
@[simp] theorem pathArcCount_apply {V : Type*} {Q : V → V → Type*} [DecidableEq (Σ x y, Q x y)]
    {s t x y : V} (p : TauCeti.ArrowWalk Q s t) (e : Q x y) :
    pathArcCount p e = p.arrows.count ⟨x, y, e⟩ := by rfl
theorem pathArcCount_eq_zero_of_notMem {V : Type*} {Q : V → V → Type*}
    [DecidableEq (Σ x y, Q x y)] {s t x y : V} (p : TauCeti.ArrowWalk Q s t)
    {e : Q x y} (h : ⟨x, y, e⟩ ∉ p.arrows) : pathArcCount p e = 0 := by
  rw [pathArcCount_apply, List.count_eq_zero]; exact h
theorem pathArcCount_comp {V : Type*} {Q : V → V → Type*} [DecidableEq (Σ x y, Q x y)]
    {s t w x y : V} (p : TauCeti.ArrowWalk Q s t) (q : TauCeti.ArrowWalk Q t w) (e : Q x y) :
    pathArcCount (p.comp q) e = pathArcCount p e + pathArcCount q e := by
  simp [pathArcCount_apply]

/-! ### Sections 4.1.2–4.1.3: Generic Master Formulation (`GMF`) & Packing Sets -/

/-- Subtype of resource-constrained source-to-sink paths `P` of an RCSP problem. -/
abbrev RCSPPath {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}
    (P : RCSPProblem V Q R source sink) : Type _ :=
  {p : TauCeti.ArrowWalk Q source sink // P.IsResourceConstrainedPath p}

/-- Generic Master Formulation (GMF) of a VRPSolver model on a single RCSP graph `rcsp` with
`n₁` mapped integer variables, `n₂` generic integer variables, and `m` linear constraints. -/
structure VRPSolverMaster {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}
    [DecidableEq (Σ x y, Q x y)] (rcsp : RCSPProblem V Q R source sink) (n₁ n₂ m : ℕ) where
  /-- Arc mapping `M(x_j)` for each first-stage variable `j`. -/
  mapping : Fin n₁ → Finset (Σ x y, Q x y)
  /-- Every variable maps to a nonempty set of arcs. -/
  mapping_nonempty : ∀ j, (mapping j).Nonempty
  /-- Objective coefficients `c_j` for mapped variables. -/
  costX : Fin n₁ → ℝ
  /-- Objective coefficients `f_s` for generic integer variables. -/
  costY : Fin n₂ → ℝ
  /-- Constraint matrix `α_{ij}` for mapped variables. -/
  alpha : Fin m → Fin n₁ → ℝ
  /-- Constraint matrix `β_{is}` for generic integer variables. -/
  beta : Fin m → Fin n₂ → ℝ
  /-- Right-hand side vector `d_i`. -/
  rhs : Fin m → ℝ
  /-- Lower bound `\mathcal{L}` on the total number of paths used. -/
  lowerPaths : ℕ
  /-- Upper bound `\mathcal{U}` on the total number of paths used. -/
  upperPaths : ℕ

namespace VRPSolverMaster

variable {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}
  [DecidableEq (Σ x y, Q x y)] {rcsp : RCSPProblem V Q R source sink} {n₁ n₂ m : ℕ}

/-- Inverse mapping `M⁻¹(a) = {j | a ∈ M(x_j)}` for an arc `a`. -/
def invMapping (M : VRPSolverMaster rcsp n₁ n₂ m) (a : Σ x y, Q x y) : Finset (Fin n₁) :=
  Finset.univ.filter fun j ↦ a ∈ M.mapping j

theorem invMapping_def (M : VRPSolverMaster rcsp n₁ n₂ m) (a : Σ x y, Q x y) :
    M.invMapping a = Finset.univ.filter fun j ↦ a ∈ M.mapping j := by rfl
@[simp] theorem mem_invMapping_iff (M : VRPSolverMaster rcsp n₁ n₂ m) (a : Σ x y, Q x y)
    (j : Fin n₁) : j ∈ M.invMapping a ↔ a ∈ M.mapping j := by simp [invMapping_def]

end VRPSolverMaster

/-- A feasible solution `(x, y, λ)` to a VRPSolver Generic Master Formulation `M`. -/
@[ext]
structure VRPSolverSolution {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}
    [DecidableEq (Σ x y, Q x y)] {rcsp : RCSPProblem V Q R source sink} {n₁ n₂ m : ℕ}
    (M : VRPSolverMaster rcsp n₁ n₂ m) where
  /-- Mapped integer variables `x_j ∈ ℤ`. -/
  x : Fin n₁ → ℤ
  /-- Generic integer variables `y_s ∈ ℤ`. -/
  y : Fin n₂ → ℤ
  /-- Nonnegative integer path variables `λ_p ∈ ℤ⁺` with finite support. -/
  lam : RCSPPath rcsp →₀ ℕ
  /-- General linear constraints `(4)`: `∑ α_{ij} x_j + ∑ β_{is} y_s ≥ d_i`. -/
  gen_constr : ∀ i : Fin m,
    (∑ j : Fin n₁, M.alpha i j * (x j : ℝ)) + (∑ s : Fin n₂, M.beta i s * (y s : ℝ)) ≥ M.rhs i
  /-- Mapping constraints `(5)`: `x_j = ∑_p (∑_{a ∈ M(x_j)} h^p_a) λ_p`. -/
  map_constr : ∀ j : Fin n₁,
    x j = ↑(lam.sum fun p k ↦ (∑ a ∈ M.mapping j, pathArcCount p.1 a.2.2) * k)
  /-- Lower bound `(6)`: `\mathcal{L} ≤ ∑_p λ_p`. -/
  lower_bound : M.lowerPaths ≤ (lam.sum fun _ k ↦ k)
  /-- Upper bound `(6)`: `∑_p λ_p ≤ \mathcal{U}`. -/
  upper_bound : (lam.sum fun _ k ↦ k) ≤ M.upperPaths

namespace VRPSolverMaster

variable {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}
  [DecidableEq (Σ x y, Q x y)] {rcsp : RCSPProblem V Q R source sink} {n₁ n₂ m : ℕ}

/-- Objective value `∑ c_j x_j + ∑ f_s y_s` of a feasible GMF solution. -/
def objVal (M : VRPSolverMaster rcsp n₁ n₂ m) (sol : VRPSolverSolution M) : ℝ :=
  (∑ j : Fin n₁, M.costX j * (sol.x j : ℝ)) + (∑ s : Fin n₂, M.costY s * (sol.y s : ℝ))

theorem objVal_def (M : VRPSolverMaster rcsp n₁ n₂ m) (sol : VRPSolverSolution M) :
    M.objVal sol = (∑ j : Fin n₁, M.costX j * (sol.x j : ℝ)) +
      (∑ s : Fin n₂, M.costY s * (sol.y s : ℝ)) := by rfl

/-- Optimality of a feasible GMF solution `sol`. -/
def IsOptimal (M : VRPSolverMaster rcsp n₁ n₂ m) (sol : VRPSolverSolution M) : Prop :=
  ∀ sol' : VRPSolverSolution M, M.objVal sol ≤ M.objVal sol'

theorem isOptimal_def (M : VRPSolverMaster rcsp n₁ n₂ m) (sol : VRPSolverSolution M) :
    M.IsOptimal sol ↔ ∀ sol' : VRPSolverSolution M, M.objVal sol ≤ M.objVal sol' := by rfl

/-- A feasible solution satisfies the packing-set bound on `S` if
`∑_p (∑_{a ∈ S} h^p_a) λ_p ≤ 1`. -/
def IsPackingSetSatisfied {M : VRPSolverMaster rcsp n₁ n₂ m} (sol : VRPSolverSolution M)
    (S : Finset (Σ x y, Q x y)) : Prop :=
  (sol.lam.sum fun p k ↦ (∑ a ∈ S, pathArcCount p.1 a.2.2) * k) ≤ 1

theorem isPackingSetSatisfied_def {M : VRPSolverMaster rcsp n₁ n₂ m}
    (sol : VRPSolverSolution M) (S : Finset (Σ x y, Q x y)) :
    IsPackingSetSatisfied sol S ↔
      (sol.lam.sum fun p k ↦ (∑ a ∈ S, pathArcCount p.1 a.2.2) * k) ≤ 1 := by rfl

/-- A collection `Pset` of arc sets is a valid packing-set family for `M` if its sets are mutually
disjoint and some optimal solution of `M` uses at most one arc from each set in `Pset`. -/
def IsValidPackingSets (M : VRPSolverMaster rcsp n₁ n₂ m) {ι : Type*}
    (Pset : ι → Finset (Σ x y, Q x y)) : Prop :=
  Pairwise (fun i j ↦ Disjoint (Pset i) (Pset j)) ∧
    ∃ sol : VRPSolverSolution M, M.IsOptimal sol ∧ ∀ i : ι, IsPackingSetSatisfied sol (Pset i)

theorem isValidPackingSets_def (M : VRPSolverMaster rcsp n₁ n₂ m) {ι : Type*}
    (Pset : ι → Finset (Σ x y, Q x y)) :
    M.IsValidPackingSets Pset ↔ Pairwise (fun i j ↦ Disjoint (Pset i) (Pset j)) ∧
      ∃ sol : VRPSolverSolution M, M.IsOptimal sol ∧
        ∀ i : ι, IsPackingSetSatisfied sol (Pset i) := by rfl

end VRPSolverMaster

/-! ### Section 4.2: Color-Resources Partition Model (`CR-partition`) -/

/-- Canonical bijection `I' ≃ Fin |I'|` between expanded copy items and `Fin N`. -/
noncomputable def crItemEquiv (I : CBPPInstance) : I.CopyItem ≃ Fin (Fintype.card I.CopyItem) :=
  Fintype.equivFin I.CopyItem

theorem crItemEquiv_def (I : CBPPInstance) :
    crItemEquiv I = Fintype.equivFin I.CopyItem := by rfl
/-- Copy item corresponding to index `i : Fin |I'|` in `I'`. -/
noncomputable def crItem (I : CBPPInstance) (i : Fin (Fintype.card I.CopyItem)) : I.CopyItem :=
  (crItemEquiv I).symm i
theorem crItem_def (I : CBPPInstance) (i : Fin (Fintype.card I.CopyItem)) :
    crItem I i = (crItemEquiv I).symm i := by rfl
@[simp] theorem crItemEquiv_crItem (I : CBPPInstance) (i : Fin (Fintype.card I.CopyItem)) :
    crItemEquiv I (crItem I i) = i := (crItemEquiv I).apply_symm_apply i
@[simp] theorem crItem_crItemEquiv (I : CBPPInstance) (x : I.CopyItem) :
    crItem I (crItemEquiv I x) = x := (crItemEquiv I).symm_apply_apply x

theorem card_copyItem_pos {I : CBPPInstance} (hm : 0 < I.m) : 0 < Fintype.card I.CopyItem := by
  rw [CBPPInstance.card_copyItem]
  exact lt_of_lt_of_le (I.demand_pos ⟨0, hm⟩) (Finset.single_le_sum
    (fun u _ ↦ Nat.zero_le (I.demand u)) (Finset.mem_univ (⟨0, hm⟩ : Fin I.m)))

/-- Trivial CBPP partition placing each copy item of `I'` into its own singleton bin. -/
noncomputable def singletonCBPPPartition (I : CBPPInstance)
    (hlen : ∀ u : Fin I.m, I.len u ≤ I.L) : CBPPPartitionSolution I where
  partition := Finpartition.ofExistsUnique
    (Finset.univ.image fun x : I.CopyItem ↦ ({x} : Finset I.CopyItem))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ ⟨{x}, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_singleton_self _⟩,
      by rintro B ⟨hB, hxB⟩; obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hB
         rw [Finset.mem_singleton] at hxB; subst hxB; rfl⟩)
    (by rintro h0; obtain ⟨x, _, hx⟩ := Finset.mem_image.1 h0; exact Finset.singleton_ne_empty x hx)
  length_le B hB := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (by exact hB)
    simpa [CBPPInstance.binLength_def, CBPPInstance.copyLen_def] using hlen x.1
  alternating B hB := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (by exact hB)
    exact (I.admitsColorAlternatingPerm_def _).2
      ⟨[x], List.nodup_singleton x, fun _ ↦ by simp, I.isColorAlternating_singleton x⟩

/-- A CBPP instance admits a partition solution iff every item type has length at most `L`. -/
theorem cbppPartition_nonempty_iff (I : CBPPInstance) :
    Nonempty (CBPPPartitionSolution I) ↔ ∀ u : Fin I.m, I.len u ≤ I.L := by
  constructor
  · rintro ⟨part⟩ u
    obtain ⟨B, hB, hxB⟩ := part.partition.exists_mem
      (Finset.mem_univ (⟨u, ⟨0, I.demand_pos u⟩⟩ : I.CopyItem))
    have hle := part.length_le B hB; rw [CBPPInstance.binLength_def] at hle
    simpa [CBPPInstance.copyLen_def] using
      (Finset.single_le_sum (fun y _ ↦ Nat.zero_le (I.copyLen y)) hxB).trans hle
  · exact fun hlen ↦ ⟨singletonCBPPPartition I hlen⟩

private def cbppAlpha (N : ℕ) (k : Fin (2 * N)) (j : Fin (N + 1)) : ℝ :=
  if hk : k.1 < N then if j = Fin.succ ⟨k.1, hk⟩ then 1 else 0
  else if j = Fin.succ ⟨k.1 - N, by omega⟩ then -1 else 0

private def cbppRhs (N : ℕ) (k : Fin (2 * N)) : ℝ := if k.1 < N then 1 else -1

/-- Shared CBPP master template `(9)-(13)` parameterized by an RCSP problem and arc mappings
`M(x_0), M(x_1), ..., M(x_{|I'|})`. -/
noncomputable def cbppVRPMaster {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}
    [DecidableEq (Σ x y, Q x y)] (I : CBPPInstance) (P : RCSPProblem V Q R source sink)
    (mapping : Fin (Fintype.card I.CopyItem + 1) → Finset (Σ x y, Q x y))
    (mapping_nonempty : ∀ j, (mapping j).Nonempty) :
    VRPSolverMaster P (Fintype.card I.CopyItem + 1) 0 (2 * Fintype.card I.CopyItem) where
  mapping := mapping
  mapping_nonempty := mapping_nonempty
  costX j := if j = 0 then 1 else 0
  costY := Fin.elim0
  alpha := cbppAlpha (Fintype.card I.CopyItem)
  beta _ := Fin.elim0
  rhs := cbppRhs (Fintype.card I.CopyItem)
  lowerPaths := 1
  upperPaths := Fintype.card I.CopyItem

private lemma cbppAlpha_sum_eq {N : ℕ} (k : Fin (2 * N)) (f : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), cbppAlpha N k j * f j) =
      if hk : k.1 < N then f (Fin.succ ⟨k.1, hk⟩)
      else -f (Fin.succ ⟨k.1 - N, by have := k.2; omega⟩) := by
  dsimp [cbppAlpha]; split_ifs with hk <;> simp

section CBPPVRPMaster
variable {V : Type*} {Q : V → V → Type*} {R : Type*} {source sink : V}
  [DecidableEq (Σ x y, Q x y)] (I : CBPPInstance) (P : RCSPProblem V Q R source sink)
  (mapping : Fin (Fintype.card I.CopyItem + 1) → Finset (Σ x y, Q x y))
  (hmap_ne : ∀ j, (mapping j).Nonempty)

private lemma cbppVRPMaster_objVal_eq
    (sol : VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne)) :
    (cbppVRPMaster I P mapping hmap_ne).objVal sol = (sol.x 0 : ℝ) := by
  rw [VRPSolverMaster.objVal_def, Fin.sum_univ_succ]; dsimp [cbppVRPMaster]; simp

lemma cbppVRPMaster_objVal_lam
    (h0 : ∀ p : RCSPPath P, (∑ a ∈ mapping 0, pathArcCount p.1 a.2.2) = 1)
    (sol : VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne)) :
    (cbppVRPMaster I P mapping hmap_ne).objVal sol = (sol.x 0 : ℝ) ∧
      sol.x 0 = ↑(sol.lam.sum fun _ k ↦ k) := by
  refine ⟨cbppVRPMaster_objVal_eq I P mapping hmap_ne sol, (sol.map_constr 0).trans ?_⟩
  congr 1; rw [Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    change (∑ a ∈ mapping 0, pathArcCount p.1 a.2.2) * sol.lam p = _; rw [h0 p, one_mul]

lemma cbppVRPMaster_demand_eq_one
    (sol : VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne))
    (i : Fin (Fintype.card I.CopyItem)) : sol.x i.succ = 1 ∧
      (sol.lam.sum fun p k ↦ (∑ a ∈ mapping i.succ, pathArcCount p.1 a.2.2) * k) = 1 := by
  have hk1 := sol.gen_constr ⟨i.1, by omega⟩
  have hk2 := sol.gen_constr ⟨Fintype.card I.CopyItem + i.1, by omega⟩
  have hge : ¬ (Fintype.card I.CopyItem + i.1 < Fintype.card I.CopyItem) := by omega
  dsimp [cbppVRPMaster] at hk1 hk2
  simp only [cbppAlpha_sum_eq, cbppRhs, i.2, hge, ↓reduceDIte, ↓reduceIte,
    Nat.add_sub_cancel_left, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hk1 hk2
  have hx1 : sol.x i.succ = 1 := by
    have h1 : (1 : ℤ) ≤ sol.x i.succ := by exact_mod_cast hk1
    have h2 : sol.x i.succ ≤ 1 := by exact_mod_cast (by linarith : (sol.x i.succ : ℝ) ≤ 1)
    omega
  have hmap := sol.map_constr i.succ
  change sol.x i.succ =
    ↑(sol.lam.sum fun p k ↦ (∑ a ∈ mapping i.succ, pathArcCount p.1 a.2.2) * k) at hmap
  exact ⟨hx1, by rw [hx1] at hmap; exact_mod_cast hmap.symm⟩

/-- Constructs a feasible `VRPSolverSolution` of `cbppVRPMaster` from a path-weight function `lam`
covering each copy item once and respecting the lower and upper path bounds. -/
noncomputable def mkCBPPVRPSolution (lam : RCSPPath P →₀ ℕ)
    (h0 : ∀ p ∈ lam.support, (∑ a ∈ mapping 0, pathArcCount p.1 a.2.2) = 1)
    (hi : ∀ i : Fin (Fintype.card I.CopyItem),
      (lam.sum fun p k ↦ (∑ a ∈ mapping i.succ, pathArcCount p.1 a.2.2) * k) = 1)
    (hlo : 1 ≤ (lam.sum fun _ k ↦ k)) (hhi : (lam.sum fun _ k ↦ k) ≤ Fintype.card I.CopyItem) :
    VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne) where
  x j := if j = 0 then ↑(lam.sum fun _ k ↦ k) else 1
  y := Fin.elim0
  lam := lam
  gen_constr k := by
    change (∑ j, cbppAlpha _ k j * _) + (∑ s : Fin 0, _) ≥ cbppRhs _ k
    rw [cbppAlpha_sum_eq]
    simp only [cbppRhs, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Fin.succ_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num
  map_constr j := by
    change (if j = 0 then (↑(lam.sum fun _ k ↦ k) : ℤ) else 1) =
      ↑(lam.sum fun p k ↦ (∑ a ∈ mapping j, pathArcCount p.1 a.2.2) * k)
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte]; congr 1; rw [Finsupp.sum, Finsupp.sum]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [h0 p hp, one_mul]
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero i)), hi i]; rfl
  lower_bound := hlo
  upper_bound := hhi

@[simp]
lemma mkCBPPVRPSolution_lam (lam : RCSPPath P →₀ ℕ)
    (h0 : ∀ p ∈ lam.support, (∑ a ∈ mapping 0, pathArcCount p.1 a.2.2) = 1)
    (hi : ∀ i : Fin (Fintype.card I.CopyItem),
      (lam.sum fun p k ↦ (∑ a ∈ mapping i.succ, pathArcCount p.1 a.2.2) * k) = 1)
    (hlo : 1 ≤ (lam.sum fun _ k ↦ k)) (hhi : (lam.sum fun _ k ↦ k) ≤ Fintype.card I.CopyItem) :
    (mkCBPPVRPSolution I P mapping hmap_ne lam h0 hi hlo hhi).lam = lam := by rfl

lemma cbppVRPMaster_exists_optimal
    (hobj : ∀ sol : VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne),
      (cbppVRPMaster I P mapping hmap_ne).objVal sol = ↑(sol.lam.sum fun _ k ↦ k))
    (hfeas : Nonempty (VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne))) :
    ∃ sol : VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne),
      (cbppVRPMaster I P mapping hmap_ne).IsOptimal sol := by
  classical
  have hex : ∃ k : ℕ, ∃ sol : VRPSolverSolution (cbppVRPMaster I P mapping hmap_ne),
      (sol.lam.sum fun _ c ↦ c) = k := let ⟨sol⟩ := hfeas; ⟨sol.lam.sum fun _ c ↦ c, sol, rfl⟩
  obtain ⟨solStar, hsolStar⟩ := Nat.find_spec hex
  exact ⟨solStar, fun sol' ↦ by
    rw [hobj solStar, hobj sol', hsolStar]; exact_mod_cast Nat.find_min' hex ⟨sol', rfl⟩⟩

end CBPPVRPMaster

lemma sum_finsupp_single_one {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α) (g : α → ℕ → β) (hg0 : ∀ a, g a 0 = 0)
    (hgadd : ∀ a m n, g a (m + n) = g a m + g a n) :
    (∑ i ∈ s, Finsupp.single (f i) 1).sum g = ∑ i ∈ s, g (f i) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, Finsupp.sum_add_index' hg0 hgadd, ih,
      Finsupp.sum_single_index (hg0 _)]

lemma support_mul_eq_one {α : Type*} (lam : α →₀ ℕ) (f : α → ℕ)
    (hsum : (lam.sum fun p k ↦ f p * k) = 1) {p : α} (hp : p ∈ lam.support) (hf : 1 ≤ f p) :
    lam p = 1 ∧ f p = 1 ∧ ∀ q ∈ lam.support, q ≠ p → f q = 0 := by
  have hp0 : 0 < lam p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)
  have h1 : f p * lam p ≤ 1 := by
    rw [← hsum, Finsupp.sum]
    exact Finset.single_le_sum (f := fun q ↦ f q * lam q) (fun _ _ ↦ Nat.zero_le _) hp
  have hmul : f p * lam p = 1 := le_antisymm h1 (Nat.mul_le_mul hf hp0)
  refine ⟨Nat.le_antisymm (by nlinarith) hp0,
    Nat.le_antisymm (by nlinarith) hf, fun q hq hqp ↦ ?_⟩
  have hq0 : 0 < lam q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hq)
  have h2 : f q * lam q + f p * lam p ≤ 1 := by
    rw [← hsum, Finsupp.sum]
    exact Finset.add_le_sum (f := fun r ↦ f r * lam r) (fun _ _ ↦ Nat.zero_le _) hq hp hqp
  exact (Nat.mul_eq_zero.1 (by omega : f q * lam q = 0)).resolve_right hq0.ne'


end Papers.arxiv_2305_15291
