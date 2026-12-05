module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu
   Besançon, Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic
   Abstract Branching Model", arXiv:2312.07041, https://arxiv.org/abs/2312.07041v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Mixed-Integer Programming, Strong Branching, Working Limits, and Shifted Geometric Mean

This module formalizes the Mixed-Integer Programming (MIP), LP relaxation, strong branching,
solver working limits, and shifted geometric mean machinery from Sections 1, 2, and 7 of Mexi,
Shamsi, Besançon, and Le Bodic (`arXiv:2312.07041v1`), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **MIP & LP relaxation**: `mipFeasibleSet` on `Matrix.halfspacePolyhedron` and `mixedIntPoints`,
  `IsLPFeasible`, `IsLPOptimal`, `IsMIPOptimal`, `IsSubproblemLPOptimal`, dual-bound validity,
  MIP optimality of integral LP optima, and fractional `branchingCandidates` via
  `mem_intPoints_iff_fract_eq_zero`.
- **Strong branching & pruning**: `leftBranchSet` and `rightBranchSet`, floor/ceiling strict
  inequalities, fractional cut-off, disjointness, exact mixed-integer partition, nonnegative
  `downGain`/`upGain`, child dual bounds, pruning by bound, and a non-degenerate `Fin 2 → ℝ`
  MIP witness.
- **SCIP working limits & shifted geometric mean**: `maxLookahead` bounds, `maxSBLPIters`, and
  `shiftedGeomMean` (constancy, monotonicity, nonnegativity, AM-GM bound via
  `Real.geom_mean_le_arith_mean_weighted`, zero-shift limit, and shifts `1` and `100`).

## Main declarations

- **MIP & LP relaxations**: `mipFeasibleSet`, `IsLPFeasible`, `IsSubproblemLPOptimal`,
  `IsLPOptimal`, `IsMIPOptimal`, `isLPOptimal_le_of_mem_mipFeasibleSet`,
  `isLPOptimal_isMIPOptimal_of_mem_mixedIntPoints`, `branchingCandidates`,
  `mem_mixedIntPoints_iff_branchingCandidates_eq_empty`.
- **Strong branching & pruning**: `leftBranchSet`, `rightBranchSet`,
  `disjoint_leftBranchSet_rightBranchSet`,
  `leftBranchSet_union_rightBranchSet_inter_mipFeasibleSet`, `downGain`, `upGain`,
  `downGain_nonneg`, `upGain_nonneg`, `dualBound_min_le_of_mem_mipFeasibleSet`,
  `prune_branches_by_bound`, `isMIPOptimal_of_branches_bound_ge`,
  `exists_nondegenerate_mip_strong_branching_witness`.
- **SCIP working limits & shifted geometric mean**: `maxLookahead`, `le_maxLookahead`,
  `maxLookahead_le_two_mul`, `maxSBLPIters`, `le_maxSBLPIters`, `shiftedGeomMean`,
  `shiftedGeomMean_const`, `shiftedGeomMean_mono`, `shiftedGeomMean_nonneg`,
  `shiftedGeomMean_le_arithMean`, `timeShiftedGeomMean_bounds`, `nodeShiftedGeomMean_bounds`.

## Source correspondence

Corresponds to `arXiv:2312.07041v1` (`dynamiclookahead.tex`):
- Section 1 (MIP, LP relaxation, fractional candidates, branching partition, down/upgain,
  pruning): `mipFeasibleSet`, `IsLPOptimal`, `IsMIPOptimal`, `branchingCandidates`,
  `leftBranchSet`, `rightBranchSet`, `downGain`, `upGain`,
  `dualBound_min_le_of_mem_mipFeasibleSet`, `prune_branches_by_bound`.
- Section 2 (`\label{sec:parameter_tuning}`, working limits `L^max`, `γ^max`, shifted geometric
  mean): `maxLookahead`, `maxSBLPIters`, `shiftedGeomMean`.
- Section 7 (`\label{sec:experiments_on_MIP}`, shifted geometric means with shifts `1` and `100`):
  `timeShiftedGeomMean_bounds`, `nodeShiftedGeomMean_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

/-! ### MIP feasible sets, LP relaxations, and fractional branching candidates -/

section MIPAndRelaxation

/-- Feasible set `{x | A *ᵥ x ≤ b} ∩ mixedIntPoints I` of a mixed-integer linear program. -/
def mipFeasibleSet {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n) :
    Set (n → ℝ) := A.halfspacePolyhedron b ∩ mixedIntPoints I

/-- Definitional equality for `mipFeasibleSet`. -/
lemma mipFeasibleSet_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n) :
    mipFeasibleSet A b I = A.halfspacePolyhedron b ∩ mixedIntPoints I := (rfl)

/-- Membership characterization for `mipFeasibleSet`. -/
@[simp, grind =]
lemma mem_mipFeasibleSet_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {I : Set n} {x : n → ℝ} :
    x ∈ mipFeasibleSet A b I ↔ x ∈ A.halfspacePolyhedron b ∧ x ∈ mixedIntPoints I := Iff.rfl

/-- Every MIP feasible point satisfies the LP relaxation constraints. -/
lemma mipFeasibleSet_subset_halfspace {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (I : Set n) : mipFeasibleSet A b I ⊆ A.halfspacePolyhedron b := Set.inter_subset_left

/-- Every MIP feasible point satisfies the integrality constraints on `I`. -/
lemma mipFeasibleSet_subset_mixedIntPoints {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (I : Set n) : mipFeasibleSet A b I ⊆ mixedIntPoints I := Set.inter_subset_right

/-- Feasibility for the LP relaxation `A *ᵥ x ≤ b`. -/
def IsLPFeasible {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  x ∈ A.halfspacePolyhedron b

/-- Definitional equality for `IsLPFeasible`. -/
lemma isLPFeasible_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsLPFeasible A b x = (x ∈ A.halfspacePolyhedron b) := (rfl)

/-- Characterization of `IsLPFeasible`. -/
@[simp, grind =]
lemma isLPFeasible_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsLPFeasible A b x ↔ x ∈ A.halfspacePolyhedron b := Iff.rfl

/-- Optimality of `x` for minimizing `c ⬝ᵥ y` over an arbitrary subproblem feasible set `Q`. -/
def IsSubproblemLPOptimal {n : Type*} [Fintype n] (Q : Set (n → ℝ)) (c x : n → ℝ) : Prop :=
  x ∈ Q ∧ ∀ y ∈ Q, c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional equality for `IsSubproblemLPOptimal`. -/
lemma isSubproblemLPOptimal_def {n : Type*} [Fintype n] (Q : Set (n → ℝ)) (c x : n → ℝ) :
    IsSubproblemLPOptimal Q c x = (x ∈ Q ∧ ∀ y ∈ Q, c ⬝ᵥ x ≤ c ⬝ᵥ y) := (rfl)

/-- Characterization of `IsSubproblemLPOptimal`. -/
@[simp, grind =]
lemma isSubproblemLPOptimal_iff {n : Type*} [Fintype n] {Q : Set (n → ℝ)} {c x : n → ℝ} :
    IsSubproblemLPOptimal Q c x ↔ x ∈ Q ∧ ∀ y ∈ Q, c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-- Optimality of `x` for minimizing `c ⬝ᵥ y` over the LP relaxation `A.halfspacePolyhedron b`. -/
def IsLPOptimal {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c x : n → ℝ) : Prop :=
  x ∈ A.halfspacePolyhedron b ∧ ∀ y ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional equality for `IsLPOptimal`. -/
lemma isLPOptimal_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (c x : n → ℝ) :
    IsLPOptimal A b c x =
      (x ∈ A.halfspacePolyhedron b ∧ ∀ y ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ c ⬝ᵥ y) := (rfl)

/-- Characterization of `IsLPOptimal`. -/
@[simp, grind =]
lemma isLPOptimal_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} :
    IsLPOptimal A b c x ↔
      x ∈ A.halfspacePolyhedron b ∧ ∀ y ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-- `IsLPOptimal` coincides with subproblem optimality on `A.halfspacePolyhedron b`. -/
lemma isLPOptimal_iff_isSubproblemLPOptimal {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c x : n → ℝ} :
    IsLPOptimal A b c x ↔ IsSubproblemLPOptimal (A.halfspacePolyhedron b) c x := Iff.rfl

/-- Optimality of `x` for minimizing `c ⬝ᵥ y` over `mipFeasibleSet A b I`. -/
def IsMIPOptimal {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (c x : n → ℝ) : Prop :=
  x ∈ mipFeasibleSet A b I ∧ ∀ y ∈ mipFeasibleSet A b I, c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional equality for `IsMIPOptimal`. -/
lemma isMIPOptimal_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n)
    (c x : n → ℝ) :
    IsMIPOptimal A b I c x =
      (x ∈ mipFeasibleSet A b I ∧ ∀ y ∈ mipFeasibleSet A b I, c ⬝ᵥ x ≤ c ⬝ᵥ y) := (rfl)

/-- Characterization of `IsMIPOptimal`. -/
@[simp, grind =]
lemma isMIPOptimal_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {I : Set n} {c x : n → ℝ} :
    IsMIPOptimal A b I c x ↔
      x ∈ mipFeasibleSet A b I ∧ ∀ y ∈ mipFeasibleSet A b I, c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-- Any LP relaxation optimum provides a lower (dual) bound on all MIP feasible solutions. -/
theorem isLPOptimal_le_of_mem_mipFeasibleSet {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {I : Set n} {c xHat x : n → ℝ} (hxHat : IsLPOptimal A b c xHat)
    (hx : x ∈ mipFeasibleSet A b I) : c ⬝ᵥ xHat ≤ c ⬝ᵥ x :=
  hxHat.2 x (mipFeasibleSet_subset_halfspace A b I hx)

/-- If an LP optimal solution satisfies the integrality constraints on `I`, it is MIP optimal. -/
theorem isLPOptimal_isMIPOptimal_of_mem_mixedIntPoints {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {I : Set n} {c xHat : n → ℝ} (hxHat : IsLPOptimal A b c xHat)
    (hint : xHat ∈ mixedIntPoints I) : IsMIPOptimal A b I c xHat :=
  ⟨⟨hxHat.1, hint⟩, fun _ hy ↦ isLPOptimal_le_of_mem_mipFeasibleSet hxHat hy⟩

/-- Every MIP optimal solution is feasible for the LP relaxation. -/
theorem isMIPOptimal_isLPFeasible {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {I : Set n} {c x : n → ℝ} (hx : IsMIPOptimal A b I c x) : IsLPFeasible A b x := hx.1.1

/-- Integer-constrained coordinates `j ∈ I` whose relaxation value `xHat j` is fractional. -/
def branchingCandidates {n : Type*} (I : Set n) (xHat : n → ℝ) : Set n :=
  {j ∈ I | Int.fract (xHat j) ≠ 0}

/-- Definitional equality for `branchingCandidates`. -/
lemma branchingCandidates_def {n : Type*} (I : Set n) (xHat : n → ℝ) :
    branchingCandidates I xHat = {j ∈ I | Int.fract (xHat j) ≠ 0} := (rfl)

/-- Membership characterization for `branchingCandidates`. -/
@[simp, grind =]
lemma mem_branchingCandidates_iff {n : Type*} {I : Set n} {xHat : n → ℝ} {j : n} :
    j ∈ branchingCandidates I xHat ↔ j ∈ I ∧ Int.fract (xHat j) ≠ 0 := Iff.rfl

/-- All branching candidates belong to the integer index set `I`. -/
lemma branchingCandidates_subset {n : Type*} (I : Set n) (xHat : n → ℝ) :
    branchingCandidates I xHat ⊆ I := fun _ hj ↦ hj.1

/-- Membership in `mixedIntPoints I` means zero fractional part on all coordinates `j ∈ I`. -/
theorem mem_mixedIntPoints_iff_forall_fract_eq_zero {n : Type*} {I : Set n} {x : n → ℝ} :
    x ∈ mixedIntPoints I ↔ ∀ j ∈ I, Int.fract (x j) = 0 := by
  have hsub : x ∈ mixedIntPoints I ↔ (fun j : I ↦ x j) ∈ intPoints I := by
    simp [mem_mixedIntPoints_iff, mem_intPoints_iff]
  rw [hsub, mem_intPoints_iff_fract_eq_zero, Subtype.forall]

/-- A vector `xHat` belongs to `mixedIntPoints I` iff it has no branching candidates. -/
theorem mem_mixedIntPoints_iff_branchingCandidates_eq_empty {n : Type*} {I : Set n}
    {xHat : n → ℝ} : xHat ∈ mixedIntPoints I ↔ branchingCandidates I xHat = ∅ := by
  rw [mem_mixedIntPoints_iff_forall_fract_eq_zero, Set.eq_empty_iff_forall_notMem]
  simp [mem_branchingCandidates_iff]

/-- If `xHat ∉ mixedIntPoints I`, then `branchingCandidates I xHat` is nonempty. -/
theorem exists_mem_branchingCandidates_of_notMem_mixedIntPoints {n : Type*} {I : Set n}
    {xHat : n → ℝ} (hxHat : xHat ∉ mixedIntPoints I) : (branchingCandidates I xHat).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  exact fun h ↦ hxHat (mem_mixedIntPoints_iff_branchingCandidates_eq_empty.mpr h)

end MIPAndRelaxation

/-! ### Strong branching partition, dual gains, and pruning by bound -/

section StrongBranching

/-- Downward child feasible set `{x ∈ P | x j ≤ ⌊xHat j⌋}`. -/
def leftBranchSet {n : Type*} (P : Set (n → ℝ)) (xHat : n → ℝ) (j : n) : Set (n → ℝ) :=
  P ∩ {x | x j ≤ (⌊xHat j⌋ : ℝ)}

/-- Definitional equality for `leftBranchSet`. -/
lemma leftBranchSet_def {n : Type*} (P : Set (n → ℝ)) (xHat : n → ℝ) (j : n) :
    leftBranchSet P xHat j = P ∩ {x | x j ≤ (⌊xHat j⌋ : ℝ)} := (rfl)

/-- Membership characterization for `leftBranchSet`. -/
@[simp, grind =]
lemma mem_leftBranchSet_iff {n : Type*} {P : Set (n → ℝ)} {xHat : n → ℝ} {j : n} {x : n → ℝ} :
    x ∈ leftBranchSet P xHat j ↔ x ∈ P ∧ x j ≤ (⌊xHat j⌋ : ℝ) := Iff.rfl

/-- The left branch set is contained in `P`. -/
lemma leftBranchSet_subset {n : Type*} (P : Set (n → ℝ)) (xHat : n → ℝ) (j : n) :
    leftBranchSet P xHat j ⊆ P := Set.inter_subset_left

/-- Upward child feasible set `{x ∈ P | ⌈xHat j⌉ ≤ x j}`. -/
def rightBranchSet {n : Type*} (P : Set (n → ℝ)) (xHat : n → ℝ) (j : n) : Set (n → ℝ) :=
  P ∩ {x | (⌈xHat j⌉ : ℝ) ≤ x j}

/-- Definitional equality for `rightBranchSet`. -/
lemma rightBranchSet_def {n : Type*} (P : Set (n → ℝ)) (xHat : n → ℝ) (j : n) :
    rightBranchSet P xHat j = P ∩ {x | (⌈xHat j⌉ : ℝ) ≤ x j} := (rfl)

/-- Membership characterization for `rightBranchSet`. -/
@[simp, grind =]
lemma mem_rightBranchSet_iff {n : Type*} {P : Set (n → ℝ)} {xHat : n → ℝ} {j : n} {x : n → ℝ} :
    x ∈ rightBranchSet P xHat j ↔ x ∈ P ∧ (⌈xHat j⌉ : ℝ) ≤ x j := Iff.rfl

/-- The right branch set is contained in `P`. -/
lemma rightBranchSet_subset {n : Type*} (P : Set (n → ℝ)) (xHat : n → ℝ) (j : n) :
    rightBranchSet P xHat j ⊆ P := Set.inter_subset_left

/-- If `Int.fract a ≠ 0`, then `(⌊a⌋ : ℝ) < a`. -/
lemma floor_lt_of_fract_ne_zero {a : ℝ} (ha : Int.fract a ≠ 0) : (⌊a⌋ : ℝ) < a := by
  have hpos : 0 < Int.fract a := lt_of_le_of_ne (Int.fract_nonneg a) ha.symm
  linarith [Int.floor_add_fract a]

/-- If `Int.fract a ≠ 0`, then `a < (⌈a⌉ : ℝ)`. -/
lemma lt_ceil_of_fract_ne_zero {a : ℝ} (ha : Int.fract a ≠ 0) : a < (⌈a⌉ : ℝ) := by
  rcases Int.fract_eq_zero_or_add_one_sub_ceil a with h0 | h1
  · exact absurd h0 ha
  · have hlt : Int.fract a < 1 := Int.fract_lt_one a
    linarith

/-- If `Int.fract a ≠ 0`, then `⌈a⌉ = ⌊a⌋ + 1`. -/
lemma ceil_eq_floor_add_one_of_fract_ne_zero {a : ℝ} (ha : Int.fract a ≠ 0) : ⌈a⌉ = ⌊a⌋ + 1 := by
  rw [Int.ceil_eq_iff]; push_cast
  exact ⟨by linarith [floor_lt_of_fract_ne_zero ha], (Int.lt_floor_add_one a).le⟩

/-- Branching on a fractional coordinate cuts off `xHat` from the left child. -/
theorem notMem_leftBranchSet_of_fract_ne_zero {n : Type*} (P : Set (n → ℝ)) {xHat : n → ℝ}
    {j : n} (hj : Int.fract (xHat j) ≠ 0) : xHat ∉ leftBranchSet P xHat j := by
  rw [mem_leftBranchSet_iff]
  exact fun h ↦ not_lt_of_ge h.2 (floor_lt_of_fract_ne_zero hj)

/-- Branching on a fractional coordinate cuts off `xHat` from the right child. -/
theorem notMem_rightBranchSet_of_fract_ne_zero {n : Type*} (P : Set (n → ℝ)) {xHat : n → ℝ}
    {j : n} (hj : Int.fract (xHat j) ≠ 0) : xHat ∉ rightBranchSet P xHat j := by
  rw [mem_rightBranchSet_iff]
  exact fun h ↦ not_lt_of_ge h.2 (lt_ceil_of_fract_ne_zero hj)

/-- When `xHat j` is fractional, the left and right branch polyhedra are disjoint. -/
theorem disjoint_leftBranchSet_rightBranchSet {n : Type*} (P : Set (n → ℝ)) {xHat : n → ℝ}
    {j : n} (hj : Int.fract (xHat j) ≠ 0) :
    Disjoint (leftBranchSet P xHat j) (rightBranchSet P xHat j) := by
  rw [Set.disjoint_left]
  intro x hxL hxR
  rw [mem_leftBranchSet_iff] at hxL; rw [mem_rightBranchSet_iff] at hxR
  have hlt : (⌊xHat j⌋ : ℝ) < (⌈xHat j⌉ : ℝ) :=
    (floor_lt_of_fract_ne_zero hj).trans (lt_ceil_of_fract_ne_zero hj)
  linarith [hxL.2, hxR.2]

/-- Branching on an integer variable `j ∈ I` partitions `P ∩ mixedIntPoints I` into the
mixed-integer feasible points of the left and right child subproblems. -/
theorem leftBranchSet_union_rightBranchSet_inter_mixedIntPoints {n : Type*} (P : Set (n → ℝ))
    (xHat : n → ℝ) {I : Set n} {j : n} (hj : j ∈ I) :
    leftBranchSet P xHat j ∩ mixedIntPoints I ∪ rightBranchSet P xHat j ∩ mixedIntPoints I =
      P ∩ mixedIntPoints I := by
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, mem_leftBranchSet_iff, mem_rightBranchSet_iff]
  constructor
  · rintro (⟨⟨hxP, _⟩, hxI⟩ | ⟨⟨hxP, _⟩, hxI⟩) <;> exact ⟨hxP, hxI⟩
  · rintro ⟨hxP, hxI⟩
    obtain ⟨z, hz⟩ := hxI j hj
    rcases le_or_gt z ⌊xHat j⌋ with hle | hgt
    · exact Or.inl ⟨⟨hxP, by rw [← hz]; exact_mod_cast hle⟩, hxI⟩
    · have hceil : ⌈xHat j⌉ ≤ z := (Int.ceil_le_floor_add_one (xHat j)).trans hgt
      exact Or.inr ⟨⟨hxP, by rw [← hz]; exact_mod_cast hceil⟩, hxI⟩

/-- Specialization of the integer-preserving partition to `mipFeasibleSet A b I`. -/
theorem leftBranchSet_union_rightBranchSet_inter_mipFeasibleSet {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (xHat : n → ℝ) {I : Set n} {j : n} (hj : j ∈ I) :
    leftBranchSet (A.halfspacePolyhedron b) xHat j ∩ mixedIntPoints I ∪
        rightBranchSet (A.halfspacePolyhedron b) xHat j ∩ mixedIntPoints I =
      mipFeasibleSet A b I :=
  leftBranchSet_union_rightBranchSet_inter_mixedIntPoints (A.halfspacePolyhedron b) xHat hj

/-- Strong-branching downgain `Δ⁻ = c ⬝ᵥ xLeft - c ⬝ᵥ xHat`. -/
def downGain {n : Type*} [Fintype n] (c xHat xLeft : n → ℝ) : ℝ := c ⬝ᵥ xLeft - c ⬝ᵥ xHat

/-- Definitional equality for `downGain`. -/
lemma downGain_def {n : Type*} [Fintype n] (c xHat xLeft : n → ℝ) :
    downGain c xHat xLeft = c ⬝ᵥ xLeft - c ⬝ᵥ xHat := (rfl)

/-- Evaluation formula for `downGain`. -/
@[simp, grind =]
lemma downGain_apply {n : Type*} [Fintype n] (c xHat xLeft : n → ℝ) :
    downGain c xHat xLeft = c ⬝ᵥ xLeft - c ⬝ᵥ xHat := (rfl)

/-- Strong-branching upgain `Δ⁺ = c ⬝ᵥ xRight - c ⬝ᵥ xHat`. -/
def upGain {n : Type*} [Fintype n] (c xHat xRight : n → ℝ) : ℝ := c ⬝ᵥ xRight - c ⬝ᵥ xHat

/-- Definitional equality for `upGain`. -/
lemma upGain_def {n : Type*} [Fintype n] (c xHat xRight : n → ℝ) :
    upGain c xHat xRight = c ⬝ᵥ xRight - c ⬝ᵥ xHat := (rfl)

/-- Evaluation formula for `upGain`. -/
@[simp, grind =]
lemma upGain_apply {n : Type*} [Fintype n] (c xHat xRight : n → ℝ) :
    upGain c xHat xRight = c ⬝ᵥ xRight - c ⬝ᵥ xHat := (rfl)

/-- Any feasible solution `xLeft` of the left branch LP yields nonnegative downgain. -/
theorem downGain_nonneg {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c xHat xLeft : n → ℝ} {j : n} (hxHat : IsLPOptimal A b c xHat)
    (hxLeft : xLeft ∈ leftBranchSet (A.halfspacePolyhedron b) xHat j) :
    0 ≤ downGain c xHat xLeft :=
  sub_nonneg.mpr (hxHat.2 xLeft (leftBranchSet_subset _ _ _ hxLeft))

/-- Any feasible solution `xRight` of the right branch LP yields nonnegative upgain. -/
theorem upGain_nonneg {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c xHat xRight : n → ℝ} {j : n} (hxHat : IsLPOptimal A b c xHat)
    (hxRight : xRight ∈ rightBranchSet (A.halfspacePolyhedron b) xHat j) :
    0 ≤ upGain c xHat xRight :=
  sub_nonneg.mpr (hxHat.2 xRight (rightBranchSet_subset _ _ _ hxRight))

/-- Child dual bound validity on any node polyhedron `P`: `min zLeft zRight` lower-bounds all
mixed-integer feasible points in `P ∩ mixedIntPoints I`. -/
theorem dualBound_min_le_of_mem_inter_mixedIntPoints {n : Type*} [Fintype n] {P : Set (n → ℝ)}
    {I : Set n} {c xHat : n → ℝ} {j : n} (hj : j ∈ I) {zLeft zRight : ℝ}
    (hLeft : ∀ x ∈ leftBranchSet P xHat j, zLeft ≤ c ⬝ᵥ x)
    (hRight : ∀ x ∈ rightBranchSet P xHat j, zRight ≤ c ⬝ᵥ x) :
    ∀ x ∈ P ∩ mixedIntPoints I, min zLeft zRight ≤ c ⬝ᵥ x := by
  intro x hx; have hx' := hx
  rw [← leftBranchSet_union_rightBranchSet_inter_mixedIntPoints P xHat hj] at hx'
  rcases hx' with ⟨hxL, _⟩ | ⟨hxR, _⟩
  · exact (min_le_left zLeft zRight).trans (hLeft x hxL)
  · exact (min_le_right zLeft zRight).trans (hRight x hxR)

/-- Child dual bound validity for `mipFeasibleSet A b I`. -/
theorem dualBound_min_le_of_mem_mipFeasibleSet {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {I : Set n} {c xHat : n → ℝ} {j : n} (hj : j ∈ I) {zLeft zRight : ℝ}
    (hLeft : ∀ x ∈ leftBranchSet (A.halfspacePolyhedron b) xHat j, zLeft ≤ c ⬝ᵥ x)
    (hRight : ∀ x ∈ rightBranchSet (A.halfspacePolyhedron b) xHat j, zRight ≤ c ⬝ᵥ x) :
    ∀ x ∈ mipFeasibleSet A b I, min zLeft zRight ≤ c ⬝ᵥ x :=
  dualBound_min_le_of_mem_inter_mixedIntPoints hj hLeft hRight

/-- Pruning a subproblem by bound: if `c ⬝ᵥ xInc ≤ zDual`, no MIP point in `Q` beats `xInc`. -/
theorem prune_subproblem_by_bound {n : Type*} [Fintype n] {Q : Set (n → ℝ)} {I : Set n}
    {c xInc : n → ℝ} {zDual : ℝ} (hDual : ∀ x ∈ Q, zDual ≤ c ⬝ᵥ x)
    (hPrune : c ⬝ᵥ xInc ≤ zDual) : ∀ x ∈ Q ∩ mixedIntPoints I, c ⬝ᵥ xInc ≤ c ⬝ᵥ x :=
  fun x hx ↦ hPrune.trans (hDual x hx.1)

/-- Pruning both child branches by bound (`c ⬝ᵥ xInc ≤ zLeft` and `c ⬝ᵥ xInc ≤ zRight`). -/
theorem prune_branches_by_bound {n : Type*} [Fintype n] {P : Set (n → ℝ)} {I : Set n}
    {c xHat xInc : n → ℝ} {j : n} (hj : j ∈ I) {zLeft zRight : ℝ}
    (hLeft : ∀ x ∈ leftBranchSet P xHat j, zLeft ≤ c ⬝ᵥ x)
    (hRight : ∀ x ∈ rightBranchSet P xHat j, zRight ≤ c ⬝ᵥ x)
    (hLeftInc : c ⬝ᵥ xInc ≤ zLeft) (hRightInc : c ⬝ᵥ xInc ≤ zRight) :
    ∀ x ∈ P ∩ mixedIntPoints I, c ⬝ᵥ xInc ≤ c ⬝ᵥ x := fun x hx ↦
  (le_min hLeftInc hRightInc).trans
    (dualBound_min_le_of_mem_inter_mixedIntPoints hj hLeft hRight x hx)

/-- Strict fathoming corollary: if `c ⬝ᵥ xInc < zLeft` and `c ⬝ᵥ xInc < zRight`, every MIP point
in `P` has objective strictly worse than `xInc`. -/
theorem prune_branches_by_bound_strict {n : Type*} [Fintype n] {P : Set (n → ℝ)} {I : Set n}
    {c xHat xInc : n → ℝ} {j : n} (hj : j ∈ I) {zLeft zRight : ℝ}
    (hLeft : ∀ x ∈ leftBranchSet P xHat j, zLeft ≤ c ⬝ᵥ x)
    (hRight : ∀ x ∈ rightBranchSet P xHat j, zRight ≤ c ⬝ᵥ x)
    (hLeftInc : c ⬝ᵥ xInc < zLeft) (hRightInc : c ⬝ᵥ xInc < zRight) :
    ∀ x ∈ P ∩ mixedIntPoints I, c ⬝ᵥ xInc < c ⬝ᵥ x := fun x hx ↦
  (lt_min hLeftInc hRightInc).trans_le
    (dualBound_min_le_of_mem_inter_mixedIntPoints hj hLeft hRight x hx)

/-- A MIP feasible incumbent with objective at most `min zLeft zRight` is MIP optimal. -/
theorem isMIPOptimal_of_branches_bound_ge {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {I : Set n} {c xHat xInc : n → ℝ} {j : n} (hj : j ∈ I) {zLeft zRight : ℝ}
    (hxInc : xInc ∈ mipFeasibleSet A b I)
    (hLeft : ∀ x ∈ leftBranchSet (A.halfspacePolyhedron b) xHat j, zLeft ≤ c ⬝ᵥ x)
    (hRight : ∀ x ∈ rightBranchSet (A.halfspacePolyhedron b) xHat j, zRight ≤ c ⬝ᵥ x)
    (hBound : c ⬝ᵥ xInc ≤ min zLeft zRight) : IsMIPOptimal A b I c xInc :=
  ⟨hxInc, fun y hy ↦ hBound.trans (dualBound_min_le_of_mem_mipFeasibleSet hj hLeft hRight y hy)⟩

end StrongBranching

/-! ### Non-degenerate two-variable MIP witness -/

section Witness

/-- Concrete non-degenerate MIP witness on `Fin 2 → ℝ` (`x₀ + x₁ ≤ 1`, `-x₀ + x₁ ≤ 0`, `x₀ ≥ 0`,
`x₁ ≥ 0`, minimizing `-x₀ - 2 x₁`): LP optimum `(1/2, 1/2)` with fractional candidate `0`,
child LP optima `(0, 0)` and `(1, 0)` with positive `downGain` and `upGain`, and MIP optimum
`(1, 0)`. -/
theorem exists_nondegenerate_mip_strong_branching_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (c xHat xLeft xRight : Fin 2 → ℝ),
      IsLPOptimal A b c xHat ∧ xHat ∉ mixedIntPoints (Set.univ : Set (Fin 2)) ∧
      (0 : Fin 2) ∈ branchingCandidates (Set.univ : Set (Fin 2)) xHat ∧
      IsSubproblemLPOptimal (leftBranchSet (A.halfspacePolyhedron b) xHat 0) c xLeft ∧
      IsSubproblemLPOptimal (rightBranchSet (A.halfspacePolyhedron b) xHat 0) c xRight ∧
      0 < downGain c xHat xLeft ∧ 0 < upGain c xHat xRight ∧
      IsMIPOptimal A b (Set.univ : Set (Fin 2)) c xRight := by
  let A : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of ![![1, 1], ![-1, 1], ![-1, 0], ![0, -1]]
  let b : Fin 4 → ℝ := ![1, 0, 0, 0]
  let c : Fin 2 → ℝ := ![-1, -2]
  let xHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let xLeft : Fin 2 → ℝ := ![0, 0]
  let xRight : Fin 2 → ℝ := ![1, 0]
  have hxHat_feas : xHat ∈ A.halfspacePolyhedron b := by
    intro i; fin_cases i <;> simp [A, b, xHat, Matrix.mulVec, dotProduct]; norm_num
  have hxHat_opt : IsLPOptimal A b c xHat := by
    refine ⟨hxHat_feas, fun y hy ↦ ?_⟩
    have h0 : y 0 + y 1 ≤ 1 := by simpa [A, b, Matrix.mulVec, dotProduct] using hy 0
    have h1 : -y 0 + y 1 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hy 1
    simp only [c, xHat, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hfract0 : Int.fract (xHat 0) ≠ 0 := by
    have hx0 : xHat 0 = 1 / 2 := rfl
    simp only [hx0, ne_eq, Int.fract_eq_zero_iff]
    rintro ⟨z, hz⟩
    have hz_eq : 2 * z = 1 :=
      Int.cast_injective (by push_cast; linarith : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
    omega
  have hxHat_notInt : xHat ∉ mixedIntPoints (Set.univ : Set (Fin 2)) := fun hmem ↦
    hfract0 (mem_mixedIntPoints_iff_forall_fract_eq_zero.mp hmem 0 (Set.mem_univ 0))
  have hfloor0 : (⌊xHat 0⌋ : ℝ) = 0 := by
    have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
    exact_mod_cast hfl
  have hceil0 : (⌈xHat 0⌉ : ℝ) = 1 := by
    have hcl : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
    exact_mod_cast hcl
  have hxLeft_opt :
      IsSubproblemLPOptimal (leftBranchSet (A.halfspacePolyhedron b) xHat 0) c xLeft := by
    refine ⟨⟨fun i ↦ ?_, ?_⟩, fun y hy ↦ ?_⟩
    · fin_cases i <;> simp [A, b, xLeft, Matrix.mulVec, dotProduct]
    · simp [xLeft, hfloor0]
    · have hy1 : -y 0 + y 1 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hy.1 1
      have hy2 : -y 0 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hy.1 2
      have hy3 : -y 1 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hy.1 3
      have hyL : y 0 ≤ 0 := by simpa [hfloor0] using hy.2
      simp [c, xLeft, dotProduct]; linarith
  have hxRight_feas : xRight ∈ A.halfspacePolyhedron b := by
    intro i; fin_cases i <;> simp [A, b, xRight, Matrix.mulVec, dotProduct]
  have hxRight_opt :
      IsSubproblemLPOptimal (rightBranchSet (A.halfspacePolyhedron b) xHat 0) c xRight := by
    refine ⟨⟨hxRight_feas, ?_⟩, fun y hy ↦ ?_⟩
    · simp [xRight, hceil0]
    · have hy0 : y 0 + y 1 ≤ 1 := by simpa [A, b, Matrix.mulVec, dotProduct] using hy.1 0
      have hy3 : -y 1 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hy.1 3
      have hyR : 1 ≤ y 0 := by simpa [hceil0] using hy.2
      simp [c, xRight, dotProduct]; linarith
  have hxRight_mip : IsMIPOptimal A b (Set.univ : Set (Fin 2)) c xRight := by
    refine isMIPOptimal_of_branches_bound_ge (Set.mem_univ (0 : Fin 2)) ⟨hxRight_feas, ?_⟩
      hxLeft_opt.2 hxRight_opt.2 ?_
    · intro i _; fin_cases i <;> [exact ⟨1, by simp [xRight]⟩; exact ⟨0, by simp [xRight]⟩]
    · simp [c, xLeft, xRight, dotProduct]
  refine ⟨A, b, c, xHat, xLeft, xRight, hxHat_opt, hxHat_notInt, ⟨Set.mem_univ 0, hfract0⟩,
    hxLeft_opt, hxRight_opt, ?_, ?_, hxRight_mip⟩
  · simp [downGain_apply, c, xHat, xLeft, dotProduct]; norm_num
  · simp [upGain_apply, c, xHat, xRight, dotProduct]

end Witness

/-! ### SCIP working limits and shifted geometric mean -/

section WorkingLimitsAndShiftedGeomMean

/-- SCIP maximum strong-branching lookahead limit `L^max = (1 + cUninit / cAll) * L`. -/
def maxLookahead (L : ℝ) (cUninit cAll : ℕ) : ℝ := (1 + (cUninit : ℝ) / (cAll : ℝ)) * L

/-- Definitional equality for `maxLookahead`. -/
lemma maxLookahead_def (L : ℝ) (cUninit cAll : ℕ) :
    maxLookahead L cUninit cAll = (1 + (cUninit : ℝ) / (cAll : ℝ)) * L := (rfl)

/-- Evaluation formula for `maxLookahead`. -/
@[simp, grind =] lemma maxLookahead_apply (L : ℝ) (cUninit cAll : ℕ) :
    maxLookahead L cUninit cAll = (1 + (cUninit : ℝ) / (cAll : ℝ)) * L := (rfl)

/-- For nonnegative `L`, `L ≤ maxLookahead L cUninit cAll`. -/
theorem le_maxLookahead {L : ℝ} (hL : 0 ≤ L) (cUninit cAll : ℕ) :
    L ≤ maxLookahead L cUninit cAll := by
  have h1 : (1 : ℝ) ≤ 1 + (cUninit : ℝ) / (cAll : ℝ) :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simpa [maxLookahead] using mul_le_mul_of_nonneg_right h1 hL

/-- When `0 < cAll`, `cUninit ≤ cAll`, and `0 ≤ L`, `maxLookahead L cUninit cAll ≤ 2 * L`. -/
theorem maxLookahead_le_two_mul {L : ℝ} (hL : 0 ≤ L) {cUninit cAll : ℕ} (hcAll : 0 < cAll)
    (hc : cUninit ≤ cAll) : maxLookahead L cUninit cAll ≤ 2 * L := by
  have hdiv : (cUninit : ℝ) / (cAll : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hcAll)).mpr (Nat.cast_le.mpr hc)
  simpa [maxLookahead] using
    mul_le_mul_of_nonneg_right ((add_le_add_right hdiv 1).trans_eq one_add_one_eq_two) hL

/-- When `cUninit = 0`, `maxLookahead` equals `L`. -/
lemma maxLookahead_zero_uninit (L : ℝ) (cAll : ℕ) : maxLookahead L 0 cAll = L := by
  simp [maxLookahead]

/-- SCIP strong-branching simplex iteration limit `γ^max = γNode + K`. -/
def maxSBLPIters (γNode K : ℕ) : ℕ := γNode + K

/-- Definitional equality for `maxSBLPIters`. -/
lemma maxSBLPIters_def (γNode K : ℕ) : maxSBLPIters γNode K = γNode + K := (rfl)

/-- Evaluation formula for `maxSBLPIters`. -/
@[simp, grind =] lemma maxSBLPIters_apply (γNode K : ℕ) :
    maxSBLPIters γNode K = γNode + K := (rfl)

/-- The strong-branching iteration limit is at least `γNode`. -/
theorem le_maxSBLPIters (γNode K : ℕ) : γNode ≤ maxSBLPIters γNode K := Nat.le_add_right γNode K

/-- Shifted geometric mean with shift `s`: `(∏ k, (x k + s)) ^ ((Fintype.card κ : ℝ)⁻¹) - s`. -/
def shiftedGeomMean {κ : Type*} [Fintype κ] (s : ℝ) (x : κ → ℝ) : ℝ :=
  (∏ k, (x k + s)) ^ ((Fintype.card κ : ℝ)⁻¹) - s

/-- Definitional equality for `shiftedGeomMean`. -/
lemma shiftedGeomMean_def {κ : Type*} [Fintype κ] (s : ℝ) (x : κ → ℝ) :
    shiftedGeomMean s x = (∏ k, (x k + s)) ^ ((Fintype.card κ : ℝ)⁻¹) - s := (rfl)

/-- Evaluation formula for `shiftedGeomMean`. -/
@[simp, grind =] lemma shiftedGeomMean_apply {κ : Type*} [Fintype κ] (s : ℝ) (x : κ → ℝ) :
    shiftedGeomMean s x = (∏ k, (x k + s)) ^ ((Fintype.card κ : ℝ)⁻¹) - s := (rfl)

/-- Shifted geometric mean of a constant family `fun _ ↦ c` with `0 ≤ c + s` equals `c`. -/
theorem shiftedGeomMean_const {κ : Type*} [Fintype κ] [Nonempty κ] (s c : ℝ) (hc : 0 ≤ c + s) :
    shiftedGeomMean s (fun _ : κ ↦ c) = c := by
  have hn_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shiftedGeomMean_apply, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
    Real.rpow_rpow_inv hc hn_ne]
  ring

/-- Monotonicity of `shiftedGeomMean` when all shifted entries are nonnegative. -/
theorem shiftedGeomMean_mono {κ : Type*} [Fintype κ] (s : ℝ) {x y : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k + s) (hxy : ∀ k, x k ≤ y k) :
    shiftedGeomMean s x ≤ shiftedGeomMean s y :=
  sub_le_sub_right (Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hx k)
    (Finset.prod_le_prod₀ (fun k _ ↦ hx k) (fun k _ ↦ add_le_add_left (hxy k) s))
    (inv_nonneg.mpr (Nat.cast_nonneg _))) s

/-- Lower-bound monotonicity for `shiftedGeomMean`. -/
theorem le_shiftedGeomMean_of_forall_le {κ : Type*} [Fintype κ] [Nonempty κ] {s a : ℝ}
    {x : κ → ℝ} (ha : 0 ≤ a + s) (hax : ∀ k, a ≤ x k) : a ≤ shiftedGeomMean s x :=
  (shiftedGeomMean_const s a ha).symm.trans_le (shiftedGeomMean_mono s (fun _ ↦ ha) hax)

/-- Upper-bound monotonicity for `shiftedGeomMean`. -/
theorem shiftedGeomMean_le_of_forall_le {κ : Type*} [Fintype κ] [Nonempty κ] {s b : ℝ}
    {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k + s) (hxb : ∀ k, x k ≤ b) : shiftedGeomMean s x ≤ b := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hb : 0 ≤ b + s := (hx k₀).trans (add_le_add_left (hxb k₀) s)
  exact (shiftedGeomMean_mono s hx hxb).trans_eq (shiftedGeomMean_const s b hb)

/-- Nonnegativity of `shiftedGeomMean` for `0 ≤ s` and `∀ k, 0 ≤ x k`. -/
theorem shiftedGeomMean_nonneg {κ : Type*} [Fintype κ] [Nonempty κ] {s : ℝ} {x : κ → ℝ}
    (hs : 0 ≤ s) (hx : ∀ k, 0 ≤ x k) : 0 ≤ shiftedGeomMean s x :=
  le_shiftedGeomMean_of_forall_le (by linarith) hx

/-- Weighted AM-GM upper bound for `shiftedGeomMean`. -/
theorem shiftedGeomMean_le_arithMean {κ : Type*} [Fintype κ] [Nonempty κ] (s : ℝ) {x : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k + s) : shiftedGeomMean s x ≤ (∑ k, x k) / (Fintype.card κ : ℝ) := by
  let N : ℝ := (Fintype.card κ : ℝ)
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ N⁻¹ := fun _ _ ↦
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw_sum : ∑ _k ∈ (Finset.univ : Finset κ), N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : κ ↦ N⁻¹)
    (fun k ↦ x k + s) hw hw_sum (fun k _ ↦ hx k)
  have hprod : ∏ k : κ, (x k + s) ^ N⁻¹ = (∏ k : κ, (x k + s)) ^ N⁻¹ :=
    Real.finsetProd_rpow Finset.univ (fun k ↦ x k + s) (fun k _ ↦ hx k) N⁻¹
  have harith : (∑ k : κ, N⁻¹ * (x k + s)) = (∑ k : κ, x k) / N + s := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul, div_eq_inv_mul]
  rw [hprod, harith] at hamgm; rw [shiftedGeomMean_apply]
  exact sub_le_iff_le_add.mpr hamgm

/-- At `s = 0`, `shiftedGeomMean` equals the unshifted geometric mean. -/
theorem shiftedGeomMean_zero_eq_geomMean {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    shiftedGeomMean 0 x = (∏ k, x k) ^ ((Fintype.card κ : ℝ)⁻¹) := by simp [shiftedGeomMean]

/-- Nonnegativity and AM-GM bound for the time shifted geometric mean (`s = 1`). -/
theorem timeShiftedGeomMean_bounds {κ : Type*} [Fintype κ] [Nonempty κ] {x : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k) :
    0 ≤ shiftedGeomMean 1 x ∧ shiftedGeomMean 1 x ≤ (∑ k, x k) / (Fintype.card κ : ℝ) :=
  ⟨shiftedGeomMean_nonneg zero_le_one hx,
    shiftedGeomMean_le_arithMean 1 fun k ↦ add_nonneg (hx k) zero_le_one⟩

/-- Nonnegativity and AM-GM bound for the node shifted geometric mean (`s = 100`). -/
theorem nodeShiftedGeomMean_bounds {κ : Type*} [Fintype κ] [Nonempty κ] {x : κ → ℝ}
    (hx : ∀ k, 0 ≤ x k) :
    0 ≤ shiftedGeomMean 100 x ∧ shiftedGeomMean 100 x ≤ (∑ k, x k) / (Fintype.card κ : ℝ) :=
  ⟨shiftedGeomMean_nonneg (by norm_num) hx,
    shiftedGeomMean_le_arithMean 100 fun k ↦ add_nonneg (hx k) (by norm_num)⟩

end WorkingLimitsAndShiftedGeomMean

end Papers.arxiv_2312_07041
