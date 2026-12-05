module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Yatharth Dubey,
   "Branch-and-Bound versus Lift-and-Project Relaxations in Combinatorial Optimization",
   arXiv:2311.00185, https://arxiv.org/abs/2311.00185, DOI:
   https://doi.org/10.1007/s10107-025-02248-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Branch-and-Bound Relaxations and Balas Extended Formulations

This module formalizes variable-disjunction branch-and-bound relaxations in `[0, 1]^n`, Balas's
extended formulation for branch-and-bound hulls, and the complete-graph fractional stable-set
example from Cornuéjols and Dubey, *Branch-and-Bound versus Lift-and-Project Relaxations in
Combinatorial Optimization* (`arXiv:2311.00185`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_00185.unitCube`, `Papers.arxiv_2311_00185.zeroOnePoints`,
  `Papers.arxiv_2311_00185.cubePolytope`, `Papers.arxiv_2311_00185.IsExtendedFormulation`:
  `[0, 1]^n`, binary vectors `{0, 1}^n`, compact H-polytopes, and linear extended formulations.
- `Papers.arxiv_2311_00185.BBTree`, `Papers.arxiv_2311_00185.BBTree.IsSimple`,
  `Papers.arxiv_2311_00185.BBTree.atom`, `Papers.arxiv_2311_00185.BBTree.hull`,
  `Papers.arxiv_2311_00185.BBTree.Separates`:
  variable-disjunction trees (`|T| = 2 N - 1`, `h(T) ≤ |n|` on simple trees, deduplication),
  leaf atoms, branch-and-bound hulls `T(P)`, and separation.
- `Papers.arxiv_2311_00185.BBTree.exists_extendedFormulation_cubePolytope`,
  `Papers.arxiv_2311_00185.BBTree.exists_extendedFormulation_halfspace`:
  Balas's `O(|T|(n + 1))`-variable, `O(|T|(m + n + 1))` / `O(|T| m)`-constraint extended
  formulation for `T(P)`, valid unconditionally including when leaf atoms are empty.
- `Papers.arxiv_2311_00185.edgeStableSetPolytope`,
  `Papers.arxiv_2311_00185.completeGraphSpineTree`,
  `Papers.arxiv_2311_00185.exists_completeGraph_bb_extendedFormulation`:
  size-`(2 |V| + 1)` spine tree on `K_n` giving `T(P) = P_I` and an `O(n^2)`-variable,
  `O(n^3)`-constraint extended formulation on which `∑ v, x v ≤ 1` holds.

## Source correspondence

- Section 1 (setup and Example 1, branch-and-bound half): `unitCube`, `zeroOnePoints`,
  `cubePolytope`, `IsExtendedFormulation`, `edgeStableSetPolytope`, `completeGraphSpineTree`,
  `exists_completeGraph_bb_extendedFormulation`.
- Section 2.1, Definition 1: `BBTree`, `BBTree.size`,
  `BBTree.leafCount`, `BBTree.constraints`, `BBTree.zeroVars`, `BBTree.oneVars`,
  `BBTree.nodeHeight`, `BBTree.height`, `BBTree.IsSimple`, `BBTree.atom`, `BBTree.hull`,
  `BBTree.Separates`.
- Section 2.1, Theorem 1:
  `BBTree.exists_extendedFormulation_cubePolytope`,
  `BBTree.exists_extendedFormulation_halfspace`,
  `BBTree.exists_extendedFormulation_halfspace_le_mul`.

## Formalization Notes

None in Section 2.1. In Section 1, Example 1 writes `x_u + x_v ≤ 1` over `u, v ∈ V`; following
standard graph convention on simple graphs (matching Section 3.2), `edgeStableSetPolytope` indexes
over adjacent distinct vertices `u ≠ v` (`(⊤ : SimpleGraph V).Adj u v`) inside `unitCube V`. In
Definition 1, `h(T) ≤ n` holds for simple (no-repeat) trees (`BBTree.IsSimple`), to which every
tree reduces without changing `T(P)` or increasing height/leaves (`BBTree.exists_isSimple_hull_eq`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2311_00185

/-! ### Unit hypercube, binary points, H-polytopes, and extended formulations -/

/-- The unit hypercube `[0, 1]^n` in `n → ℝ`, defined as `Convex.piBox 0 1`. -/
def unitCube (n : Type*) : Set (n → ℝ) := Convex.piBox (0 : n → ℝ) 1

lemma unitCube_def (n : Type*) : unitCube n = Convex.piBox (0 : n → ℝ) 1 := rfl

/-- Membership in `unitCube n` means every coordinate lies in `[0, 1]`. -/
@[simp, grind =] lemma mem_unitCube_iff {n : Type*} {x : n → ℝ} :
    x ∈ unitCube n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by simp [unitCube]

lemma zero_mem_unitCube (n : Type*) : (0 : n → ℝ) ∈ unitCube n := by simp
lemma one_mem_unitCube (n : Type*) : (1 : n → ℝ) ∈ unitCube n := by simp
lemma unitCube_nonempty (n : Type*) : (unitCube n).Nonempty := ⟨0, zero_mem_unitCube n⟩

/-- `unitCube n` is convex. -/
lemma convex_unitCube (n : Type*) : Convex ℝ (unitCube n) := by
  rw [unitCube_def, Convex.piBox_eq_univ_pi]; exact convex_pi fun _ _ ↦ convex_Icc 0 1

/-- `unitCube n` is closed in the product topology on `n → ℝ`. -/
lemma isClosed_unitCube (n : Type*) : IsClosed (unitCube n) := by
  rw [unitCube_def, Convex.piBox_eq_univ_pi]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- For a finite index type `n`, `unitCube n` is a convex polytope. -/
lemma isPolytope_unitCube (n : Type*) [Finite n] : Convex.IsPolytope (unitCube n) :=
  Convex.isPolytope_piBox 0 1

/-- For a finite index type `n`, `unitCube n` is compact. -/
lemma isCompact_unitCube (n : Type*) [Finite n] : IsCompact (unitCube n) :=
  (isPolytope_unitCube n).isCompact

/-- The set `{0, 1}^n` of binary vectors in `n → ℝ`. -/
def zeroOnePoints (n : Type*) : Set (n → ℝ) := {x | ∀ i, x i = 0 ∨ x i = 1}

lemma zeroOnePoints_def (n : Type*) : zeroOnePoints n = {x | ∀ i, x i = 0 ∨ x i = 1} := rfl

/-- Membership in `zeroOnePoints n` means each coordinate is `0` or `1`. -/
@[simp, grind =] lemma mem_zeroOnePoints_iff {n : Type*} {x : n → ℝ} :
    x ∈ zeroOnePoints n ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

lemma zero_mem_zeroOnePoints (n : Type*) : (0 : n → ℝ) ∈ zeroOnePoints n :=
  fun _ ↦ Or.inl rfl
lemma one_mem_zeroOnePoints (n : Type*) : (1 : n → ℝ) ∈ zeroOnePoints n :=
  fun _ ↦ Or.inr rfl

/-- Every binary vector lies in `unitCube n`. -/
lemma zeroOnePoints_subset_unitCube (n : Type*) : zeroOnePoints n ⊆ unitCube n := by
  intro x hx; rw [mem_unitCube_iff]; intro i
  rcases hx i with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- Every binary vector is an integer lattice point in `intPoints n`. -/
lemma zeroOnePoints_subset_intPoints (n : Type*) : zeroOnePoints n ⊆ intPoints n := by
  intro x hx; rw [mem_intPoints_iff]; intro i
  rcases hx i with h0 | h1 <;> [exact ⟨0, by simp [h0]⟩; exact ⟨1, by simp [h1]⟩]

/-- Intersecting `unitCube n` with `intPoints n` yields `zeroOnePoints n`. -/
lemma unitCube_inter_intPoints_eq_zeroOnePoints (n : Type*) :
    unitCube n ∩ intPoints n = zeroOnePoints n := by
  ext x; refine ⟨fun ⟨hc, hi⟩ i ↦ ?_, fun hx ↦
    ⟨zeroOnePoints_subset_unitCube n hx, zeroOnePoints_subset_intPoints n hx⟩⟩
  obtain ⟨h0, h1⟩ := mem_unitCube_iff.mp hc i; obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hi i
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz.trans_ge h0
  have hz1 : z ≤ 1 := by exact_mod_cast hz.le.trans h1
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
    [exact Or.inl (by simpa using hz.symm); exact Or.inr (by simpa using hz.symm)]

/-- For any subset `P ⊆ unitCube n`, `integerHull P` equals the convex hull of `P ∩ {0, 1}^n`. -/
theorem integerHull_eq_convexHull_inter_zeroOnePoints {n : Type*} {P : Set (n → ℝ)}
    (hP : P ⊆ unitCube n) : integerHull P = convexHull ℝ (P ∩ zeroOnePoints n) := by
  rw [integerHull_def]; congr 1
  rw [← unitCube_inter_intPoints_eq_zeroOnePoints n, ← Set.inter_assoc,
    Set.inter_eq_self_of_subset_left hP]

/-- The extreme points of `unitCube n` are precisely `zeroOnePoints n`. -/
theorem extremePoints_unitCube (n : Type*) :
    (unitCube n).extremePoints ℝ = zeroOnePoints n := by
  simpa [unitCube_def, zeroOnePoints_def] using
    (Convex.extremePoints_piBox (l := (0 : n → ℝ)) (u := 1) fun _ ↦ zero_le_one)

/-- For a finite index type `n`, the convex hull of `zeroOnePoints n` is `unitCube n`. -/
theorem convexHull_zeroOnePoints (n : Type*) [Finite n] :
    convexHull ℝ (zeroOnePoints n) = unitCube n := by
  have := Fintype.ofFinite n
  rw [← extremePoints_unitCube n]; exact ((isPolytope_unitCube n).convexHull_extremePoints).symm

/-- For a finite index type `n`, the integer hull of `unitCube n` is `unitCube n`. -/
@[simp] lemma integerHull_unitCube (n : Type*) [Finite n] :
    integerHull (unitCube n) = unitCube n := by
  rw [integerHull_eq_convexHull_inter_zeroOnePoints Set.Subset.rfl,
    Set.inter_eq_self_of_subset_right (zeroOnePoints_subset_unitCube n), convexHull_zeroOnePoints]

/-- A cube-bounded H-polyhedron `{x ∈ [0, 1]^n | b ≤ A *ᵥ x}`. -/
def cubePolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x ∈ unitCube n | b ≤ A *ᵥ x}

lemma cubePolytope_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    cubePolytope A b = {x ∈ unitCube n | b ≤ A *ᵥ x} := rfl

@[simp, grind =] lemma mem_cubePolytope_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {x : n → ℝ} : x ∈ cubePolytope A b ↔ x ∈ unitCube n ∧ b ≤ A *ᵥ x := Iff.rfl

lemma cubePolytope_subset_unitCube {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    cubePolytope A b ⊆ unitCube n := fun _ hx ↦ hx.1

/-- Expressing `cubePolytope A b` as `unitCube n ∩ (-A).halfspacePolyhedron (-b)`. -/
lemma cubePolytope_eq_unitCube_inter_halfspacePolyhedron {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    cubePolytope A b = unitCube n ∩ (-A).halfspacePolyhedron (-b) := by
  ext x; simp [Pi.le_def, Matrix.neg_mulVec]

/-- `cubePolytope A b` is convex. -/
lemma convex_cubePolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (cubePolytope A b) :=
  cubePolytope_eq_unitCube_inter_halfspacePolyhedron A b ▸
    (convex_unitCube n).inter (Matrix.convex_halfspacePolyhedron (-A) (-b))

/-- `cubePolytope A b` is closed. -/
lemma isClosed_cubePolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (cubePolytope A b) :=
  cubePolytope_eq_unitCube_inter_halfspacePolyhedron A b ▸
    (isClosed_unitCube n).inter (Matrix.isClosed_halfspacePolyhedron (-A) (-b))

/-- `cubePolytope A b` is compact. -/
lemma isCompact_cubePolytope {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsCompact (cubePolytope A b) :=
  (isCompact_unitCube n).of_isClosed_subset (isClosed_cubePolytope A b)
    (cubePolytope_subset_unitCube A b)

/-- When `m` is finite, `cubePolytope A b` is a convex polytope (possibly empty). -/
theorem isPolytope_cubePolytope {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) : Convex.IsPolytope (cubePolytope A b) := by
  by_cases hne : (cubePolytope A b).Nonempty
  · refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      ⟨hne, isCompact_cubePolytope A b, ?_⟩).2
    have hcube : TauCeti.IsConvexPolyhedron (unitCube n) :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨unitCube_nonempty n, isPolytope_unitCube n⟩).isConvexPolyhedron
    let g : m → ((n → ℝ) →ᴬ[ℝ] ℝ) := fun i ↦
      { toFun := fun x ↦ b i - (A *ᵥ x) i, linear := -(LinearMap.proj i ∘ₗ A.mulVecLin)
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, Matrix.mulVec_add, Pi.add_apply, LinearMap.neg_apply,
            LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply, Matrix.mulVecLin_apply]
          ring
        cont := continuous_const.sub <|
          (show (fun x : n → ℝ ↦ (A *ᵥ x) i) =
            (∑ j : n, A i j • ContinuousLinearMap.proj j : (n → ℝ) →L[ℝ] ℝ) by
              ext x; simp [Matrix.mulVec, dotProduct]) ▸ ContinuousLinearMap.continuous _ }
    exact (show cubePolytope A b = unitCube n ∩ {x : n → ℝ | ∀ i, g i x ≤ 0} by
      ext x; simp [g, Pi.le_def]) ▸ hcube.inter (TauCeti.isConvexPolyhedron_setOf_forall g)
  · exact Set.not_nonempty_iff_eq_empty.mp hne ▸ Convex.isPolytope_empty

/-- The lifted polyhedron `{(x, y) ∈ (n → ℝ) × (p → ℝ) | b' ≤ A' *ᵥ x + B' *ᵥ y}` of an
extended formulation. -/
def extendedFormulationSet {r n p : Type*} [Fintype n] [Fintype p]
    (A' : Matrix r n ℝ) (B' : Matrix r p ℝ) (b' : r → ℝ) : Set ((n → ℝ) × (p → ℝ)) :=
  {xy | b' ≤ A' *ᵥ xy.1 + B' *ᵥ xy.2}

lemma extendedFormulationSet_def {r n p : Type*} [Fintype n] [Fintype p]
    (A' : Matrix r n ℝ) (B' : Matrix r p ℝ) (b' : r → ℝ) :
    extendedFormulationSet A' B' b' = {xy | b' ≤ A' *ᵥ xy.1 + B' *ᵥ xy.2} := rfl

@[simp, grind =] lemma mem_extendedFormulationSet_iff {r n p : Type*} [Fintype n] [Fintype p]
    {A' : Matrix r n ℝ} {B' : Matrix r p ℝ} {b' : r → ℝ} {xy : (n → ℝ) × (p → ℝ)} :
    xy ∈ extendedFormulationSet A' B' b' ↔ b' ≤ A' *ᵥ xy.1 + B' *ᵥ xy.2 := Iff.rfl

/-- `extendedFormulationSet A' B' b'` is convex. -/
lemma convex_extendedFormulationSet {r n p : Type*} [Fintype n] [Fintype p]
    (A' : Matrix r n ℝ) (B' : Matrix r p ℝ) (b' : r → ℝ) :
    Convex ℝ (extendedFormulationSet A' B' b') := by
  let L : ((n → ℝ) × (p → ℝ)) →ₗ[ℝ] (r → ℝ) :=
    A'.mulVecLin.comp (LinearMap.fst ℝ (n → ℝ) (p → ℝ)) +
      B'.mulVecLin.comp (LinearMap.snd ℝ (n → ℝ) (p → ℝ))
  have heq : extendedFormulationSet A' B' b' = L ⁻¹' Set.Ici b' := by ext xy; simp [L]
  exact heq ▸ (convex_Ici b').linear_preimage L

/-- Projection of `extendedFormulationSet A' B' b'` onto the original variable space `n → ℝ`. -/
def extendedFormulationProj {r n p : Type*} [Fintype n] [Fintype p]
    (A' : Matrix r n ℝ) (B' : Matrix r p ℝ) (b' : r → ℝ) : Set (n → ℝ) :=
  Prod.fst '' extendedFormulationSet A' B' b'

/-- `(A', B', b')` is a linear extended formulation of `Q ⊆ (n → ℝ)` if the `x`-projection of
`extendedFormulationSet A' B' b'` equals `Q`. -/
def IsExtendedFormulation {r n p : Type*} [Fintype n] [Fintype p]
    (A' : Matrix r n ℝ) (B' : Matrix r p ℝ) (b' : r → ℝ) (Q : Set (n → ℝ)) : Prop :=
  Prod.fst '' extendedFormulationSet A' B' b' = Q

lemma isExtendedFormulation_def {r n p : Type*} [Fintype n] [Fintype p]
    (A' : Matrix r n ℝ) (B' : Matrix r p ℝ) (b' : r → ℝ) (Q : Set (n → ℝ)) :
    IsExtendedFormulation A' B' b' Q = (Prod.fst '' extendedFormulationSet A' B' b' = Q) := rfl

@[simp, grind =] lemma isExtendedFormulation_iff {r n p : Type*} [Fintype n] [Fintype p]
    {A' : Matrix r n ℝ} {B' : Matrix r p ℝ} {b' : r → ℝ} {Q : Set (n → ℝ)} :
    IsExtendedFormulation A' B' b' Q ↔ ∀ x, (∃ y, b' ≤ A' *ᵥ x + B' *ᵥ y) ↔ x ∈ Q := by
  simp [IsExtendedFormulation, Set.ext_iff]

/-- Any set admitting a linear extended formulation is convex. -/
lemma IsExtendedFormulation.convex {r n p : Type*} [Fintype n] [Fintype p]
    {A' : Matrix r n ℝ} {B' : Matrix r p ℝ} {b' : r → ℝ} {Q : Set (n → ℝ)}
    (hEF : IsExtendedFormulation A' B' b' Q) : Convex ℝ Q :=
  hEF ▸ (convex_extendedFormulationSet A' B' b').linear_image (LinearMap.fst ℝ (n → ℝ) (p → ℝ))

/-- Validity of a linear inequality `c ⬝ᵥ x ≤ δ` over `Q` is equivalent to validity of
`c ⬝ᵥ xy.1 ≤ δ` over `extendedFormulationSet A' B' b'`. -/
theorem IsExtendedFormulation.forall_dotProduct_le_iff {r n p : Type*} [Fintype n] [Fintype p]
    {A' : Matrix r n ℝ} {B' : Matrix r p ℝ} {b' : r → ℝ} {Q : Set (n → ℝ)}
    (hEF : IsExtendedFormulation A' B' b' Q) (c : n → ℝ) (δ : ℝ) :
    (∀ x ∈ Q, c ⬝ᵥ x ≤ δ) ↔ ∀ xy ∈ extendedFormulationSet A' B' b', c ⬝ᵥ xy.1 ≤ δ := by
  rw [← hEF]; simp

/-! ### Variable-disjunction branch-and-bound trees -/

/-- A binary branch-and-bound tree over variable index type `n`. Each internal node branches on a
single variable `j : n`, sending `x j = 0` to `left` and `x j = 1` to `right`. -/
inductive BBTree (n : Type*) : Type _
  | leaf : BBTree n
  | branch (j : n) (left right : BBTree n) : BBTree n
  deriving DecidableEq, Repr

/-- Root-to-node direction addresses (`false` for `x_j = 0`, `true` for `x_j = 1`). -/
abbrev BBNode : Type := List Bool

namespace BBTree

/-- Preorder list of all valid root-to-node addresses in `T`. -/
def nodes {n : Type*} : BBTree n → List (List Bool)
  | .leaf => [[]]
  | .branch _ left right => [] :: (left.nodes.map (false :: ·) ++ right.nodes.map (true :: ·))

/-- Left-to-right list of all root-to-leaf addresses in `T`. -/
def leaves {n : Type*} : BBTree n → List (List Bool)
  | .leaf => [[]]
  | .branch _ left right => left.leaves.map (false :: ·) ++ right.leaves.map (true :: ·)

/-- Total number of nodes `|T|` of a branch-and-bound tree `T`. -/
def size {n : Type*} : BBTree n → ℕ
  | .leaf => 1
  | .branch _ left right => 1 + left.size + right.size

/-- Number of leaf nodes `|leaves(T)|` of a branch-and-bound tree `T`. -/
def leafCount {n : Type*} : BBTree n → ℕ
  | .leaf => 1
  | .branch _ left right => left.leafCount + right.leafCount

@[simp] lemma nodes_leaf {n : Type*} : (leaf : BBTree n).nodes = [[]] := rfl
@[simp] lemma nodes_branch {n : Type*} (j : n) (T₀ T₁ : BBTree n) :
    (branch j T₀ T₁).nodes = [] :: (T₀.nodes.map (false :: ·) ++ T₁.nodes.map (true :: ·)) := rfl
@[simp] lemma leaves_leaf {n : Type*} : (leaf : BBTree n).leaves = [[]] := rfl
@[simp] lemma leaves_branch {n : Type*} (j : n) (T₀ T₁ : BBTree n) :
    (branch j T₀ T₁).leaves = T₀.leaves.map (false :: ·) ++ T₁.leaves.map (true :: ·) := rfl
@[simp] lemma size_leaf {n : Type*} : (leaf : BBTree n).size = 1 := rfl
@[simp] lemma size_branch {n : Type*} (j : n) (T₀ T₁ : BBTree n) :
    (branch j T₀ T₁).size = 1 + T₀.size + T₁.size := rfl
@[simp] lemma leafCount_leaf {n : Type*} : (leaf : BBTree n).leafCount = 1 := rfl
@[simp] lemma leafCount_branch {n : Type*} (j : n) (T₀ T₁ : BBTree n) :
    (branch j T₀ T₁).leafCount = T₀.leafCount + T₁.leafCount := rfl
@[simp] lemma nil_mem_nodes {n : Type*} (T : BBTree n) : [] ∈ T.nodes := by cases T <;> simp

lemma cons_mem_nodes_branch {n : Type*} {j : n} {T₀ T₁ : BBTree n} {b : Bool}
    {v : List Bool} :
    b :: v ∈ (branch j T₀ T₁).nodes ↔ (if b then v ∈ T₁.nodes else v ∈ T₀.nodes) := by
  cases b <;> simp

lemma cons_mem_leaves_branch {n : Type*} {j : n} {T₀ T₁ : BBTree n} {b : Bool}
    {v : List Bool} :
    b :: v ∈ (branch j T₀ T₁).leaves ↔ (if b then v ∈ T₁.leaves else v ∈ T₀.leaves) := by
  cases b <;> simp

/-- Every leaf address of `T` is a node address of `T`. -/
lemma leaves_subset_nodes {n : Type*} (T : BBTree n) {v : List Bool} (hv : v ∈ T.leaves) :
    v ∈ T.nodes := by
  induction T generalizing v with
  | leaf => simpa using hv
  | branch _ _ _ ih₀ ih₁ =>
    simp only [leaves_branch, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [ih₀, ih₁, hw]

private lemma nodup_append_cons {L₀ L₁ : List (List Bool)} (h₀ : L₀.Nodup) (h₁ : L₁.Nodup) :
    (L₀.map (false :: ·) ++ L₁.map (true :: ·)).Nodup := by
  rw [List.nodup_append]
  refine ⟨h₀.map (fun _ _ h ↦ by simpa using h), h₁.map (fun _ _ h ↦ by simpa using h),
    fun _ hx₁ _ hy₂ hxy ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy₂
  exact Bool.false_ne_true (List.cons.inj hxy).1

/-- `T.nodes` has no duplicate addresses. -/
lemma nodes_nodup {n : Type*} (T : BBTree n) : T.nodes.Nodup := by
  induction T with
  | leaf => simp
  | branch _ _ _ ih₀ ih₁ =>
    rw [nodes_branch, List.nodup_cons]; exact ⟨by simp, nodup_append_cons ih₀ ih₁⟩

/-- `T.leaves` has no duplicate addresses. -/
lemma leaves_nodup {n : Type*} (T : BBTree n) : T.leaves.Nodup := by
  induction T with
  | leaf => simp
  | branch _ _ _ ih₀ ih₁ => exact nodup_append_cons ih₀ ih₁

/-- The length of `T.nodes` equals `T.size`. -/
@[simp] lemma length_nodes {n : Type*} (T : BBTree n) : T.nodes.length = T.size := by
  induction T with | leaf => rfl | branch _ _ _ ih₀ ih₁ => simp [ih₀, ih₁]; omega

/-- The length of `T.leaves` equals `T.leafCount`. -/
@[simp] lemma length_leaves {n : Type*} (T : BBTree n) : T.leaves.length = T.leafCount := by
  induction T with | leaf => rfl | branch _ _ _ ih₀ ih₁ => simp [ih₀, ih₁]

/-- Every branch-and-bound tree has at least one leaf. -/
lemma one_le_leafCount {n : Type*} (T : BBTree n) : 1 ≤ T.leafCount := by
  induction T with | leaf => simp | branch _ _ _ ih₀ _ => simp; omega

lemma leafCount_pos {n : Type*} (T : BBTree n) : 0 < T.leafCount := T.one_le_leafCount
lemma leaves_ne_nil {n : Type*} (T : BBTree n) : T.leaves ≠ [] :=
  fun h ↦ Nat.not_lt_zero _ ((h ▸ T.length_leaves) ▸ T.leafCount_pos)

/-- Every branch-and-bound tree has size at least `1`. -/
lemma one_le_size {n : Type*} (T : BBTree n) : 1 ≤ T.size := by
  cases T with | leaf => simp | branch _ _ _ => simp; omega

lemma size_pos {n : Type*} (T : BBTree n) : 0 < T.size := T.one_le_size
lemma nodes_ne_nil {n : Type*} (T : BBTree n) : T.nodes ≠ [] := List.ne_nil_of_mem T.nil_mem_nodes

/-- Binary-tree relation `|T| + 1 = 2 * |leaves(T)|`. -/
theorem size_add_one_eq_two_mul_leafCount {n : Type*} (T : BBTree n) :
    T.size + 1 = 2 * T.leafCount := by
  induction T with
  | leaf => rfl
  | branch _ _ _ ih₀ ih₁ => simp only [size_branch, leafCount_branch]; omega

/-- A binary branch-and-bound tree with `N` leaves has `2 * N - 1` total nodes. -/
theorem size_eq_two_mul_leafCount_sub_one {n : Type*} (T : BBTree n) :
    T.size = 2 * T.leafCount - 1 := by have h := T.size_add_one_eq_two_mul_leafCount; omega

/-- The number of leaves of `T` never exceeds its total node count `T.size`. -/
lemma leafCount_le_size {n : Type*} (T : BBTree n) : T.leafCount ≤ T.size := by
  have h := T.size_add_one_eq_two_mul_leafCount; have h1 := T.one_le_leafCount; omega

/-- Branching constraints `C_v` accumulated from the root along path `v` in `T`, recorded as pairs
`(j, false)` for `x_j = 0` and `(j, true)` for `x_j = 1`. -/
def constraints {n : Type*} : BBTree n → List Bool → List (n × Bool)
  | .leaf, _ => []
  | .branch _ _ _, [] => []
  | .branch j left _, false :: v => (j, false) :: left.constraints v
  | .branch j _ right, true :: v => (j, true) :: right.constraints v

@[simp] lemma constraints_leaf {n : Type*} (v : List Bool) :
    (leaf : BBTree n).constraints v = [] := rfl
@[simp] lemma constraints_nil {n : Type*} (T : BBTree n) :
    T.constraints [] = [] := by cases T <;> rfl
@[simp] lemma constraints_branch_false {n : Type*} (j : n) (T₀ T₁ : BBTree n) (v : List Bool) :
    (branch j T₀ T₁).constraints (false :: v) = (j, false) :: T₀.constraints v := rfl
@[simp] lemma constraints_branch_true {n : Type*} (j : n) (T₀ T₁ : BBTree n) (v : List Bool) :
    (branch j T₀ T₁).constraints (true :: v) = (j, true) :: T₁.constraints v := rfl

/-- The set `J_v^0` of variables fixed to `0` along path `v` in `T`. -/
def zeroVarSet {n : Type*} (T : BBTree n) (v : List Bool) : Set n :=
  {j | (j, false) ∈ T.constraints v}

/-- The set `J_v^1` of variables fixed to `1` along path `v` in `T`. -/
def oneVarSet {n : Type*} (T : BBTree n) (v : List Bool) : Set n :=
  {j | (j, true) ∈ T.constraints v}

@[simp, grind =] lemma mem_zeroVarSet_iff {n : Type*} {T : BBTree n} {v : List Bool} {j : n} :
    j ∈ T.zeroVarSet v ↔ (j, false) ∈ T.constraints v := Iff.rfl
@[simp, grind =] lemma mem_oneVarSet_iff {n : Type*} {T : BBTree n} {v : List Bool} {j : n} :
    j ∈ T.oneVarSet v ↔ (j, true) ∈ T.constraints v := Iff.rfl

/-- Finite set `J_v^0` of variables fixed to `0` along path `v` in `T`. -/
def zeroVars {n : Type*} [DecidableEq n] (T : BBTree n) (v : List Bool) : Finset n :=
  ((T.constraints v).filterMap (fun jb ↦ if jb.2 then none else some jb.1)).toFinset

/-- Finite set `J_v^1` of variables fixed to `1` along path `v` in `T`. -/
def oneVars {n : Type*} [DecidableEq n] (T : BBTree n) (v : List Bool) : Finset n :=
  ((T.constraints v).filterMap (fun jb ↦ if jb.2 then some jb.1 else none)).toFinset

@[simp, grind =] lemma mem_zeroVars_iff {n : Type*} [DecidableEq n] {T : BBTree n} {v : List Bool}
    {j : n} : j ∈ T.zeroVars v ↔ (j, false) ∈ T.constraints v := by
  simp only [zeroVars, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨⟨i, b⟩, hmem, h⟩ ↦ ?_, fun hmem ↦ ⟨(j, false), hmem, rfl⟩⟩
  cases b
  · cases h; exact hmem
  · simp at h

@[simp, grind =] lemma mem_oneVars_iff {n : Type*} [DecidableEq n] {T : BBTree n} {v : List Bool}
    {j : n} : j ∈ T.oneVars v ↔ (j, true) ∈ T.constraints v := by
  simp only [oneVars, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨⟨i, b⟩, hmem, h⟩ ↦ ?_, fun hmem ↦ ⟨(j, true), hmem, rfl⟩⟩
  cases b
  · simp at h
  · cases h; exact hmem

@[simp] lemma coe_zeroVars {n : Type*} [DecidableEq n] (T : BBTree n) (v : List Bool) :
    (T.zeroVars v : Set n) = T.zeroVarSet v := by ext j; simp
@[simp] lemma coe_oneVars {n : Type*} [DecidableEq n] (T : BBTree n) (v : List Bool) :
    (T.oneVars v : Set n) = T.oneVarSet v := by ext j; simp

/-- Auxiliary predicate asserting that `T` never branches on variables in `forbidden` and never
repeats a branching variable along any root-to-leaf path. -/
def IsSimpleWith {n : Type*} (forbidden : Set n) : BBTree n → Prop
  | .leaf => True
  | .branch j left right =>
      j ∉ forbidden ∧ left.IsSimpleWith (insert j forbidden) ∧
        right.IsSimpleWith (insert j forbidden)

/-- A branch-and-bound tree is simple if no variable `j : n` is branched on more than once along
any root-to-leaf path. -/
def IsSimple {n : Type*} (T : BBTree n) : Prop := T.IsSimpleWith ∅

@[simp] lemma isSimple_leaf {n : Type*} : (leaf : BBTree n).IsSimple := trivial

lemma isSimpleWith_mono {n : Type*} {S₁ S₂ : Set n} (h : S₁ ⊆ S₂) {T : BBTree n}
    (hT : T.IsSimpleWith S₂) : T.IsSimpleWith S₁ := by
  induction T generalizing S₁ S₂ with
  | leaf => trivial
  | branch _ _ _ ih₀ ih₁ =>
    exact ⟨fun hj₁ ↦ hT.1 (h hj₁), ih₀ (Set.insert_subset_insert h) hT.2.1,
      ih₁ (Set.insert_subset_insert h) hT.2.2⟩

private lemma not_mem_forbidden_of_mem_constraints {n : Type*} {forbidden : Set n} {T : BBTree n}
    (hT : T.IsSimpleWith forbidden) {v : List Bool} {jb : n × Bool}
    (hjb : jb ∈ T.constraints v) : jb.1 ∉ forbidden := by
  induction T generalizing forbidden v with
  | leaf => simp at hjb
  | branch j T₀ T₁ ih₀ ih₁ =>
    rcases hT with ⟨hj, h₀, h₁⟩
    rcases v with _ | ⟨b, w⟩
    · simp at hjb
    · cases b
      · rcases List.mem_cons.mp hjb with rfl | hm
        · exact hj
        · exact fun hf ↦ ih₀ h₀ hm (Set.mem_insert_of_mem j hf)
      · rcases List.mem_cons.mp hjb with rfl | hm
        · exact hj
        · exact fun hf ↦ ih₁ h₁ hm (Set.mem_insert_of_mem j hf)

private lemma nodup_constraints_fst_of_isSimpleWith {n : Type*} {forbidden : Set n} {T : BBTree n}
    (hT : T.IsSimpleWith forbidden) (v : List Bool) :
    ((T.constraints v).map Prod.fst).Nodup := by
  induction T generalizing forbidden v with
  | leaf => simp
  | branch j T₀ T₁ ih₀ ih₁ =>
    rcases hT with ⟨_, h₀, h₁⟩
    rcases v with _ | ⟨b, w⟩
    · simp
    · cases b <;> simp only [constraints_branch_false, constraints_branch_true,
        List.map_cons, List.nodup_cons, List.mem_map]
      · exact ⟨fun ⟨jb, hjb, hf⟩ ↦ not_mem_forbidden_of_mem_constraints h₀ hjb
          (hf ▸ Set.mem_insert j forbidden), ih₀ h₀ w⟩
      · exact ⟨fun ⟨jb, hjb, hf⟩ ↦ not_mem_forbidden_of_mem_constraints h₁ hjb
          (hf ▸ Set.mem_insert j forbidden), ih₁ h₁ w⟩

/-- In a simple branch-and-bound tree, the variables branched on along any path `v` are pairwise
distinct. -/
theorem IsSimple.nodup_constraints_fst {n : Type*} {T : BBTree n} (hT : T.IsSimple)
    (v : List Bool) : ((T.constraints v).map Prod.fst).Nodup :=
  nodup_constraints_fst_of_isSimpleWith hT v

private lemma not_both_bool_of_nodup_fst {n : Type*} {L : List (n × Bool)}
    (h : (L.map Prod.fst).Nodup) {j : n} (h0 : (j, false) ∈ L) (h1 : (j, true) ∈ L) : False := by
  induction L with
  | nil => simp at h0
  | cons p tl ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h0 with rfl | hm0 <;> rcases List.mem_cons.mp h1 with heq | hm1
    · exact Bool.false_ne_true (Prod.mk.inj heq).2.symm
    · exact h.1 (List.mem_map.mpr ⟨(j, true), hm1, rfl⟩)
    · subst heq; exact h.1 (List.mem_map.mpr ⟨(j, false), hm0, rfl⟩)
    · exact ih h.2 hm0 hm1

/-- In a simple tree, `zeroVarSet` and `oneVarSet` along any path are disjoint. -/
theorem IsSimple.disjoint_zeroVarSet_oneVarSet {n : Type*} {T : BBTree n} (hT : T.IsSimple)
    (v : List Bool) : Disjoint (T.zeroVarSet v) (T.oneVarSet v) :=
  Set.disjoint_left.mpr fun _ hj₀ hj₁ ↦
    not_both_bool_of_nodup_fst (hT.nodup_constraints_fst v) hj₀ hj₁

/-- In a simple tree, `zeroVars` and `oneVars` along any path are disjoint. -/
theorem IsSimple.disjoint_zeroVars_oneVars {n : Type*} [DecidableEq n] {T : BBTree n}
    (hT : T.IsSimple) (v : List Bool) : Disjoint (T.zeroVars v) (T.oneVars v) := by
  rw [← Finset.disjoint_coe, coe_zeroVars, coe_oneVars]; exact hT.disjoint_zeroVarSet_oneVarSet v

/-- Union of `zeroVars` and `oneVars` equals the set of variables occurring in `T.constraints v`. -/
lemma zeroVars_union_oneVars {n : Type*} [DecidableEq n] (T : BBTree n) (v : List Bool) :
    T.zeroVars v ∪ T.oneVars v = ((T.constraints v).map Prod.fst).toFinset := by
  ext j; simp only [Finset.mem_union, mem_zeroVars_iff, mem_oneVars_iff, List.mem_toFinset,
    List.mem_map]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨(j, false), h0, rfl⟩) (fun h1 ↦ ⟨(j, true), h1, rfl⟩),
    by rintro ⟨⟨i, b⟩, hm, rfl⟩; cases b <;> [exact Or.inl hm; exact Or.inr hm]⟩

/-- In a simple tree, `|J_v^0| + |J_v^1| = |C_v|`. -/
theorem IsSimple.card_zeroVars_add_card_oneVars {n : Type*} [DecidableEq n] {T : BBTree n}
    (hT : T.IsSimple) (v : List Bool) :
    (T.zeroVars v).card + (T.oneVars v).card = (T.constraints v).length := by
  rw [← Finset.card_union_of_disjoint (hT.disjoint_zeroVars_oneVars v), zeroVars_union_oneVars,
    List.toFinset_card_of_nodup (hT.nodup_constraints_fst v), List.length_map]

/-- Height `h(v) = |C_v|` of a node `v` in `T`, defined as the number of branching constraints
accumulated from the root to `v`. -/
def nodeHeight {n : Type*} (T : BBTree n) (v : List Bool) : ℕ := (T.constraints v).length

@[simp]
lemma nodeHeight_nil {n : Type*} (T : BBTree n) : T.nodeHeight [] = 0 := by simp [nodeHeight]

/-- For every valid node `v ∈ T.nodes`, `T.nodeHeight v` equals the path length `v.length`. -/
lemma nodeHeight_eq_length {n : Type*} {T : BBTree n} {v : List Bool} (hv : v ∈ T.nodes) :
    T.nodeHeight v = v.length := by
  induction T generalizing v with
  | leaf => simp only [nodes_leaf, List.mem_singleton] at hv; subst hv; rfl
  | branch _ T₀ T₁ ih₀ ih₁ =>
    rcases v with _ | ⟨b, w⟩
    · rfl
    · cases b
      · simp only [cons_mem_nodes_branch, Bool.false_eq_true, ↓reduceIte] at hv
        exact congrArg (· + 1) (ih₀ hv)
      · simp only [cons_mem_nodes_branch, ↓reduceIte] at hv
        exact congrArg (· + 1) (ih₁ hv)

/-- Height `h(T)` of a branch-and-bound tree `T`. -/
def height {n : Type*} : BBTree n → ℕ
  | .leaf => 0
  | .branch _ left right => 1 + max left.height right.height

@[simp] lemma height_leaf {n : Type*} : (leaf : BBTree n).height = 0 := rfl
@[simp] lemma height_branch {n : Type*} (j : n) (T₀ T₁ : BBTree n) :
    (branch j T₀ T₁).height = 1 + max T₀.height T₁.height := rfl

/-- Every path `v` satisfies `T.nodeHeight v ≤ T.height`. -/
lemma nodeHeight_le_height {n : Type*} (T : BBTree n) (v : List Bool) :
    T.nodeHeight v ≤ T.height := by
  induction T generalizing v with
  | leaf => simp [nodeHeight]
  | branch _ T₀ T₁ ih₀ ih₁ =>
    rcases v with _ | ⟨b, w⟩
    · simp
    · cases b
      · have h := ih₀ w; rw [nodeHeight] at h; simp [nodeHeight]; omega
      · have h := ih₁ w; rw [nodeHeight] at h; simp [nodeHeight]; omega

/-- Every tree `T` has a leaf `v ∈ T.leaves` attaining `T.nodeHeight v = T.height`. -/
lemma exists_leaf_nodeHeight_eq_height {n : Type*} (T : BBTree n) :
    ∃ v ∈ T.leaves, T.nodeHeight v = T.height := by
  induction T with
  | leaf => exact ⟨[], by simp, rfl⟩
  | branch _ T₀ T₁ ih₀ ih₁ =>
    obtain ⟨v₀, hv₀, hh₀⟩ := ih₀; obtain ⟨v₁, hv₁, hh₁⟩ := ih₁
    by_cases hle : T₁.height ≤ T₀.height
    · refine ⟨false :: v₀, by simp [hv₀], ?_⟩
      rw [nodeHeight] at hh₀ ⊢; simp [max_eq_left hle, hh₀]; omega
    · refine ⟨true :: v₁, by simp [hv₁], ?_⟩
      rw [nodeHeight] at hh₁ ⊢; simp [max_eq_right (Nat.le_of_not_ge hle), hh₁]; omega

private lemma foldr_max_le {L : List ℕ} {m : ℕ} (hle : ∀ x ∈ L, x ≤ m) : L.foldr max 0 ≤ m := by
  induction L with
  | nil => exact Nat.zero_le m
  | cons a tl ih =>
    exact max_le (hle a List.mem_cons_self) (ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx))

private lemma le_foldr_max_of_mem {L : List ℕ} {m : ℕ} (hm : m ∈ L) : m ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hm
  | cons a tl ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- `T.height` equals `max_{v ∈ T} h(v)` over all nodes of `T`. -/
theorem height_eq_sup_nodes {n : Type*} (T : BBTree n) :
    T.height = (T.nodes.map T.nodeHeight).foldr max 0 := by
  obtain ⟨v, hv, hvh⟩ := T.exists_leaf_nodeHeight_eq_height
  refine le_antisymm (le_foldr_max_of_mem (List.mem_map.mpr ⟨v, T.leaves_subset_nodes hv, hvh⟩))
    (foldr_max_le fun x hx ↦ ?_)
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx; exact T.nodeHeight_le_height w

/-- `T.height` equals `max_{v ∈ leaves(T)} h(v)` over all leaves of `T`. -/
theorem height_eq_sup_leaves {n : Type*} (T : BBTree n) :
    T.height = (T.leaves.map T.nodeHeight).foldr max 0 := by
  obtain ⟨v, hv, hvh⟩ := T.exists_leaf_nodeHeight_eq_height
  refine le_antisymm (le_foldr_max_of_mem (List.mem_map.mpr ⟨v, hv, hvh⟩))
    (foldr_max_le fun x hx ↦ ?_)
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx; exact T.nodeHeight_le_height w

/-- A binary tree of height `h(T)` has at most `2 ^ h(T)` leaves. -/
theorem leafCount_le_two_pow_height {n : Type*} (T : BBTree n) :
    T.leafCount ≤ 2 ^ T.height := by
  induction T with
  | leaf => simp
  | branch _ T₀ T₁ ih₀ ih₁ =>
    have h₀ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left T₀.height T₁.height)
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right T₀.height T₁.height)
    have hpow : 2 ^ (1 + max T₀.height T₁.height) = 2 * 2 ^ max T₀.height T₁.height := by
      rw [Nat.add_comm 1, Nat.pow_succ]; omega
    simp only [leafCount_branch, height_branch]; omega

/-- Any simple branch-and-bound tree over a finite variable set `n` has height at most `|n|`. -/
theorem IsSimple.height_le_card {n : Type*} [Fintype n] {T : BBTree n} (hT : T.IsSimple) :
    T.height ≤ Fintype.card n := by
  classical
  obtain ⟨v, _, hvh⟩ := T.exists_leaf_nodeHeight_eq_height
  rw [← hvh, nodeHeight, ← hT.card_zeroVars_add_card_oneVars v,
    ← Finset.card_union_of_disjoint (hT.disjoint_zeroVars_oneVars v)]
  exact Finset.card_le_univ _

/-! ### Leaf atoms, branch-and-bound hulls, exactness, and deduplication -/

/-- The coordinate subspace `{x : n → ℝ | C_v}` satisfying all branching constraints at `v`. -/
def constraintRegion {n : Type*} (T : BBTree n) (v : List Bool) : Set (n → ℝ) :=
  {x | ∀ jb ∈ T.constraints v, x jb.1 = if jb.2 then 1 else 0}

@[simp, grind =] lemma mem_constraintRegion_iff {n : Type*} {T : BBTree n} {v : List Bool}
    {x : n → ℝ} :
    x ∈ T.constraintRegion v ↔ ∀ jb ∈ T.constraints v, x jb.1 = if jb.2 then 1 else 0 := Iff.rfl

@[simp] lemma constraintRegion_leaf {n : Type*} (v : List Bool) :
    (leaf : BBTree n).constraintRegion v = Set.univ := by ext x; simp
@[simp] lemma constraintRegion_nil {n : Type*} (T : BBTree n) :
    T.constraintRegion [] = Set.univ := by ext x; simp
@[simp] lemma constraintRegion_branch_false {n : Type*} (j : n) (T₀ T₁ : BBTree n) (v : List Bool) :
    (branch j T₀ T₁).constraintRegion (false :: v) = {x | x j = 0} ∩ T₀.constraintRegion v := by
  ext x; simp
@[simp] lemma constraintRegion_branch_true {n : Type*} (j : n) (T₀ T₁ : BBTree n) (v : List Bool) :
    (branch j T₀ T₁).constraintRegion (true :: v) = {x | x j = 1} ∩ T₁.constraintRegion v := by
  ext x; simp

/-- The atom `P_v = P ∩ {x : C_v}` at node `v` of `T`. -/
def atom {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) (v : List Bool) : Set (n → ℝ) :=
  P ∩ T.constraintRegion v

lemma atom_def {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) (v : List Bool) :
    T.atom P v = P ∩ T.constraintRegion v := rfl
@[simp, grind =] lemma mem_atom_iff {n : Type*} {T : BBTree n} {P : Set (n → ℝ)} {v : List Bool}
    {x : n → ℝ} : x ∈ T.atom P v ↔ x ∈ P ∧ x ∈ T.constraintRegion v := Iff.rfl
@[simp] lemma atom_leaf {n : Type*} (P : Set (n → ℝ)) (v : List Bool) :
    (leaf : BBTree n).atom P v = P := by simp [atom]
@[simp] lemma atom_nil {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) :
    T.atom P [] = P := by simp [atom]
@[simp] lemma atom_empty {n : Type*} (T : BBTree n) (v : List Bool) :
    T.atom ∅ v = ∅ := by simp [atom]

@[simp] lemma atom_branch_false {n : Type*} (j : n) (T₀ T₁ : BBTree n) (P : Set (n → ℝ))
    (v : List Bool) :
    (branch j T₀ T₁).atom P (false :: v) = T₀.atom (P ∩ {x | x j = 0}) v := by
  ext x; simp [atom, and_assoc]
@[simp] lemma atom_branch_true {n : Type*} (j : n) (T₀ T₁ : BBTree n) (P : Set (n → ℝ))
    (v : List Bool) :
    (branch j T₀ T₁).atom P (true :: v) = T₁.atom (P ∩ {x | x j = 1}) v := by
  ext x; simp [atom, and_assoc]

lemma atom_subset {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) (v : List Bool) :
    T.atom P v ⊆ P := Set.inter_subset_left
lemma atom_mono {n : Type*} (T : BBTree n) {P Q : Set (n → ℝ)} (h : P ⊆ Q) (v : List Bool) :
    T.atom P v ⊆ T.atom Q v := Set.inter_subset_inter_left _ h

/-- The branch-and-bound relaxation `T(P) = conv(⋃_{v ∈ leaves(T)} P_v)` obtained by taking the
convex hull of all leaf atoms of `T`. -/
def hull {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) : Set (n → ℝ) :=
  convexHull ℝ (⋃ v ∈ T.leaves, T.atom P v)

lemma hull_def {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) :
    T.hull P = convexHull ℝ (⋃ v ∈ T.leaves, T.atom P v) := rfl
@[simp] lemma hull_empty {n : Type*} (T : BBTree n) : T.hull (∅ : Set (n → ℝ)) = ∅ := by simp [hull]
@[simp] lemma hull_leaf {n : Type*} (P : Set (n → ℝ)) :
    (leaf : BBTree n).hull P = convexHull ℝ P := by simp [hull]
lemma hull_leaf_of_convex {n : Type*} {P : Set (n → ℝ)} (hP : Convex ℝ P) :
    (leaf : BBTree n).hull P = P := by rw [hull_leaf, hP.convexHull_eq]

private lemma convexHull_union_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (s t : Set E) :
    convexHull ℝ (convexHull ℝ s ∪ convexHull ℝ t) = convexHull ℝ (s ∪ t) :=
  Set.Subset.antisymm
    (convexHull_min (Set.union_subset (convexHull_mono Set.subset_union_left)
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ (s ∪ t)))
    (convexHull_mono (Set.union_subset_union (subset_convexHull ℝ s) (subset_convexHull ℝ t)))

/-- Recursive branching formula for `BBTree.hull` at an internal node `branch j T₀ T₁`. -/
theorem hull_branch {n : Type*} (j : n) (T₀ T₁ : BBTree n) (P : Set (n → ℝ)) :
    (branch j T₀ T₁).hull P =
      convexHull ℝ (T₀.hull (P ∩ {x | x j = 0}) ∪ T₁.hull (P ∩ {x | x j = 1})) := by
  rw [hull_def, hull_def, hull_def, convexHull_union_convexHull]; congr 1; ext x
  simp only [leaves_branch, List.mem_append, List.mem_map, Set.mem_iUnion, Set.mem_union]
  exact ⟨by rintro ⟨v, (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩), hx⟩
            · exact Or.inl ⟨w, hw, by simpa using hx⟩
            · exact Or.inr ⟨w, hw, by simpa using hx⟩,
         by rintro (⟨w, hw, hx⟩ | ⟨w, hw, hx⟩)
            · exact ⟨false :: w, Or.inl ⟨w, hw, rfl⟩, by simpa using hx⟩
            · exact ⟨true :: w, Or.inr ⟨w, hw, rfl⟩, by simpa using hx⟩⟩

/-- `T.hull P` is always convex. -/
lemma convex_hull {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) : Convex ℝ (T.hull P) :=
  convex_convexHull ℝ _

/-- `BBTree.hull` is monotone in `P`. -/
lemma hull_mono {n : Type*} (T : BBTree n) {P Q : Set (n → ℝ)} (h : P ⊆ Q) :
    T.hull P ⊆ T.hull Q := convexHull_mono (Set.iUnion₂_mono fun v _ ↦ T.atom_mono h v)

/-- `T.hull P` is contained in `convexHull ℝ P`. -/
lemma hull_subset_convexHull {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) :
    T.hull P ⊆ convexHull ℝ P := convexHull_mono (Set.iUnion₂_subset fun v _ ↦ T.atom_subset P v)

/-- When `P` is convex, `T.hull P ⊆ P`. -/
lemma hull_subset {n : Type*} (T : BBTree n) {P : Set (n → ℝ)} (hP : Convex ℝ P) :
    T.hull P ⊆ P := (T.hull_subset_convexHull P).trans hP.convexHull_eq.subset

/-- Unique leaf address of `T` visited by a binary vector `x : n → ℝ`. -/
noncomputable def leafOfPoint {n : Type*} : BBTree n → (n → ℝ) → List Bool
  | .leaf, _ => []
  | .branch j left right, x =>
      if x j = 0 then false :: left.leafOfPoint x else true :: right.leafOfPoint x

lemma leafOfPoint_mem_leaves {n : Type*} (T : BBTree n) (x : n → ℝ) :
    T.leafOfPoint x ∈ T.leaves := by
  induction T with
  | leaf => simp [leafOfPoint]
  | branch _ _ _ ih₀ ih₁ => simp only [leafOfPoint]; split_ifs <;> simp [ih₀, ih₁]

lemma mem_constraintRegion_leafOfPoint {n : Type*} (T : BBTree n) {x : n → ℝ}
    (hx : x ∈ zeroOnePoints n) : x ∈ T.constraintRegion (T.leafOfPoint x) := by
  induction T with
  | leaf => simp
  | branch j _ _ ih₀ ih₁ =>
    simp only [leafOfPoint]; rcases hx j with hj0 | hj1 <;> [simp [hj0, ih₀]; simp [hj1, ih₁]]

/-- Every binary vector `x ∈ zeroOnePoints n` satisfies the branching constraints of a unique leaf
of `T`. -/
theorem existsUnique_leaf_mem_constraintRegion {n : Type*} (T : BBTree n) {x : n → ℝ}
    (hx : x ∈ zeroOnePoints n) : ∃! v, v ∈ T.leaves ∧ x ∈ T.constraintRegion v := by
  refine ⟨T.leafOfPoint x, ⟨T.leafOfPoint_mem_leaves x, T.mem_constraintRegion_leafOfPoint hx⟩, ?_⟩
  intro v ⟨hv, hxv⟩
  induction T generalizing v with
  | leaf => simpa [leafOfPoint] using hv
  | branch j T₀ T₁ ih₀ ih₁ =>
    simp only [leaves_branch, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · simp only [constraintRegion_branch_false, Set.mem_inter_iff, Set.mem_ofPred_eq] at hxv
      simp [leafOfPoint, hxv.1, ih₀ w hw hxv.2]
    · simp only [constraintRegion_branch_true, Set.mem_inter_iff, Set.mem_ofPred_eq] at hxv
      simp [leafOfPoint, hxv.1, ih₁ w hw hxv.2]

/-- Every binary solution in `P ∩ zeroOnePoints n` belongs to the union of leaf atoms of `T`. -/
theorem inter_zeroOnePoints_subset_iUnion_leaves {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) :
    P ∩ zeroOnePoints n ⊆ ⋃ v ∈ T.leaves, T.atom P v := fun x ⟨hxP, hx01⟩ ↦
  Set.mem_iUnion₂.mpr ⟨T.leafOfPoint x, T.leafOfPoint_mem_leaves x,
    ⟨hxP, T.mem_constraintRegion_leafOfPoint hx01⟩⟩

/-- For any `P ⊆ unitCube n`, the integer hull `P_I` is contained in `T.hull P`. -/
theorem integerHull_subset_hull {n : Type*} (T : BBTree n) {P : Set (n → ℝ)}
    (hP : P ⊆ unitCube n) : integerHull P ⊆ T.hull P := by
  rw [integerHull_eq_convexHull_inter_zeroOnePoints hP, hull_def]
  exact convexHull_mono (T.inter_zeroOnePoints_subset_iUnion_leaves P)

private lemma convex_sdiff_singleton_of_mem_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {z : E} (hz : z ∈ C.extremePoints ℝ) : Convex ℝ (C \ {z}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hC hx.1 hy.1 ha hb hab, fun heq ↦ ?_⟩
  rw [Set.mem_singleton_iff] at heq
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab
    simp only [zero_smul, one_smul, zero_add] at heq; exact hy.2 heq
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simp only [one_smul, zero_smul, add_zero] at heq
      exact hx.2 heq
    · exact hx.2 (Set.mem_singleton_iff.mpr (hz.2 hx.1 hy.1 ⟨a, b, ha_pos, hb_pos, hab, heq⟩))

/-- When `P ⊆ unitCube n`, the binary points of `T.hull P` coincide with the binary points of `P`.
-/
theorem hull_inter_zeroOnePoints {n : Type*} (T : BBTree n) {P : Set (n → ℝ)}
    (hP : P ⊆ unitCube n) : T.hull P ∩ zeroOnePoints n = P ∩ zeroOnePoints n := by
  refine Set.Subset.antisymm ?_ fun x hx ↦
    ⟨subset_convexHull ℝ _ (T.inter_zeroOnePoints_subset_iUnion_leaves P hx), hx.2⟩
  rintro z ⟨hzH, hz01⟩; refine ⟨?_, hz01⟩; by_contra hzP
  have hzext : z ∈ (unitCube n).extremePoints ℝ := (extremePoints_unitCube n).symm ▸ hz01
  have hsub : (⋃ v ∈ T.leaves, T.atom P v) ⊆ unitCube n \ {z} := fun y hy ↦ by
    have hyP : y ∈ P := (Set.iUnion₂_subset fun v _ ↦ T.atom_subset P v) hy
    exact ⟨hP hyP, fun hyz ↦ hzP (Set.mem_singleton_iff.mp hyz ▸ hyP)⟩
  exact (convexHull_min hsub
    (convex_sdiff_singleton_of_mem_extremePoints (convex_unitCube n) hzext) hzH).2 rfl

/-- Leafwise criterion for exactness `T(P) = P_I`: if `P ⊆ unitCube n` and every leaf atom
`P_v` is contained in `integerHull P`, then `T.hull P = integerHull P`. -/
theorem hull_eq_integerHull_of_leaves {n : Type*} (T : BBTree n) {P : Set (n → ℝ)}
    (hP : P ⊆ unitCube n) (hleaves : ∀ v ∈ T.leaves, T.atom P v ⊆ integerHull P) :
    T.hull P = integerHull P :=
  Set.Subset.antisymm (convexHull_min (Set.iUnion₂_subset hleaves) (convex_integerHull P))
    (T.integerHull_subset_hull hP)

/-- If a leaf atom `T.atom P v` is either empty or a singleton `{z}` with `z ∈ zeroOnePoints n`,
then `T.atom P v ⊆ integerHull P`. -/
lemma atom_subset_integerHull_of_subsingleton_zeroOne {n : Type*} (T : BBTree n)
    {P : Set (n → ℝ)} {v : List Bool}
    (hv : T.atom P v = ∅ ∨ ∃ z ∈ zeroOnePoints n, T.atom P v = {z}) :
    T.atom P v ⊆ integerHull P := by
  rcases hv with hemp | ⟨z, hz01, hsing⟩
  · rw [hemp]; exact Set.empty_subset _
  · intro x hx
    have hxz : x = z := by simpa [hsing] using hx
    subst hxz
    exact inter_intPoints_subset_integerHull P ⟨hx.1, zeroOnePoints_subset_intPoints n hz01⟩

private lemma convexHull_inter_coord_eq {n : Type*} {G : Set (n → ℝ)} (hG : G ⊆ unitCube n)
    (j : n) (b : Bool) :
    convexHull ℝ G ∩ {x : n → ℝ | x j = if b then 1 else 0} =
      convexHull ℝ (G ∩ {x : n → ℝ | x j = if b then 1 else 0}) := by
  let H : Set (n → ℝ) := {x | x j = if b then 1 else 0}
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_min Set.inter_subset_right ((convex_singleton _).linear_preimage
      (LinearMap.proj j))))
  let K : Set (n → ℝ) := convexHull ℝ (G ∩ H)
  let U : Set (n → ℝ) := {x ∈ unitCube n | if b then x j < 1 else 0 < x j}
  have hKU : K ∪ U ⊆ unitCube n :=
    Set.union_subset (convexHull_min (Set.inter_subset_left.trans hG) (convex_unitCube n))
      fun _ hx ↦ hx.1
  have hstep {u v : n → ℝ} (hu : u ∈ unitCube n) (hv : v ∈ U) {t₀ t₁ : ℝ}
      (ht₀ : 0 ≤ t₀) (ht₁ : 0 < t₁) (ht : t₀ + t₁ = 1) : t₀ • u + t₁ • v ∈ U := by
    refine ⟨(convex_unitCube n) hu hv.1 ht₀ ht₁.le ht, ?_⟩
    have huc := mem_unitCube_iff.mp hu j; have hvj : if b then v j < 1 else 0 < v j := hv.2
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hvj ⊢ <;> nlinarith [huc.1, huc.2]
  have hconv : Convex ℝ (K ∪ U) := fun x hx y hy t₀ t₁ ht₀ ht₁ ht ↦ by
    rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · rw [zero_add] at ht; subst ht; simpa
    · rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
      · rw [add_zero] at ht; subst ht; simpa
      · rcases hx with hxK | hxU
        · rcases hy with hyK | hyU
          · exact Or.inl ((convex_convexHull ℝ _) hxK hyK ht₀ ht₁ ht)
          · exact Or.inr (hstep (hKU (Or.inl hxK)) hyU ht₀ ht₁_pos ht)
        · rw [add_comm (t₀ • x)]
          exact Or.inr (hstep (hKU hy) hxU ht₁ ht₀_pos (by linarith))
  have hG_sub : G ⊆ K ∪ U := fun g hg ↦ by
    obtain ⟨hg0, hg1⟩ := mem_unitCube_iff.mp (hG hg) j
    cases b
    · rcases eq_or_lt_of_le hg0 with h0 | hpos
      · exact Or.inl (subset_convexHull ℝ _ ⟨hg, by simp [H, h0.symm]⟩)
      · exact Or.inr ⟨hG hg, by simp [hpos]⟩
    · rcases eq_or_lt_of_le hg1 with h1 | hlt
      · exact Or.inl (subset_convexHull ℝ _ ⟨hg, by simp [H, h1]⟩)
      · exact Or.inr ⟨hG hg, by simp [hlt]⟩
  rintro x ⟨hxG, hxH⟩
  refine (convexHull_min hG_sub hconv hxG).resolve_right fun hxU ↦ ?_
  have hxHj : x j = if b then 1 else 0 := hxH
  have hxUj : if b then x j < 1 else 0 < x j := hxU.2
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxHj hxUj <;> linarith

/-- Intersecting `convexHull ℝ G` (`G ⊆ unitCube n`) with the branching constraints at any node `v`
commutes with `convexHull ℝ`. -/
theorem atom_convexHull_eq {n : Type*} (T : BBTree n) {G : Set (n → ℝ)} (hG : G ⊆ unitCube n)
    (v : List Bool) :
    T.atom (convexHull ℝ G) v = convexHull ℝ (G ∩ T.constraintRegion v) := by
  suffices hL : ∀ (L : List (n × Bool)) {G' : Set (n → ℝ)}, G' ⊆ unitCube n →
      convexHull ℝ G' ∩ {x : n → ℝ | ∀ jb ∈ L, x jb.1 = if jb.2 then 1 else 0} =
        convexHull ℝ (G' ∩ {x : n → ℝ | ∀ jb ∈ L, x jb.1 = if jb.2 then 1 else 0}) from
    hL (T.constraints v) hG
  intro L; induction L with
  | nil => intro G' _; simp
  | cons jb tl ih =>
    intro G' hG'
    have heq : {x : n → ℝ | ∀ p ∈ jb :: tl, x p.1 = if p.2 then 1 else 0} =
        {x : n → ℝ | x jb.1 = if jb.2 then 1 else 0} ∩
          {x : n → ℝ | ∀ p ∈ tl, x p.1 = if p.2 then 1 else 0} := by ext x; simp
    rw [heq, ← Set.inter_assoc, convexHull_inter_coord_eq hG' jb.1 jb.2,
      ih (Set.inter_subset_left.trans hG'), Set.inter_assoc]

private noncomputable def simplifyAux {n : Type*} (assigned : n → Option Bool) :
    BBTree n → BBTree n
  | .leaf => .leaf
  | .branch j left right =>
      let _ := Classical.propDecidable
      match assigned j with
      | some false => simplifyAux assigned left
      | some true => simplifyAux assigned right
      | none =>
          .branch j (simplifyAux (Function.update assigned j (some false)) left)
            (simplifyAux (Function.update assigned j (some true)) right)

private lemma simplifyAux_isSimpleWith {n : Type*} (assigned : n → Option Bool) (T : BBTree n) :
    (simplifyAux assigned T).IsSimpleWith {i | (assigned i).isSome} := by
  classical
  induction T generalizing assigned with
  | leaf => simp [simplifyAux, IsSimpleWith]
  | branch j T₀ T₁ ih₀ ih₁ =>
    simp only [simplifyAux]
    cases hj : assigned j with
    | none =>
      refine ⟨by simp [hj],
        isSimpleWith_mono ?_ (ih₀ (Function.update assigned j (some false))),
        isSimpleWith_mono ?_ (ih₁ (Function.update assigned j (some true)))⟩
      all_goals
        intro i hi; by_cases hij : i = j
        · simp [Function.update, hij]
        · rcases Set.mem_insert_iff.mp hi with rfl | hmem
          · exact (hij rfl).elim
          · simpa [Function.update, hij] using hmem
    | some b => cases b <;> [exact ih₀ assigned; exact ih₁ assigned]

private lemma simplifyAux_height_le {n : Type*} (assigned : n → Option Bool) (T : BBTree n) :
    (simplifyAux assigned T).height ≤ T.height := by
  classical
  induction T generalizing assigned with
  | leaf => simp [simplifyAux]
  | branch j T₀ T₁ ih₀ ih₁ =>
    simp only [simplifyAux]
    cases hj : assigned j with
    | none =>
      have h₀ := ih₀ (Function.update assigned j (some false))
      have h₁ := ih₁ (Function.update assigned j (some true))
      simp only [height_branch]; omega
    | some b =>
      cases b <;> [exact (ih₀ assigned).trans (by simp; omega);
        exact (ih₁ assigned).trans (by simp; omega)]

private lemma simplifyAux_leafCount_le {n : Type*} (assigned : n → Option Bool) (T : BBTree n) :
    (simplifyAux assigned T).leafCount ≤ T.leafCount := by
  classical
  induction T generalizing assigned with
  | leaf => simp [simplifyAux]
  | branch j T₀ T₁ ih₀ ih₁ =>
    simp only [simplifyAux]
    cases hj : assigned j with
    | none => simp only [leafCount_branch]; exact add_le_add (ih₀ _) (ih₁ _)
    | some b =>
      cases b <;> [exact (ih₀ assigned).trans (Nat.le_add_right _ _);
        exact (ih₁ assigned).trans (Nat.le_add_left _ _)]

private lemma simplifyAux_hull_eq {n : Type*} (assigned : n → Option Bool) (T : BBTree n)
    (P : Set (n → ℝ)) (hP : ∀ i b, assigned i = some b → ∀ x ∈ P, x i = if b then 1 else 0) :
    (simplifyAux assigned T).hull P = T.hull P := by
  classical
  induction T generalizing assigned P with
  | leaf => simp [simplifyAux]
  | branch j T₀ T₁ ih₀ ih₁ =>
    simp only [simplifyAux]
    cases hj : assigned j with
    | none =>
      rw [hull_branch, hull_branch, ih₀ (Function.update assigned j (some false))
        (P ∩ {x | x j = 0}), ih₁ (Function.update assigned j (some true)) (P ∩ {x | x j = 1})]
      all_goals
        intro i b hib x hx; by_cases hij : i = j
        · subst hij; simp only [Function.update_self, Option.some.injEq] at hib
          subst hib; simpa using hx.2
        · rw [Function.update_of_ne hij] at hib; exact hP i b hib x hx.1
    | some b =>
      cases b
      · have hP0 : P ∩ {x | x j = 0} = P :=
          Set.inter_eq_self_of_subset_left fun x hx ↦ by simpa using hP j false hj x hx
        have hP1 : P ∩ {x | x j = 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hx1⟩ ↦ by
          have := hP j false hj x hx; simp_all
        rw [ih₀ assigned P hP, hull_branch, hP0, hP1, hull_empty, Set.union_empty,
          (T₀.convex_hull P).convexHull_eq]
      · have hP0 : P ∩ {x | x j = 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hx0⟩ ↦ by
          have := hP j true hj x hx; simp_all
        have hP1 : P ∩ {x | x j = 1} = P :=
          Set.inter_eq_self_of_subset_left fun x hx ↦ by simpa using hP j true hj x hx
        rw [ih₁ assigned P hP, hull_branch, hP0, hP1, hull_empty, Set.empty_union,
          (T₁.convex_hull P).convexHull_eq]

/-- Every branch-and-bound tree `T` can be pruned to a simple (no-repeat) tree `T'` with no larger
height, no larger leaf count, and identical hull `T'(P) = T(P)` for every `P`. -/
theorem exists_isSimple_hull_eq {n : Type*} (T : BBTree n) :
    ∃ T' : BBTree n, T'.IsSimple ∧ T'.height ≤ T.height ∧ T'.leafCount ≤ T.leafCount ∧
      ∀ P : Set (n → ℝ), T'.hull P = T.hull P := by
  refine ⟨simplifyAux (fun _ ↦ none) T, ?_, simplifyAux_height_le _ T,
    simplifyAux_leafCount_le _ T, fun P ↦ simplifyAux_hull_eq _ T P (by simp)⟩
  have h := simplifyAux_isSimpleWith (fun _ : n ↦ none) T
  have hempty : {i : n | ((fun _ : n ↦ (none : Option Bool)) i).isSome} = ∅ := by ext; simp
  simpa [IsSimple, hempty] using h

/-- A branch-and-bound tree `T` separates `x` with respect to `P` if `x ∉ T.hull P`. -/
def Separates {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) (x : n → ℝ) : Prop := x ∉ T.hull P

lemma separates_def {n : Type*} (T : BBTree n) (P : Set (n → ℝ)) (x : n → ℝ) :
    T.Separates P x = (x ∉ T.hull P) := rfl
@[simp, grind =] lemma separates_iff {n : Type*} {T : BBTree n} {P : Set (n → ℝ)} {x : n → ℝ} :
    T.Separates P x ↔ x ∉ T.hull P := Iff.rfl

/-! ### Balas extended formulation for branch-and-bound hulls -/

private lemma isExtendedFormulation_reindex {R P_aux n : Type*} [Fintype R] [Fintype P_aux]
    [Fintype n] {r p : ℕ} (hr : Fintype.card R = r) (hp : Fintype.card P_aux = p)
    {A₀ : Matrix R n ℝ} {B₀ : Matrix R P_aux ℝ} {b₀ : R → ℝ} {Q : Set (n → ℝ)}
    (hEF : IsExtendedFormulation A₀ B₀ b₀ Q) :
    ∃ (A' : Matrix (Fin r) n ℝ) (B' : Matrix (Fin r) (Fin p) ℝ) (b' : Fin r → ℝ),
      IsExtendedFormulation A' B' b' Q := by
  let er : R ≃ Fin r := (Fintype.equivFin R).trans (finCongr hr)
  let ep : P_aux ≃ Fin p := (Fintype.equivFin P_aux).trans (finCongr hp)
  refine ⟨Matrix.of fun i j ↦ A₀ (er.symm i) j, Matrix.of fun i q ↦ B₀ (er.symm i) (ep.symm q),
    b₀ ∘ er.symm, ?_⟩
  rw [isExtendedFormulation_iff] at hEF ⊢; intro x; rw [← hEF x]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ ep, fun i ↦ ?_⟩, fun ⟨y₀, hy₀⟩ ↦ ⟨y₀ ∘ ep.symm, fun i ↦ ?_⟩⟩
  · have hi := hy (er i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply] at hi ⊢
    rwa [← ep.symm.sum_comp (fun q ↦ B₀ i q * y (ep q)),
      show (∑ q, B₀ i (ep.symm q) * y (ep (ep.symm q))) =
        ∑ q, B₀ i (ep.symm q) * y q from Finset.sum_congr rfl fun q _ ↦ by simp]
  · have hi := hy₀ (er.symm i)
    simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply] at hi ⊢
    rwa [ep.symm.sum_comp (fun q ↦ B₀ (er.symm i) q * y₀ q)]

private lemma exists_ef_cubePolytope_raw {m : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin m) n ℝ) (b : Fin m → ℝ) :
    ∃ (A' : Matrix (Fin (m + 2 * Fintype.card n)) n ℝ)
      (B' : Matrix (Fin (m + 2 * Fintype.card n)) (Fin 0) ℝ)
      (b' : Fin (m + 2 * Fintype.card n) → ℝ),
      IsExtendedFormulation A' B' b' (cubePolytope A b) := by
  classical
  let R := Fin m ⊕ (n × Bool)
  let A₀ : Matrix R n ℝ := fun r j ↦ match r with
    | Sum.inl k => A k j | Sum.inr (i, false) => if j = i then 1 else 0
    | Sum.inr (i, true) => if j = i then -1 else 0
  let B₀ : Matrix R (Fin 0) ℝ := 0
  let b₀ : R → ℝ := fun r ↦ match r with
    | Sum.inl k => b k | Sum.inr (_, false) => 0 | Sum.inr (_, true) => -1
  have hR : Fintype.card R = m + 2 * Fintype.card n := by
    simp only [R, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  refine isExtendedFormulation_reindex (A₀ := A₀) (B₀ := B₀) (b₀ := b₀) hR (Fintype.card_fin 0) ?_
  rw [isExtendedFormulation_iff]; intro x; simp only [B₀, Matrix.zero_mulVec, add_zero]
  refine ⟨fun ⟨_, hx⟩ ↦ ⟨mem_unitCube_iff.mpr fun i ↦ ⟨?_, ?_⟩, fun k ↦ hx (Sum.inl k)⟩,
    fun ⟨hc, hAb⟩ ↦ ⟨Fin.elim0, fun r ↦ ?_⟩⟩
  · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using hx (Sum.inr (i, false))
  · have h1 := hx (Sum.inr (i, true))
    simp only [A₀, b₀, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1; linarith
  · rcases r with k | ⟨i, (_ | _)⟩
    · exact hAb k
    · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using (mem_unitCube_iff.mp hc i).1
    · have hi := (mem_unitCube_iff.mp hc i).2
      simp only [A₀, b₀, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith

private lemma exists_balas_ef_general {m : ℕ} {n : Type*} [Fintype n]
    (T : BBTree n) (A : Matrix (Fin m) n ℝ) (b : Fin m → ℝ) :
    ∃ (A' : Matrix (Fin (2 * Fintype.card n + 2 + T.leafCount * (1 + m + 2 * Fintype.card n))) n ℝ)
      (B' : Matrix (Fin (2 * Fintype.card n + 2 + T.leafCount * (1 + m + 2 * Fintype.card n)))
        (Fin (T.leafCount * (Fintype.card n + 1))) ℝ)
      (b' : Fin (2 * Fintype.card n + 2 + T.leafCount * (1 + m + 2 * Fintype.card n)) → ℝ),
      IsExtendedFormulation A' B' b' (T.hull (cubePolytope A b)) := by
  classical
  let P_aux := Fin T.leafCount × Option n
  let LeafRow := Unit ⊕ Fin m ⊕ (n × Bool)
  let R := (n × Bool) ⊕ Bool ⊕ (Fin T.leafCount × LeafRow)
  let vPath (i : Fin T.leafCount) : List Bool := T.leaves[i.1]'(by rw [T.length_leaves]; exact i.2)
  let cLow (i : Fin T.leafCount) (j : n) : ℝ :=
    if (j, true) ∈ T.constraints (vPath i) then 1 else 0
  let cHigh (i : Fin T.leafCount) (j : n) : ℝ :=
    if (j, false) ∈ T.constraints (vPath i) then 0 else 1
  let A₀ : Matrix R n ℝ := fun r k ↦ match r with
    | Sum.inl (j, false) => if k = j then 1 else 0
    | Sum.inl (j, true) => if k = j then -1 else 0 | Sum.inr _ => 0
  let B₀ : Matrix R P_aux ℝ := fun r ⟨i, o⟩ ↦ match r with
    | Sum.inl (j, false) => if o = some j then -1 else 0
    | Sum.inl (j, true) => if o = some j then 1 else 0
    | Sum.inr (Sum.inl false) => if o = none then 1 else 0
    | Sum.inr (Sum.inl true) => if o = none then -1 else 0
    | Sum.inr (Sum.inr (i₀, lr)) =>
        if i = i₀ then match lr, o with
          | Sum.inl (), none => 1 | Sum.inl (), some _ => 0
          | Sum.inr (Sum.inl k), none => -b k | Sum.inr (Sum.inl k), some j => A k j
          | Sum.inr (Sum.inr (j, false)), none => -cLow i₀ j
          | Sum.inr (Sum.inr (j, false)), some j' => if j' = j then 1 else 0
          | Sum.inr (Sum.inr (j, true)), none => cHigh i₀ j
          | Sum.inr (Sum.inr (j, true)), some j' => if j' = j then -1 else 0
        else 0
  let b₀ : R → ℝ := fun r ↦ match r with
    | Sum.inr (Sum.inl false) => 1 | Sum.inr (Sum.inl true) => -1 | _ => 0
  have heval_leaf (y : P_aux → ℝ) (i₀ : Fin T.leafCount) (lr : LeafRow) :
      (B₀ *ᵥ y) (Sum.inr (Sum.inr (i₀, lr))) =
        ∑ o : Option n, B₀ (Sum.inr (Sum.inr (i₀, lr))) (i₀, o) * y (i₀, o) := by
    simp only [Matrix.mulVec, dotProduct, P_aux, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₀]
    · intro i _ hne; simp [B₀, hne]
    · simp
  have hzero_A (x : n → ℝ) (s : Bool ⊕ (Fin T.leafCount × LeafRow)) :
      (A₀ *ᵥ x) (Sum.inr s) = 0 := by simp [A₀, Matrix.mulVec, dotProduct]
  have hR : Fintype.card R =
      2 * Fintype.card n + 2 + T.leafCount * (1 + m + 2 * Fintype.card n) := by
    simp only [R, LeafRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_unit]; ring
  have hP : Fintype.card P_aux = T.leafCount * (Fintype.card n + 1) := by simp [P_aux]
  refine isExtendedFormulation_reindex (A₀ := A₀) (B₀ := B₀) (b₀ := b₀) hR hP
    (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; rw [mem_extendedFormulationSet_iff] at hxy
    let lam : Fin T.leafCount → ℝ := fun i ↦ y (i, none)
    let yv : Fin T.leafCount → n → ℝ := fun i j ↦ y (i, some j)
    have hlam_nn (i : Fin T.leafCount) : 0 ≤ lam i := by
      simpa [b₀, Pi.add_apply, hzero_A, heval_leaf, Fintype.sum_option, B₀, lam] using
        hxy (Sum.inr (Sum.inr (i, Sum.inl ())))
    have hlam_sum : ∑ i : Fin T.leafCount, lam i = 1 := by
      have hge := hxy (Sum.inr (Sum.inl false)); have hle := hxy (Sum.inr (Sum.inl true))
      simp only [Pi.add_apply, hzero_A, zero_add] at hge hle
      simp only [b₀, B₀, Matrix.mulVec, dotProduct, P_aux, Fintype.sum_prod_type,
        Fintype.sum_option, ↓reduceIte, reduceCtorEq, one_mul, neg_mul, zero_mul,
        Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at hge hle
      exact le_antisymm (by linarith) (by simpa [lam] using hge)
    have hlow (i : Fin T.leafCount) (j : n) : cLow i j * lam i ≤ yv i j := by
      have h := hxy (Sum.inr (Sum.inr (i, Sum.inr (Sum.inr (j, false)))))
      simp only [b₀, Pi.add_apply, hzero_A, zero_add, heval_leaf, Fintype.sum_option, B₀,
        ↓reduceIte, ite_mul, one_mul, zero_mul, neg_mul] at h
      linarith [(by simp [yv] : (∑ x_1 : n, if x_1 = j then y (i, some x_1) else 0) = yv i j)]
    have hhigh (i : Fin T.leafCount) (j : n) : yv i j ≤ cHigh i j * lam i := by
      have h := hxy (Sum.inr (Sum.inr (i, Sum.inr (Sum.inr (j, true)))))
      simp only [b₀, Pi.add_apply, hzero_A, zero_add, heval_leaf, Fintype.sum_option, B₀,
        ↓reduceIte, ite_mul, neg_mul, one_mul, zero_mul] at h
      linarith [(by simp [yv] : (∑ x_1 : n, if x_1 = j then -y (i, some x_1) else 0) = -yv i j)]
    have hx_sum (j : n) : x j = ∑ i : Fin T.leafCount, yv i j := by
      have h1 := hxy (Sum.inl (j, false)); have h2 := hxy (Sum.inl (j, true))
      have hev1 : (B₀ *ᵥ y) (Sum.inl (j, false)) = -∑ i : Fin T.leafCount, yv i j := by
        simp only [B₀, Matrix.mulVec, dotProduct, P_aux, Fintype.sum_prod_type, ite_mul, neg_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_neg_distrib, yv]
      have hev2 : (B₀ *ᵥ y) (Sum.inl (j, true)) = ∑ i : Fin T.leafCount, yv i j := by
        simp only [B₀, Matrix.mulVec, dotProduct, P_aux, Fintype.sum_prod_type, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, yv]
      have ha1 : (A₀ *ᵥ x) (Sum.inl (j, false)) = x j := by simp [A₀, Matrix.mulVec, dotProduct]
      have ha2 : (A₀ *ᵥ x) (Sum.inl (j, true)) = -x j := by simp [A₀, Matrix.mulVec, dotProduct]
      simp only [b₀, Pi.add_apply, hev1, hev2, ha1, ha2] at h1 h2; linarith
    let Spos : Finset (Fin T.leafCount) := Finset.univ.filter (fun i ↦ 0 < lam i)
    have hy0 (i : Fin T.leafCount) (hi : i ∉ Spos) : lam i = 0 ∧ yv i = 0 := by
      have h0 : lam i = 0 := le_antisymm (by simpa [Spos] using hi) (hlam_nn i)
      exact ⟨h0, funext fun j ↦ le_antisymm (by simpa [h0] using hhigh i j)
        (by simpa [h0] using hlow i j)⟩
    have hatom (i : Fin T.leafCount) (hi : i ∈ Spos) :
        (lam i)⁻¹ • yv i ∈ T.atom (cubePolytope A b) (vPath i) := by
      have hpos : 0 < lam i := (Finset.mem_filter.mp hi).2
      have hcL_nn (j : n) : 0 ≤ cLow i j := by simp only [cLow]; split_ifs <;> norm_num
      have hcH_le (j : n) : cHigh i j ≤ 1 := by simp only [cHigh]; split_ifs <;> norm_num
      refine ⟨⟨mem_unitCube_iff.mpr fun j ↦ ⟨mul_nonneg (inv_nonneg.mpr hpos.le)
          ((mul_nonneg (hcL_nn j) hpos.le).trans (hlow i j)), ?_⟩, fun k ↦ ?_⟩,
        fun ⟨j, bv⟩ hjb ↦ ?_⟩
      · rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_one]
        exact (hhigh i j).trans (mul_le_of_le_one_left hpos.le (hcH_le j))
      · have hk := hxy (Sum.inr (Sum.inr (i, Sum.inr (Sum.inl k))))
        simp only [b₀, Pi.add_apply, hzero_A, zero_add, heval_leaf, Fintype.sum_option, B₀,
          ↓reduceIte, neg_mul] at hk
        have hmul : (A *ᵥ ((lam i)⁻¹ • yv i)) k =
            (lam i)⁻¹ * ∑ j : n, A k j * y (i, some j) := by
          simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum, yv]
        rw [hmul, le_inv_mul_iff₀ hpos]; linarith
      · cases bv
        · simp [le_antisymm (by simpa [cHigh, hjb] using hhigh i j)
            ((mul_nonneg (hcL_nn j) hpos.le).trans (hlow i j))]
        · simp [le_antisymm ((hhigh i j).trans (mul_le_of_le_one_left hpos.le (hcH_le j)))
            (by simpa [cLow, hjb] using hlow i j), inv_mul_cancel₀ hpos.ne']
    have hx_eq : x = ∑ i ∈ Spos, lam i • ((lam i)⁻¹ • yv i) := by
      ext j; rw [hx_sum j, Finset.sum_apply, ← Finset.sum_subset Spos.subset_univ]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_inv_cancel_left₀ (Finset.mem_filter.mp hi).2.ne' (yv i j)).symm
      · intro i _ hi; simp [(hy0 i hi).2]
    have hSpos_sum : ∑ i ∈ Spos, lam i = 1 := by
      rw [← hlam_sum]; exact Finset.sum_subset Spos.subset_univ fun i _ hi ↦ (hy0 i hi).1
    rw [hx_eq]
    exact (T.convex_hull (cubePolytope A b)).sum_mem
      (fun i hi ↦ (Finset.mem_filter.mp hi).2.le) hSpos_sum fun i hi ↦
        subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨vPath i, List.getElem_mem _, hatom i hi⟩)
  · refine convexHull_min (Set.iUnion₂_subset fun v hv z hz ↦ ?_)
      ((convex_extendedFormulationSet A₀ B₀ b₀).linear_image (LinearMap.fst ℝ _ _))
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    let idx : Fin T.leafCount := ⟨k, by rwa [← T.length_leaves]⟩
    let y : P_aux → ℝ := fun ⟨i, o⟩ ↦
      if i = idx then match o with | none => 1 | some j => z j else 0
    refine ⟨(z, y), mem_extendedFormulationSet_iff.mpr fun r ↦ ?_, rfl⟩
    rcases r with ⟨j, b_sgn⟩ | b_sgn | ⟨i₀, lr⟩
    · cases b_sgn <;> simp [A₀, B₀, b₀, y, P_aux, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · cases b_sgn <;> simp [A₀, B₀, b₀, y, P_aux, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · simp only [b₀, Pi.add_apply, hzero_A, zero_add, heval_leaf]
      by_cases hi : i₀ = idx
      · subst hi; rcases lr with ⟨⟩ | k' | ⟨j, (_ | _)⟩
        · simp [B₀, y, Fintype.sum_option]
        · have hzk := hz.1.2 k'; simp only [B₀, y, Fintype.sum_option, ↓reduceIte, mul_one]
          have hAz : (A *ᵥ z) k' = ∑ j : n, A k' j * z j := rfl; linarith
        · have hsum : (∑ j' : n, (if j' = j then (1 : ℝ) else 0) * z j') = z j := by simp
          simp only [B₀, y, Fintype.sum_option, ↓reduceIte, mul_one, hsum, cLow]
          by_cases hjb : (j, true) ∈ T.constraints (vPath idx)
          · simp [hjb, (by simpa using hz.2 (j, true) hjb : z j = 1)]
          · simp only [hjb, ↓reduceIte]; linarith [(mem_unitCube_iff.mp hz.1.1 j).1]
        · have hsum : (∑ j' : n, (if j' = j then (-1 : ℝ) else 0) * z j') = -z j := by simp
          simp only [B₀, y, Fintype.sum_option, ↓reduceIte, mul_one, hsum, cHigh]
          by_cases hjb : (j, false) ∈ T.constraints (vPath idx)
          · simp [hjb, (by simpa using hz.2 (j, false) hjb : z j = 0)]
          · simp only [hjb, ↓reduceIte]; linarith [(mem_unitCube_iff.mp hz.1.1 j).2]
      · simp [y, hi]

/-- Balas's extended formulation for `T.hull (cubePolytope A b)` using at most
`T.size * (|n| + 1)` auxiliary variables and `T.size * (m + 2 |n| + 3)` linear constraints. Holds
unconditionally, including when some or all leaf atoms are empty. -/
theorem exists_extendedFormulation_cubePolytope {m : ℕ} {n : Type*} [Fintype n]
    (T : BBTree n) (A : Matrix (Fin m) n ℝ) (b : Fin m → ℝ) :
    ∃ (p r : ℕ) (A' : Matrix (Fin r) n ℝ) (B' : Matrix (Fin r) (Fin p) ℝ) (b' : Fin r → ℝ),
      IsExtendedFormulation A' B' b' (T.hull (cubePolytope A b)) ∧
        p ≤ T.size * (Fintype.card n + 1) ∧ r ≤ T.size * (m + 2 * Fintype.card n + 3) := by
  cases T with
  | leaf =>
    obtain ⟨A', B', b', hEF⟩ := exists_ef_cubePolytope_raw A b
    exact ⟨0, m + 2 * Fintype.card n, A', B', b',
      (hull_leaf_of_convex (convex_cubePolytope A b)).symm ▸ hEF, Nat.zero_le _, by simp⟩
  | branch j T₀ T₁ =>
    let T := branch j T₀ T₁; obtain ⟨A', B', b', hEF⟩ := exists_balas_ef_general T A b
    have hL : 2 ≤ T.leafCount := by
      have := T₀.one_le_leafCount; have := T₁.one_le_leafCount
      simp only [T, leafCount_branch]; omega
    have hS := T.size_add_one_eq_two_mul_leafCount
    exact ⟨T.leafCount * (Fintype.card n + 1),
      2 * Fintype.card n + 2 + T.leafCount * (1 + m + 2 * Fintype.card n),
      A', B', b', hEF, Nat.mul_le_mul_right _ T.leafCount_le_size, by nlinarith⟩

/-- Pure H-polytope version of Balas's extended formulation: when `{x | b ≤ A *ᵥ x} ⊆ unitCube n`,
`T.hull {x | b ≤ A *ᵥ x}` admits an extended formulation with `p ≤ |T|(|n| + 1)` auxiliary
variables and `r ≤ |T|(m + 2|n| + 3)` constraints. -/
theorem exists_extendedFormulation_halfspace {m : ℕ} {n : Type*} [Fintype n]
    (T : BBTree n) (A : Matrix (Fin m) n ℝ) (b : Fin m → ℝ)
    (hsub : {x : n → ℝ | b ≤ A *ᵥ x} ⊆ unitCube n) :
    ∃ (p r : ℕ) (A' : Matrix (Fin r) n ℝ) (B' : Matrix (Fin r) (Fin p) ℝ) (b' : Fin r → ℝ),
      IsExtendedFormulation A' B' b' (T.hull {x : n → ℝ | b ≤ A *ᵥ x}) ∧
        p ≤ T.size * (Fintype.card n + 1) ∧ r ≤ T.size * (m + 2 * Fintype.card n + 3) := by
  have heq : {x : n → ℝ | b ≤ A *ᵥ x} = cubePolytope A b :=
    (Set.inter_eq_self_of_subset_right hsub).symm
  rw [heq]; exact T.exists_extendedFormulation_cubePolytope A b

/-- Under the dimension regime `1 ≤ m` and `|n| ≤ m` for `{x | b ≤ A *ᵥ x} ⊆ unitCube n`, Balas's
extended formulation uses at most `|T|(|n| + 1)` auxiliary variables and `6 |T| m` constraints
(i.e., `O(|T| m)`). -/
theorem exists_extendedFormulation_halfspace_le_mul {m : ℕ} {n : Type*} [Fintype n]
    (T : BBTree n) (A : Matrix (Fin m) n ℝ) (b : Fin m → ℝ)
    (hsub : {x : n → ℝ | b ≤ A *ᵥ x} ⊆ unitCube n) (hm : 1 ≤ m) (hnm : Fintype.card n ≤ m) :
    ∃ (p r : ℕ) (A' : Matrix (Fin r) n ℝ) (B' : Matrix (Fin r) (Fin p) ℝ) (b' : Fin r → ℝ),
      IsExtendedFormulation A' B' b' (T.hull {x : n → ℝ | b ≤ A *ᵥ x}) ∧
        p ≤ T.size * (Fintype.card n + 1) ∧ r ≤ 6 * T.size * m := by
  obtain ⟨p, r, A', B', b', hEF, hp, hr⟩ := T.exists_extendedFormulation_halfspace A b hsub
  exact ⟨p, r, A', B', b', hEF, hp, hr.trans (by nlinarith)⟩

end BBTree

/-! ### Complete-graph fractional stable-set polytope and linear-size spine BB tree -/

/-- The edge-constrained fractional stable-set polytope `{x ∈ [0, 1]^V | ∀ u v, G.Adj u v → x u +
x v ≤ 1}` of a simple graph `G`. On the complete graph `G = ⊤`, `G.Adj u v` is `u ≠ v` (requiring
`u = v` would impose `2 x_u ≤ 1` and exclude binary indicator vectors `Pi.single u 1`). -/
def edgeStableSetPolytope {V : Type*} (G : SimpleGraph V) : Set (V → ℝ) :=
  {x ∈ unitCube V | ∀ u v, G.Adj u v → x u + x v ≤ 1}

lemma edgeStableSetPolytope_def {V : Type*} (G : SimpleGraph V) :
    edgeStableSetPolytope G = {x ∈ unitCube V | ∀ u v, G.Adj u v → x u + x v ≤ 1} := rfl
@[simp, grind =] lemma mem_edgeStableSetPolytope_iff {V : Type*} {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ edgeStableSetPolytope G ↔ x ∈ unitCube V ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1 := Iff.rfl
lemma edgeStableSetPolytope_subset_unitCube {V : Type*} (G : SimpleGraph V) :
    edgeStableSetPolytope G ⊆ unitCube V := fun _ hx ↦ hx.1

/-- `edgeStableSetPolytope G` is convex for every simple graph `G`. -/
lemma convex_edgeStableSetPolytope {V : Type*} (G : SimpleGraph V) :
    Convex ℝ (edgeStableSetPolytope G) := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨(convex_unitCube V) hx.1 hy.1 ha hb hab, fun u v hadj ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2 u v hadj, hy.2 u v hadj]⟩

/-- Binary vectors in `edgeStableSetPolytope ⊤` are `0` and the standard basis vectors
`Pi.single v 1`. -/
theorem mem_edgeStableSetPolytope_top_inter_zeroOnePoints_iff {V : Type*} [DecidableEq V]
    {x : V → ℝ} : x ∈ edgeStableSetPolytope (⊤ : SimpleGraph V) ∩ zeroOnePoints V ↔
      x = 0 ∨ ∃ v : V, x = Pi.single v 1 := by
  refine ⟨fun ⟨⟨_, hadj⟩, h01⟩ ↦ ?_, ?_⟩
  · by_cases hall : ∀ v : V, x v = 0
    · exact Or.inl (funext hall)
    · push Not at hall; obtain ⟨v, hv⟩ := hall
      have hv1 : x v = 1 := (h01 v).resolve_left hv
      refine Or.inr ⟨v, funext fun u ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; simp [hv1]
      · have hle := hadj v u (Ne.symm huv)
        rcases h01 u with hu0 | hu1 <;> [simp [Pi.single_eq_of_ne huv, hu0]; linarith]
  · rintro (rfl | ⟨v, rfl⟩)
    · exact ⟨⟨zero_mem_unitCube V, fun _ _ _ ↦ by norm_num⟩, zero_mem_zeroOnePoints V⟩
    · refine ⟨⟨mem_unitCube_iff.mpr fun u ↦ by by_cases h : u = v <;> simp [h],
        fun u w huw ↦ ?_⟩,
        fun u ↦ by by_cases h : u = v <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]⟩
      by_cases huv : u = v
      · subst huv; simp [Pi.single_eq_of_ne (Ne.symm huw)]
      · by_cases hwv : w = v <;> simp [Pi.single_eq_of_ne huv, hwv]

/-- The integer hull of `edgeStableSetPolytope ⊤` is the convex hull of `0` and all standard basis
vectors `Pi.single v 1`. -/
theorem integerHull_edgeStableSetPolytope_top (V : Type*) [DecidableEq V] :
    integerHull (edgeStableSetPolytope (⊤ : SimpleGraph V)) =
      convexHull ℝ (insert (0 : V → ℝ) (Set.range fun v : V ↦ Pi.single v 1)) := by
  rw [integerHull_eq_convexHull_inter_zeroOnePoints (edgeStableSetPolytope_subset_unitCube _)]
  congr 1; ext x; rw [mem_edgeStableSetPolytope_top_inter_zeroOnePoints_iff]
  simp [eq_comm (a := Pi.single _ _)]

/-- The clique inequality `∑ v, x v ≤ 1` is valid on `integerHull (edgeStableSetPolytope ⊤)`. -/
theorem integerHull_edgeStableSetPolytope_top_sum_le_one {V : Type*} [Fintype V] {x : V → ℝ}
    (hx : x ∈ integerHull (edgeStableSetPolytope (⊤ : SimpleGraph V))) : ∑ v : V, x v ≤ 1 := by
  classical
  rw [integerHull_edgeStableSetPolytope_top] at hx
  let f : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v : V, LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  have hsub : insert (0 : V → ℝ) (Set.range fun v : V ↦ Pi.single v 1) ⊆ f ⁻¹' Set.Iic 1 := by
    rintro y (rfl | ⟨v, rfl⟩) <;> simp [f]
  simpa [f] using convexHull_min hsub ((convex_Iic 1).linear_preimage f) hx

/-- Spine branch-and-bound tree branching on each vertex of `ord` along the `x_v = 0` child and
terminating immediately at a leaf on every `x_v = 1` child. -/
def completeGraphSpineTree {V : Type*} : List V → BBTree V
  | [] => .leaf | v :: rest => .branch v (completeGraphSpineTree rest) .leaf

@[simp] lemma completeGraphSpineTree_leafCount {V : Type*} (ord : List V) :
    (completeGraphSpineTree ord).leafCount = ord.length + 1 := by
  induction ord with | nil => rfl | cons _ rest ih => simp [completeGraphSpineTree, ih]

@[simp] lemma completeGraphSpineTree_size {V : Type*} (ord : List V) :
    (completeGraphSpineTree ord).size = 2 * ord.length + 1 := by
  have h := (completeGraphSpineTree ord).size_add_one_eq_two_mul_leafCount
  rw [completeGraphSpineTree_leafCount] at h; omega

/-- When `ord` enumerates `V` without duplicates, `completeGraphSpineTree ord` has size
`2 |V| + 1`. -/
theorem completeGraphSpineTree_size_eq_card {V : Type*} [Fintype V] {ord : List V}
    (hnd : ord.Nodup) (hcov : ∀ v : V, v ∈ ord) :
    (completeGraphSpineTree ord).size = 2 * Fintype.card V + 1 := by
  classical
  rw [completeGraphSpineTree_size, ← List.toFinset_card_of_nodup hnd,
    show ord.toFinset = Finset.univ from Finset.ext fun v ↦ by simp [hcov v], Finset.card_univ]

private lemma completeGraphSpineTree_isSimpleWith {V : Type*} {ord : List V} {S : Set V}
    (hnd : ord.Nodup) (hdisj : ∀ v ∈ ord, v ∉ S) :
    (completeGraphSpineTree ord).IsSimpleWith S := by
  induction ord generalizing S with
  | nil => trivial
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    exact ⟨hdisj v List.mem_cons_self, ih hnd.2 fun u hu hmem ↦
      (Set.mem_insert_iff.mp hmem).elim (fun h ↦ hnd.1 (h ▸ hu))
        (hdisj u (List.mem_cons_of_mem v hu)), trivial⟩

/-- For any duplicate-free vertex ordering `ord`, `completeGraphSpineTree ord` is simple. -/
theorem completeGraphSpineTree_isSimple {V : Type*} {ord : List V} (hnd : ord.Nodup) :
    (completeGraphSpineTree ord).IsSimple := completeGraphSpineTree_isSimpleWith hnd (by simp)

private lemma completeGraphSpineTree_leaves_cases {V : Type*} (ord : List V) {w : List Bool}
    (hw : w ∈ (completeGraphSpineTree ord).leaves) :
    (∀ u ∈ ord, (u, false) ∈ (completeGraphSpineTree ord).constraints w) ∨
      ∃ u ∈ ord, (u, true) ∈ (completeGraphSpineTree ord).constraints w := by
  induction ord generalizing w with
  | nil => exact Or.inl (by simp)
  | cons v rest ih =>
    simp only [completeGraphSpineTree, BBTree.leaves_branch, BBTree.leaves_leaf,
      List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (ih hw').elim
        (fun hall ↦ Or.inl fun u hu ↦ (List.mem_cons.mp hu).elim
          (fun h ↦ h ▸ List.mem_cons_self) (fun hr ↦ List.mem_cons_of_mem _ (hall u hr)))
        (fun ⟨u, hu, hut⟩ ↦ Or.inr ⟨u, List.mem_cons_of_mem v hu, List.mem_cons_of_mem _ hut⟩)
    · exact Or.inr ⟨v, List.mem_cons_self, List.mem_cons_self⟩

/-- When `ord` covers all vertices of `V`, `completeGraphSpineTree ord` recovers the exact integer
hull of `edgeStableSetPolytope (⊤ : SimpleGraph V)`. -/
theorem completeGraphSpineTree_hull_eq_integerHull {V : Type*} {ord : List V}
    (hcov : ∀ v : V, v ∈ ord) :
    (completeGraphSpineTree ord).hull (edgeStableSetPolytope (⊤ : SimpleGraph V)) =
      integerHull (edgeStableSetPolytope (⊤ : SimpleGraph V)) := by
  refine (completeGraphSpineTree ord).hull_eq_integerHull_of_leaves
    (edgeStableSetPolytope_subset_unitCube _) fun w hw x ⟨hxP, hxc⟩ ↦ ?_
  refine inter_intPoints_subset_integerHull _ ⟨hxP, zeroOnePoints_subset_intPoints V fun v ↦ ?_⟩
  rcases completeGraphSpineTree_leaves_cases ord hw with hall | ⟨u, -, hut⟩
  · exact Or.inl (by simpa using hxc (v, false) (hall v (hcov v)))
  · by_cases hvu : v = u
    · subst hvu; exact Or.inr (by simpa using hxc (v, true) hut)
    · have hxu : x u = 1 := by simpa using hxc (u, true) hut
      have hle := hxP.2 u v (Ne.symm hvu); have hxv0 := (mem_unitCube_iff.mp hxP.1 v).1
      exact Or.inl (by linarith)

/-- Branch-and-bound on `edgeStableSetPolytope (⊤ : SimpleGraph V)` produces an extended
formulation of `integerHull (edgeStableSetPolytope ⊤)` via a simple spine tree of size `2 |V| + 1`,
using at most `(2 |V| + 1)(|V| + 1)` auxiliary variables (`O(n^2)`) and
`(2 |V| + 1)(|V|^2 + 2 |V| + 3)` linear constraints (`O(n^3)`), on which `∑ v, x v ≤ 1` is valid. -/
theorem exists_completeGraph_bb_extendedFormulation (V : Type*) [Fintype V] :
    ∃ (T : BBTree V) (p r : ℕ) (A' : Matrix (Fin r) V ℝ) (B' : Matrix (Fin r) (Fin p) ℝ)
      (b' : Fin r → ℝ),
      T.IsSimple ∧ T.size = 2 * Fintype.card V + 1 ∧
        T.hull (edgeStableSetPolytope (⊤ : SimpleGraph V)) =
          integerHull (edgeStableSetPolytope (⊤ : SimpleGraph V)) ∧
        IsExtendedFormulation A' B' b' (integerHull (edgeStableSetPolytope (⊤ : SimpleGraph V))) ∧
        p ≤ (2 * Fintype.card V + 1) * (Fintype.card V + 1) ∧
        r ≤ (2 * Fintype.card V + 1) * (Fintype.card V ^ 2 + 2 * Fintype.card V + 3) ∧
        ∀ xy ∈ extendedFormulationSet A' B' b', ∑ v : V, xy.1 v ≤ 1 := by
  classical
  let n := Fintype.card V
  let ePair : (V × V) ≃ Fin (n * n) :=
    ((Fintype.equivFin V).prodCongr (Fintype.equivFin V)).trans finProdFinEquiv
  let A : Matrix (Fin (n * n)) V ℝ := fun k w ↦
    if (ePair.symm k).1 = (ePair.symm k).2 then 0
    else (if w = (ePair.symm k).1 then -1 else 0) + (if w = (ePair.symm k).2 then -1 else 0)
  let b : Fin (n * n) → ℝ := fun k ↦ if (ePair.symm k).1 = (ePair.symm k).2 then 0 else -1
  have hcube : edgeStableSetPolytope (⊤ : SimpleGraph V) = cubePolytope A b := by
    ext x; simp only [mem_edgeStableSetPolytope_iff, SimpleGraph.top_adj, mem_cubePolytope_iff]
    refine and_congr_right fun _ ↦ ⟨fun hadj k ↦ ?_, fun hAb u v huv ↦ ?_⟩
    · by_cases heq : (ePair.symm k).1 = (ePair.symm k).2
      · simp [A, b, heq, Matrix.mulVec, dotProduct]
      · have hle := hadj _ _ heq
        simp only [A, b, heq, ↓reduceIte, Matrix.mulVec, dotProduct, add_mul, ite_mul, neg_mul,
          one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; linarith
    · have hk := hAb (ePair (u, v))
      simp only [A, b, Equiv.symm_apply_apply, huv, ↓reduceIte, Matrix.mulVec, dotProduct, add_mul,
        ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ] at hk; linarith
  let ord : List V := (Finset.univ : Finset V).toList
  have hnd : ord.Nodup := Finset.nodup_toList _
  have hcov : ∀ v : V, v ∈ ord := fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v)
  let T := completeGraphSpineTree ord
  have hsize : T.size = 2 * n + 1 := completeGraphSpineTree_size_eq_card hnd hcov
  have hhull : T.hull (edgeStableSetPolytope (⊤ : SimpleGraph V)) =
      integerHull (edgeStableSetPolytope (⊤ : SimpleGraph V)) :=
    completeGraphSpineTree_hull_eq_integerHull hcov
  obtain ⟨p, r, A', B', b', hEF, hp, hr⟩ := T.exists_extendedFormulation_cubePolytope A b
  rw [← hcube, hhull] at hEF
  refine ⟨T, p, r, A', B', b', completeGraphSpineTree_isSimple hnd, hsize, hhull, hEF,
    hsize ▸ hp, ?_, fun xy hxy ↦ integerHull_edgeStableSetPolytope_top_sum_le_one
      (hEF ▸ ⟨xy, hxy, rfl⟩)⟩
  rw [hsize] at hr; simpa [n, sq] using hr

end Papers.arxiv_2311_00185
