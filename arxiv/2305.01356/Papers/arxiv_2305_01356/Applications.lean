module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01356.LOrderCompare
public import Papers.arxiv_2305_01356.RealRAMAVL

/-!
# Approximate Closest Pair and Dynamic Approximate Nearest Neighbours (`thm:applications`)

This module formalizes Section 5 ("Applications", Theorem `thm:applications`) of
`main.tex` (`arXiv:2305.01356`, lines 124–135 and 740–757).

Using the `3 * (evenDim d + 1) ≤ 3d + 3` shifted infinite hyperbolic quadtrees `Q_{ij}` from
Theorem `thm:locsens` (`Covering`), their order-convex L-orders (`LOrder`), their `O(d)` Real-RAM
comparators (`LOrderCompare`), and `Cslib.DataStructure.AVLTree` height-balanced search trees
(`RealRAMAVL`), we construct:

1. A dynamic data structure `HyperbolicANNStruct d` occupying `O(d^2 n)` words of space, built in
   `O(d^2 n log n)` Real-RAM operations, supporting `64 d √d`-approximate nearest-neighbour queries
   in `O(d^2 log n)` operations and point insertions/removals in `O(d^2 log n)` operations.
2. An `O(d^2 n log n)` Real-RAM algorithm `approxClosestPairOp` returning a `64 d √d`-approximate
   closest pair of any `n`-point set `P ⊂ ℍ^d` (`n ≥ 2`).

## Main definitions

* `IsApproxClosestPair`, `IsApproxNearestNeighbour`: exact `c`-approximation predicates
  (`main.tex:124-126`).
* `hypDistKey`, `hypDistKeyOp`: `O(d)` monotone hyperbolic distance comparison key.
* `HyperbolicANNStruct`: dynamic `O(d^2 n)`-space AVL-forest data structure storing `P` under the
  `3 * (evenDim d + 1)` hyperbolic L-orders.
* `HyperbolicANNStruct.buildOp`, `insertOp`, `removeOp`, `queryOp`: operation-counted Real-RAM
  construction, update, and approximate nearest-neighbour query algorithms.
* `approxClosestPairOp`: operation-counted Real-RAM `64 d √d`-approximate closest-pair algorithm.

## Main results

* `approx_closest_pair_theorem`: Part 1 of **Theorem `thm:applications`** (`main.tex:131`).
* `dynamic_approx_nn_theorem`: Part 2 of **Theorem `thm:applications`** (`main.tex:132`).
* `applications_theorem`: combined **Theorem `thm:applications`** (`main.tex:128-135`).
* `nonvacuity_witness_dim3`: unconditional non-degenerate joint-hypothesis witness in `ℍ^3`.
-/

public section

open Cslib.DataStructure

namespace Papers.arxiv_2305_01356

/-! ### Approximation predicates and `O(d)` hyperbolic distance comparison key -/

section DistanceKey

variable {d : ℕ}

/-- A pair `p, p' ∈ P` of distinct points is a `c`-approximate closest pair in `P` if
`dist p p' ≤ c * dist a a'` for all distinct `a, a' ∈ P` (`main.tex:124`). -/
def IsApproxClosestPair (c : ℝ) (P : Finset (HypSpace d)) (p p' : HypSpace d) : Prop :=
  p ∈ P ∧ p' ∈ P ∧ p ≠ p' ∧ ∀ a ∈ P, ∀ a' ∈ P, a ≠ a' → dist p p' ≤ c * dist a a'

/-- A point `p ∈ P` is a `c`-approximate nearest neighbour of `q` in `P` if
`dist q p ≤ c * dist q a` for all `a ∈ P` (`main.tex:125-126`). -/
def IsApproxNearestNeighbour (c : ℝ) (P : Finset (HypSpace d)) (q p : HypSpace d) : Prop :=
  p ∈ P ∧ ∀ a ∈ P, dist q p ≤ c * dist q a

/-- Rational hyperbolic distance comparison key `(‖x - x'‖² + (z - z')²) / (z z')`, strictly
monotone in `dist p q` and computable in `O(d)` arithmetic operations without `arsinh` or `√`. -/
noncomputable def hypDistKey (p q : HypSpace d) : ℝ :=
  (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (p.height * q.height)

theorem hypDistKey_nonneg (p q : HypSpace d) : 0 ≤ hypDistKey p q := by
  unfold hypDistKey
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos p.height_pos q.height_pos).le

theorem dist_le_dist_iff_hypDistKey_le (p₁ q₁ p₂ q₂ : HypSpace d) :
    dist p₁ q₁ ≤ dist p₂ q₂ ↔ hypDistKey p₁ q₁ ≤ hypDistKey p₂ q₂ := by
  rw [HypSpace.dist_eq, HypSpace.dist_eq]
  change 2 * Real.arsinh ((1 / 2 : ℝ) * √(hypDistKey p₁ q₁)) ≤
    2 * Real.arsinh ((1 / 2 : ℝ) * √(hypDistKey p₂ q₂)) ↔ _
  rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), Real.arsinh_strictMono.le_iff_le,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2),
    Real.sqrt_le_sqrt_iff (hypDistKey_nonneg p₂ q₂)]

private noncomputable def sumSqLoopOp (d : ℕ) (p q : HypSpace d) :
    ∀ k : ℕ, k ≤ d - 1 → RealRAM ℝ
  | 0, _ => ⟨0, 0⟩
  | k + 1, hk =>
    RealRAM.bind (sumSqLoopOp d p q k (by omega)) fun acc ↦
      let diff : ℝ := p.coord ⟨k, by omega⟩ - q.coord ⟨k, by omega⟩
      ⟨acc + diff * diff, 4⟩

private theorem sumSqLoopOp_cost_le (d : ℕ) (p q : HypSpace d) (k : ℕ) (hk : k ≤ d - 1) :
    (sumSqLoopOp d p q k hk).cost ≤ 4 * k := by
  induction k with
  | zero => simp [sumSqLoopOp]
  | succ k ih =>
    simp only [sumSqLoopOp, RealRAM.bind_cost]
    have := ih (by omega)
    omega

private theorem sumSqLoopOp_val (d : ℕ) (p q : HypSpace d) (k : ℕ) (hk : k ≤ d - 1) :
    (sumSqLoopOp d p q k hk).val =
      ∑ t : Fin (d - 1), if t.val < k then (p.coord t - q.coord t) ^ 2 else 0 := by
  induction k with
  | zero => simp [sumSqLoopOp]
  | succ k ih =>
    simp only [sumSqLoopOp, RealRAM.bind_val, ih (by omega)]
    set idx : Fin (d - 1) := ⟨k, by omega⟩
    have hsplit : (∑ t : Fin (d - 1), if t.val < k + 1 then (p.coord t - q.coord t) ^ 2 else 0) =
        (∑ t : Fin (d - 1), if t.val < k then (p.coord t - q.coord t) ^ 2 else 0) +
          (p.coord idx - q.coord idx) ^ 2 := by
      have hterm : ∀ t : Fin (d - 1),
          (if t.val < k + 1 then (p.coord t - q.coord t) ^ 2 else 0) =
          (if t.val < k then (p.coord t - q.coord t) ^ 2 else 0) +
            (if t = idx then (p.coord t - q.coord t) ^ 2 else 0) := by
        intro t
        by_cases htk : t.val < k
        · have hne : t ≠ idx := fun h ↦ by subst h; simp [idx] at htk
          have htk1 : t.val < k + 1 := by omega
          simp [htk, htk1, hne]
        · by_cases hteq : t = idx
          · subst hteq; simp [idx]
          · have hgt : ¬ t.val < k + 1 := by
              have : t.val ≠ k := fun h ↦ hteq (Fin.ext h)
              omega
            simp [htk, hteq, hgt]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    ring

/-- Evaluate `hypDistKey p q` in `≤ 4 * d + 6` Real-RAM arithmetic operations. -/
noncomputable def hypDistKeyOp (d : ℕ) (p q : HypSpace d) : RealRAM ℝ :=
  RealRAM.bind (sumSqLoopOp d p q (d - 1) le_rfl) fun s ↦
    let dz : ℝ := p.height - q.height
    ⟨(s + dz * dz) / (p.height * q.height), 5⟩

theorem hypDistKeyOp_cost_le (d : ℕ) (p q : HypSpace d) :
    (hypDistKeyOp d p q).cost ≤ 4 * d + 6 := by
  simp only [hypDistKeyOp, RealRAM.bind_cost]
  have := sumSqLoopOp_cost_le d p q (d - 1) le_rfl
  omega

theorem hypDistKeyOp_val (d : ℕ) (p q : HypSpace d) :
    (hypDistKeyOp d p q).val = hypDistKey p q := by
  simp only [hypDistKeyOp, RealRAM.bind_val, sumSqLoopOp_val]
  have hsum : (∑ t : Fin (d - 1), if t.val < d - 1 then (p.coord t - q.coord t) ^ 2 else 0) =
      ‖p.horiz - q.horiz‖ ^ 2 := by
    rw [HypSpace.norm_horiz_sub_sq_eq]
    refine Finset.sum_congr rfl fun t _ ↦ by simp [t.isLt]
  rw [hsum, hypDistKey]
  ring

end DistanceKey

/-! ### Dynamic `O(d^2 n)`-space approximate nearest-neighbour data structure -/

section DynamicANN

variable {d : ℕ}

private noncomputable def finLoopOp {m : ℕ} {β : Type*}
    (step : Fin m → β → RealRAM β) (init : β) : ∀ k : ℕ, k ≤ m → RealRAM β
  | 0, _ => ⟨init, 0⟩
  | k + 1, hk =>
    RealRAM.bind (finLoopOp step init k (by omega)) fun acc ↦ step ⟨k, by omega⟩ acc

private theorem finLoopOp_cost_le {m : ℕ} {β : Type*}
    (step : Fin m → β → RealRAM β) (init : β) (B : ℕ)
    (hB : ∀ t acc, (step t acc).cost ≤ B) (k : ℕ) (hk : k ≤ m) :
    (finLoopOp step init k hk).cost ≤ k * B := by
  induction k with
  | zero => simp [finLoopOp]
  | succ k ih =>
    simp only [finLoopOp, RealRAM.bind_cost]
    have h1 := ih (by omega)
    have h2 := hB ⟨k, by omega⟩ (finLoopOp step init k (by omega)).val
    have : (k + 1) * B = k * B + B := Nat.succ_mul k B
    omega

private noncomputable def finBuildOp {m : ℕ} {γ : Fin m → Type*}
    (f : ∀ t : Fin m, RealRAM (γ t)) : RealRAM (∀ t : Fin m, γ t) :=
  ⟨fun t ↦ (f t).val, ∑ t : Fin m, (f t).cost⟩

private theorem finBuildOp_cost_le {m : ℕ} {γ : Fin m → Type*}
    (f : ∀ t : Fin m, RealRAM (γ t)) (B : ℕ) (hB : ∀ t, (f t).cost ≤ B) :
    (finBuildOp f).cost ≤ m * B := by
  simp only [finBuildOp]
  calc ∑ t : Fin m, (f t).cost ≤ ∑ _t : Fin m, B := Finset.sum_le_sum fun t _ ↦ hB t
    _ = m * B := by simp

/-- Dynamic hyperbolic approximate nearest-neighbour data structure (`main.tex:132, 743-750`):
stores `P ⊂ ℍ^d` in `3 * (evenDim d + 1) ≤ 3d + 3` height-balanced AVL trees (`Cslib.AVLTree`),
each ordered by the hyperbolic L-order of `Q_{ij}`, together with the shared `O(d)`-word inverse
power table `tblX`. -/
@[ext]
structure HyperbolicANNStruct (d : ℕ) where
  /-- Precomputed modular inverse-power table for odd modulus `evenDim d + 1`. -/
  tblX : Inv2PowTable (evenDim d + 1)
  /-- Forest of `3 * (evenDim d + 1)` AVL trees sorted by the L-orders of `Q_{ij}`. -/
  trees : (i : Fin 3) → (j : Fin (evenDim d + 1)) → AVLTree (LOrderedPoint d i j)
  /-- Currently represented finite point set `P ⊂ ℍ^d`. -/
  pointSet : Finset (HypSpace d)
  /-- Every AVL tree satisfies strict BST ordering, cached-height consistency, and AVL balance. -/
  valid : ∀ i j, (trees i j).Valid
  /-- Every AVL tree stores exactly `pointSet`. -/
  sync : ∀ i j p, LOrderedPoint.mk (i := i) (j := j) p ∈ (trees i j).elements ↔ p ∈ pointSet

namespace HyperbolicANNStruct

/-- Number of machine words stored by `S`: the `O(d)`-word table `tblX` plus `d + 3` words
(`d` point coordinates, cached height, and two child pointers) per node across all
`3 * (evenDim d + 1)` AVL trees. -/
def spaceWords (S : HyperbolicANNStruct d) : ℕ :=
  S.tblX.entries.size +
    ∑ i : Fin 3, ∑ j : Fin (evenDim d + 1), (d + 3) * (S.trees i j).numNodes

theorem tree_card_eq (S : HyperbolicANNStruct d) (i : Fin 3) (j : Fin (evenDim d + 1)) :
    (S.trees i j).elements.card = S.pointSet.card := by
  let f : LOrderedPoint d i j ↪ HypSpace d := ⟨LOrderedPoint.point, fun a b h ↦ LOrderedPoint.ext h⟩
  have hmap : (S.trees i j).elements.map f = S.pointSet := by
    ext p
    simp only [Finset.mem_map, f]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (S.sync i j x.point).mp hx
    · intro hp
      exact ⟨LOrderedPoint.mk p, (S.sync i j p).mpr hp, rfl⟩
  rw [← hmap, Finset.card_map]

theorem tree_numNodes_eq (S : HyperbolicANNStruct d) (i : Fin 3) (j : Fin (evenDim d + 1)) :
    (S.trees i j).numNodes = S.pointSet.card := by
  rw [← AVLTree.card_elements (S.valid i j).ordered, S.tree_card_eq i j]

theorem tree_cachedHeight_le (S : HyperbolicANNStruct d) (i : Fin 3) (j : Fin (evenDim d + 1)) :
    (S.trees i j).cachedHeight ≤ 2 * Nat.log 2 (S.pointSet.card + 1) := by
  simpa only [S.tree_card_eq i j] using (S.valid i j).cachedHeight_le_two_mul_log

/-- `O(d^2 n)` space bound for `HyperbolicANNStruct` (`main.tex:132`). -/
theorem spaceWords_le (S : HyperbolicANNStruct d) :
    S.spaceWords ≤ (d + 1) + (3 * d + 3) * (d + 3) * S.pointSet.card := by
  unfold spaceWords
  have htbl : S.tblX.entries.size ≤ d + 1 := S.tblX.size_le.trans (by have := evenDim_le d; omega)
  have hsum : ∑ i : Fin 3, ∑ j : Fin (evenDim d + 1), (d + 3) * (S.trees i j).numNodes =
      3 * (evenDim d + 1) * ((d + 3) * S.pointSet.card) := by
    simp_rw [S.tree_numNodes_eq]
    simp [mul_assoc]
  rw [hsum]
  have htrees : 3 * (evenDim d + 1) ≤ 3 * d + 3 := numShiftedQuadtrees_le d
  have hmul : 3 * (evenDim d + 1) * ((d + 3) * S.pointSet.card) ≤
      (3 * d + 3) * ((d + 3) * S.pointSet.card) := Nat.mul_le_mul_right _ htrees
  have hassoc : (3 * d + 3) * ((d + 3) * S.pointSet.card) =
      (3 * d + 3) * (d + 3) * S.pointSet.card := by ring
  omega

/-- Initialize an empty `HyperbolicANNStruct d` in `O(d)` Real-RAM operations. -/
noncomputable def emptyOp (d : ℕ) : RealRAM (HyperbolicANNStruct d) :=
  RealRAM.bind (buildInv2PowTableOp (n := evenDim d + 1) (odd_evenDim_add_one d)) fun tblX ↦
    ⟨{ tblX := tblX
       trees := fun _ _ ↦ .nil
       pointSet := ∅
       valid := fun _ _ ↦ AVLTree.valid_nil
       sync := fun _ _ _ ↦ by simp }, 3 * (evenDim d + 1)⟩

theorem emptyOp_pointSet (d : ℕ) : (emptyOp d).val.pointSet = ∅ := by
  simp only [emptyOp, RealRAM.bind_val]

theorem emptyOp_cost_le (d : ℕ) : (emptyOp d).cost ≤ 7 * d + 11 := by
  simp only [emptyOp, RealRAM.bind_cost]
  have h1 := buildInv2PowTableOp_cost (n := evenDim d + 1) (odd_evenDim_add_one d)
  have h2 := evenDim_le d
  omega

/-- Insert a point `p ∈ ℍ^d` into all `3 * (evenDim d + 1)` L-order AVL trees in `O(d^2 log n)`
Real-RAM operations. -/
noncomputable def insertOp (S : HyperbolicANNStruct d) (p : HypSpace d) :
    RealRAM (HyperbolicANNStruct d) :=
  let raw := finBuildOp fun i : Fin 3 ↦ finBuildOp fun j : Fin (evenDim d + 1) ↦
    avlInsertOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
      (LOrderedPoint.mk p) (S.trees i j)
  ⟨{ tblX := S.tblX
     trees := raw.val
     pointSet := @insert _ _ (@Finset.instInsert _ (Classical.decEq _)) p S.pointSet
     valid := fun i j ↦ by
       have hval : raw.val i j = AVLTree.insert (LOrderedPoint.mk p) (S.trees i j) :=
         avlInsertOp_val (fun x y ↦ lOrderCompareOp_eq_compare d i j S.tblX x.point y.point)
           (LOrderedPoint.mk p) (S.trees i j)
       rw [hval]
       exact AVLTree.valid_insert (S.valid i j) _
     sync := fun i j q ↦ by
       classical
       have hval : raw.val i j = AVLTree.insert (LOrderedPoint.mk p) (S.trees i j) :=
         avlInsertOp_val (fun x y ↦ lOrderCompareOp_eq_compare d i j S.tblX x.point y.point)
           (LOrderedPoint.mk p) (S.trees i j)
       rw [hval, AVLTree.elements_insert, Finset.mem_insert, Finset.mem_insert, S.sync i j q]
       constructor <;> rintro (h | h)
       · exact Or.inl (congrArg LOrderedPoint.point h)
       · exact Or.inr h
       · exact Or.inl (LOrderedPoint.ext h)
       · exact Or.inr h }, raw.cost + 1⟩

theorem insertOp_pointSet (S : HyperbolicANNStruct d) (p : HypSpace d) :
    (insertOp S p).val.pointSet =
      @insert _ _ (@Finset.instInsert _ (Classical.decEq _)) p S.pointSet := by
  simp only [insertOp]

theorem insertOp_cost_le (hd : 2 ≤ d) (S : HyperbolicANNStruct d) (p : HypSpace d) :
    (insertOp S p).cost ≤ 1200 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1) := by
  simp only [insertOp]
  set L := Nat.log 2 (S.pointSet.card + 1)
  have htree : ∀ i j,
      (avlInsertOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk p) (S.trees i j)).cost ≤ (64 * d + 110) * (2 * L) + 2 := by
    intro i j
    have h1 := avlInsertOp_cost_le
      (fun x y ↦ lOrderCompareOp_cost_le d i j S.tblX x.point y.point)
      (LOrderedPoint.mk p) (S.valid i j).heightConsistent
    have h2 := S.tree_cachedHeight_le i j
    have h3 : (64 * d + 100 + 10) * (S.trees i j).cachedHeight ≤ (64 * d + 110) * (2 * L) :=
      Nat.mul_le_mul_left _ h2
    omega
  have hbuild : (finBuildOp fun i : Fin 3 ↦ finBuildOp fun j : Fin (evenDim d + 1) ↦
      avlInsertOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk p) (S.trees i j)).cost ≤
      3 * ((evenDim d + 1) * ((64 * d + 110) * (2 * L) + 2)) :=
    finBuildOp_cost_le _ _ fun i ↦ finBuildOp_cost_le _ _ fun j ↦ htree i j
  have htrees : 3 * (evenDim d + 1) ≤ 3 * d + 3 := numShiftedQuadtrees_le d
  have h1 : 3 * ((evenDim d + 1) * ((64 * d + 110) * (2 * L) + 2)) ≤
      (3 * d + 3) * ((64 * d + 110) * (2 * L) + 2) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ htrees
  nlinarith

/-- Remove a point `p ∈ ℍ^d` from all `3 * (evenDim d + 1)` L-order AVL trees in `O(d^2 log n)`
Real-RAM operations. -/
noncomputable def removeOp (S : HyperbolicANNStruct d) (p : HypSpace d) :
    RealRAM (HyperbolicANNStruct d) :=
  let raw := finBuildOp fun i : Fin 3 ↦ finBuildOp fun j : Fin (evenDim d + 1) ↦
    avlEraseOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
      (LOrderedPoint.mk p) (S.trees i j)
  ⟨{ tblX := S.tblX
     trees := raw.val
     pointSet := @Finset.erase _ (Classical.decEq _) S.pointSet p
     valid := fun i j ↦ by
       have hval : raw.val i j = AVLTree.erase (LOrderedPoint.mk p) (S.trees i j) :=
         avlEraseOp_val (fun x y ↦ lOrderCompareOp_eq_compare d i j S.tblX x.point y.point)
           (LOrderedPoint.mk p) (S.trees i j)
       rw [hval]
       exact AVLTree.valid_erase (S.valid i j) _
     sync := fun i j q ↦ by
       classical
       have hval : raw.val i j = AVLTree.erase (LOrderedPoint.mk p) (S.trees i j) :=
         avlEraseOp_val (fun x y ↦ lOrderCompareOp_eq_compare d i j S.tblX x.point y.point)
           (LOrderedPoint.mk p) (S.trees i j)
       rw [hval, AVLTree.elements_erase (S.valid i j).ordered, Finset.mem_erase,
         Finset.mem_erase, S.sync i j q]
       constructor <;> rintro ⟨hne, hmem⟩
       · exact ⟨fun h ↦ hne (LOrderedPoint.ext h), hmem⟩
       · exact ⟨fun h ↦ hne (congrArg LOrderedPoint.point h), hmem⟩ }, raw.cost + 1⟩

theorem removeOp_pointSet (S : HyperbolicANNStruct d) (p : HypSpace d) :
    (removeOp S p).val.pointSet = @Finset.erase _ (Classical.decEq _) S.pointSet p := by
  simp only [removeOp]

theorem removeOp_cost_le (hd : 2 ≤ d) (S : HyperbolicANNStruct d) (p : HypSpace d) :
    (removeOp S p).cost ≤ 1200 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1) := by
  simp only [removeOp]
  set L := Nat.log 2 (S.pointSet.card + 1)
  have htree : ∀ i j,
      (avlEraseOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk p) (S.trees i j)).cost ≤ (64 * d + 110) * (2 * L) + 1 := by
    intro i j
    have h1 := avlEraseOp_cost_le
      (fun x y ↦ lOrderCompareOp_cost_le d i j S.tblX x.point y.point)
      (LOrderedPoint.mk p) (S.valid i j).heightConsistent
    have h2 := S.tree_cachedHeight_le i j
    have h3 : (64 * d + 100 + 10) * (S.trees i j).cachedHeight ≤ (64 * d + 110) * (2 * L) :=
      Nat.mul_le_mul_left _ h2
    omega
  have hbuild : (finBuildOp fun i : Fin 3 ↦ finBuildOp fun j : Fin (evenDim d + 1) ↦
      avlEraseOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk p) (S.trees i j)).cost ≤
      3 * ((evenDim d + 1) * ((64 * d + 110) * (2 * L) + 1)) :=
    finBuildOp_cost_le _ _ fun i ↦ finBuildOp_cost_le _ _ fun j ↦ htree i j
  have htrees : 3 * (evenDim d + 1) ≤ 3 * d + 3 := numShiftedQuadtrees_le d
  have h1 : 3 * ((evenDim d + 1) * ((64 * d + 110) * (2 * L) + 1)) ≤
      (3 * d + 3) * ((64 * d + 110) * (2 * L) + 1) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ htrees
  nlinarith

private noncomputable def buildLoopOp :
    List (HypSpace d) → HyperbolicANNStruct d → RealRAM (HyperbolicANNStruct d)
  | [], S => ⟨S, 0⟩
  | p :: rest, S =>
    RealRAM.bind (insertOp S p) fun S' ↦ buildLoopOp rest S'

private theorem buildLoopOp_mem (pts : List (HypSpace d)) (S : HyperbolicANNStruct d)
    (x : HypSpace d) :
    x ∈ (buildLoopOp pts S).val.pointSet ↔ x ∈ pts ∨ x ∈ S.pointSet := by
  classical
  induction pts generalizing S with
  | nil => simp [buildLoopOp]
  | cons p rest ih =>
    simp only [buildLoopOp, RealRAM.bind_val, ih, insertOp_pointSet, Finset.mem_insert,
      List.mem_cons]
    tauto

private theorem buildLoopOp_cost_le (hd : 2 ≤ d) (pts : List (HypSpace d))
    (S : HyperbolicANNStruct d) (N : ℕ) (hN : S.pointSet.card + pts.length ≤ N) :
    (buildLoopOp pts S).cost ≤ 1200 * d ^ 2 * pts.length * (Nat.log 2 (N + 1) + 1) := by
  classical
  induction pts generalizing S with
  | nil => simp [buildLoopOp]
  | cons p rest ih =>
    simp only [buildLoopOp, RealRAM.bind_cost, List.length_cons] at hN ⊢
    have hins := insertOp_cost_le hd S p
    have hlog_le : Nat.log 2 (S.pointSet.card + 1) ≤ Nat.log 2 (N + 1) :=
      Nat.log_mono_right (by omega)
    have hcard_next : (insertOp S p).val.pointSet.card + rest.length ≤ N := by
      rw [insertOp_pointSet]
      have := Finset.card_insert_le p S.pointSet
      omega
    have hrest := ih (insertOp S p).val hcard_next
    have hstep : 1200 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1) ≤
        1200 * d ^ 2 * (Nat.log 2 (N + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    have hmul : 1200 * d ^ 2 * (rest.length + 1) * (Nat.log 2 (N + 1) + 1) =
        1200 * d ^ 2 * (Nat.log 2 (N + 1) + 1) +
        1200 * d ^ 2 * rest.length * (Nat.log 2 (N + 1) + 1) := by ring
    omega

/-- Build `HyperbolicANNStruct d` for a point list `pts` in `O(d^2 n log n)` Real-RAM operations
(`main.tex:132, 743-744`). -/
noncomputable def buildOp (d : ℕ) (pts : List (HypSpace d)) : RealRAM (HyperbolicANNStruct d) :=
  RealRAM.bind (emptyOp d) fun S0 ↦ buildLoopOp pts S0

theorem buildOp_pointSet (d : ℕ) (pts : List (HypSpace d)) :
    (buildOp d pts).val.pointSet = @List.toFinset _ (Classical.decEq _) pts := by
  classical
  ext x
  simp [buildOp, buildLoopOp_mem, emptyOp_pointSet]

theorem buildOp_cost_le (hd : 2 ≤ d) (pts : List (HypSpace d)) :
    (buildOp d pts).cost ≤
      1200 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) + 7 * d + 11 := by
  simp only [buildOp, RealRAM.bind_cost]
  have h1 := emptyOp_cost_le d
  have h2 := buildLoopOp_cost_le hd pts (emptyOp d).val pts.length (by simp [emptyOp_pointSet])
  omega

private noncomputable def pickCloserPointOp (d : ℕ) (q : HypSpace d)
    (best : Option (HypSpace d × ℝ)) (cand : Option (HypSpace d)) :
    RealRAM (Option (HypSpace d × ℝ)) :=
  match cand with
  | none => ⟨best, 1⟩
  | some c =>
    RealRAM.bind (hypDistKeyOp d q c) fun kc ↦
      match best with
      | none => ⟨some (c, kc), 1⟩
      | some (b, kb) => ⟨if kc < kb then some (c, kc) else some (b, kb), 2⟩

private theorem pickCloserPointOp_cost_le (d : ℕ) (q : HypSpace d)
    (best : Option (HypSpace d × ℝ)) (cand : Option (HypSpace d)) :
    (pickCloserPointOp d q best cand).cost ≤ 4 * d + 8 := by
  cases cand with
  | none => simp [pickCloserPointOp]
  | some c =>
    simp only [pickCloserPointOp, RealRAM.bind_cost]
    have := hypDistKeyOp_cost_le d q c
    cases best with
    | none => dsimp only; omega
    | some p => dsimp only; omega

private def BestPointInv (q : HypSpace d) (P : Finset (HypSpace d))
    (best : Option (HypSpace d × ℝ)) : Prop :=
  ∀ b kb, best = some (b, kb) → b ∈ P ∧ kb = hypDistKey q b

private theorem pickCloserPointOp_spec (q : HypSpace d) (P : Finset (HypSpace d))
    {best : Option (HypSpace d × ℝ)} {cand : Option (HypSpace d)}
    (hbest : BestPointInv q P best) (hcand : ∀ c, cand = some c → c ∈ P) :
    let res := (pickCloserPointOp d q best cand).val
    BestPointInv q P res ∧
    (∀ b kb, best = some (b, kb) → ∃ b' kb', res = some (b', kb') ∧ kb' ≤ kb) ∧
    (∀ c, cand = some c → ∃ b' kb', res = some (b', kb') ∧ kb' ≤ hypDistKey q c) := by
  cases cand with
  | none =>
    simp only [pickCloserPointOp]
    exact ⟨hbest, fun b kb hb ↦ ⟨b, kb, hb, le_rfl⟩, (fun _ hc ↦ by cases hc)⟩
  | some c =>
    simp only [pickCloserPointOp, RealRAM.bind_val, hypDistKeyOp_val]
    have hcP : c ∈ P := hcand c rfl
    cases best with
    | none =>
      refine ⟨fun b kb h ↦ ?_, (fun _ _ h ↦ by cases h), fun c' hc' ↦ ?_⟩
      · cases h; exact ⟨hcP, rfl⟩
      · cases hc'; exact ⟨c, hypDistKey q c, rfl, le_rfl⟩
    | some pair =>
      rcases pair with ⟨b, kb⟩
      obtain ⟨hbP, hkb⟩ := hbest b kb rfl
      by_cases hlt : hypDistKey q c < kb
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun b' kb' h ↦ ?_, fun b0 kb0 h0 ↦ ?_, fun c' hc' ↦ ?_⟩
        · cases h; exact ⟨hcP, rfl⟩
        · cases h0; exact ⟨c, hypDistKey q c, rfl, hlt.le⟩
        · cases hc'; exact ⟨c, hypDistKey q c, rfl, le_rfl⟩
      · simp only [hlt, ↓reduceIte]
        refine ⟨fun b' kb' h ↦ ?_, fun b0 kb0 h0 ↦ ?_, fun c' hc' ↦ ?_⟩
        · cases h; exact ⟨hbP, hkb⟩
        · cases h0; exact ⟨b, kb, rfl, le_rfl⟩
        · cases hc'; exact ⟨b, kb, rfl, not_lt.mp hlt⟩

private noncomputable def queryTreeStepOp (S : HyperbolicANNStruct d) (q : HypSpace d)
    (i : Fin 3) (j : Fin (evenDim d + 1)) (best : Option (HypSpace d × ℝ)) :
    RealRAM (Option (HypSpace d × ℝ)) :=
  RealRAM.bind
    (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
      (LOrderedPoint.mk q) (S.trees i j)) fun pred ↦
    RealRAM.bind (pickCloserPointOp d q best (pred.map LOrderedPoint.point)) fun best1 ↦
      RealRAM.bind
        (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
          (LOrderedPoint.mk q) (S.trees i j)) fun succ ↦
        pickCloserPointOp d q best1 (succ.map LOrderedPoint.point)

private theorem queryTreeStepOp_cost_le (S : HyperbolicANNStruct d) (q : HypSpace d)
    (i : Fin 3) (j : Fin (evenDim d + 1)) (best : Option (HypSpace d × ℝ)) :
    (queryTreeStepOp S q i j best).cost ≤
      2 * ((64 * d + 102) * (2 * Nat.log 2 (S.pointSet.card + 1)) + 1) + 2 * (4 * d + 8) := by
  simp only [queryTreeStepOp, RealRAM.bind_cost]
  set pred := (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
    (LOrderedPoint.mk q) (S.trees i j)).val
  set best1 := (pickCloserPointOp d q best (pred.map LOrderedPoint.point)).val
  set succ := (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
    (LOrderedPoint.mk q) (S.trees i j)).val
  have hpred := avlPredLEOp_cost_le
    (fun x y ↦ lOrderCompareOp_cost_le d i j S.tblX x.point y.point)
    (LOrderedPoint.mk q) (S.valid i j).heightConsistent
  have hsucc := avlSuccGEOp_cost_le
    (fun x y ↦ lOrderCompareOp_cost_le d i j S.tblX x.point y.point)
    (LOrderedPoint.mk q) (S.valid i j).heightConsistent
  have hht := S.tree_cachedHeight_le i j
  have h1 := pickCloserPointOp_cost_le d q best (pred.map LOrderedPoint.point)
  have h2 := pickCloserPointOp_cost_le d q best1 (succ.map LOrderedPoint.point)
  have hmul : (64 * d + 100 + 2) * (S.trees i j).cachedHeight ≤
      (64 * d + 102) * (2 * Nat.log 2 (S.pointSet.card + 1)) := Nat.mul_le_mul_left _ hht
  omega

private theorem queryTreeStepOp_spec (S : HyperbolicANNStruct d) (q : HypSpace d)
    (i : Fin 3) (j : Fin (evenDim d + 1)) {best : Option (HypSpace d × ℝ)}
    (hbest : BestPointInv q S.pointSet best) :
    let res := (queryTreeStepOp S q i j best).val
    BestPointInv q S.pointSet res ∧
    (∀ b kb, best = some (b, kb) → ∃ b' kb', res = some (b', kb') ∧ kb' ≤ kb) ∧
    (∀ m, (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk q) (S.trees i j)).val = some m →
      ∃ b' kb', res = some (b', kb') ∧ kb' ≤ hypDistKey q m.point) ∧
    (∀ m, (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk q) (S.trees i j)).val = some m →
      ∃ b' kb', res = some (b', kb') ∧ kb' ≤ hypDistKey q m.point) := by
  simp only [queryTreeStepOp, RealRAM.bind_val]
  set pred := (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
    (LOrderedPoint.mk q) (S.trees i j)).val
  set succ := (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
    (LOrderedPoint.mk q) (S.trees i j)).val
  have hpred_mem : ∀ c, pred.map LOrderedPoint.point = some c → c ∈ S.pointSet := by
    intro c hc
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hsp := avlPredLEOp_spec (fun x y ↦ lOrderCompareOp_eq_compare d i j S.tblX x.point y.point)
      (LOrderedPoint.mk q) (S.valid i j).ordered
    have hm' : (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk q) (S.trees i j)).val = some m := hm
    rw [hm'] at hsp
    exact (S.sync i j m.point).mp hsp.1
  have hsucc_mem : ∀ c, succ.map LOrderedPoint.point = some c → c ∈ S.pointSet := by
    intro c hc
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hsp := avlSuccGEOp_spec (fun x y ↦ lOrderCompareOp_eq_compare d i j S.tblX x.point y.point)
      (LOrderedPoint.mk q) (S.valid i j).ordered
    have hm' : (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
        (LOrderedPoint.mk q) (S.trees i j)).val = some m := hm
    rw [hm'] at hsp
    exact (S.sync i j m.point).mp hsp.1
  obtain ⟨hinv1, hmon1, hcand1⟩ := pickCloserPointOp_spec q S.pointSet hbest hpred_mem
  obtain ⟨hinv2, hmon2, hcand2⟩ := pickCloserPointOp_spec q S.pointSet hinv1 hsucc_mem
  refine ⟨hinv2, fun b kb hb ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨b1, kb1, h1, hle1⟩ := hmon1 b kb hb
    obtain ⟨b2, kb2, h2, hle2⟩ := hmon2 b1 kb1 h1
    exact ⟨b2, kb2, h2, hle2.trans hle1⟩
  · obtain ⟨b1, kb1, h1, hle1⟩ := hcand1 m.point (by simp [pred, hm])
    obtain ⟨b2, kb2, h2, hle2⟩ := hmon2 b1 kb1 h1
    exact ⟨b2, kb2, h2, hle2.trans hle1⟩
  · exact hcand2 m.point (by simp [succ, hm])

private noncomputable def queryLoopOp (S : HyperbolicANNStruct d) (q : HypSpace d) :
    RealRAM (Option (HypSpace d × ℝ)) :=
  finLoopOp
    (fun i acc ↦ finLoopOp (fun j ↦ queryTreeStepOp S q i j) acc (evenDim d + 1) le_rfl)
    none 3 le_rfl

/-- Query a `64 * d * √d`-approximate nearest neighbour of `q` in `S.pointSet` in `O(d^2 log n)`
Real-RAM operations (`main.tex:132, 746-750`). -/
noncomputable def queryOp (S : HyperbolicANNStruct d) (q : HypSpace d) :
    RealRAM (Option (HypSpace d)) :=
  RealRAM.bind (queryLoopOp S q) fun best ↦ ⟨best.map Prod.fst, 1⟩

theorem queryOp_cost_le (hd : 2 ≤ d) (S : HyperbolicANNStruct d) (q : HypSpace d) :
    (queryOp S q).cost ≤ 2400 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1) := by
  simp only [queryOp, queryLoopOp, RealRAM.bind_cost]
  set B := 2 * ((64 * d + 102) * (2 * Nat.log 2 (S.pointSet.card + 1)) + 1) + 2 * (4 * d + 8)
  have hloop : (finLoopOp
      (fun i acc ↦ finLoopOp (fun j ↦ queryTreeStepOp S q i j) acc (evenDim d + 1) le_rfl)
      none 3 le_rfl).cost ≤ 3 * ((evenDim d + 1) * B) :=
    finLoopOp_cost_le _ none ((evenDim d + 1) * B)
      (fun i acc ↦ finLoopOp_cost_le _ acc B (fun j _ ↦ queryTreeStepOp_cost_le S q i j _)
        (evenDim d + 1) le_rfl) 3 le_rfl
  have htrees : 3 * (evenDim d + 1) ≤ 3 * d + 3 := numShiftedQuadtrees_le d
  have h1 : 3 * ((evenDim d + 1) * B) ≤ (3 * d + 3) * B := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right B htrees
  set L := Nat.log 2 (S.pointSet.card + 1)
  have hbound : (finLoopOp
      (fun i acc ↦ finLoopOp (fun j ↦ queryTreeStepOp S q i j) acc (evenDim d + 1) le_rfl)
      none 3 le_rfl).cost + 1 ≤
      (3 * d + 3) * (2 * ((64 * d + 102) * (2 * L) + 1) + 2 * (4 * d + 8)) + 1 := by
    change _ ≤ (3 * d + 3) * B + 1
    omega
  refine hbound.trans ?_
  have hA : (3 * d + 3) * (4 * (64 * d + 102)) ≤ 2400 * d ^ 2 := by nlinarith
  have hAL : (3 * d + 3) * (4 * (64 * d + 102)) * L ≤ 2400 * d ^ 2 * L :=
    Nat.mul_le_mul_right L hA
  have hB0 : (3 * d + 3) * (8 * d + 18) + 1 ≤ 2400 * d ^ 2 := by nlinarith
  linarith

private theorem queryLoopOp_spec (S : HyperbolicANNStruct d) (q : HypSpace d) :
    let res := (queryLoopOp S q).val
    BestPointInv q S.pointSet res ∧
    ∀ (i : Fin 3) (j : Fin (evenDim d + 1)),
      (∀ m, (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
          (LOrderedPoint.mk q) (S.trees i j)).val = some m →
        ∃ b kb, res = some (b, kb) ∧ kb ≤ hypDistKey q m.point) ∧
      (∀ m, (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
          (LOrderedPoint.mk q) (S.trees i j)).val = some m →
        ∃ b kb, res = some (b, kb) ∧ kb ≤ hypDistKey q m.point) := by
  have hinner : ∀ (i : Fin 3) (k : ℕ) (hk : k ≤ evenDim d + 1)
      (init : Option (HypSpace d × ℝ)), BestPointInv q S.pointSet init →
      let res := (finLoopOp (fun j ↦ queryTreeStepOp S q i j) init k hk).val
      BestPointInv q S.pointSet res ∧
      (∀ b kb, init = some (b, kb) → ∃ b' kb', res = some (b', kb') ∧ kb' ≤ kb) ∧
      ∀ j : Fin (evenDim d + 1), j.val < k →
        (∀ m, (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
            (LOrderedPoint.mk q) (S.trees i j)).val = some m →
          ∃ b kb, res = some (b, kb) ∧ kb ≤ hypDistKey q m.point) ∧
        (∀ m, (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
            (LOrderedPoint.mk q) (S.trees i j)).val = some m →
          ∃ b kb, res = some (b, kb) ∧ kb ≤ hypDistKey q m.point) := by
    intro i k
    induction k with
    | zero =>
      intro _ init hinit
      exact ⟨hinit, fun b kb h ↦ ⟨b, kb, h, le_rfl⟩, fun j hj ↦ by omega⟩
    | succ k ih =>
      intro hk init hinit
      simp only [finLoopOp, RealRAM.bind_val]
      obtain ⟨hinv1, hmon1, hcov1⟩ := ih (by omega) init hinit
      have hk_lt : k < evenDim d + 1 := by omega
      obtain ⟨hinv2, hmon2, hpred2, hsucc2⟩ :=
        queryTreeStepOp_spec S q i ⟨k, hk_lt⟩ hinv1
      refine ⟨hinv2, fun b kb h ↦ ?_, fun j hj ↦ ?_⟩
      · obtain ⟨b1, kb1, h1, hle1⟩ := hmon1 b kb h
        obtain ⟨b2, kb2, h2, hle2⟩ := hmon2 b1 kb1 h1
        exact ⟨b2, kb2, h2, hle2.trans hle1⟩
      · by_cases hjk : j.val < k
        · obtain ⟨hp, hs⟩ := hcov1 j hjk
          refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
          · obtain ⟨b1, kb1, h1, hle1⟩ := hp m hm
            obtain ⟨b2, kb2, h2, hle2⟩ := hmon2 b1 kb1 h1
            exact ⟨b2, kb2, h2, hle2.trans hle1⟩
          · obtain ⟨b1, kb1, h1, hle1⟩ := hs m hm
            obtain ⟨b2, kb2, h2, hle2⟩ := hmon2 b1 kb1 h1
            exact ⟨b2, kb2, h2, hle2.trans hle1⟩
        · have hj_eq : j = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
          subst hj_eq
          exact ⟨hpred2, hsucc2⟩
  have houter : ∀ (k : ℕ) (hk : k ≤ 3),
      let res := (finLoopOp
        (fun i acc ↦ finLoopOp (fun j ↦ queryTreeStepOp S q i j) acc (evenDim d + 1) le_rfl)
        none k hk).val
      BestPointInv q S.pointSet res ∧
      ∀ (i : Fin 3), i.val < k → ∀ (j : Fin (evenDim d + 1)),
        (∀ m, (avlPredLEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
            (LOrderedPoint.mk q) (S.trees i j)).val = some m →
          ∃ b kb, res = some (b, kb) ∧ kb ≤ hypDistKey q m.point) ∧
        (∀ m, (avlSuccGEOp (fun x y ↦ lOrderCompareOp d i j S.tblX x.point y.point)
            (LOrderedPoint.mk q) (S.trees i j)).val = some m →
          ∃ b kb, res = some (b, kb) ∧ kb ≤ hypDistKey q m.point) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨(fun _ _ h ↦ by cases h), fun i hi ↦ by omega⟩
    | succ k ih =>
      intro hk
      simp only [finLoopOp, RealRAM.bind_val]
      obtain ⟨hinv1, hcov1⟩ := ih (by omega)
      have hk_lt : k < 3 := by omega
      obtain ⟨hinv2, hmon2, hcov2⟩ := hinner ⟨k, hk_lt⟩ (evenDim d + 1) le_rfl _ hinv1
      refine ⟨hinv2, fun i hi j ↦ ?_⟩
      by_cases hik : i.val < k
      · obtain ⟨hp, hs⟩ := hcov1 i hik j
        refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · obtain ⟨b1, kb1, h1, hle1⟩ := hp m hm
          obtain ⟨b2, kb2, h2, hle2⟩ := hmon2 b1 kb1 h1
          exact ⟨b2, kb2, h2, hle2.trans hle1⟩
        · obtain ⟨b1, kb1, h1, hle1⟩ := hs m hm
          obtain ⟨b2, kb2, h2, hle2⟩ := hmon2 b1 kb1 h1
          exact ⟨b2, kb2, h2, hle2.trans hle1⟩
      · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
        subst hi_eq
        exact hcov2 j j.isLt
  obtain ⟨hinv, hcov⟩ := houter 3 le_rfl
  exact ⟨hinv, fun i j ↦ hcov i i.isLt j⟩

/-- **Correctness of `queryOp` (`main.tex:746-750`)**: for `d ≥ 2` and any nonempty point set
`S.pointSet`, `queryOp S q` returns `some p` where `p` is a `64 * d * √d`-approximate nearest
neighbour of `q` in `S.pointSet`. -/
theorem queryOp_spec (hd : 2 ≤ d) (S : HyperbolicANNStruct d) (hne : S.pointSet.Nonempty)
    (q : HypSpace d) :
    ∃ p : HypSpace d,
      (queryOp S q).val = some p ∧
      IsApproxNearestNeighbour (64 * (d : ℝ) * √(d : ℝ)) S.pointSet q p := by
  obtain ⟨hinv, hcov⟩ := queryLoopOp_spec S q
  obtain ⟨a0, ha0⟩ := hne
  have hsome : ∃ b kb, (queryLoopOp S q).val = some (b, kb) := by
    let i0 : Fin 3 := ⟨0, by decide⟩
    let j0 : Fin (evenDim d + 1) := ⟨0, Nat.succ_pos _⟩
    have hmem0 : LOrderedPoint.mk (i := i0) (j := j0) a0 ∈ (S.trees i0 j0).elements :=
      (S.sync i0 j0 a0).mpr ha0
    have hps := pred_or_succ_mem_of_ordConnected
      (q := LOrderedPoint.mk (i := i0) (j := j0) q)
      (fun x y ↦ lOrderCompareOp_eq_compare d i0 j0 S.tblX x.point y.point)
      (S.valid i0 j0).ordered Set.ordConnected_univ (Set.mem_univ _) (Set.mem_univ _) hmem0
    rcases hps with ⟨m, hm, _, _⟩ | ⟨m, hm, _, _⟩
    · obtain ⟨b, kb, hres, _⟩ := (hcov i0 j0).1 m hm
      exact ⟨b, kb, hres⟩
    · obtain ⟨b, kb, hres, _⟩ := (hcov i0 j0).2 m hm
      exact ⟨b, kb, hres⟩
  obtain ⟨p, kp, hres⟩ := hsome
  obtain ⟨hp_mem, hkp_eq⟩ := hinv p kp hres
  refine ⟨p, ?_, hp_mem, fun a ha ↦ ?_⟩
  · simp [queryOp, hres]
  · by_cases hqa : q = a
    · subst hqa
      let i0 : Fin 3 := ⟨0, by decide⟩
      let j0 : Fin (evenDim d + 1) := ⟨0, Nat.succ_pos _⟩
      have hpred := avlPredLEOp_spec
        (fun x y ↦ lOrderCompareOp_eq_compare d i0 j0 S.tblX x.point y.point)
        (LOrderedPoint.mk (i := i0) (j := j0) q) (S.valid i0 j0).ordered
      have hq_mem : LOrderedPoint.mk (i := i0) (j := j0) q ∈ (S.trees i0 j0).elements :=
        (S.sync i0 j0 q).mpr ha
      cases hpr : (avlPredLEOp (fun x y ↦ lOrderCompareOp d i0 j0 S.tblX x.point y.point)
          (LOrderedPoint.mk q) (S.trees i0 j0)).val with
      | none =>
        rw [hpr] at hpred
        exact absurd (hpred _ hq_mem) (lt_irrefl _)
      | some m =>
        rw [hpr] at hpred
        have hm_eq : m = LOrderedPoint.mk q := le_antisymm hpred.2.1 (hpred.2.2 _ hq_mem le_rfl)
        obtain ⟨b', kb', hres', hle⟩ := (hcov i0 j0).1 m hpr
        rw [hres] at hres'
        cases hres'
        rw [hkp_eq, hm_eq] at hle
        have hdist : dist q p ≤ dist q q := (dist_le_dist_iff_hypDistKey_le q p q q).mpr hle
        simp only [dist_self, mul_zero] at hdist ⊢
        exact hdist
    · obtain ⟨i, j, ℓ, b, a_vec, hqC, haC, hdiam⟩ := shiftedQuadtrees_cover_pair hd hqa
      set C := shiftedCell d i j ℓ b a_vec
      have hord := shiftedCell_ordConnected hd i j ℓ b a_vec
      have ha_mem : LOrderedPoint.mk (i := i) (j := j) a ∈ (S.trees i j).elements :=
        (S.sync i j a).mpr ha
      have hps := pred_or_succ_mem_of_ordConnected
        (fun x y ↦ lOrderCompareOp_eq_compare d i j S.tblX x.point y.point)
        (S.valid i j).ordered hord hqC haC ha_mem
      have hex_m : ∃ m : LOrderedPoint d i j, m.point ∈ C.toSet ∧ dist q p ≤ dist q m.point := by
        rcases hps with ⟨m, hm, _, hmC⟩ | ⟨m, hm, _, hmC⟩
        · obtain ⟨b', kb', hres', hle⟩ := (hcov i j).1 m hm
          rw [hres] at hres'; cases hres'
          rw [hkp_eq] at hle
          exact ⟨m, hmC, (dist_le_dist_iff_hypDistKey_le q p q m.point).mpr hle⟩
        · obtain ⟨b', kb', hres', hle⟩ := (hcov i j).2 m hm
          rw [hres] at hres'; cases hres'
          rw [hkp_eq] at hle
          exact ⟨m, hmC, (dist_le_dist_iff_hypDistKey_le q p q m.point).mpr hle⟩
      obtain ⟨m, hmC, hdist_le⟩ := hex_m
      have hdist_diam : dist q m.point ≤ Metric.diam C.toSet :=
        Metric.dist_le_diam_of_mem (Horobox.isBounded_toSet hd C) hqC hmC
      exact hdist_le.trans (hdist_diam.trans hdiam)

end HyperbolicANNStruct

end DynamicANN

/-! ### `O(d^2 n log n)` approximate closest pair and Theorem `thm:applications` -/

section ClosestPairAndMainTheorem

variable {d : ℕ}

private noncomputable def pickCloserPairOp (d : ℕ)
    (best : Option (HypSpace d × HypSpace d × ℝ)) (u v : HypSpace d) :
    RealRAM (Option (HypSpace d × HypSpace d × ℝ)) :=
  RealRAM.bind (hypDistKeyOp d u v) fun k ↦
    match best with
    | none => ⟨some (u, v, k), 1⟩
    | some (b1, b2, kb) => ⟨if k < kb then some (u, v, k) else some (b1, b2, kb), 2⟩

private theorem pickCloserPairOp_cost_le (d : ℕ)
    (best : Option (HypSpace d × HypSpace d × ℝ)) (u v : HypSpace d) :
    (pickCloserPairOp d best u v).cost ≤ 4 * d + 8 := by
  simp only [pickCloserPairOp, RealRAM.bind_cost]
  have := hypDistKeyOp_cost_le d u v
  cases best with
  | none => dsimp only; omega
  | some p => dsimp only; omega

private def BestPairInv (P : Finset (HypSpace d))
    (best : Option (HypSpace d × HypSpace d × ℝ)) : Prop :=
  ∀ a b kb, best = some (a, b, kb) → a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ kb = hypDistKey a b

private theorem pickCloserPairOp_spec (P : Finset (HypSpace d))
    {best : Option (HypSpace d × HypSpace d × ℝ)} {u v : HypSpace d}
    (hbest : BestPairInv P best) (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) :
    let res := (pickCloserPairOp d best u v).val
    BestPairInv P res ∧
    (∀ a b kb, best = some (a, b, kb) → ∃ a' b' kb', res = some (a', b', kb') ∧ kb' ≤ kb) ∧
    (∃ a' b' kb', res = some (a', b', kb') ∧ kb' ≤ hypDistKey u v) := by
  simp only [pickCloserPairOp, RealRAM.bind_val, hypDistKeyOp_val]
  cases best with
  | none =>
    refine ⟨fun a b kb h ↦ ?_, (fun _ _ _ h ↦ by cases h), ⟨u, v, hypDistKey u v, rfl, le_rfl⟩⟩
    cases h; exact ⟨hu, hv, huv, rfl⟩
  | some triple =>
    rcases triple with ⟨a, b, kb⟩
    obtain ⟨haP, hbP, hab, hkb⟩ := hbest a b kb rfl
    by_cases hlt : hypDistKey u v < kb
    · simp only [hlt, ↓reduceIte]
      refine ⟨fun a' b' kb' h ↦ ?_, fun a0 b0 kb0 h0 ↦ ?_, ⟨u, v, hypDistKey u v, rfl, le_rfl⟩⟩
      · cases h; exact ⟨hu, hv, huv, rfl⟩
      · cases h0; exact ⟨u, v, hypDistKey u v, rfl, hlt.le⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨fun a' b' kb' h ↦ ?_, fun a0 b0 kb0 h0 ↦ ?_, ⟨a, b, kb, rfl, not_lt.mp hlt⟩⟩
      · cases h; exact ⟨haP, hbP, hab, hkb⟩
      · cases h0; exact ⟨a, b, kb, rfl, le_rfl⟩

private noncomputable def scanAdjPairsOp {i : Fin 3} {j : Fin (evenDim d + 1)} :
    List (LOrderedPoint d i j) → Option (HypSpace d × HypSpace d × ℝ) →
      RealRAM (Option (HypSpace d × HypSpace d × ℝ))
  | [], best => ⟨best, 1⟩
  | [_], best => ⟨best, 1⟩
  | u :: v :: rest, best =>
    RealRAM.bind (pickCloserPairOp d best u.point v.point) fun best' ↦
      scanAdjPairsOp (v :: rest) best'

private theorem scanAdjPairsOp_cost_le {i : Fin 3} {j : Fin (evenDim d + 1)}
    (L : List (LOrderedPoint d i j)) (best : Option (HypSpace d × HypSpace d × ℝ)) :
    (scanAdjPairsOp L best).cost ≤ (4 * d + 8) * L.length + 1 := by
  induction L generalizing best with
  | nil => simp [scanAdjPairsOp]
  | cons u tl ih =>
    cases tl with
    | nil => simp [scanAdjPairsOp]
    | cons v rest =>
      simp only [scanAdjPairsOp, RealRAM.bind_cost, List.length_cons]
      have h1 := pickCloserPairOp_cost_le d best u.point v.point
      have h2 := ih (pickCloserPairOp d best u.point v.point).val
      simp only [List.length_cons] at h2
      nlinarith

private theorem scanAdjPairsOp_spec {i : Fin 3} {j : Fin (evenDim d + 1)}
    (P : Finset (HypSpace d)) (L : List (LOrderedPoint d i j))
    (hL_mem : ∀ x ∈ L, x.point ∈ P) (hL_pw : List.Pairwise (· < ·) L)
    {best : Option (HypSpace d × HypSpace d × ℝ)} (hbest : BestPairInv P best) :
    let res := (scanAdjPairsOp L best).val
    BestPairInv P res ∧
    (∀ a b kb, best = some (a, b, kb) → ∃ a' b' kb', res = some (a', b', kb') ∧ kb' ≤ kb) ∧
    (∀ (k : ℕ) (hk : k + 1 < L.length),
      ∃ a' b' kb', res = some (a', b', kb') ∧
        kb' ≤ hypDistKey (L[k]'(by omega)).point L[k + 1].point) := by
  induction L generalizing best with
  | nil =>
    exact ⟨hbest, fun a b kb h ↦ ⟨a, b, kb, h, le_rfl⟩, fun k hk ↦ by simp at hk⟩
  | cons u tl ih =>
    cases tl with
    | nil =>
      exact ⟨hbest, fun a b kb h ↦ ⟨a, b, kb, h, le_rfl⟩, fun k hk ↦ by simp at hk⟩
    | cons v rest =>
      simp only [scanAdjPairsOp, RealRAM.bind_val]
      have huP : u.point ∈ P := hL_mem u (by simp)
      have hvP : v.point ∈ P := hL_mem v (by simp)
      have huv_lt : u < v := (List.pairwise_cons.mp hL_pw).1 v (by simp)
      have huv_ne : u.point ≠ v.point :=
        fun h ↦ lt_irrefl v (by rwa [LOrderedPoint.ext h] at huv_lt)
      obtain ⟨hinv1, hmon1, hcur1⟩ := pickCloserPairOp_spec P hbest huP hvP huv_ne
      obtain ⟨hinv2, hmon2, hrest2⟩ :=
        ih (fun x hx ↦ hL_mem x (List.mem_cons_of_mem u hx))
          (List.pairwise_cons.mp hL_pw).2 hinv1
      refine ⟨hinv2, fun a b kb h ↦ ?_, fun k hk ↦ ?_⟩
      · obtain ⟨a1, b1, kb1, h1, hle1⟩ := hmon1 a b kb h
        obtain ⟨a2, b2, kb2, h2, hle2⟩ := hmon2 a1 b1 kb1 h1
        exact ⟨a2, b2, kb2, h2, hle2.trans hle1⟩
      · cases k with
        | zero =>
          obtain ⟨a1, b1, kb1, h1, hle1⟩ := hcur1
          obtain ⟨a2, b2, kb2, h2, hle2⟩ := hmon2 a1 b1 kb1 h1
          exact ⟨a2, b2, kb2, h2, hle2.trans hle1⟩
        | succ k' =>
          have hk' : k' + 1 < (v :: rest).length := by simp at hk ⊢; omega
          simpa using hrest2 k' hk'

private noncomputable def scanTreePairsOp (S : HyperbolicANNStruct d)
    (i : Fin 3) (j : Fin (evenDim d + 1)) (best : Option (HypSpace d × HypSpace d × ℝ)) :
    RealRAM (Option (HypSpace d × HypSpace d × ℝ)) :=
  RealRAM.bind (avlInOrderAuxOp (S.trees i j) []) fun L ↦ scanAdjPairsOp L best

private theorem scanTreePairsOp_cost_le (S : HyperbolicANNStruct d)
    (i : Fin 3) (j : Fin (evenDim d + 1)) (best : Option (HypSpace d × HypSpace d × ℝ)) :
    (scanTreePairsOp S i j best).cost ≤ (4 * d + 10) * S.pointSet.card + 2 := by
  simp only [scanTreePairsOp, RealRAM.bind_cost, avlInOrderAuxOp_cost]
  have h1 := scanAdjPairsOp_cost_le (avlInOrderAuxOp (S.trees i j) []).val best
  rw [avlInOrderAuxOp_length] at h1
  rw [S.tree_numNodes_eq i j] at h1 ⊢
  nlinarith

private noncomputable def scanAllTreesPairsOp (S : HyperbolicANNStruct d) :
    RealRAM (Option (HypSpace d × HypSpace d × ℝ)) :=
  finLoopOp
    (fun i acc ↦ finLoopOp (fun j ↦ scanTreePairsOp S i j) acc (evenDim d + 1) le_rfl)
    none 3 le_rfl

/-- `O(d^2 n log n)` Real-RAM algorithm returning a `64 * d * √d`-approximate closest pair of a
finite point list `pts` in `ℍ^d` (`main.tex:131, 752-755`). -/
noncomputable def approxClosestPairOp (d : ℕ) (pts : List (HypSpace d)) :
    RealRAM (Option (HypSpace d × HypSpace d)) :=
  RealRAM.bind (HyperbolicANNStruct.buildOp d pts) fun S ↦
    RealRAM.bind (scanAllTreesPairsOp S) fun best ↦
      ⟨best.map fun t ↦ (t.1, t.2.1), 1⟩

theorem approxClosestPairOp_cost_le (hd : 2 ≤ d) (pts : List (HypSpace d)) :
    (approxClosestPairOp d pts).cost ≤
      1300 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) + 20 * d + 20 := by
  classical
  simp only [approxClosestPairOp, scanAllTreesPairsOp, RealRAM.bind_cost]
  have hbuild := HyperbolicANNStruct.buildOp_cost_le hd pts
  set S := (HyperbolicANNStruct.buildOp d pts).val
  have hcard : S.pointSet.card ≤ pts.length := by
    rw [HyperbolicANNStruct.buildOp_pointSet]
    exact List.toFinset_card_le pts
  set B := (4 * d + 10) * pts.length + 2
  have hscan : (finLoopOp
      (fun i acc ↦ finLoopOp (fun j ↦ scanTreePairsOp S i j) acc (evenDim d + 1) le_rfl)
      none 3 le_rfl).cost ≤ 3 * ((evenDim d + 1) * B) :=
    finLoopOp_cost_le _ none ((evenDim d + 1) * B)
      (fun i acc ↦ finLoopOp_cost_le _ acc B
        (fun j _ ↦ (scanTreePairsOp_cost_le S i j _).trans
          (by have := Nat.mul_le_mul_left (4 * d + 10) hcard; omega))
        (evenDim d + 1) le_rfl) 3 le_rfl
  have htrees : 3 * (evenDim d + 1) ≤ 3 * d + 3 := numShiftedQuadtrees_le d
  have h1 : 3 * ((evenDim d + 1) * B) ≤ (3 * d + 3) * B := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right B htrees
  have hbound : (HyperbolicANNStruct.buildOp d pts).cost +
      ((finLoopOp
        (fun i acc ↦ finLoopOp (fun j ↦ scanTreePairsOp S i j) acc (evenDim d + 1) le_rfl)
        none 3 le_rfl).cost + 1) ≤
      (1200 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) + 7 * d + 11) +
        (3 * d + 3) * ((4 * d + 10) * pts.length + 2) + 1 := by
    change _ ≤ _ + (3 * d + 3) * B + 1
    omega
  refine hbound.trans ?_
  have h41 : (3 * d + 3) * (4 * d + 10) ≤ 100 * d ^ 2 := by nlinarith
  have h41n : (3 * d + 3) * (4 * d + 10) * pts.length ≤ 100 * d ^ 2 * pts.length :=
    Nat.mul_le_mul_right pts.length h41
  have hnl2 : 100 * d ^ 2 * pts.length ≤
      100 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  linarith

private theorem scanAllTreesPairsOp_spec (S : HyperbolicANNStruct d) :
    let res := (scanAllTreesPairsOp S).val
    BestPairInv S.pointSet res ∧
    ∀ (i : Fin 3) (j : Fin (evenDim d + 1)),
      let L := (avlInOrderAuxOp (S.trees i j) []).val
      ∀ (k : ℕ) (hk : k + 1 < L.length),
        ∃ a b kb, res = some (a, b, kb) ∧
          kb ≤ hypDistKey (L[k]'(by omega)).point L[k + 1].point := by
  have hstep : ∀ (i : Fin 3) (j : Fin (evenDim d + 1))
      (best : Option (HypSpace d × HypSpace d × ℝ)),
      BestPairInv S.pointSet best →
      let res := (scanTreePairsOp S i j best).val
      BestPairInv S.pointSet res ∧
      (∀ a b kb, best = some (a, b, kb) → ∃ a' b' kb', res = some (a', b', kb') ∧ kb' ≤ kb) ∧
      ∀ (k : ℕ) (hk : k + 1 < (avlInOrderAuxOp (S.trees i j) []).val.length),
        ∃ a' b' kb', res = some (a', b', kb') ∧
          kb' ≤ hypDistKey ((avlInOrderAuxOp (S.trees i j) []).val[k]'(by omega)).point
            (avlInOrderAuxOp (S.trees i j) []).val[k + 1].point := by
    intro i j best hbest
    simp only [scanTreePairsOp, RealRAM.bind_val]
    exact scanAdjPairsOp_spec S.pointSet _
      (fun x hx ↦ (S.sync i j x.point).mp ((avlInOrderAuxOp_mem (S.trees i j) x).mp hx))
      (avlInOrderAuxOp_pairwise (S.valid i j).ordered) hbest
  have hinner : ∀ (i : Fin 3) (k : ℕ) (hk : k ≤ evenDim d + 1)
      (init : Option (HypSpace d × HypSpace d × ℝ)), BestPairInv S.pointSet init →
      let res := (finLoopOp (fun j ↦ scanTreePairsOp S i j) init k hk).val
      BestPairInv S.pointSet res ∧
      (∀ a b kb, init = some (a, b, kb) → ∃ a' b' kb', res = some (a', b', kb') ∧ kb' ≤ kb) ∧
      ∀ (j : Fin (evenDim d + 1)), j.val < k →
        ∀ (m : ℕ) (hm : m + 1 < (avlInOrderAuxOp (S.trees i j) []).val.length),
          ∃ a b kb, res = some (a, b, kb) ∧
            kb ≤ hypDistKey ((avlInOrderAuxOp (S.trees i j) []).val[m]'(by omega)).point
              (avlInOrderAuxOp (S.trees i j) []).val[m + 1].point := by
    intro i k
    induction k with
    | zero =>
      intro _ init hinit
      exact ⟨hinit, fun a b kb h ↦ ⟨a, b, kb, h, le_rfl⟩, fun j hj ↦ by omega⟩
    | succ k ih =>
      intro hk init hinit
      simp only [finLoopOp, RealRAM.bind_val]
      obtain ⟨hinv1, hmon1, hcov1⟩ := ih (by omega) init hinit
      have hk_lt : k < evenDim d + 1 := by omega
      obtain ⟨hinv2, hmon2, hcov2⟩ := hstep i ⟨k, hk_lt⟩ _ hinv1
      refine ⟨hinv2, fun a b kb h ↦ ?_, fun j hj m hm ↦ ?_⟩
      · obtain ⟨a1, b1, kb1, h1, hle1⟩ := hmon1 a b kb h
        obtain ⟨a2, b2, kb2, h2, hle2⟩ := hmon2 a1 b1 kb1 h1
        exact ⟨a2, b2, kb2, h2, hle2.trans hle1⟩
      · by_cases hjk : j.val < k
        · obtain ⟨a1, b1, kb1, h1, hle1⟩ := hcov1 j hjk m hm
          obtain ⟨a2, b2, kb2, h2, hle2⟩ := hmon2 a1 b1 kb1 h1
          exact ⟨a2, b2, kb2, h2, hle2.trans hle1⟩
        · have hj_eq : j = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
          subst hj_eq
          exact hcov2 m hm
  have houter : ∀ (k : ℕ) (hk : k ≤ 3),
      let res := (finLoopOp
        (fun i acc ↦ finLoopOp (fun j ↦ scanTreePairsOp S i j) acc (evenDim d + 1) le_rfl)
        none k hk).val
      BestPairInv S.pointSet res ∧
      ∀ (i : Fin 3), i.val < k → ∀ (j : Fin (evenDim d + 1)) (m : ℕ)
        (hm : m + 1 < (avlInOrderAuxOp (S.trees i j) []).val.length),
        ∃ a b kb, res = some (a, b, kb) ∧
          kb ≤ hypDistKey ((avlInOrderAuxOp (S.trees i j) []).val[m]'(by omega)).point
            (avlInOrderAuxOp (S.trees i j) []).val[m + 1].point := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨(fun _ _ _ h ↦ by cases h), fun i hi ↦ by omega⟩
    | succ k ih =>
      intro hk
      simp only [finLoopOp, RealRAM.bind_val]
      obtain ⟨hinv1, hcov1⟩ := ih (by omega)
      have hk_lt : k < 3 := by omega
      obtain ⟨hinv2, hmon2, hcov2⟩ := hinner ⟨k, hk_lt⟩ (evenDim d + 1) le_rfl _ hinv1
      refine ⟨hinv2, fun i hi j m hm ↦ ?_⟩
      by_cases hik : i.val < k
      · obtain ⟨a1, b1, kb1, h1, hle1⟩ := hcov1 i hik j m hm
        obtain ⟨a2, b2, kb2, h2, hle2⟩ := hmon2 a1 b1 kb1 h1
        exact ⟨a2, b2, kb2, h2, hle2.trans hle1⟩
      · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
        subst hi_eq
        exact hcov2 j j.isLt m hm
  obtain ⟨hinv, hcov⟩ := houter 3 le_rfl
  exact ⟨hinv, fun i j m hm ↦ hcov i i.isLt j m hm⟩

/-- **Correctness of `approxClosestPairOp` (`main.tex:752-755`)**: for `d ≥ 2` and any point list
with at least two distinct points (`2 ≤ pts.toFinset.card`), `approxClosestPairOp d pts` returns
`some (p, p')` forming a `64 * d * √d`-approximate closest pair of `pts.toFinset`. -/
theorem approxClosestPairOp_spec (hd : 2 ≤ d) (pts : List (HypSpace d))
    (hcard : 2 ≤ (@List.toFinset _ (Classical.decEq _) pts).card) :
    ∃ p p' : HypSpace d,
      (approxClosestPairOp d pts).val = some (p, p') ∧
      IsApproxClosestPair (64 * (d : ℝ) * √(d : ℝ))
        (@List.toFinset _ (Classical.decEq _) pts) p p' := by
  set S := (HyperbolicANNStruct.buildOp d pts).val
  have hP : S.pointSet = @List.toFinset _ (Classical.decEq _) pts :=
    HyperbolicANNStruct.buildOp_pointSet d pts
  obtain ⟨hinv, hcov⟩ := scanAllTreesPairsOp_spec S
  let i0 : Fin 3 := ⟨0, by decide⟩
  let j0 : Fin (evenDim d + 1) := ⟨0, Nat.succ_pos _⟩
  have hlen0 : 2 ≤ (avlInOrderAuxOp (S.trees i0 j0) []).val.length := by
    rw [avlInOrderAuxOp_length, S.tree_numNodes_eq i0 j0, hP]; exact hcard
  obtain ⟨p, p', kp, hres, _⟩ := hcov i0 j0 0 (by omega)
  obtain ⟨hpP, hp'P, hpp', hkp_eq⟩ := hinv p p' kp hres
  rw [hP] at hpP hp'P
  refine ⟨p, p', ?_, hpP, hp'P, hpp', fun a ha a' ha' haa' ↦ ?_⟩
  · simp [approxClosestPairOp, S, hres]
  · obtain ⟨i, j, ℓ, b, a_vec, haC, ha'C, hdiam⟩ := shiftedQuadtrees_cover_pair hd haa'
    set C := shiftedCell d i j ℓ b a_vec
    have hord := shiftedCell_ordConnected hd i j ℓ b a_vec
    set L := (avlInOrderAuxOp (S.trees i j) []).val
    have haL : LOrderedPoint.mk (i := i) (j := j) a ∈ L :=
      (avlInOrderAuxOp_mem (S.trees i j) _).mpr ((S.sync i j a).mpr (hP ▸ ha))
    have ha'L : LOrderedPoint.mk (i := i) (j := j) a' ∈ L :=
      (avlInOrderAuxOp_mem (S.trees i j) _).mpr ((S.sync i j a').mpr (hP ▸ ha'))
    have hneL : LOrderedPoint.mk (i := i) (j := j) a ≠ LOrderedPoint.mk (i := i) (j := j) a' :=
      fun h ↦ haa' (congrArg LOrderedPoint.point h)
    obtain ⟨k, hk, huC, hvC, _⟩ := exists_adj_mem_of_ordConnected
      (avlInOrderAuxOp_pairwise (S.valid i j).ordered) hord haL ha'L hneL haC ha'C
    obtain ⟨a1, b1, kb1, hres1, hle1⟩ := hcov i j k hk
    rw [hres] at hres1; cases hres1
    rw [hkp_eq] at hle1
    have hk_lt : k < L.length := Nat.lt_of_succ_lt hk
    have hdist_le : dist p p' ≤ dist (L[k]'hk_lt).point L[k + 1].point :=
      (dist_le_dist_iff_hypDistKey_le p p' (L[k]'hk_lt).point L[k + 1].point).mpr hle1
    have hdist_diam : dist (L[k]'hk_lt).point L[k + 1].point ≤ Metric.diam C.toSet :=
      Metric.dist_le_diam_of_mem (Horobox.isBounded_toSet hd C) huC hvC
    exact hdist_le.trans (hdist_diam.trans hdiam)

/-- **Theorem `thm:applications` (Part 1, `main.tex:128-131`)**: For any `d ≥ 2` and any finite set
`pts` of `n` points in `ℍ^d` (with at least two distinct points), `approxClosestPairOp` finds a
`64 d √d`-approximate closest pair in `O(d^2 n log n)` Real-RAM operations. -/
theorem approx_closest_pair_theorem (hd : 2 ≤ d) (pts : List (HypSpace d))
    (hcard : 2 ≤ (@List.toFinset _ (Classical.decEq _) pts).card) :
    (approxClosestPairOp d pts).cost ≤
      1300 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) + 20 * d + 20 ∧
    ∃ p p' : HypSpace d,
      (approxClosestPairOp d pts).val = some (p, p') ∧
      IsApproxClosestPair (64 * (d : ℝ) * √(d : ℝ))
        (@List.toFinset _ (Classical.decEq _) pts) p p' :=
  ⟨approxClosestPairOp_cost_le hd pts, approxClosestPairOp_spec hd pts hcard⟩

/-- **Theorem `thm:applications` (Part 2, `main.tex:128-132`)**: For any `d ≥ 2` and any finite set
`pts` of `n` points in `ℍ^d`, we can construct `HyperbolicANNStruct d` in `O(d^2 n log n)` Real-RAM
operations using `O(d^2 n)` words of space, answer `64 d √d`-approximate nearest-neighbour queries
in `O(d^2 log n)` operations, and perform point insertions and removals in `O(d^2 log n)`
operations. -/
theorem dynamic_approx_nn_theorem (hd : 2 ≤ d) (pts : List (HypSpace d)) :
    let build := HyperbolicANNStruct.buildOp d pts
    let S := build.val
    build.cost ≤ 1200 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) + 7 * d + 11 ∧
    S.pointSet = @List.toFinset _ (Classical.decEq _) pts ∧
    S.spaceWords ≤ (d + 1) + (3 * d + 3) * (d + 3) * S.pointSet.card ∧
    (∀ q : HypSpace d,
      (S.queryOp q).cost ≤ 2400 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1) ∧
      (S.pointSet.Nonempty →
        ∃ p : HypSpace d, (S.queryOp q).val = some p ∧
          IsApproxNearestNeighbour (64 * (d : ℝ) * √(d : ℝ)) S.pointSet q p)) ∧
    (∀ p : HypSpace d,
      (S.insertOp p).val.pointSet =
        @insert _ _ (@Finset.instInsert _ (Classical.decEq _)) p S.pointSet ∧
      (S.insertOp p).cost ≤ 1200 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1)) ∧
    (∀ p : HypSpace d,
      (S.removeOp p).val.pointSet = @Finset.erase _ (Classical.decEq _) S.pointSet p ∧
      (S.removeOp p).cost ≤ 1200 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1)) := by
  dsimp only
  refine ⟨HyperbolicANNStruct.buildOp_cost_le hd pts, HyperbolicANNStruct.buildOp_pointSet d pts,
    HyperbolicANNStruct.spaceWords_le _, fun q ↦ ⟨HyperbolicANNStruct.queryOp_cost_le hd _ q,
      fun hne ↦ HyperbolicANNStruct.queryOp_spec hd _ hne q⟩,
    fun p ↦ ⟨HyperbolicANNStruct.insertOp_pointSet _ p,
      HyperbolicANNStruct.insertOp_cost_le hd _ p⟩,
    fun p ↦ ⟨HyperbolicANNStruct.removeOp_pointSet _ p,
      HyperbolicANNStruct.removeOp_cost_le hd _ p⟩⟩

/-- **Theorem `thm:applications` (`main.tex:128-135`)**: Combined statement of both algorithmic
applications of hyperbolic quadtrees and L-orders in `ℍ^d` (`d ≥ 2`). -/
theorem applications_theorem (hd : 2 ≤ d) (pts : List (HypSpace d))
    (hcard : 2 ≤ (@List.toFinset _ (Classical.decEq _) pts).card) :
    ((approxClosestPairOp d pts).cost ≤
        1300 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) + 20 * d + 20 ∧
      ∃ p p' : HypSpace d,
        (approxClosestPairOp d pts).val = some (p, p') ∧
        IsApproxClosestPair (64 * (d : ℝ) * √(d : ℝ))
          (@List.toFinset _ (Classical.decEq _) pts) p p') ∧
    (let build := HyperbolicANNStruct.buildOp d pts
     let S := build.val
     build.cost ≤ 1200 * d ^ 2 * pts.length * (Nat.log 2 (pts.length + 1) + 1) + 7 * d + 11 ∧
     S.pointSet = @List.toFinset _ (Classical.decEq _) pts ∧
     S.spaceWords ≤ (d + 1) + (3 * d + 3) * (d + 3) * S.pointSet.card ∧
     (∀ q : HypSpace d,
       (S.queryOp q).cost ≤ 2400 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1) ∧
       (S.pointSet.Nonempty →
         ∃ p : HypSpace d, (S.queryOp q).val = some p ∧
           IsApproxNearestNeighbour (64 * (d : ℝ) * √(d : ℝ)) S.pointSet q p)) ∧
     (∀ p : HypSpace d,
       (S.insertOp p).val.pointSet =
         @insert _ _ (@Finset.instInsert _ (Classical.decEq _)) p S.pointSet ∧
       (S.insertOp p).cost ≤ 1200 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1)) ∧
     (∀ p : HypSpace d,
       (S.removeOp p).val.pointSet = @Finset.erase _ (Classical.decEq _) S.pointSet p ∧
       (S.removeOp p).cost ≤ 1200 * d ^ 2 * (Nat.log 2 (S.pointSet.card + 1) + 1))) :=
  ⟨approx_closest_pair_theorem hd pts hcard, dynamic_approx_nn_theorem hd pts⟩

end ClosestPairAndMainTheorem

/-! ### Unconditional non-degenerate joint-hypothesis witness in `ℍ^3` -/

section NonVacuityWitness

/-- Unconditional non-degenerate witness in `ℍ^3` (`d = 3`, three distinct non-collinear points
with distinct heights `1, 2, 4` and distinct horizontal coordinates, plus a fourth query point):
jointly instantiates the locality-sensitive cover (`thm:locsens`), `O(d)` L-order comparator
(`lem:lorder`), approximate closest pair, and dynamic approximate nearest-neighbour theorems
(`thm:applications`). -/
theorem nonvacuity_witness_dim3 :
    ∃ (pts : List (HypSpace 3)) (q : HypSpace 3),
      (@List.toFinset _ (Classical.decEq _) pts).card = 3 ∧
      q ∉ @List.toFinset _ (Classical.decEq _) pts ∧
      (∃ p p' : HypSpace 3,
        (approxClosestPairOp 3 pts).val = some (p, p') ∧
        IsApproxClosestPair (64 * (3 : ℝ) * √(3 : ℝ))
          (@List.toFinset _ (Classical.decEq _) pts) p p') ∧
      (∃ p : HypSpace 3,
        ((HyperbolicANNStruct.buildOp 3 pts).val.queryOp q).val = some p ∧
        IsApproxNearestNeighbour (64 * (3 : ℝ) * √(3 : ℝ))
          (@List.toFinset _ (Classical.decEq _) pts) q p) := by
  classical
  let p₁ : HypSpace 3 := HypSpace.mk (WithLp.toLp 2 ![0, 0]) 1 (by norm_num)
  let p₂ : HypSpace 3 := HypSpace.mk (WithLp.toLp 2 ![1, 0]) 2 (by norm_num)
  let p₃ : HypSpace 3 := HypSpace.mk (WithLp.toLp 2 ![0, 1]) 4 (by norm_num)
  let q : HypSpace 3 := HypSpace.mk (WithLp.toLp 2 ![1 / 2, 0]) (3 / 2) (by norm_num)
  have h12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg HypSpace.height h; norm_num [p₁, p₂] at this
  have h13 : p₁ ≠ p₃ := fun h ↦ by have := congrArg HypSpace.height h; norm_num [p₁, p₃] at this
  have h23 : p₂ ≠ p₃ := fun h ↦ by have := congrArg HypSpace.height h; norm_num [p₂, p₃] at this
  have hq1 : q ≠ p₁ := fun h ↦ by have := congrArg HypSpace.height h; norm_num [q, p₁] at this
  have hq2 : q ≠ p₂ := fun h ↦ by have := congrArg HypSpace.height h; norm_num [q, p₂] at this
  have hq3 : q ≠ p₃ := fun h ↦ by have := congrArg HypSpace.height h; norm_num [q, p₃] at this
  let pts : List (HypSpace 3) := [p₁, p₂, p₃]
  have hcard : (@List.toFinset _ (Classical.decEq _) pts).card = 3 := by
    simp [pts, h12, h13, h23]
  have hq_not : q ∉ @List.toFinset _ (Classical.decEq _) pts := by
    simp [pts, hq1, hq2, hq3]
  have hmain := applications_theorem (d := 3) (by decide) pts (by omega)
  have hne : (HyperbolicANNStruct.buildOp 3 pts).val.pointSet.Nonempty := by
    rw [HyperbolicANNStruct.buildOp_pointSet]
    exact ⟨p₁, by simp [pts]⟩
  obtain ⟨p_nn, hnn_val, hnn_spec⟩ := (hmain.2.2.2.2.1 q).2 hne
  rw [HyperbolicANNStruct.buildOp_pointSet] at hnn_spec
  exact ⟨pts, q, hcard, hq_not, hmain.1.2, ⟨p_nn, hnn_val, hnn_spec⟩⟩

end NonVacuityWitness

end Papers.arxiv_2305_01356
