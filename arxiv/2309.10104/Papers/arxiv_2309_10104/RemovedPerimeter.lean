module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Krachun, Rozalina Mirgalimova,
   "Strong greedoid structure of $r$-removed $P$-orderings", arXiv:2309.10104,
   https://arxiv.org/abs/2309.10104. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sym
public import Papers.arxiv_2309_10104.PropertyS

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $r$-Removed Perimeters, Greedy Permutations, and Strong Greedoids

This module specializes the general Strong-Property-`(S)` perimeter and greedoid theory of
`Papers.arxiv_2309_10104.PropertyS` to the $r$-removed distance `removedDist`,
yielding unconditional theorems assuming only `IsUltraTriple E d` (supplying
`IsStrongPropertyS.removedDist` internally), together with the `r = 0` unordered-pair
decomposition and a concrete intended-domain joint non-vacuity witness on `Fin 4`.
All declarations reside in `namespace Papers.arxiv_2309_10104.UltraTriple`.

## Main declarations

- **Ordered and unordered $r$-removed perimeters**: `removedOrderedPerim`,
  `removedOrderedPerim_def`, `removedOrderedPerim_nil`,
  `removedOrderedPerim_append_singleton`,
  `removedOrderedPerim_eq_sum_toFinset_add_sum_dist`,
  `removedOrderedPerim_eq_of_perm`, `removedSetPerim`,
  `removedSetPerim_def`, `removedSetPerim_empty`,
  `removedSetPerim_singleton`, `removedOrderedPerim_eq_removedSetPerim`,
  `removedSetPerim_insert`, `removedSetPerim_erase_add`,
  `sym2PairDist`, `sym2PairDist_def`,
  `sym2PairDist_mk_of_ne`, `removedSetPerim_zero`.
- **Greedy permutations, max-perimeter sets, and unconditional main theorems**:
  `IsGreedyRemovedPerm`, `isGreedyRemovedPerm_def`,
  `isGreedyRemovedPerm_iff`, `IsGreedyRemovedPerm.take`,
  `IsGreedyRemovedPerm.increment_le`, `exists_isGreedyRemovedPerm`,
  `HasMaxRemovedPerim`, `hasMaxRemovedPerim_def`,
  `hasMaxRemovedPerim_iff`, `HasMaxRemovedPerim.empty`,
  `exists_hasMaxRemovedPerim`,
  `IsGreedyRemovedPerm.hasMaxRemovedPerim_take`,
  `IsGreedyRemovedPerm.removedSetPerim_take_eq_of_isListProj`,
  `IsGreedyRemovedPerm.removedSetPerim_take_eq_of_card_eq`,
  `removed_greedy_increment_invariant`,
  `exists_isGreedyRemovedPerm_prefix_of_hasMaxRemovedPerim`,
  `removedSetPerim_swap_ineq`, `isStrongGreedoid_removedMaxPerim`,
  `isStrongGreedoid_removedMaxPerim_univ`.
- **Concrete joint non-vacuity witness on `Fin 4`**: `d4`, `w4`,
  `isUltraTriple_d4`, `isGreedyRemovedPerm_d4_0123`,
  `isGreedyRemovedPerm_d4_0132`, `hasMaxRemovedPerim_d4_witness`,
  `not_hasMaxRemovedPerim_d4_02`, `witness_d4_greedy_increment_invariant`,
  `isStrongGreedoid_d4_removedMaxPerim`, `witness_d4_joint`.

## Source correspondence

Anchored to `main.tex`:

- Definition 3: `removedOrderedPerim`,
  `removedOrderedPerim_eq_sum_toFinset_add_sum_dist`.
- Definition 4: `IsGreedyRemovedPerm`, `exists_isGreedyRemovedPerm`.
- Lemma 1: `removedOrderedPerim_eq_of_perm`.
- Definition 7: `removedSetPerim`.
- Remark 1: `sym2PairDist`, `removedSetPerim_zero`.
- Theorem 1: `IsGreedyRemovedPerm.hasMaxRemovedPerim_take`.
- Remark 2: `IsGreedyRemovedPerm.removedSetPerim_take_eq_of_isListProj`,
  `IsGreedyRemovedPerm.removedSetPerim_take_eq_of_card_eq`.
- Corollary 1.1: `removed_greedy_increment_invariant`.
- Theorem 2: `exists_isGreedyRemovedPerm_prefix_of_hasMaxRemovedPerim`.
- Lemma 2: `removedSetPerim_swap_ineq`.
- Theorem 3: `isStrongGreedoid_removedMaxPerim`,
  `isStrongGreedoid_removedMaxPerim_univ`.
-/

@[expose] public section

namespace Papers.arxiv_2309_10104.UltraTriple

/-! ### 1. Ordered and Unordered $r$-Removed Perimeters -/

section RemovedPerimeters

/-- The ordered $r$-removed perimeter of a list `A : List E` with weight `w` and distance `d`. -/
noncomputable def removedOrderedPerim {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (A : List E) : ℝ :=
  orderedPerim w (removedDist d r) A

/-- Definitional unfolding of `UltraTriple.removedOrderedPerim`. -/
theorem removedOrderedPerim_def {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (A : List E) :
    removedOrderedPerim w d r A = orderedPerim w (removedDist d r) A :=
  rfl

/-- The ordered $r$-removed perimeter of the empty list is `0`. -/
@[simp]
lemma removedOrderedPerim_nil {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) :
    removedOrderedPerim w d r [] = 0 := by
  rw [removedOrderedPerim_def, orderedPerim_nil]

/-- Appending a single element `x` to `A` adds `w x + removedDist d r A.toFinset x` to
`removedOrderedPerim`. -/
theorem removedOrderedPerim_append_singleton {E : Type*} [DecidableEq E] (w : E → ℝ)
    (d : E → E → ℝ) (r : ℕ) (A : List E) (x : E) :
    removedOrderedPerim w d r (A ++ [x]) =
      removedOrderedPerim w d r A + w x + removedDist d r A.toFinset x := by
  rw [removedOrderedPerim_def, removedOrderedPerim_def, orderedPerim_append_singleton]

/-- For a nodup list `A`, `removedOrderedPerim w d r A` splits into `∑ a ∈ A.toFinset, w a` plus
the sum of $r$-removed prefix distances along `A`. -/
theorem removedOrderedPerim_eq_sum_toFinset_add_sum_dist {E : Type*} [DecidableEq E]
    (w : E → ℝ) (d : E → E → ℝ) (r : ℕ) {A : List E} (hA : A.Nodup) :
    removedOrderedPerim w d r A =
      (∑ a ∈ A.toFinset, w a) + ∑ i : Fin A.length, removedDist d r (A.take i).toFinset A[i] := by
  rw [removedOrderedPerim_def, orderedPerim_eq_sum_toFinset_add_sum_dist _ _ hA]

/-- For an ultra triple distance `d`, `removedOrderedPerim w d r` is invariant under permutations
of nodup lists. -/
theorem removedOrderedPerim_eq_of_perm {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    [IsUltraTriple E d] (r : ℕ) {l₁ l₂ : List E} (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (hp : l₁.Perm l₂) :
    removedOrderedPerim w d r l₁ = removedOrderedPerim w d r l₂ := by
  have hS : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  rw [removedOrderedPerim_def, removedOrderedPerim_def]
  exact orderedPerim_eq_of_perm w hS.swap_eq hl₁ hl₂ hp

/-- The unordered $r$-removed set perimeter of `A : Finset E` with weight `w` and distance `d`. -/
noncomputable def removedSetPerim {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (A : Finset E) : ℝ :=
  setPerim w (removedDist d r) A

/-- Definitional unfolding of `UltraTriple.removedSetPerim`. -/
theorem removedSetPerim_def {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (A : Finset E) :
    removedSetPerim w d r A = setPerim w (removedDist d r) A :=
  rfl

/-- The $r$-removed set perimeter of the empty set is `0`. -/
@[simp]
lemma removedSetPerim_empty {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ) (r : ℕ) :
    removedSetPerim w d r ∅ = 0 := by
  rw [removedSetPerim_def, setPerim_empty]

/-- The $r$-removed set perimeter of a singleton `{x}` is `w x`. -/
lemma removedSetPerim_singleton {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (x : E) :
    removedSetPerim w d r {x} = w x := by
  rw [removedSetPerim_def, setPerim_singleton, removedDist_empty, add_zero]

/-- For an ultra triple distance `d` and any nodup list `l`, `removedOrderedPerim w d r l` equals
`removedSetPerim w d r l.toFinset`. -/
theorem removedOrderedPerim_eq_removedSetPerim {E : Type*} [DecidableEq E] (w : E → ℝ)
    (d : E → E → ℝ) [IsUltraTriple E d] (r : ℕ) {l : List E} (hl : l.Nodup) :
    removedOrderedPerim w d r l = removedSetPerim w d r l.toFinset := by
  have hS : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  rw [removedOrderedPerim_def, removedSetPerim_def]
  exact orderedPerim_eq_setPerim w hS.swap_eq hl

/-- Insertion formula for `removedSetPerim` under `IsUltraTriple E d`. -/
theorem removedSetPerim_insert {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    [IsUltraTriple E d] (r : ℕ) {A : Finset E} {x : E} (hx : x ∉ A) :
    removedSetPerim w d r (insert x A) =
      removedSetPerim w d r A + w x + removedDist d r A x := by
  have hS : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  rw [removedSetPerim_def, removedSetPerim_def]
  exact setPerim_insert w hS.swap_eq hx

/-- Erasure formula for `removedSetPerim` under `IsUltraTriple E d`. -/
theorem removedSetPerim_erase_add {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    [IsUltraTriple E d] (r : ℕ) {A : Finset E} {u : E} (hu : u ∈ A) :
    removedSetPerim w d r A =
      removedSetPerim w d r (A.erase u) + w u + removedDist d r (A.erase u) u := by
  have hS : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  rw [removedSetPerim_def, removedSetPerim_def]
  exact setPerim_erase_add w hS.swap_eq hu

/-- Symmetric pair distance lifted from an ultra triple distance `d` to unordered pairs `Sym2 E`,
taking the value `0` on the diagonal and `d x y` on distinct pairs `s(x, y)`. -/
noncomputable def sym2PairDist {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    [IsUltraTriple E d] : Sym2 E → ℝ :=
  Sym2.lift ⟨fun x y ↦ if x = y then 0 else d x y, fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]; exact IsUltraTriple.symm hxy⟩

/-- Definitional unfolding of `UltraTriple.sym2PairDist`. -/
theorem sym2PairDist_def {E : Type*} [DecidableEq E] (d : E → E → ℝ) [IsUltraTriple E d]
    (p : Sym2 E) :
    sym2PairDist d p = Sym2.lift ⟨fun x y ↦ if x = y then 0 else d x y, fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy; rfl
      · simp only [hxy, Ne.symm hxy, ↓reduceIte]; exact IsUltraTriple.symm hxy⟩ p :=
  rfl

/-- Evaluation of `sym2PairDist` on an off-diagonal unordered pair `s(x, y)`. -/
@[simp]
theorem sym2PairDist_mk_of_ne {E : Type*} [DecidableEq E] (d : E → E → ℝ) [IsUltraTriple E d]
    {x y : E} (hxy : x ≠ y) :
    sym2PairDist d s(x, y) = d x y := by
  rw [sym2PairDist_def, Sym2.lift_mk]
  simp [hxy]

/-- At `r = 0`, `removedSetPerim w d 0 A` equals the sum of weights `w a` over `a ∈ A` plus the
sum of `sym2PairDist d p` over all off-diagonal unordered pairs `p ∈ A.sym2`. -/
theorem removedSetPerim_zero {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    [IsUltraTriple E d] (A : Finset E) :
    removedSetPerim w d 0 A =
      (∑ a ∈ A, w a) + ∑ p ∈ A.sym2.filter (fun p ↦ ¬ p.IsDiag), sym2PairDist d p := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint (s.map (Sym2.mkEmbedding a)) (s.sym2.filter (fun p ↦ ¬ p.IsDiag)) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hp₁
      have hp_sym2 : s(a, x) ∈ s.sym2 := (Finset.mem_filter.mp hp₂).1
      exact ha (Finset.mem_sym2_iff.mp hp_sym2 a (Sym2.mem_mk_left a x))
    have hfilter_eq :
        (insert a s).sym2.filter (fun p ↦ ¬ p.IsDiag) =
          (s.map (Sym2.mkEmbedding a)).disjUnion (s.sym2.filter (fun p ↦ ¬ p.IsDiag)) hdisj := by
      ext p
      induction p using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_insert,
          Sym2.mk_isDiag_iff, Finset.mem_disjUnion, Finset.mem_map, Sym2.mkEmbedding_apply,
          Sym2.eq_iff]
        constructor
        · rintro ⟨⟨rfl | hx, rfl | hy⟩, hne⟩
          · exact absurd rfl hne
          · exact Or.inl ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨⟨hx, hy⟩, hne⟩
        · rintro (⟨b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨hx, hy⟩, hne⟩)
          · exact ⟨⟨Or.inl rfl, Or.inr hb⟩, fun h ↦ ha (h ▸ hb)⟩
          · exact ⟨⟨Or.inr hb, Or.inl rfl⟩, fun h ↦ ha (h.symm ▸ hb)⟩
          · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hne⟩
    have hsum_new :
        ∑ p ∈ s.map (Sym2.mkEmbedding a), sym2PairDist d p = ∑ x ∈ s, d x a := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      simp only [Sym2.mkEmbedding_apply, sym2PairDist_mk_of_ne d hxa.symm]
      exact IsUltraTriple.symm hxa.symm
    rw [removedSetPerim_insert w d 0 ha, ih, removedDist_zero, Finset.sum_insert ha, hfilter_eq,
      Finset.sum_disjUnion, hsum_new]
    linarith

end RemovedPerimeters

/-! ### 2. Unconditional $r$-Removed Main Theorems -/

section RemovedMainTheorems

/-- A greedy $r$-removed permutation `c : List E` of `C : Finset E` with respect to `(w, d)`: `c`
has distinct elements in `C`, and at each step `i < c.length`, `c[i]` maximizes
`removedOrderedPerim w d r (c.take i ++ [x])` over remaining `x ∈ C \ (c.take i).toFinset`. -/
def IsGreedyRemovedPerm {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ) (r : ℕ)
    (C : Finset E) (c : List E) : Prop :=
  IsGreedyPerm w (removedDist d r) C c

/-- Definitional equality for `UltraTriple.IsGreedyRemovedPerm`. -/
theorem isGreedyRemovedPerm_def {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (C : Finset E) (c : List E) :
    IsGreedyRemovedPerm w d r C c = IsGreedyPerm w (removedDist d r) C c :=
  rfl

/-- Logical characterization of `UltraTriple.IsGreedyRemovedPerm`. -/
@[simp, grind =]
theorem isGreedyRemovedPerm_iff {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (C : Finset E) (c : List E) :
    IsGreedyRemovedPerm w d r C c ↔
      c.Nodup ∧ c.toFinset ⊆ C ∧
        ∀ (i : ℕ), i < c.length → ∀ (x : E), x ∈ C \ (c.take i).toFinset →
          removedOrderedPerim w d r (c.take i ++ [x]) ≤
            removedOrderedPerim w d r (c.take (i + 1)) := by
  rw [isGreedyRemovedPerm_def, isGreedyPerm_iff]
  simp only [removedOrderedPerim_def]

/-- Any prefix `c.take k` of a greedy $r$-removed permutation is itself a greedy $r$-removed
permutation. -/
theorem IsGreedyRemovedPerm.take {E : Type*} [DecidableEq E] {w : E → ℝ} {d : E → E → ℝ}
    {r : ℕ} {C : Finset E} {c : List E} (hc : IsGreedyRemovedPerm w d r C c) (k : ℕ) :
    IsGreedyRemovedPerm w d r C (c.take k) :=
  IsGreedyPerm.take hc k

/-- Single-step increment inequality of a greedy $r$-removed permutation: for `i < c.length` and
`x ∈ C \ (c.take i).toFinset`, `w x + removedDist d r (c.take i).toFinset x ≤
w c[i] + removedDist d r (c.take i).toFinset c[i]`. -/
theorem IsGreedyRemovedPerm.increment_le {E : Type*} [DecidableEq E] {w : E → ℝ} {d : E → E → ℝ}
    {r : ℕ} {C : Finset E} {c : List E} (hc : IsGreedyRemovedPerm w d r C c) {i : ℕ}
    (hi : i < c.length) {x : E} (hx : x ∈ C \ (c.take i).toFinset) :
    w x + removedDist d r (c.take i).toFinset x ≤
      w c[i] + removedDist d r (c.take i).toFinset c[i] :=
  IsGreedyPerm.increment_le hc hi hx

/-- Existence of a greedy $r$-removed permutation of length `m` whenever `m ≤ C.card`. -/
theorem exists_isGreedyRemovedPerm {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) {C : Finset E} {m : ℕ} (hm : m ≤ C.card) :
    ∃ c, IsGreedyRemovedPerm w d r C c ∧ c.length = m :=
  exists_isGreedyPerm w (removedDist d r) hm

/-- `HasMaxRemovedPerim w d r C A` asserts that `A ⊆ C` maximizes `removedSetPerim w d r` among
all subsets of `C` of cardinality `A.card`. -/
def HasMaxRemovedPerim {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ) (r : ℕ)
    (C A : Finset E) : Prop :=
  HasMaxSetPerim w (removedDist d r) C A

/-- Definitional equality for `UltraTriple.HasMaxRemovedPerim`. -/
theorem hasMaxRemovedPerim_def {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (C A : Finset E) :
    HasMaxRemovedPerim w d r C A = HasMaxSetPerim w (removedDist d r) C A :=
  rfl

/-- Logical characterization of `UltraTriple.HasMaxRemovedPerim`. -/
@[simp, grind =]
theorem hasMaxRemovedPerim_iff {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) (C A : Finset E) :
    HasMaxRemovedPerim w d r C A ↔
      A ⊆ C ∧ ∀ B ⊆ C, B.card = A.card → removedSetPerim w d r B ≤ removedSetPerim w d r A := by
  rw [hasMaxRemovedPerim_def, hasMaxSetPerim_iff]
  simp only [removedSetPerim_def]

/-- The empty set always has maximum $r$-removed set perimeter among subsets of cardinality `0`. -/
lemma HasMaxRemovedPerim.empty {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ) (r : ℕ)
    (C : Finset E) : HasMaxRemovedPerim w d r C ∅ :=
  HasMaxSetPerim.empty w (removedDist d r) C

/-- For every `k ≤ C.card`, there exists a `k`-element subset `A ⊆ C` having maximum $r$-removed
set perimeter. -/
theorem exists_hasMaxRemovedPerim {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    (r : ℕ) {C : Finset E} {k : ℕ} (hk : k ≤ C.card) :
    ∃ A, HasMaxRemovedPerim w d r C A ∧ A.card = k :=
  exists_hasMaxSetPerim w (removedDist d r) hk

/-- Every prefix `(c.take k).toFinset` of a greedy $r$-removed permutation `c` of `C` has maximum
$r$-removed set perimeter among all `k`-subsets of `C`. -/
theorem IsGreedyRemovedPerm.hasMaxRemovedPerim_take {E : Type*} [DecidableEq E] {w : E → ℝ}
    {d : E → E → ℝ} {r : ℕ} [IsUltraTriple E d] {C : Finset E} {c : List E}
    (hc : IsGreedyRemovedPerm w d r C c) {k : ℕ} (hk : k ≤ c.length) :
    HasMaxRemovedPerim w d r C (c.take k).toFinset := by
  have : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  exact IsGreedyPerm.hasMaxSetPerim_take (d := d) hc hk

/-- If an ordered projection `V` of `c.take k` onto `A ⊆ C` achieves the same $r$-removed set
perimeter as `c.take k`, then every prefix `V.take j` (`j ≤ k`) achieves the same $r$-removed set
perimeter as `c.take j`. -/
theorem IsGreedyRemovedPerm.removedSetPerim_take_eq_of_isListProj {E : Type*} [DecidableEq E]
    {w : E → ℝ} {d : E → E → ℝ} {r : ℕ} [IsUltraTriple E d] {C : Finset E} {c : List E}
    (hc : IsGreedyRemovedPerm w d r C c) {k : ℕ} (hk : k ≤ c.length) {A : Finset E} (hAC : A ⊆ C)
    {V : List E} (hV : IsListProj d (c.take k) A V)
    (heq : removedSetPerim w d r V.toFinset = removedSetPerim w d r (c.take k).toFinset)
    {j : ℕ} (hj : j ≤ k) :
    removedSetPerim w d r (V.take j).toFinset = removedSetPerim w d r (c.take j).toFinset := by
  have : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  rw [removedSetPerim_def, removedSetPerim_def]
  exact IsGreedyPerm.setPerim_take_eq_of_isListProj hc hk hAC hV heq hj

/-- Variant of `IsGreedyRemovedPerm.removedSetPerim_take_eq_of_isListProj` assuming `A.card = k`
and `removedSetPerim w d r A = removedSetPerim w d r (c.take k).toFinset`. -/
theorem IsGreedyRemovedPerm.removedSetPerim_take_eq_of_card_eq {E : Type*} [DecidableEq E]
    {w : E → ℝ} {d : E → E → ℝ} {r : ℕ} [IsUltraTriple E d] {C : Finset E} {c : List E}
    (hc : IsGreedyRemovedPerm w d r C c) {k : ℕ} (hk : k ≤ c.length) {A : Finset E} (hAC : A ⊆ C)
    (hAcard : A.card = k) {V : List E} (hV : IsListProj d (c.take k) A V)
    (heq : removedSetPerim w d r A = removedSetPerim w d r (c.take k).toFinset)
    {j : ℕ} (hj : j ≤ k) :
    removedSetPerim w d r (V.take j).toFinset = removedSetPerim w d r (c.take j).toFinset := by
  have : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  rw [removedSetPerim_def, removedSetPerim_def]
  exact IsGreedyPerm.setPerim_take_eq_of_card_eq hc hk hAC hAcard hV heq hj

/-- For any ultra triple distance `d`, the sequence of greedy increments
`w c[j] + removedDist d r (c.take j).toFinset c[j]` is invariant across all greedy $r$-removed
permutations `c` of `C`. -/
theorem removed_greedy_increment_invariant {E : Type*} [DecidableEq E] {w : E → ℝ}
    {d : E → E → ℝ} {r : ℕ} [IsUltraTriple E d] {C : Finset E} {c₁ c₂ : List E}
    (hc₁ : IsGreedyRemovedPerm w d r C c₁) (hc₂ : IsGreedyRemovedPerm w d r C c₂) {j : ℕ}
    (hj₁ : j < c₁.length) (hj₂ : j < c₂.length) :
    w c₁[j] + removedDist d r (c₁.take j).toFinset c₁[j] =
      w c₂[j] + removedDist d r (c₂.take j).toFinset c₂[j] := by
  have : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  exact greedy_increment_invariant (d := d) hc₁ hc₂ hj₁ hj₂

/-- For any ultra triple distance `d`, any `k`-subset `A ⊆ C` with maximum $r$-removed set
perimeter is the `k`-prefix of some greedy $r$-removed permutation of length `m` whenever
`k ≤ m ≤ C.card`. -/
theorem exists_isGreedyRemovedPerm_prefix_of_hasMaxRemovedPerim {E : Type*} [DecidableEq E]
    {w : E → ℝ} {d : E → E → ℝ} {r : ℕ} [IsUltraTriple E d] {C A : Finset E} {m k : ℕ}
    (hm : m ≤ C.card) (hk : k ≤ m) (hA : HasMaxRemovedPerim w d r C A) (hAcard : A.card = k) :
    ∃ c, IsGreedyRemovedPerm w d r C c ∧ c.length = m ∧ (c.take k).toFinset = A := by
  have : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  exact exists_isGreedyPerm_prefix_of_hasMaxSetPerim (d := d) w (removedDist d r) hm hk hA hAcard

/-- Exchange inequality for `removedSetPerim` when `d` is an ultra triple distance. -/
theorem removedSetPerim_swap_ineq {E : Type*} [DecidableEq E] (w : E → ℝ) (d : E → E → ℝ)
    [IsUltraTriple E d] (r : ℕ) {A B : Finset E} (hcard : A.card = B.card + 1) :
    ∃ u ∈ A \ B,
      removedSetPerim w d r A + removedSetPerim w d r B ≤
        removedSetPerim w d r (A.erase u) + removedSetPerim w d r (insert u B) := by
  have : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  exact setPerim_swap_ineq w (d := d) (dist := removedDist d r) hcard

/-- The subsets of `C` with maximum $r$-removed set perimeter form a strong greedoid on `C`. -/
theorem isStrongGreedoid_removedMaxPerim {E : Type*} [DecidableEq E] (w : E → ℝ)
    (d : E → E → ℝ) [IsUltraTriple E d] (r : ℕ) (C : Finset E) :
    PaperLib.Greedoid.IsStrongGreedoid C {A : Finset E | HasMaxRemovedPerim w d r C A} := by
  have : IsStrongPropertyS d (removedDist d r) := IsStrongPropertyS.removedDist r
  exact isStrongGreedoid_maxSetPerim (d := d) w (removedDist d r) C

/-- Specialization of `isStrongGreedoid_removedMaxPerim` to `Finset.univ`. -/
theorem isStrongGreedoid_removedMaxPerim_univ {E : Type*} [DecidableEq E] [Fintype E]
    (w : E → ℝ) (d : E → E → ℝ) [IsUltraTriple E d] (r : ℕ) :
    PaperLib.Greedoid.IsStrongGreedoid (Finset.univ : Finset E)
      {A : Finset E | HasMaxRemovedPerim w d r Finset.univ A} :=
  isStrongGreedoid_removedMaxPerim w d r Finset.univ

end RemovedMainTheorems

/-! ### 3. Concrete Intended-Domain Joint Non-Vacuity Witness on `Fin 4` -/

section Fin4Witness

/-- Nontrivial ultra triple distance on `Fin 4` realizing `{0, 1} @ -5`, `{2} @ -2`, `{3} @ 0`. -/
def d4 (a b : Fin 4) : ℝ :=
  let rank : Fin 4 → ℝ | 0 => -5 | 1 => -5 | 2 => -2 | 3 => 0
  if a = b then 0 else max (rank a) (rank b)

/-- Distinct positive weights on `Fin 4` whose step-2 balance yields two greedy permutations. -/
def w4 : Fin 4 → ℝ | 0 => 6 | 1 => 5 | 2 => 3 | 3 => 1

/-- `d4` is an ultra triple distance on `Fin 4`. -/
theorem isUltraTriple_d4 : IsUltraTriple (Fin 4) d4 where
  symm a b hab := by simp [d4, hab, hab.symm, max_comm]
  ultrametric a b c hab hbc hac := by
    simp only [d4, hab, hbc, hac, ↓reduceIte]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))

private lemma removedDist_one_pair {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    {a b : E} (hab : a ≠ b) (x : E) :
    removedDist d 1 {a, b} x = max (d a x) (d b x) := by
  have hcard : ({a, b} : Finset E).card = 2 := Finset.card_pair hab
  refine le_antisymm ?_ (max_le
    (by simpa using le_removedDist_of_subset_card d
          (Finset.singleton_subset_iff.mpr (by simp)) (by simp [hcard]) x)
    (by simpa using le_removedDist_of_subset_card d
          (Finset.singleton_subset_iff.mpr (by simp)) (by simp [hcard]) x))
  obtain ⟨T, hT, hsum⟩ := exists_powersetCard_removedDist_eq d 1 {a, b} x
  obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (hcard ▸ hTcard)
  rw [← hsum, Finset.sum_singleton]
  rcases (by simpa using hTsub (Finset.mem_singleton_self z) : z = a ∨ z = b) with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma w4_add_removedDist_d4_pair {x : Fin 4}
    (hx : x ∈ (Finset.univ : Finset (Fin 4)) \ {0, 1}) :
    w4 x + removedDist d4 1 {0, 1} x = 1 := by
  have hpair := removedDist_one_pair d4 (by decide : (0 : Fin 4) ≠ 1) x
  have hx' : x = 2 ∨ x = 3 := by
    fin_cases x <;> first | exact absurd hx (by decide) | simp
  rcases hx' with rfl | rfl
  · simp [hpair, d4, w4]; norm_num
  · simp [hpair, d4, w4]

private lemma isGreedyRemovedPerm_d4_pair {c₂ c₃ : Fin 4}
    (h₂ : c₂ = 2 ∨ c₂ = 3) (h₃ : c₃ = 2 ∨ c₃ = 3) (h₂₃ : c₂ ≠ c₃) :
    IsGreedyRemovedPerm w4 d4 1 Finset.univ [0, 1, c₂, c₃] := by
  rw [isGreedyRemovedPerm_iff]
  have hnodup : ([0, 1, c₂, c₃] : List (Fin 4)).Nodup := by
    rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> first | exact absurd rfl h₂₃ | decide
  refine ⟨hnodup, Finset.subset_univ _, fun i hi x hx ↦ ?_⟩
  rcases (by simp only [List.length_cons, List.length_nil] at hi; omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp only [List.take_zero, List.nil_append, List.take_succ_cons]
    rw [show ([x] : List (Fin 4)) = [] ++ [x] from rfl,
      show ([0] : List (Fin 4)) = [] ++ [0] from rfl, removedOrderedPerim_append_singleton,
      removedOrderedPerim_append_singleton, List.toFinset_nil, removedDist_empty,
      removedDist_empty, removedOrderedPerim_nil, zero_add, add_zero]
    fin_cases x <;> norm_num [w4]
  · simp only [List.take_succ_cons, List.take_zero] at hx ⊢
    rw [show ([0, 1] : List (Fin 4)) = [0] ++ [1] from rfl, removedOrderedPerim_append_singleton,
      removedOrderedPerim_append_singleton, removedDist_of_card_le d4 (by decide),
      removedDist_of_card_le d4 (by decide)]
    fin_cases x <;> first | exact absurd hx (by decide) | norm_num [w4]
  · simp only [List.take_succ_cons, List.take_zero] at hx ⊢
    have hfin : ([0, 1] : List (Fin 4)).toFinset = {0, 1} := by decide
    have hc₂_mem : c₂ ∈ (Finset.univ : Finset (Fin 4)) \ {0, 1} := by
      rcases h₂ with rfl | rfl <;> decide
    rw [show ([0, 1, c₂] : List (Fin 4)) = [0, 1] ++ [c₂] from rfl,
      removedOrderedPerim_append_singleton, removedOrderedPerim_append_singleton, hfin, add_assoc,
      add_assoc, w4_add_removedDist_d4_pair (hfin ▸ hx), w4_add_removedDist_d4_pair hc₂_mem]
  · simp only [List.take_succ_cons, List.take_zero] at hx ⊢
    rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl
    · exact absurd rfl h₂₃
    · have hx3 : x = 3 := by fin_cases x <;> first | exact absurd hx (by decide) | rfl
      subst hx3; exact le_rfl
    · have hx2 : x = 2 := by fin_cases x <;> first | exact absurd hx (by decide) | rfl
      subst hx2; exact le_rfl
    · exact absurd rfl h₂₃

/-- `[0, 1, 2, 3]` is a greedy `1`-removed permutation of `Finset.univ` for `(w4, d4)`. -/
theorem isGreedyRemovedPerm_d4_0123 : IsGreedyRemovedPerm w4 d4 1 Finset.univ [0, 1, 2, 3] :=
  isGreedyRemovedPerm_d4_pair (Or.inl rfl) (Or.inr rfl) (by decide)

/-- `[0, 1, 3, 2]` is also a greedy `1`-removed permutation of `Finset.univ` for `(w4, d4)`,
distinct from `[0, 1, 2, 3]`. -/
theorem isGreedyRemovedPerm_d4_0132 : IsGreedyRemovedPerm w4 d4 1 Finset.univ [0, 1, 3, 2] :=
  isGreedyRemovedPerm_d4_pair (Or.inr rfl) (Or.inl rfl) (by decide)

/-- Concrete maximum `1`-removed perimeter subsets of `Finset.univ : Finset (Fin 4)` for
`(w4, d4)`, including two distinct `3`-element sets `{0, 1, 2}` and `{0, 1, 3}`. -/
theorem hasMaxRemovedPerim_d4_witness :
    HasMaxRemovedPerim w4 d4 1 Finset.univ {0} ∧ HasMaxRemovedPerim w4 d4 1 Finset.univ {0, 1} ∧
      HasMaxRemovedPerim w4 d4 1 Finset.univ {0, 1, 2} ∧
      HasMaxRemovedPerim w4 d4 1 Finset.univ {0, 1, 3} := by
  have hUT : IsUltraTriple (Fin 4) d4 := isUltraTriple_d4
  exact ⟨by simpa using isGreedyRemovedPerm_d4_0123.hasMaxRemovedPerim_take (k := 1) (by decide),
    by simpa [Finset.pair_comm] using
      isGreedyRemovedPerm_d4_0123.hasMaxRemovedPerim_take (k := 2) (by decide),
    by simpa [Finset.insert_comm] using
      isGreedyRemovedPerm_d4_0123.hasMaxRemovedPerim_take (k := 3) (by decide),
    by simpa [Finset.insert_comm] using
      isGreedyRemovedPerm_d4_0132.hasMaxRemovedPerim_take (k := 3) (by decide)⟩

/-- `{0, 2}` fails `HasMaxRemovedPerim w4 d4 1 Finset.univ`, showing non-triviality on `Fin 4`. -/
theorem not_hasMaxRemovedPerim_d4_02 : ¬ HasMaxRemovedPerim w4 d4 1 Finset.univ {0, 2} := by
  have hUT : IsUltraTriple (Fin 4) d4 := isUltraTriple_d4
  intro hmax
  have hle := (hasMaxRemovedPerim_iff w4 d4 1 Finset.univ {0, 2}).mp hmax |>.2
    {0, 1} (Finset.subset_univ _) (by decide)
  rw [removedSetPerim_insert w4 d4 1 (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
    removedSetPerim_insert w4 d4 1 (by decide : (0 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    removedSetPerim_singleton, removedSetPerim_singleton,
    removedDist_of_card_le d4 (by decide), removedDist_of_card_le d4 (by decide)] at hle
  norm_num [w4] at hle

/-- Non-vacuity witness for greedy-increment invariance on `(w4, d4, r = 1)` at index `j = 2`:
`[0, 1, 2, 3]` and `[0, 1, 3, 2]` pick distinct elements with distinct weights and distinct
removed distances `-2 ≠ 0`, yet agree in increment (`1 = 1`). -/
theorem witness_d4_greedy_increment_invariant :
    let c₁ : List (Fin 4) := [0, 1, 2, 3]
    let c₂ : List (Fin 4) := [0, 1, 3, 2]
    c₁[2] ≠ c₂[2] ∧ w4 c₁[2] ≠ w4 c₂[2] ∧
      removedDist d4 1 (c₁.take 2).toFinset c₁[2] = -2 ∧
      w4 c₁[2] + removedDist d4 1 (c₁.take 2).toFinset c₁[2] =
        w4 c₂[2] + removedDist d4 1 (c₂.take 2).toFinset c₂[2] := by
  have hUT : IsUltraTriple (Fin 4) d4 := isUltraTriple_d4
  let c₁ : List (Fin 4) := [0, 1, 2, 3]
  let c₂ : List (Fin 4) := [0, 1, 3, 2]
  have heq := removed_greedy_increment_invariant isGreedyRemovedPerm_d4_0123
    isGreedyRemovedPerm_d4_0132 (j := 2) (by decide) (by decide)
  have hdist : removedDist d4 1 (c₁.take 2).toFinset c₁[2] = -2 := by
    rw [show (c₁.take 2).toFinset = ({0, 1} : Finset (Fin 4)) by decide]
    simp [c₁, removedDist_one_pair d4 (by decide : (0 : Fin 4) ≠ 1), d4]
    norm_num
  exact ⟨by decide, by norm_num [c₁, c₂, w4], hdist, heq⟩

/-- The subsets of `Finset.univ : Finset (Fin 4)` maximizing `1`-removed set perimeter form a
strong greedoid. -/
theorem isStrongGreedoid_d4_removedMaxPerim :
    PaperLib.Greedoid.IsStrongGreedoid (Finset.univ : Finset (Fin 4))
      {A : Finset (Fin 4) | HasMaxRemovedPerim w4 d4 1 Finset.univ A} :=
  have : IsUltraTriple (Fin 4) d4 := isUltraTriple_d4
  isStrongGreedoid_removedMaxPerim_univ w4 d4 1

/-- Joint non-vacuity witness on `(d4, w4, r = 1, C = Finset.univ)` combining two greedy
permutations, distinct maximum-perimeter `3`-subsets, a non-maximal pair, the invariant
greedy increment at `j = 2`, and the strong greedoid conclusion. -/
theorem witness_d4_joint :
    let c₁ : List (Fin 4) := [0, 1, 2, 3]
    let c₂ : List (Fin 4) := [0, 1, 3, 2]
    c₁ ≠ c₂ ∧ IsGreedyRemovedPerm w4 d4 1 Finset.univ c₁ ∧
      IsGreedyRemovedPerm w4 d4 1 Finset.univ c₂ ∧
      HasMaxRemovedPerim w4 d4 1 Finset.univ {0, 1, 2} ∧
      HasMaxRemovedPerim w4 d4 1 Finset.univ {0, 1, 3} ∧
      ¬ HasMaxRemovedPerim w4 d4 1 Finset.univ {0, 2} ∧
      w4 c₁[2] + removedDist d4 1 (c₁.take 2).toFinset c₁[2] =
        w4 c₂[2] + removedDist d4 1 (c₂.take 2).toFinset c₂[2] ∧
      PaperLib.Greedoid.IsStrongGreedoid (Finset.univ : Finset (Fin 4))
        {A : Finset (Fin 4) | HasMaxRemovedPerim w4 d4 1 Finset.univ A} :=
  ⟨by decide, isGreedyRemovedPerm_d4_0123, isGreedyRemovedPerm_d4_0132,
    hasMaxRemovedPerim_d4_witness.2.2.1, hasMaxRemovedPerim_d4_witness.2.2.2,
    not_hasMaxRemovedPerim_d4_02, witness_d4_greedy_increment_invariant.2.2.2,
    isStrongGreedoid_d4_removedMaxPerim⟩

end Fin4Witness

end Papers.arxiv_2309_10104.UltraTriple
