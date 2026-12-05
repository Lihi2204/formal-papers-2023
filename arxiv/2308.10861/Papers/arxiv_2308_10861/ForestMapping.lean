module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farah Ben Naoum, Christophe Godin, Romain
   Azaïs, "Characterization of random walks on space of unordered trees using efficient metric
   simulation", arXiv:2308.10861, https://arxiv.org/abs/2308.10861. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10861.EditOps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat

/-!
# Valid Forest Mappings for Unordered Tree Edit Distance (`arXiv:2308.10861`, Section 3.1)

Formalizes valid forest mappings `M(v, w) ⊆ C(v) × C(w)` (`main.tex:291-301`), their full cost
functional (`main.tex:299`), optimal forest mapping cost `minForestMappingCost`, and the structural
maximum-cardinality theorem showing that every optimal forest mapping on positive-weight subtrees
matches exactly `min m n` child pairs.

## Main definitions

* `OTree.toUnordered`: canonical projection `OTree → UnorderedTree`.
* `ForestMapping`: valid 1-to-1 forest mapping `M ⊆ Fin m × Fin n` (`main.tex:292`), with
  unmatched sets `unmatchedLeft` (`M⁻`), `unmatchedRight` (`M⁺`), and cost `ForestMapping.cost`
  (`main.tex:299`).
* `minForestMappingCost`: optimal forest mapping cost `δ_FM(v, w)`.
* `listMin`: computable minimum over a base value and a list of natural numbers.

## Main results

* `ForestMapping.exists_maxCard_le_cost`: greedy extension to cardinality `min m n` without
  increasing cost when `d i j ≤ wL i + wR j`.
* `ForestMapping.card_pairs_eq_min_of_optimal`: strict optimality forces maximum cardinality
  `M.pairs.card = min m n` when `d i j < wL i + wR j`.
* `minForestMappingCost_symm`, `minForestMappingCost_congr_equiv`: symmetry and reindexing
  invariance of optimal forest mapping cost.
-/

public section

namespace Papers.arxiv_2308_10861

open OTree

/-! ### 1. Canonical Quotient Projection Helper -/

/-- Canonical projection from an ordered rooted tree to its unordered isomorphism class. -/
@[expose] def OTree.toUnordered (T : OTree) : UnorderedTree :=
  Quotient.mk OTree.isoSetoid T

theorem OTree.toUnordered_eq_iff {T₁ T₂ : OTree} :
    T₁.toUnordered = T₂.toUnordered ↔ T₁.Iso T₂ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[simp] theorem OTree.size_toUnordered (T : OTree) : T.toUnordered.size = T.size :=
  UnorderedTree.size_mk T

@[simp] theorem OTree.height_toUnordered (T : OTree) : T.toUnordered.height = T.height :=
  UnorderedTree.height_mk T

@[simp] theorem OTree.outdegree_toUnordered (T : OTree) :
    T.toUnordered.outdegree = T.outdegree :=
  UnorderedTree.outdegree_mk T

@[simp] theorem OTree.leafCount_toUnordered (T : OTree) :
    T.toUnordered.leafCount = T.leafCount :=
  UnorderedTree.leafCount_mk T

@[simp] theorem OTree.strahler_toUnordered (T : OTree) :
    T.toUnordered.strahler = T.strahler :=
  UnorderedTree.strahler_mk T

@[simp] theorem OTree.toUnordered_leaf : OTree.leaf.toUnordered = UnorderedTree.leaf := rfl

/-! ### 2. Valid Forest Mappings (`main.tex:291-301`) -/

/-- A valid forest mapping `M(v, w) ⊆ C(v) × C(w)` satisfying the one-to-one condition
`∀ (x, y) ∈ M, ∀ (x', y') ∈ M, x = x' ↔ y = y'` (`main.tex:292`). -/
@[ext]
structure ForestMapping (m n : ℕ) where
  /-- Matched pairs of child indices `(i, j)`. -/
  pairs : Finset (Fin m × Fin n)
  /-- Exact 1-to-1 matching constraint (`main.tex:292`). -/
  one_to_one : ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 = b.1 ↔ a.2 = b.2

namespace ForestMapping

/-- The empty forest mapping (`M = ∅`). -/
@[expose] def empty (m n : ℕ) : ForestMapping m n :=
  ⟨∅, by simp⟩

theorem empty_pairs (m n : ℕ) : (empty m n).pairs = ∅ := rfl

/-- Left children excluded from `M` (`M⁻(v, w)`, `main.tex:301`). -/
@[expose] def unmatchedLeft {m n : ℕ} (M : ForestMapping m n) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∀ j : Fin n, (i, j) ∉ M.pairs

/-- Right children excluded from `M` (`M⁺(v, w)`, `main.tex:301`). -/
@[expose] def unmatchedRight {m n : ℕ} (M : ForestMapping m n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∀ i : Fin m, (i, j) ∉ M.pairs

/-- Full cost of a forest mapping (`main.tex:299`):
`∑_{(x, y) ∈ M} d(x, y) + ∑_{x ∈ M⁻} wL(x) + ∑_{y ∈ M⁺} wR(y)`. -/
@[expose] def cost {m n : ℕ} (M : ForestMapping m n)
    (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ) : ℕ :=
  (∑ p ∈ M.pairs, d p.1 p.2) + (∑ i ∈ M.unmatchedLeft, wL i) + (∑ j ∈ M.unmatchedRight, wR j)

theorem cost_eq {m n : ℕ} (M : ForestMapping m n)
    (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    M.cost d wL wR =
      (∑ p ∈ M.pairs, d p.1 p.2) + (∑ i ∈ M.unmatchedLeft, wL i) +
        (∑ j ∈ M.unmatchedRight, wR j) :=
  rfl

theorem mem_unmatchedLeft_iff {m n : ℕ} (M : ForestMapping m n) (i : Fin m) :
    i ∈ M.unmatchedLeft ↔ ∀ j : Fin n, (i, j) ∉ M.pairs := by
  simp [unmatchedLeft]

theorem mem_unmatchedRight_iff {m n : ℕ} (M : ForestMapping m n) (j : Fin n) :
    j ∈ M.unmatchedRight ↔ ∀ i : Fin m, (i, j) ∉ M.pairs := by
  simp [unmatchedRight]

theorem cost_empty {m n : ℕ} (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    (empty m n).cost d wL wR = (∑ i : Fin m, wL i) + (∑ j : Fin n, wR j) := by
  simp [cost, empty, unmatchedLeft, unmatchedRight]

/-- Partition of `Fin m` into matched left indices and `M.unmatchedLeft`. -/
theorem sum_matched_add_unmatchedLeft {m n : ℕ} (M : ForestMapping m n) (f : Fin m → ℕ) :
    (∑ p ∈ M.pairs, f p.1) + (∑ i ∈ M.unmatchedLeft, f i) = ∑ i : Fin m, f i := by
  have hinj : Set.InjOn Prod.fst (M.pairs : Set (Fin m × Fin n)) := fun a ha b hb h =>
    Prod.ext h ((M.one_to_one a ha b hb).mp h)
  have himg : ∑ p ∈ M.pairs, f p.1 = ∑ i ∈ M.pairs.image Prod.fst, f i :=
    (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
  rw [himg]
  have hdisj : Disjoint (M.pairs.image Prod.fst) M.unmatchedLeft := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_image] at hi1
    obtain ⟨⟨i', j'⟩, hmem, rfl⟩ := hi1
    exact (mem_unmatchedLeft_iff M i').mp hi2 j' hmem
  have hunion : M.pairs.image Prod.fst ∪ M.unmatchedLeft = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true,
      mem_unmatchedLeft_iff]
    by_cases h : ∃ j : Fin n, (i, j) ∈ M.pairs
    · obtain ⟨j, hj⟩ := h; exact Or.inl ⟨(i, j), hj, rfl⟩
    · push Not at h; exact Or.inr h
  rw [← Finset.sum_union hdisj, hunion]

/-- Partition of `Fin n` into matched right indices and `M.unmatchedRight`. -/
theorem sum_matched_add_unmatchedRight {m n : ℕ} (M : ForestMapping m n) (g : Fin n → ℕ) :
    (∑ p ∈ M.pairs, g p.2) + (∑ j ∈ M.unmatchedRight, g j) = ∑ j : Fin n, g j := by
  have hinj : Set.InjOn Prod.snd (M.pairs : Set (Fin m × Fin n)) := fun a ha b hb h =>
    Prod.ext ((M.one_to_one a ha b hb).mpr h) h
  have himg : ∑ p ∈ M.pairs, g p.2 = ∑ j ∈ M.pairs.image Prod.snd, g j :=
    (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
  rw [himg]
  have hdisj : Disjoint (M.pairs.image Prod.snd) M.unmatchedRight := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_image] at hj1
    obtain ⟨⟨i', j'⟩, hmem, rfl⟩ := hj1
    exact (mem_unmatchedRight_iff M j').mp hj2 i' hmem
  have hunion : M.pairs.image Prod.snd ∪ M.unmatchedRight = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true,
      mem_unmatchedRight_iff]
    by_cases h : ∃ i : Fin m, (i, j) ∈ M.pairs
    · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨(i, j), hi, rfl⟩
    · push Not at h; exact Or.inr h
  rw [← Finset.sum_union hdisj, hunion]

theorem card_pairs_add_unmatchedLeft {m n : ℕ} (M : ForestMapping m n) :
    M.pairs.card + M.unmatchedLeft.card = m := by
  simpa using sum_matched_add_unmatchedLeft M (fun _ => 1)

theorem card_pairs_add_unmatchedRight {m n : ℕ} (M : ForestMapping m n) :
    M.pairs.card + M.unmatchedRight.card = n := by
  simpa using sum_matched_add_unmatchedRight M (fun _ => 1)

theorem card_pairs_le_min {m n : ℕ} (M : ForestMapping m n) :
    M.pairs.card ≤ min m n := by
  have h1 := M.card_pairs_add_unmatchedLeft
  have h2 := M.card_pairs_add_unmatchedRight
  omega

/-- Swap left and right sides of a forest mapping. -/
def symm {m n : ℕ} (M : ForestMapping m n) : ForestMapping n m where
  pairs := M.pairs.image Prod.swap
  one_to_one := by
    intro a ha b hb
    rw [Finset.mem_image] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact (M.one_to_one a' ha' b' hb').symm

theorem cost_symm {m n : ℕ} (M : ForestMapping m n)
    (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    M.symm.cost (fun j i => d i j) wR wL = M.cost d wL wR := by
  have h1 : ∑ p ∈ M.symm.pairs, d p.2 p.1 = ∑ p ∈ M.pairs, d p.1 p.2 := by
    change ∑ p ∈ M.pairs.image Prod.swap, d p.2 p.1 = _
    rw [Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
    rfl
  have hL : M.symm.unmatchedLeft = M.unmatchedRight := by
    ext j
    simp only [mem_unmatchedLeft_iff, mem_unmatchedRight_iff, symm, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, not_exists]
    constructor
    · intro h i hi; exact h i i j ⟨hi, rfl, rfl⟩
    · rintro h i i' j' ⟨hmem, rfl, rfl⟩; exact h i' hmem
  have hR : M.symm.unmatchedRight = M.unmatchedLeft := by
    ext i
    simp only [mem_unmatchedLeft_iff, mem_unmatchedRight_iff, symm, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, not_exists]
    constructor
    · intro h j hj; exact h j i j ⟨hj, rfl, rfl⟩
    · rintro h j i' j' ⟨hmem, rfl, rfl⟩; exact h j' hmem
  simp only [cost, h1, hL, hR]
  omega

/-- Transport a forest mapping along bijections on the left and right child index sets. -/
def ofEquiv {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (M : ForestMapping m₁ n₁) : ForestMapping m₂ n₂ where
  pairs := M.pairs.image fun p => (e₁ p.1, e₂ p.2)
  one_to_one := by
    intro a ha b hb
    rw [Finset.mem_image] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    simp only [e₁.injective.eq_iff, e₂.injective.eq_iff]
    exact M.one_to_one a' ha' b' hb'

theorem cost_ofEquiv {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (M : ForestMapping m₁ n₁) (d : Fin m₂ → Fin n₂ → ℕ) (wL : Fin m₂ → ℕ) (wR : Fin n₂ → ℕ) :
    (M.ofEquiv e₁ e₂).cost d wL wR =
      M.cost (fun i j => d (e₁ i) (e₂ j)) (fun i => wL (e₁ i)) (fun j => wR (e₂ j)) := by
  have hp : ∑ p ∈ (M.ofEquiv e₁ e₂).pairs, d p.1 p.2 =
      ∑ p ∈ M.pairs, d (e₁ p.1) (e₂ p.2) := by
    change ∑ p ∈ M.pairs.image (fun p => (e₁ p.1, e₂ p.2)), d p.1 p.2 = _
    rw [Finset.sum_image]
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e₁.injective h.1) (e₂.injective h.2)
  have hL : (M.ofEquiv e₁ e₂).unmatchedLeft = M.unmatchedLeft.image e₁ := by
    ext i₂
    simp only [mem_unmatchedLeft_iff, Finset.mem_image, ofEquiv, Prod.exists, Prod.mk.injEq,
      not_exists]
    constructor
    · intro h
      refine ⟨e₁.symm i₂, fun j₁ hj₁ =>
        h (e₂ j₁) (e₁.symm i₂) j₁ ⟨hj₁, e₁.apply_symm_apply i₂, rfl⟩, e₁.apply_symm_apply i₂⟩
    · rintro ⟨i₁, hi₁, rfl⟩ j₂ i₁' j₁' ⟨hmem, h1, _⟩
      exact hi₁ j₁' ((e₁.injective h1) ▸ hmem)
  have hR : (M.ofEquiv e₁ e₂).unmatchedRight = M.unmatchedRight.image e₂ := by
    ext j₂
    simp only [mem_unmatchedRight_iff, Finset.mem_image, ofEquiv, Prod.exists, Prod.mk.injEq,
      not_exists]
    constructor
    · intro h
      refine ⟨e₂.symm j₂, fun i₁ hi₁ =>
        h (e₁ i₁) i₁ (e₂.symm j₂) ⟨hi₁, rfl, e₂.apply_symm_apply j₂⟩, e₂.apply_symm_apply j₂⟩
    · rintro ⟨j₁, hj₁, rfl⟩ i₂ i₁' j₁' ⟨hmem, _, h2⟩
      exact hj₁ i₁' ((e₂.injective h2) ▸ hmem)
  simp only [cost, hp, hL, hR,
    Finset.sum_image (fun _ _ _ _ h => e₁.injective h),
    Finset.sum_image (fun _ _ _ _ h => e₂.injective h)]

/-- Insert a fresh pair `(i, j)` of unmatched indices into `M`. -/
def insertPair {m n : ℕ} (M : ForestMapping m n) {i : Fin m} {j : Fin n}
    (hi : i ∈ M.unmatchedLeft) (hj : j ∈ M.unmatchedRight) : ForestMapping m n where
  pairs := insert (i, j) M.pairs
  one_to_one := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb
    rw [Finset.mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · cases ha; cases hb; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · cases ha
      constructor
      · intro h1; dsimp only at h1
        exact False.elim ((mem_unmatchedLeft_iff M i).mp hi b2 (h1 ▸ hb))
      · intro h2; dsimp only at h2
        exact False.elim ((mem_unmatchedRight_iff M j).mp hj b1 (h2 ▸ hb))
    · cases hb
      constructor
      · intro h1; dsimp only at h1
        exact False.elim ((mem_unmatchedLeft_iff M i).mp hi a2 (h1.symm ▸ ha))
      · intro h2; dsimp only at h2
        exact False.elim ((mem_unmatchedRight_iff M j).mp hj a1 (h2.symm ▸ ha))
    · exact M.one_to_one (a1, a2) ha (b1, b2) hb

theorem card_insertPair {m n : ℕ} (M : ForestMapping m n) {i : Fin m} {j : Fin n}
    (hi : i ∈ M.unmatchedLeft) (hj : j ∈ M.unmatchedRight) :
    (M.insertPair hi hj).pairs.card = M.pairs.card + 1 := by
  have hnot : (i, j) ∉ M.pairs := (mem_unmatchedLeft_iff M i).mp hi j
  exact Finset.card_insert_of_notMem hnot

theorem cost_insertPair {m n : ℕ} (M : ForestMapping m n) {i : Fin m} {j : Fin n}
    (hi : i ∈ M.unmatchedLeft) (hj : j ∈ M.unmatchedRight)
    (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    (M.insertPair hi hj).cost d wL wR + wL i + wR j = M.cost d wL wR + d i j := by
  have hnot : (i, j) ∉ M.pairs := (mem_unmatchedLeft_iff M i).mp hi j
  have hp : ∑ p ∈ (M.insertPair hi hj).pairs, d p.1 p.2 =
      d i j + ∑ p ∈ M.pairs, d p.1 p.2 :=
    Finset.sum_insert hnot
  have hL : (M.insertPair hi hj).unmatchedLeft = M.unmatchedLeft.erase i := by
    ext x
    simp only [mem_unmatchedLeft_iff, Finset.mem_erase, insertPair, Finset.mem_insert,
      Prod.mk.injEq, not_or]
    constructor
    · intro h
      refine ⟨fun hx => (h j).1 ⟨hx, rfl⟩, fun y => (h y).2⟩
    · rintro ⟨hne, hx⟩ y
      exact ⟨fun ⟨h1, _⟩ => hne h1, hx y⟩
  have hR : (M.insertPair hi hj).unmatchedRight = M.unmatchedRight.erase j := by
    ext y
    simp only [mem_unmatchedRight_iff, Finset.mem_erase, insertPair, Finset.mem_insert,
      Prod.mk.injEq, not_or]
    constructor
    · intro h
      refine ⟨fun hy => (h i).1 ⟨rfl, hy⟩, fun x => (h x).2⟩
    · rintro ⟨hne, hy⟩ x
      exact ⟨fun ⟨_, h2⟩ => hne h2, hy x⟩
  have hsumL : (∑ x ∈ M.unmatchedLeft.erase i, wL x) + wL i = ∑ x ∈ M.unmatchedLeft, wL x :=
    Finset.sum_erase_add _ _ hi
  have hsumR : (∑ y ∈ M.unmatchedRight.erase j, wR y) + wR j = ∑ y ∈ M.unmatchedRight, wR y :=
    Finset.sum_erase_add _ _ hj
  simp only [cost, hp, hL, hR]
  omega

/-- Any mapping can be greedily extended to a maximum-cardinality mapping (`card = min m n`)
without increasing cost whenever `d i j ≤ wL i + wR j`. -/
theorem exists_maxCard_le_cost {m n : ℕ} (d : Fin m → Fin n → ℕ)
    (wL : Fin m → ℕ) (wR : Fin n → ℕ) (hle : ∀ i j, d i j ≤ wL i + wR j) :
    ∀ (M : ForestMapping m n), ∃ M' : ForestMapping m n,
      M'.pairs.card = min m n ∧ M'.cost d wL wR ≤ M.cost d wL wR := by
  suffices h : ∀ k (M : ForestMapping m n), min m n - M.pairs.card = k →
      ∃ M' : ForestMapping m n, M'.pairs.card = min m n ∧ M'.cost d wL wR ≤ M.cost d wL wR by
    intro M; exact h _ M rfl
  intro k
  induction k with
  | zero =>
    intro M hk
    have hcard := M.card_pairs_le_min
    exact ⟨M, by omega, le_rfl⟩
  | succ k ih =>
    intro M hk
    have hlt : M.pairs.card < min m n := by omega
    have hLpos : 0 < M.unmatchedLeft.card := by have := M.card_pairs_add_unmatchedLeft; omega
    have hRpos : 0 < M.unmatchedRight.card := by have := M.card_pairs_add_unmatchedRight; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hLpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hRpos
    let M₁ := M.insertPair hi hj
    have hcard₁ : M₁.pairs.card = M.pairs.card + 1 := M.card_insertPair hi hj
    have hcost₁ : M₁.cost d wL wR ≤ M.cost d wL wR := by
      have hc : M₁.cost d wL wR + wL i + wR j = M.cost d wL wR + d i j :=
        M.cost_insertPair hi hj d wL wR
      have := hle i j
      omega
    obtain ⟨M', hM'card, hM'cost⟩ := ih M₁ (by omega)
    exact ⟨M', hM'card, hM'cost.trans hcost₁⟩

end ForestMapping

/-- Optimal forest mapping cost `δ_FM(v, w)` (`main.tex:299`). -/
noncomputable def minForestMappingCost {m n : ℕ}
    (d : Fin m → Fin n → ℕ) (wL : Fin m → ℕ) (wR : Fin n → ℕ) : ℕ :=
  sInf {c : ℕ | ∃ M : ForestMapping m n, M.cost d wL wR = c}

theorem minForestMappingCost_le {m n : ℕ} (d : Fin m → Fin n → ℕ)
    (wL : Fin m → ℕ) (wR : Fin n → ℕ) (M : ForestMapping m n) :
    minForestMappingCost d wL wR ≤ M.cost d wL wR :=
  Nat.sInf_le ⟨M, rfl⟩

theorem exists_minForestMapping {m n : ℕ} (d : Fin m → Fin n → ℕ)
    (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    ∃ M : ForestMapping m n, M.cost d wL wR = minForestMappingCost d wL wR := by
  have hne : {c : ℕ | ∃ M : ForestMapping m n, M.cost d wL wR = c}.Nonempty :=
    ⟨(ForestMapping.empty m n).cost d wL wR, ForestMapping.empty m n, rfl⟩
  exact Nat.sInf_mem hne

theorem le_minForestMappingCost {m n : ℕ} {k : ℕ} (d : Fin m → Fin n → ℕ)
    (wL : Fin m → ℕ) (wR : Fin n → ℕ) (h : ∀ M : ForestMapping m n, k ≤ M.cost d wL wR) :
    k ≤ minForestMappingCost d wL wR := by
  obtain ⟨M, hM⟩ := exists_minForestMapping d wL wR
  rw [← hM]
  exact h M

/-- When `d i j < wL i + wR j` for all `(i, j)` (as holds for nonempty subtrees since
`δ(v_i, w_j) ≤ #v_i + #w_j - 2`), every optimal forest mapping has maximum cardinality `min m n`.
-/
theorem ForestMapping.card_pairs_eq_min_of_optimal {m n : ℕ} {d : Fin m → Fin n → ℕ}
    {wL : Fin m → ℕ} {wR : Fin n → ℕ} (hlt : ∀ i j, d i j < wL i + wR j)
    {M : ForestMapping m n} (hopt : M.cost d wL wR = minForestMappingCost d wL wR) :
    M.pairs.card = min m n := by
  by_contra hne
  have hle := M.card_pairs_le_min
  have hcard_lt : M.pairs.card < min m n := by omega
  have hLpos : 0 < M.unmatchedLeft.card := by have := M.card_pairs_add_unmatchedLeft; omega
  have hRpos : 0 < M.unmatchedRight.card := by have := M.card_pairs_add_unmatchedRight; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hLpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hRpos
  have hc := M.cost_insertPair hi hj d wL wR
  have hmin := minForestMappingCost_le d wL wR (M.insertPair hi hj)
  have := hlt i j
  omega

theorem minForestMappingCost_symm {m n : ℕ} (d : Fin m → Fin n → ℕ)
    (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    minForestMappingCost (fun j i => d i j) wR wL = minForestMappingCost d wL wR := by
  apply le_antisymm
  · obtain ⟨M, hM⟩ := exists_minForestMapping d wL wR
    rw [← hM, ← M.cost_symm d wL wR]
    exact minForestMappingCost_le _ _ _ M.symm
  · obtain ⟨M, hM⟩ := exists_minForestMapping (fun j i => d i j) wR wL
    rw [← hM]
    have hcost : M.symm.cost d wL wR = M.cost (fun j i => d i j) wR wL := M.cost_symm _ _ _
    rw [← hcost]
    exact minForestMappingCost_le _ _ _ M.symm

theorem minForestMappingCost_congr_equiv {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂)
    (d₂ : Fin m₂ → Fin n₂ → ℕ) (wL₂ : Fin m₂ → ℕ) (wR₂ : Fin n₂ → ℕ) :
    minForestMappingCost (fun i j => d₂ (e₁ i) (e₂ j)) (fun i => wL₂ (e₁ i)) (fun j => wR₂ (e₂ j)) =
      minForestMappingCost d₂ wL₂ wR₂ := by
  apply le_antisymm
  · obtain ⟨M₂, hM₂⟩ := exists_minForestMapping d₂ wL₂ wR₂
    let M₁ := M₂.ofEquiv e₁.symm e₂.symm
    have hcost : M₁.cost (fun i j => d₂ (e₁ i) (e₂ j)) (fun i => wL₂ (e₁ i)) (fun j => wR₂ (e₂ j)) =
        M₂.cost d₂ wL₂ wR₂ := by
      have h := M₂.cost_ofEquiv e₁.symm e₂.symm (fun i j => d₂ (e₁ i) (e₂ j))
        (fun i => wL₂ (e₁ i)) (fun j => wR₂ (e₂ j))
      simpa using h
    rw [← hM₂, ← hcost]
    exact minForestMappingCost_le _ _ _ M₁
  · obtain ⟨M₁, hM₁⟩ := exists_minForestMapping (fun i j => d₂ (e₁ i) (e₂ j))
      (fun i => wL₂ (e₁ i)) (fun j => wR₂ (e₂ j))
    rw [← hM₁, ← M₁.cost_ofEquiv e₁ e₂ d₂ wL₂ wR₂]
    exact minForestMappingCost_le _ _ _ (M₁.ofEquiv e₁ e₂)

/-! ### 3. List Minimum Helper -/

/-- Minimum of `base` and all elements of a list `xs`. -/
@[expose] def listMin (base : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl min base

theorem listMin_le_base (base : ℕ) (xs : List ℕ) : listMin base xs ≤ base := by
  induction xs generalizing base with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [listMin, List.foldl_cons] at ih ⊢
    exact (ih (min base x)).trans (min_le_left _ _)

theorem listMin_le_of_mem {base x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    listMin base xs ≤ x := by
  induction xs generalizing base with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [listMin, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact (listMin_le_base (min base x) rest).trans (min_le_right _ _)
    · exact ih hrest

theorem le_listMin_iff {k base : ℕ} {xs : List ℕ} :
    k ≤ listMin base xs ↔ k ≤ base ∧ ∀ x ∈ xs, k ≤ x := by
  constructor
  · intro h
    exact ⟨h.trans (listMin_le_base base xs), fun x hx => h.trans (listMin_le_of_mem hx)⟩
  · rintro ⟨hb, hxs⟩
    induction xs generalizing base with
    | nil => exact hb
    | cons a rest ih =>
      simp only [listMin, List.foldl_cons]
      exact ih (le_min hb (hxs a List.mem_cons_self))
        (fun x hx => hxs x (List.mem_cons_of_mem a hx))

theorem listMin_eq_or_mem (base : ℕ) (xs : List ℕ) :
    listMin base xs = base ∨ ∃ x ∈ xs, listMin base xs = x := by
  induction xs generalizing base with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    simp only [listMin, List.foldl_cons]
    rcases ih (min base a) with h | ⟨x, hx, h⟩
    · rcases min_choice base a with hm | hm
      · exact Or.inl (h.trans hm)
      · exact Or.inr ⟨a, List.mem_cons_self, h.trans hm⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, h⟩

end Papers.arxiv_2308_10861
