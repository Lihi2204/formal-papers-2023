module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.MinorFreeness

/-!
# Symmetry, Minimal-Split Reduction, and Finite Decidability Helpers

This module provides the computational and combinatorial reduction machinery used in Section 3 of
Wei, Xu, Yang, and Zhang (`arXiv:2310.12283`) under standard Lean axioms:

1. **Computational helpers (`addEdge`, `finFourSplit`, `finInv`, `mapsToFinset`, `splitInl`)**:
   single-edge additions, `Finset`-backed vertex $4$-splits, computable finite inverses,
   surjective finset image checks, and left-summand embeddings with scoped decidability instances.
2. **Automorphism and symmetry helpers (`isoOfInvPair`, `finset_image_eq_of_mapsToFinset`,
   `autoFourSplitIso`, `isMinor_finFourSplit_of_perm`, `isMinor_finFourSplit_swap`,
   `isoAddEdgeOfAuto`)**: transporting $4$-splits and single-edge additions along graph
   automorphisms and swapping the split halves.
3. **Minimal $4$-split reduction (`exists_minimal_finset_three_split`,
   `eq_erase_pair_of_card_four`, `eq_inter_triple_of_card_five`,
   `eq_triple_and_sdiff_of_card_six`, `iso_of_not_isMinor_of_minimal_iso`,
   `isFourSplitAt_of_finset_iso`)**: trimming arbitrary $4$-splits at vertices of degree at most
   `6` to minimal $(3, 3)$-splits and upgrading minimal isomorphisms to full characterizations via
   edge-addition minor containment.
-/

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-! ### 1. Computational Definitions and Scoped Decidability Instances -/

@[expose] public section

/-- The simple graph obtained from `G` by adding the undirected edge `s(a, b)`. -/
def addEdge {U : Type*} (G : SimpleGraph U) (a b : U) : SimpleGraph U :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}

/-- Scoped decidable adjacency instance for `addEdge G a b`. -/
scoped instance instDecidableRelAddEdgeAdj {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    [DecidableRel G.Adj] {a b : U} : DecidableRel (addEdge G a b).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∨ (s(u, v) = s(a, b) ∧ u ≠ v))
    (by simp [addEdge, sup_adj, fromEdgeSet_adj])

/-- The `Finset`-backed vertex $4$-split `G.fourSplit v (A : Set U) (B : Set U)`. -/
def finFourSplit {U : Type*} (G : SimpleGraph U) (v : U) (A B : Finset U) :
    SimpleGraph ({x : U // x ≠ v} ⊕ Bool) :=
  G.fourSplit v (A : Set U) (B : Set U)

/-- Scoped decidable adjacency instance for `finFourSplit G v A B`. -/
scoped instance instDecidableRelFinFourSplitAdj {U : Type*} [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {v : U} {A B : Finset U} :
    DecidableRel (finFourSplit G v A B).Adj
  | .inl x, .inl y => decidable_of_iff (G.Adj x.1 y.1) fourSplit_adj_inl_inl.symm
  | .inl x, .inr false => decidable_of_iff (x.1 ∈ A) fourSplit_adj_inl_inr_false.symm
  | .inr false, .inl x => decidable_of_iff (x.1 ∈ A) fourSplit_adj_inr_false_inl.symm
  | .inl x, .inr true => decidable_of_iff (x.1 ∈ B) fourSplit_adj_inl_inr_true.symm
  | .inr true, .inl x => decidable_of_iff (x.1 ∈ B) fourSplit_adj_inr_true_inl.symm
  | .inr b₁, .inr b₂ => decidable_of_iff (b₁ ≠ b₂) fourSplit_adj_inr_inr.symm

/-- Computable search-based right/left inverse on `Fin m` for finite bijections. -/
def finInv {m : ℕ} (f : Fin m → Fin m) (x : Fin m) : Fin m :=
  ((List.finRange m).find? fun y ↦ f y == x).getD x

/-- Predicate asserting that `f` maps `A` onto `C` (`A.image f = C`). -/
def mapsToFinset {U : Type*} (f : U → U) (A C : Finset U) : Prop :=
  (∀ x ∈ A, f x ∈ C) ∧ (∀ y ∈ C, ∃ x ∈ A, f x = y)

/-- Scoped decidability instance for `mapsToFinset f A C`. -/
scoped instance instDecidableMapsToFinset {U : Type*} [DecidableEq U]
    (f : U → U) (A C : Finset U) : Decidable (mapsToFinset f A C) :=
  inferInstanceAs (Decidable ((∀ x ∈ A, f x ∈ C) ∧ (∀ y ∈ C, ∃ x ∈ A, f x = y)))

/-- Embed a vertex `x ≠ v` into the left summand `{z : U // z ≠ v} ⊕ Bool` of a $4$-split. -/
def splitInl {U : Type*} {v : U} (x : U) (hx : x ≠ v := by decide) :
    {z : U // z ≠ v} ⊕ Bool :=
  .inl ⟨x, hx⟩

end

/-! ### 2. Automorphism, Symmetry, and Minimal-Split Reductions -/

public section

/-- Definitional expansion of `addEdge`. -/
theorem addEdge_def {U : Type*} (G : SimpleGraph U) (a b : U) :
    addEdge G a b = G ⊔ SimpleGraph.fromEdgeSet {s(a, b)} := rfl

/-- Adjacency characterization for `addEdge`. -/
@[simp] theorem addEdge_adj {U : Type*} {G : SimpleGraph U} {a b u v : U} :
    (addEdge G a b).Adj u v ↔ G.Adj u v ∨ (s(u, v) = s(a, b) ∧ u ≠ v) := by
  rw [addEdge_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]

/-- Definitional expansion of `finFourSplit`. -/
theorem finFourSplit_def {U : Type*} (G : SimpleGraph U) (v : U) (A B : Finset U) :
    finFourSplit G v A B = G.fourSplit v (A : Set U) (B : Set U) := rfl

/-- Construct an automorphism `G ≃g G` from mutually inverse adjacency-preserving maps. -/
def isoOfInvPair {U : Type*} {G : SimpleGraph U} (f g : U → U)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hadj : ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v) : G ≃g G where
  toFun := f
  invFun := g
  left_inv := hgf
  right_inv := hfg
  map_rel_iff' {u v} := hadj u v

/-- Function coercion of `isoOfInvPair f g hfg hgf hadj` equals `f`. -/
theorem isoOfInvPair_coe {U : Type*} {G : SimpleGraph U} (f g : U → U)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hadj : ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v) :
    (isoOfInvPair f g hfg hgf hadj : U → U) = f := by rfl

/-- Applying `isoOfInvPair f g hfg hgf hadj` to a vertex `x` yields `f x`. -/
@[simp] theorem isoOfInvPair_apply {U : Type*} {G : SimpleGraph U} (f g : U → U)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hadj : ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v) (x : U) :
    isoOfInvPair f g hfg hgf hadj x = f x := by rfl

/-- A `mapsToFinset f A C` witness implies `A.image f = C`. -/
theorem finset_image_eq_of_mapsToFinset {U : Type*} [DecidableEq U]
    (f : U → U) {A C : Finset U} (h : mapsToFinset f A C) :
    A.image f = C := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact h.1 x hx
  · rcases h.2 y hy with ⟨x, hx, hxy⟩
    exact Finset.mem_image.mpr ⟨x, hx, hxy⟩

/-- An automorphism `g` fixing `v` lifts to an isomorphism between the corresponding
`finFourSplit` graphs. -/
def autoFourSplitIso {U : Type*} [DecidableEq U] {G : SimpleGraph U}
    (g : G ≃g G) {v : U} (hv : g v = v) (A₀ B₀ : Finset U) :
    finFourSplit G v A₀ B₀ ≃g finFourSplit G v (A₀.image g) (B₀.image g) where
  toFun := Sum.map (fun x ↦ ⟨g x.1, fun h ↦ x.2 (g.injective (h.trans hv.symm))⟩) id
  invFun := Sum.map (fun y ↦ ⟨g.symm y.1,
    fun h ↦ y.2 ((g.apply_symm_apply y.1).symm.trans ((congrArg g h).trans hv))⟩) id
  left_inv u := by rcases u with x | b <;> simp
  right_inv u := by rcases u with y | b <;> simp
  map_rel_iff' {u w} := by
    rcases u with x | (_ | _) <;> rcases w with y | (_ | _) <;>
      simp [finFourSplit_def, g.map_rel_iff]

/-- Transport `IsMinor k33PlusV` from `finFourSplit G v C D` to `finFourSplit G v A₀ B₀` along a
`v`-fixing automorphism mapping `A₀` onto `C` and `B₀` onto `D`. -/
theorem isMinor_finFourSplit_of_perm {U : Type*}
    {G : SimpleGraph U} (g : G ≃g G) {v : U} (hv : g v = v) {A₀ B₀ C D : Finset U}
    (hA : mapsToFinset g A₀ C) (hB : mapsToFinset g B₀ D)
    (hmin : IsMinor k33PlusV (finFourSplit G v C D)) :
    IsMinor k33PlusV (finFourSplit G v A₀ B₀) := by
  classical
  have hCA := finset_image_eq_of_mapsToFinset g hA
  have hDB := finset_image_eq_of_mapsToFinset g hB
  exact (Iso.isMinor_congr_right (autoFourSplitIso g hv A₀ B₀)).mpr (by rwa [hCA, hDB])

/-- Swap the two split parts in `IsMinor k33PlusV (finFourSplit G v B₀ A₀)`. -/
theorem isMinor_finFourSplit_swap {U : Type*} {G : SimpleGraph U} {v : U}
    {A₀ B₀ : Finset U} (hmin : IsMinor k33PlusV (finFourSplit G v B₀ A₀)) :
    IsMinor k33PlusV (finFourSplit G v A₀ B₀) :=
  (Iso.isMinor_congr_right (G.fourSplitSwapIso v (A₀ : Set U) (B₀ : Set U))).mpr hmin

/-- Given a $4$-split `(A, B)` of a vertex `v` of degree at most `6` (with `neighborFinset v = N`),
there exist $3$-element subsets `A₀ ⊆ A` and `B₀ ⊆ B` covering `N`. -/
theorem exists_minimal_finset_three_split {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {v : U} {N : Finset U}
    (hN : G.neighborFinset v = N) (hcard : N.card ≤ 6)
    {A B : Set U} (hA : A ⊆ G.neighborSet v) (hB : B ⊆ G.neighborSet v)
    (hAB : A ∪ B = G.neighborSet v) (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) :
    ∃ A₀ B₀ : Finset U, A₀ ⊆ N ∧ B₀ ⊆ N ∧ A₀ ∪ B₀ = N ∧
      A₀.card = 3 ∧ B₀.card = 3 ∧ (A₀ : Set U) ⊆ A ∧ (B₀ : Set U) ⊆ B := by
  classical
  let Af := A.toFinset
  let Bf := B.toFinset
  have hmemN : ∀ x, x ∈ N ↔ G.Adj v x := fun x ↦ by rw [← hN, mem_neighborFinset]
  have hAfN : Af ⊆ N := fun x hx ↦ (hmemN x).mpr (hA (Set.mem_toFinset.mp hx))
  have hBfN : Bf ⊆ N := fun x hx ↦ (hmemN x).mpr (hB (Set.mem_toFinset.mp hx))
  have hAfBf : Af ∪ Bf = N := by
    ext x
    simp only [Finset.mem_union, Af, Bf, Set.mem_toFinset, hmemN]
    exact (Set.ext_iff.mp hAB x).trans (mem_neighborSet G v x)
  have hAf3 : 3 ≤ Af.card := by
    have hc : Af.card = A.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    omega
  have hBf3 : 3 ≤ Bf.card := by
    have hc : Bf.card = B.ncard := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    omega
  have hsdiffB_sub : N \ Bf ⊆ Af := fun x hx ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxBf⟩
    rcases Finset.mem_union.mp (hAfBf.symm ▸ hxN) with hxAf | hxBf'
    · exact hxAf
    · exact (hxBf hxBf').elim
  have hsdiffB_card : (N \ Bf).card ≤ 3 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hBfN
    omega
  obtain ⟨A₀, hNBA₀, hA₀Af, hA₀3⟩ :=
    Finset.exists_subsuperset_card_eq hsdiffB_sub hsdiffB_card hAf3
  have hA₀N : A₀ ⊆ N := hA₀Af.trans hAfN
  have hA₀Bf : A₀ ∪ Bf = N := Finset.Subset.antisymm (Finset.union_subset hA₀N hBfN)
    fun x hxN ↦ by
      by_cases hxB : x ∈ Bf
      · exact Finset.mem_union_right _ hxB
      · exact Finset.mem_union_left _ (hNBA₀ (Finset.mem_sdiff.mpr ⟨hxN, hxB⟩))
  have hsdiffA_sub : N \ A₀ ⊆ Bf := fun x hx ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxA₀⟩
    rcases Finset.mem_union.mp (hA₀Bf.symm ▸ hxN) with hxA₀' | hxBf
    · exact (hxA₀ hxA₀').elim
    · exact hxBf
  have hsdiffA_card : (N \ A₀).card ≤ 3 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hA₀N
    omega
  obtain ⟨B₀, hNAB₀, hB₀Bf, hB₀3⟩ :=
    Finset.exists_subsuperset_card_eq hsdiffA_sub hsdiffA_card hBf3
  have hB₀N : B₀ ⊆ N := hB₀Bf.trans hBfN
  have hA₀B₀ : A₀ ∪ B₀ = N := Finset.Subset.antisymm (Finset.union_subset hA₀N hB₀N)
    fun x hxN ↦ by
      by_cases hxA : x ∈ A₀
      · exact Finset.mem_union_left _ hxA
      · exact Finset.mem_union_right _ (hNAB₀ (Finset.mem_sdiff.mpr ⟨hxN, hxA⟩))
  refine ⟨A₀, B₀, hA₀N, hB₀N, hA₀B₀, hA₀3, hB₀3, ?_, ?_⟩
  · intro x hx; exact Set.mem_toFinset.mp (hA₀Af hx)
  · intro x hx; exact Set.mem_toFinset.mp (hB₀Bf hx)

/-- Every minimal $(3, 3)$-cover `(A₀, B₀)` of a $4$-element set `N` has the form
`(N.erase a, N.erase b)` for distinct `a, b ∈ N`. -/
theorem eq_erase_pair_of_card_four {U : Type*} [DecidableEq U] {N A₀ B₀ : Finset U}
    (hN4 : N.card = 4) (hA₀N : A₀ ⊆ N) (hB₀N : B₀ ⊆ N) (hAB : A₀ ∪ B₀ = N)
    (hA₀3 : A₀.card = 3) (hB₀3 : B₀.card = 3) :
    ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ A₀ = N.erase a ∧ B₀ = N.erase b := by
  have hcardA : (N \ A₀).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hA₀N; omega
  have hcardB : (N \ B₀).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hB₀N; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcardA
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcardB
  have haN : a ∈ N := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
  have hbN : b ∈ N := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).1
  have hAeq : A₀ = N.erase a := by
    ext x; have hx := Finset.ext_iff.mp ha x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase] at hx ⊢
    exact ⟨fun h ↦ ⟨fun hxa ↦ (hx.mpr hxa).2 h, hA₀N h⟩,
      fun ⟨hxa, hxN⟩ ↦ by_contra fun hnA ↦ hxa (hx.mp ⟨hxN, hnA⟩)⟩
  have hBeq : B₀ = N.erase b := by
    ext x; have hx := Finset.ext_iff.mp hb x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase] at hx ⊢
    exact ⟨fun h ↦ ⟨fun hxb ↦ (hx.mpr hxb).2 h, hB₀N h⟩,
      fun ⟨hxb, hxN⟩ ↦ by_contra fun hnB ↦ hxb (hx.mp ⟨hxN, hnB⟩)⟩
  have hab : a ≠ b := fun heq ↦ by
    subst heq
    have haAB : a ∈ A₀ ∪ B₀ := hAB.symm ▸ haN
    simp [hAeq, hBeq] at haAB
  exact ⟨a, haN, b, hbN, hab, hAeq, hBeq⟩

/-- Every minimal $(3, 3)$-cover `(A₀, B₀)` of a $5$-element set `N` shares a unique common element
`w` and satisfies `A₀ = {w, x, y}` and `B₀ = insert w (N \ {w, x, y})`. -/
theorem eq_inter_triple_of_card_five {U : Type*} [DecidableEq U] {N A₀ B₀ : Finset U}
    (hN5 : N.card = 5) (hA₀N : A₀ ⊆ N) (hB₀N : B₀ ⊆ N) (hAB : A₀ ∪ B₀ = N)
    (hA₀3 : A₀.card = 3) (hB₀3 : B₀.card = 3) :
    ∃ w ∈ N, ∃ x ∈ N, ∃ y ∈ N, w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
      A₀ = {w, x, y} ∧ B₀ = insert w (N \ {w, x, y}) := by
  have hinter1 : (A₀ ∩ B₀).card = 1 := by
    have := Finset.card_union_add_card_inter A₀ B₀
    rw [hAB, hN5, hA₀3, hB₀3] at this; omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hinter1
  have hwAB : w ∈ A₀ ∩ B₀ := hw ▸ Finset.mem_singleton_self w
  obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hwAB
  have herase2 : (A₀.erase w).card = 2 := by
    rw [Finset.card_erase_of_mem hwA, hA₀3]
  obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp herase2
  have hx_er : x ∈ A₀.erase w := hxy_eq ▸ by simp
  have hy_er : y ∈ A₀.erase w := hxy_eq ▸ by simp
  obtain ⟨hxw, hxA⟩ := Finset.mem_erase.mp hx_er
  obtain ⟨hyw, hyA⟩ := Finset.mem_erase.mp hy_er
  have hAeq : A₀ = {w, x, y} := by
    rw [← Finset.insert_erase hwA, hxy_eq]
  have hBeq : B₀ = insert w (N \ {w, x, y}) := by
    rw [← hAeq]
    ext u
    simp only [Finset.mem_insert, Finset.mem_sdiff]
    refine ⟨fun huB ↦ ?_, ?_⟩
    · by_cases huw : u = w
      · exact Or.inl huw
      · refine Or.inr ⟨hB₀N huB, fun huA ↦ huw ?_⟩
        exact Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨huA, huB⟩)
    · rintro (rfl | ⟨huN, huA⟩)
      · exact hwB
      · rcases Finset.mem_union.mp (hAB.symm ▸ huN) with huA' | huB
        · exact (huA huA').elim
        · exact huB
  exact ⟨w, hA₀N hwA, x, hA₀N hxA, y, hA₀N hyA, hxw.symm, hyw.symm, hxy, hAeq, hBeq⟩

/-- Every minimal $(3, 3)$-cover `(A₀, B₀)` of a $6$-element set `N` partitions `N` into a triple
`{x, y, z}` and its complement `N \ {x, y, z}`. -/
theorem eq_triple_and_sdiff_of_card_six {U : Type*} [DecidableEq U] {N A₀ B₀ : Finset U}
    (hN6 : N.card = 6) (hA₀N : A₀ ⊆ N) (hB₀N : B₀ ⊆ N) (hAB : A₀ ∪ B₀ = N)
    (hA₀3 : A₀.card = 3) (hB₀3 : B₀.card = 3) :
    ∃ x ∈ N, ∃ y ∈ N, ∃ z ∈ N, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      A₀ = {x, y, z} ∧ B₀ = N \ {x, y, z} := by
  have hinter0 : (A₀ ∩ B₀).card = 0 := by
    have := Finset.card_union_add_card_inter A₀ B₀
    rw [hAB, hN6, hA₀3, hB₀3] at this; omega
  have hdisj : A₀ ∩ B₀ = ∅ := Finset.card_eq_zero.mp hinter0
  have hBeq : B₀ = N \ A₀ := by
    ext u; simp only [Finset.mem_sdiff]
    refine ⟨fun huB ↦ ⟨hB₀N huB, fun huA ↦ ?_⟩, fun ⟨huN, huA⟩ ↦ ?_⟩
    · have hm : u ∈ (∅ : Finset U) := hdisj ▸ Finset.mem_inter.mpr ⟨huA, huB⟩
      simp at hm
    · rcases Finset.mem_union.mp (hAB.symm ▸ huN) with huA' | huB
      · exact (huA huA').elim
      · exact huB
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hA₀3
  exact ⟨x, hA₀N (by simp), y, hA₀N (by simp), z, hA₀N (by simp),
    hxy, hxz, hyz, rfl, hBeq⟩

/-- If `G'` is isomorphic to `G.fourSplit v A B`, contains no `k33PlusV` minor, and the minimal
split `finFourSplit G v A₀ B₀` is isomorphic to `H₀` whose single-edge additions all have a
`k33PlusV` minor, then `G'` is isomorphic to `H₀`. -/
theorem iso_of_not_isMinor_of_minimal_iso {U V W : Type*} {G : SimpleGraph U} {v : U}
    {A₀ B₀ : Finset U} {A B : Set U} {G' : SimpleGraph V} {H₀ : SimpleGraph W}
    (hA₀ : (A₀ : Set U) ⊆ A) (hB₀ : (B₀ : Set U) ⊆ B)
    (hA : A ⊆ G.neighborSet v) (hB : B ⊆ G.neighborSet v)
    (e : G' ≃g G.fourSplit v A B) (hnot : ¬ IsMinor k33PlusV G')
    (iso₀ : finFourSplit G v A₀ B₀ ≃g H₀)
    (hedge : ∀ K : SimpleGraph ({x : U // x ≠ v} ⊕ Bool),
      IsEdgeAddition H₀ K → IsMinor k33PlusV K) :
    Nonempty (G' ≃g H₀) := by
  by_cases hsub : A ⊆ (A₀ : Set U) ∧ B ⊆ (B₀ : Set U)
  · have hAeq : A = (A₀ : Set U) := Set.Subset.antisymm hsub.1 hA₀
    have hBeq : B = (B₀ : Set U) := Set.Subset.antisymm hsub.2 hB₀
    subst hAeq hBeq
    exact ⟨e.trans iso₀⟩
  · obtain ⟨K, hKle, hKedge⟩ := exists_isEdgeAddition_le_fourSplit hA₀ hB₀ hA hB hsub
    have hKedge' : IsEdgeAddition H₀ K :=
      (Iso.isEdgeAddition_congr iso₀ (Iso.refl : K ≃g K)).mp hKedge
    exact False.elim (hnot ((Iso.isMinor_congr_right e).mpr
      ((hedge K hKedge').trans (IsMinor.of_le hKle))))

/-- An automorphism `g` of `G` induces an isomorphism `addEdge G u v ≃g addEdge G (g u) (g v)`.
-/
def isoAddEdgeOfAuto {U : Type*} {G : SimpleGraph U} (g : G ≃g G) (u v : U) :
    addEdge G u v ≃g addEdge G (g u) (g v) where
  toEquiv := g.toEquiv
  map_rel_iff' {x y} := by
    simp [addEdge_def, sup_adj, fromEdgeSet_adj, g.map_rel_iff, g.injective.eq_iff,
      g.injective.ne_iff]

/-- Package a `finFourSplit` isomorphism with finite neighbor-cover witnesses into a
`G.IsFourSplitAt v G'` witness. -/
theorem isFourSplitAt_of_finset_iso {U V : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {v : U} {A₀ B₀ : Finset U} {G' : SimpleGraph V}
    (hA₀ : A₀ ⊆ G.neighborFinset v) (hB₀ : B₀ ⊆ G.neighborFinset v)
    (hAB₀ : A₀ ∪ B₀ = G.neighborFinset v) (hA3 : 3 ≤ A₀.card) (hB3 : 3 ≤ B₀.card)
    (e : G' ≃g finFourSplit G v A₀ B₀) : G.IsFourSplitAt v G' := by
  rw [isFourSplitAt_iff]
  refine ⟨A₀, B₀, ?_, ?_, ?_, ?_, ?_, ⟨e⟩⟩
  · rw [← G.coe_neighborFinset v]; exact Finset.coe_subset.mpr hA₀
  · rw [← G.coe_neighborFinset v]; exact Finset.coe_subset.mpr hB₀
  · rw [← Finset.coe_union, ← G.coe_neighborFinset v, hAB₀]
  · rwa [Set.ncard_coe_finset]
  · rwa [Set.ncard_coe_finset]

end

end Papers.arxiv_2310_12283
