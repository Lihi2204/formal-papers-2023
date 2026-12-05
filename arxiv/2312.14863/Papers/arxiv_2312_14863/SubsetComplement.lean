module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza
   Gilani, "Generalized T-Edge Distance-Balanced Graphs", arXiv:2312.14863 (v1),
   https://arxiv.org/abs/2312.14863. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14863.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Bipartite Subset-Complement Graph Family

This module defines the bipartite graph family `subsetComplementGraph a k` on
`Fin a ⊕ (Fin a × Fin k)` (joining `.inl i` to `.inr (j, r)` whenever `i ≠ j`) inside
`namespace Papers.arxiv_2312_14863` under standard Lean axioms, and proves its connectivity,
bipartiteness, exact edge count, exact vertex-closeness and edge-closeness cardinalities, and
concrete balancedness / non-balancedness realizations on `subsetComplementGraph 4 5` (`G_{4,20}`)
and `subsetComplementGraph 18 3` (`G_{18,17,3}`).

## Main declarations

* `Papers.arxiv_2312_14863.subsetComplementGraph`,
  `Papers.arxiv_2312_14863.subsetComplementGraph_def`,
  `Papers.arxiv_2312_14863.instDecidableRelSubsetComplementGraphAdj`.
* `Papers.arxiv_2312_14863.isBipartite_subsetComplementGraph`,
  `Papers.arxiv_2312_14863.connected_subsetComplementGraph`,
  `Papers.arxiv_2312_14863.natCard_edgeSet_subsetComplementGraph`.
* `Papers.arxiv_2312_14863.closerVertexCard_subsetComplementGraph_inl_inr`,
  `Papers.arxiv_2312_14863.closerVertexCard_subsetComplementGraph_inr_inl`,
  `Papers.arxiv_2312_14863.closerEdgeCard_subsetComplementGraph_inl_inr`,
  `Papers.arxiv_2312_14863.closerEdgeCard_subsetComplementGraph_inr_inl`.
* `Papers.arxiv_2312_14863.isCoorientedGenBalanced_subsetComplementGraph_four_five`,
  `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_subsetComplementGraph_four_five`,
  `Papers.arxiv_2312_14863.isNicelyGenDistBalanced_subsetComplementGraph_four_five`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_subsetComplementGraph_eighteen_three`,
  `Papers.arxiv_2312_14863.not_isGenDistBalanced_subsetComplementGraph_eighteen_three`.

## Source correspondence

Supports the Cartesian-product realizations and counterexamples for Section 3 (Proposition 3.1) and
Section 4 (introductory remark, Lemma 4.2, and Lemma 4.3) of
`template.tex` (`arXiv:2312.14863v1`).

See `README.md#formalization-notes` for how `subsetComplementGraph 4 5` and
`subsetComplementGraph 18 3` witness the repaired Cartesian-product criteria and refute the
unguarded forward implications in Section 3 and Section 4.
-/

public section

namespace Papers.arxiv_2312_14863

open SimpleGraph

/-- Bipartite graph `subsetComplementGraph a k` on `Fin a ⊕ (Fin a × Fin k)` where `.inl i` is
adjacent to `.inr (j, r)` iff `i ≠ j`. -/
@[expose] def subsetComplementGraph (a k : ℕ) : SimpleGraph (Fin a ⊕ (Fin a × Fin k)) where
  Adj
    | .inl i, .inr p => i ≠ p.1
    | .inr p, .inl i => p.1 ≠ i
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => id
    | .inl _, .inr _ => Ne.symm
    | .inr _, .inl _ => Ne.symm
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl _ => id
    | .inr _ => id

/-- Definitional expansion of adjacency in `subsetComplementGraph`. -/
theorem subsetComplementGraph_def (a k : ℕ) :
    (subsetComplementGraph a k).Adj = fun x y ↦ match x, y with
      | .inl i, .inr p => i ≠ p.1
      | .inr p, .inl i => p.1 ≠ i
      | .inl _, .inl _ => False
      | .inr _, .inr _ => False := by rfl

@[simp, grind =] theorem subsetComplementGraph_adj_inl_inr (a k : ℕ) (i : Fin a)
    (p : Fin a × Fin k) :
    (subsetComplementGraph a k).Adj (.inl i) (.inr p) ↔ i ≠ p.1 := by rfl

@[simp, grind =] theorem subsetComplementGraph_adj_inr_inl (a k : ℕ) (p : Fin a × Fin k)
    (i : Fin a) :
    (subsetComplementGraph a k).Adj (.inr p) (.inl i) ↔ p.1 ≠ i := by rfl

@[simp, grind =] theorem subsetComplementGraph_adj_inl_inl (a k : ℕ) (i₁ i₂ : Fin a) :
    (subsetComplementGraph a k).Adj (.inl i₁) (.inl i₂) ↔ False := by rfl

@[simp, grind =] theorem subsetComplementGraph_adj_inr_inr (a k : ℕ) (p₁ p₂ : Fin a × Fin k) :
    (subsetComplementGraph a k).Adj (.inr p₁) (.inr p₂) ↔ False := by rfl

/-- Adjacency in `subsetComplementGraph a k` is decidable. -/
instance instDecidableRelSubsetComplementGraphAdj (a k : ℕ) :
    DecidableRel (subsetComplementGraph a k).Adj
  | .inl i, .inr p => inferInstanceAs <| Decidable (i ≠ p.1)
  | .inr p, .inl i => inferInstanceAs <| Decidable (p.1 ≠ i)
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- Every graph `subsetComplementGraph a k` is bipartite. -/
theorem isBipartite_subsetComplementGraph (a k : ℕ) :
    (subsetComplementGraph a k).IsBipartite :=
  ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) (by
    rintro (i | ⟨j, r⟩) (i' | ⟨j', r'⟩) h <;> simp at h ⊢)⟩

private lemma exists_fin_ne_two {a : ℕ} (ha : 3 ≤ a) (i j : Fin a) :
    ∃ m : Fin a, m ≠ i ∧ m ≠ j := by
  by_cases h0 : i.1 ≠ 0 ∧ j.1 ≠ 0
  · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h.symm),
      fun h ↦ h0.2 (congrArg Fin.val h.symm)⟩
  · by_cases h1 : i.1 ≠ 1 ∧ j.1 ≠ 1
    · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h.symm),
        fun h ↦ h1.2 (congrArg Fin.val h.symm)⟩
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro h <;>
        have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

private lemma edist_subsetComplementGraph_inl_inl {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    (i₁ i₂ : Fin a) :
    (subsetComplementGraph a k).edist (.inl i₁) (.inl i₂) = if i₁ = i₂ then 0 else 2 := by
  by_cases h : i₁ = i₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨m, hm₁, hm₂⟩ := exists_fin_ne_two ha i₁ i₂
    refine edist_eq_two_iff.mpr ⟨fun hc ↦ h (Sum.inl.inj hc), by simp,
      ⟨.inr (m, ⟨0, hk⟩), by simp [mem_commonNeighbors, hm₁.symm, hm₂.symm]⟩⟩

private lemma edist_subsetComplementGraph_inr_inr {a k : ℕ} (ha : 3 ≤ a)
    (p₁ p₂ : Fin a × Fin k) :
    (subsetComplementGraph a k).edist (.inr p₁) (.inr p₂) = if p₁ = p₂ then 0 else 2 := by
  by_cases h : p₁ = p₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨m, hm₁, hm₂⟩ := exists_fin_ne_two ha p₁.1 p₂.1
    refine edist_eq_two_iff.mpr ⟨fun hc ↦ h (Sum.inr.inj hc), by simp,
      ⟨.inl m, by simp [mem_commonNeighbors, hm₁.symm, hm₂.symm]⟩⟩

private lemma edist_subsetComplementGraph_inl_inr {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    (i : Fin a) (p : Fin a × Fin k) :
    (subsetComplementGraph a k).edist (.inl i) (.inr p) = if i = p.1 then 3 else 1 := by
  by_cases h : i = p.1
  · simp only [h, ↓reduceIte]
    obtain ⟨j', hj', _⟩ := exists_fin_ne_two ha p.1 p.1
    obtain ⟨i', hi'₁, hi'₂⟩ := exists_fin_ne_two ha p.1 j'
    have h1 : (subsetComplementGraph a k).Adj (.inl p.1) (.inr (j', ⟨0, hk⟩)) := by
      simp [hj'.symm]
    have h2 : (subsetComplementGraph a k).Adj (.inr (j', ⟨0, hk⟩)) (.inl i') := by
      simp [hi'₂.symm]
    have h3 : (subsetComplementGraph a k).Adj (.inl i') (.inr p) := by simp [hi'₁]
    have hle : (subsetComplementGraph a k).edist (.inl p.1) (.inr p) ≤ 3 :=
      edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))
    have hgt : (2 : ℕ∞) < (subsetComplementGraph a k).edist (.inl p.1) (.inr p) := by
      rw [two_lt_edist_iff]
      refine ⟨by simp, by simp, ?_⟩
      ext (x | q) <;> simp [mem_commonNeighbors]
    have hge : (3 : ℕ∞) ≤ (subsetComplementGraph a k).edist (.inl p.1) (.inr p) := by
      rw [show (3 : ℕ∞) = 2 + 1 from rfl]
      exact Order.add_one_le_of_lt hgt
    exact le_antisymm hle hge
  · simp only [h, ↓reduceIte]
    exact edist_eq_one_iff_adj.mpr (by simp [h])

private lemma edist_subsetComplementGraph_inr_inl {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    (p : Fin a × Fin k) (i : Fin a) :
    (subsetComplementGraph a k).edist (.inr p) (.inl i) = if i = p.1 then 3 else 1 := by
  rw [edist_comm, edist_subsetComplementGraph_inl_inr ha hk]

/-- For `3 ≤ a` and `1 ≤ k`, `subsetComplementGraph a k` is connected. -/
theorem connected_subsetComplementGraph {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k) :
    (subsetComplementGraph a k).Connected := by
  have hne : Nonempty (Fin a ⊕ (Fin a × Fin k)) := ⟨.inl ⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  rw [← edist_ne_top_iff_reachable]
  rcases u with i | p <;> rcases v with j | q
  · rw [edist_subsetComplementGraph_inl_inl ha hk]; split_ifs <;> simp
  · rw [edist_subsetComplementGraph_inl_inr ha hk]; split_ifs <;> simp
  · rw [edist_subsetComplementGraph_inr_inl ha hk]; split_ifs <;> simp
  · rw [edist_subsetComplementGraph_inr_inr ha]; split_ifs <;> simp

private def subsetComplementGraphEdgeMap (a k : ℕ) :
    ({p : Fin a × Fin a // p.1 ≠ p.2} × Fin k) → (subsetComplementGraph a k).edgeSet :=
  fun q ↦ ⟨s(.inl q.1.1.1, .inr (q.1.1.2, q.2)),
    (subsetComplementGraph_adj_inl_inr a k q.1.1.1 (q.1.1.2, q.2)).mpr q.1.2⟩

private lemma subsetComplementGraphEdgeMap_bijective (a k : ℕ) :
    Function.Bijective (subsetComplementGraphEdgeMap a k) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨i₁, j₁⟩, h₁⟩, r₁⟩ ⟨⟨⟨i₂, j₂⟩, h₂⟩, r₂⟩ h
    have hval := congrArg Subtype.val h
    simp only [subsetComplementGraphEdgeMap, Sym2.eq_iff] at hval
    rcases hval with ⟨ha, hb⟩ | ⟨ha, _⟩
    · obtain rfl := Sum.inl.inj ha
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj hb)
      rfl
    · exact absurd ha Sum.inl_ne_inr
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at hs
      rcases x with i | ⟨j, r⟩ <;> rcases y with i' | ⟨j', r'⟩
      · simp at hs
      · rw [subsetComplementGraph_adj_inl_inr] at hs
        exact ⟨(⟨(i, j'), hs⟩, r'), rfl⟩
      · rw [subsetComplementGraph_adj_inr_inl] at hs
        exact ⟨(⟨(i', j), hs.symm⟩, r), Subtype.ext Sym2.eq_swap⟩
      · simp at hs

private lemma ncard_fin_pair_ne (a : ℕ) :
    Nat.card {p : Fin a × Fin a // p.1 ≠ p.2} = a * (a - 1) := by
  have hset : {p : Fin a × Fin a | p.1 ≠ p.2} = (Set.diagonal (Fin a))ᶜ := by
    ext ⟨i, j⟩; simp
  have hdiag : (Set.diagonal (Fin a)).ncard = a := by
    have hrg : Set.diagonal (Fin a) = Set.range (fun i : Fin a ↦ (i, i)) := by
      ext ⟨i, j⟩; simp [eq_comm]
    rw [hrg, ← Set.image_univ, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  change Nat.card ({p : Fin a × Fin a | p.1 ≠ p.2} : Set (Fin a × Fin a)) = a * (a - 1)
  rw [Nat.card_coe_set_eq, hset, Set.ncard_compl, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, hdiag]
  rcases Nat.eq_zero_or_pos a with rfl | _
  · simp
  · rw [Nat.mul_sub_left_distrib, mul_one]

/-- Exact edge cardinality of `subsetComplementGraph a k`: `a * k * (a - 1)`. -/
theorem natCard_edgeSet_subsetComplementGraph (a k : ℕ) :
    Nat.card (subsetComplementGraph a k).edgeSet = a * k * (a - 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (subsetComplementGraphEdgeMap_bijective a k)),
    Nat.card_prod, ncard_fin_pair_ne, Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

private lemma ncard_fin_prod_fst_ne (a k : ℕ) (i : Fin a) :
    ({p : Fin a × Fin k | p.1 ≠ i} : Set (Fin a × Fin k)).ncard = k * (a - 1) := by
  have hset : ({p : Fin a × Fin k | p.1 ≠ i} : Set (Fin a × Fin k)) =
      ({i}ᶜ : Set (Fin a)) ×ˢ (Set.univ : Set (Fin k)) := by
    ext ⟨j, r⟩; simp
  rw [hset, Set.ncard_prod, Set.ncard_compl, Set.ncard_singleton, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin,
    mul_comm]

private lemma ncard_fin_ne_two {a : ℕ} {i j : Fin a} (hij : i ≠ j) :
    ({m : Fin a | m ≠ i ∧ m ≠ j} : Set (Fin a)).ncard = a - 2 := by
  have hset : ({m : Fin a | m ≠ i ∧ m ≠ j} : Set (Fin a)) = ({i, j} : Set (Fin a))ᶜ := by
    ext m; simp [not_or]
  rw [hset, Set.ncard_compl, Set.ncard_pair hij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact vertex-closeness cardinality on the left side of an edge in `subsetComplementGraph a k`
for `3 ≤ a` and `1 ≤ k`: `k * (a - 1) + 1`. -/
theorem closerVertexCard_subsetComplementGraph_inl_inr {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    {i j : Fin a} (hij : i ≠ j) (r : Fin k) :
    (subsetComplementGraph a k).closerVertexCard (.inl i) (.inr (j, r)) = k * (a - 1) + 1 := by
  let S₁ : Set (Fin a ⊕ (Fin a × Fin k)) := Sum.inl '' ({i, j} : Set (Fin a))
  let S₂ : Set (Fin a ⊕ (Fin a × Fin k)) :=
    Sum.inr '' (({p : Fin a × Fin k | p.1 ≠ i} \ {(j, r)}) : Set (Fin a × Fin k))
  have hset : {w : Fin a ⊕ (Fin a × Fin k) |
        (subsetComplementGraph a k).edist w (.inl i) <
          (subsetComplementGraph a k).edist w (.inr (j, r))} = S₁ ∪ S₂ := by
    ext (i' | ⟨j', r'⟩)
    · simp only [Set.mem_ofPred_eq, edist_subsetComplementGraph_inl_inl ha hk,
        edist_subsetComplementGraph_inl_inr ha hk, Set.mem_union, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, exists_eq_right,
        Set.mem_sdiff, reduceCtorEq, and_false, exists_false, or_false, S₁, S₂]
      by_cases h1 : i' = i
      · simp [h1, hij]
      · by_cases h2 : i' = j
        · simp [h2, hij.symm]; norm_num
        · simp [h1, h2]
    · simp only [Set.mem_ofPred_eq, edist_subsetComplementGraph_inr_inl ha hk,
        edist_subsetComplementGraph_inr_inr ha, Set.mem_union, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, and_false, exists_false,
        Set.mem_sdiff, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_right, false_or, S₁, S₂]
      by_cases h1 : i = j'
      · have hne : (j', r') ≠ (j, r) := fun h ↦ hij (h1.trans (congrArg Prod.fst h))
        simp [h1, hne]
      · by_cases h2 : (j', r') = (j, r)
        · simp [h1, h2]
        · simp [h1, h2, ne_comm]
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by
    subst h1; exact Sum.inr_ne_inl h2
  have hmem : (j, r) ∈ ({p : Fin a × Fin k | p.1 ≠ i} : Set (Fin a × Fin k)) := hij.symm
  have hpos : 1 ≤ k * (a - 1) := Nat.succ_le_of_lt (Nat.mul_pos hk (by omega))
  rw [closerVertexCard_def, hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_pair hij,
    Set.ncard_sdiff_singleton_of_mem hmem, ncard_fin_prod_fst_ne]
  omega

/-- Exact vertex-closeness cardinality on the right side of an edge in `subsetComplementGraph a k`
for `3 ≤ a` and `1 ≤ k`: `a + k - 1`. -/
theorem closerVertexCard_subsetComplementGraph_inr_inl {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    {i j : Fin a} (hij : i ≠ j) (r : Fin k) :
    (subsetComplementGraph a k).closerVertexCard (.inr (j, r)) (.inl i) = a + k - 1 := by
  have hsum := (isBipartite_subsetComplementGraph a k).closerVertexCard_add_eq_card
    (connected_subsetComplementGraph ha hk) (by simp [hij] :
      (subsetComplementGraph a k).Adj (.inl i) (.inr (j, r)))
  rw [closerVertexCard_subsetComplementGraph_inl_inr ha hk hij r, Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  have hmul : k ≤ a * k := Nat.le_mul_of_pos_left k (by omega)
  have hsub : k * (a - 1) + 1 = a * k - k + 1 := by
    rw [mul_comm k (a - 1), Nat.mul_sub_right_distrib, one_mul]
  omega

private lemma subsetComplementGraph_edgeEDist_inl {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    (i i' j' : Fin a) (hi'j' : i' ≠ j') (r' : Fin k) :
    (subsetComplementGraph a k).edgeEDist (.inl i) s(.inl i', .inr (j', r')) =
      if i' = i then 0 else if j' = i then 2 else 1 := by
  rw [edgeEDist_mk, edist_subsetComplementGraph_inl_inl ha hk,
    edist_subsetComplementGraph_inl_inr ha hk]
  by_cases h1 : i' = i
  · have h2 : i ≠ j' := h1 ▸ hi'j'
    simp [h1, h2]
  · by_cases h2 : j' = i
    · simp [h1, h2, Ne.symm h1]; norm_num
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma subsetComplementGraph_edgeEDist_inr {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    (j : Fin a) (r : Fin k) (i' j' : Fin a) (hi'j' : i' ≠ j') (r' : Fin k) :
    (subsetComplementGraph a k).edgeEDist (.inr (j, r)) s(.inl i', .inr (j', r')) =
      if (j', r') = (j, r) then 0 else if i' = j then 2 else 1 := by
  rw [edgeEDist_mk, edist_subsetComplementGraph_inr_inl ha hk,
    edist_subsetComplementGraph_inr_inr ha]
  by_cases h1 : (j', r') = (j, r)
  · have hj' : j' = j := (Prod.ext_iff.mp h1).1
    have hi'j : i' ≠ j := hj' ▸ hi'j'
    simp [h1, hi'j]
  · have h1' : ¬ (j = j' ∧ r = r') := fun ⟨hj, hr⟩ ↦ h1 (Prod.ext hj.symm hr.symm)
    by_cases h2 : i' = j
    · simp [h1, h1', h2]; norm_num
    · simp [h1, h1', h2]

/-- Exact edge-closeness cardinality on the left side of an edge in `subsetComplementGraph a k`
for `3 ≤ a` and `1 ≤ k`: `k * (2 * a - 3) - 1`. -/
theorem closerEdgeCard_subsetComplementGraph_inl_inr {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    {i j : Fin a} (hij : i ≠ j) (r : Fin k) :
    (subsetComplementGraph a k).closerEdgeCard (.inl i) (.inr (j, r)) =
      k * (2 * a - 3) - 1 := by
  let f := subsetComplementGraphEdgeMap a k
  have hf := subsetComplementGraphEdgeMap_bijective a k
  let A : Set ({p : Fin a × Fin a // p.1 ≠ p.2} × Fin k) :=
    {q | q.1.1.1 = i ∧ (q.1.1.2, q.2) ≠ (j, r)}
  let B : Set ({p : Fin a × Fin a // p.1 ≠ p.2} × Fin k) :=
    {q | q.1.1.1 = j ∧ q.1.1.2 ≠ i}
  have himg : (subsetComplementGraph a k).closerEdgeSet (.inl i) (.inr (j, r)) =
      f '' (A ∪ B) := by
    ext e
    obtain ⟨⟨⟨⟨i', j'⟩, hi'j'⟩, r'⟩, rfl⟩ := hf.2 e
    rw [hf.1.mem_set_image, mem_closerEdgeSet]
    change (subsetComplementGraph a k).edgeEDist (.inl i) s(.inl i', .inr (j', r')) <
        (subsetComplementGraph a k).edgeEDist (.inr (j, r)) s(.inl i', .inr (j', r')) ↔
      (i' = i ∧ (j', r') ≠ (j, r)) ∨ (i' = j ∧ j' ≠ i)
    rw [subsetComplementGraph_edgeEDist_inl ha hk i i' j' hi'j' r',
      subsetComplementGraph_edgeEDist_inr ha hk j r i' j' hi'j' r']
    by_cases h1 : i' = i
    · by_cases hp : (j', r') = (j, r) <;> simp [h1, hp, hij]
    · by_cases h2 : i' = j
      · have hp : (j', r') ≠ (j, r) := fun h ↦ hi'j' (h2.trans (congrArg Prod.fst h).symm)
        have hp' : ¬ (i = j ∧ r' = r) := fun ⟨h, _⟩ ↦ hij h
        by_cases hj' : j' = i <;> simp [h2, hp, hj', hij.symm, hp']
      · by_cases hp : (j', r') = (j, r)
        · have hj' : j' ≠ i := fun h ↦ hij (((congrArg Prod.fst hp).symm.trans h).symm)
          simp [h1, h2, hp, hj']
        · have hp' : ¬ (i = j ∧ r' = r) := fun ⟨h, _⟩ ↦ hij h
          by_cases hj' : j' = i <;> simp [h1, h2, hp, hj', hp']
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hij (hA.1.symm.trans hB.1)
  have hA : A.ncard = k * (a - 1) - 1 := by
    let g : ({p : Fin a × Fin k | p.1 ≠ i} \ {(j, r)} : Set (Fin a × Fin k)) →
        {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k :=
      fun p ↦ (⟨(i, p.1.1), Ne.symm p.2.1⟩, p.1.2)
    have hginj : Function.Injective g := fun p₁ p₂ h ↦ by
      have h1 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.2) h
      have h2 := congrArg Prod.snd h
      exact Subtype.ext (Prod.ext h1 h2)
    have hAg : A = Set.range g := by
      ext ⟨⟨⟨i', j'⟩, hi'j'⟩, r'⟩
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(j', r'), ⟨h1 ▸ hi'j'.symm, h2⟩⟩, ?_⟩, ?_⟩
      · subst h1; rfl
      · rintro ⟨⟨⟨j₀, r₀⟩, hj₀⟩, h⟩
        have h1 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.1) h
        have h2 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.2) h
        have h3 := congrArg Prod.snd h
        dsimp [g] at h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, hj₀.2⟩
    have hmem : (j, r) ∈ ({p : Fin a × Fin k | p.1 ≠ i} : Set (Fin a × Fin k)) := hij.symm
    rw [hAg, ← Set.image_univ, Set.ncard_image_of_injective _ hginj, Set.ncard_univ,
      Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hmem, ncard_fin_prod_fst_ne]
  have hB : B.ncard = k * (a - 2) := by
    let g : ({m : Fin a | m ≠ i ∧ m ≠ j} : Set (Fin a)) × Fin k →
        {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k :=
      fun ⟨⟨m, hm⟩, r'⟩ ↦ (⟨(j, m), hm.2.symm⟩, r')
    have hginj : Function.Injective g := fun ⟨⟨m₁, _⟩, r₁⟩ ⟨⟨m₂, _⟩, r₂⟩ h ↦ by
      have h1 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.2) h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) h2
    have hBg : B = Set.range g := by
      ext ⟨⟨⟨i', j'⟩, hi'j'⟩, r'⟩
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(⟨j', ⟨h2, h1 ▸ hi'j'.symm⟩⟩, r'), ?_⟩, ?_⟩
      · subst h1; rfl
      · rintro ⟨⟨⟨m, hm⟩, r₀⟩, h⟩
        have h1 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.1) h
        have h2 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.2) h
        dsimp [g] at h1 h2; subst h1 h2; exact ⟨rfl, hm.1⟩
    rw [hBg, ← Set.image_univ, Set.ncard_image_of_injective _ hginj, Set.ncard_univ,
      Nat.card_prod, Nat.card_coe_set_eq, ncard_fin_ne_two hij,
      Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]
  rw [closerEdgeCard_def, himg, Set.ncard_image_of_injective _ hf.1,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA, hB]
  have hpos1 : 1 ≤ k * (a - 1) := Nat.succ_le_of_lt (Nat.mul_pos hk (by omega))
  have h12 : (a - 1) + (a - 2) = 2 * a - 3 := by omega
  calc (k * (a - 1) - 1) + k * (a - 2)
      = k * (a - 1) + k * (a - 2) - 1 := by omega
    _ = k * ((a - 1) + (a - 2)) - 1 := by rw [← mul_add]
    _ = k * (2 * a - 3) - 1 := by rw [h12]

/-- Exact edge-closeness cardinality on the right side of an edge in `subsetComplementGraph a k`
for `3 ≤ a` and `1 ≤ k`: `(a - 2) * (k + 1)`. -/
theorem closerEdgeCard_subsetComplementGraph_inr_inl {a k : ℕ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    {i j : Fin a} (hij : i ≠ j) (r : Fin k) :
    (subsetComplementGraph a k).closerEdgeCard (.inr (j, r)) (.inl i) = (a - 2) * (k + 1) := by
  let f := subsetComplementGraphEdgeMap a k
  have hf := subsetComplementGraphEdgeMap_bijective a k
  let A : Set ({p : Fin a × Fin a // p.1 ≠ p.2} × Fin k) :=
    {q | q.1.1.1 ≠ i ∧ q.1.1.1 ≠ j ∧ (q.1.1.2, q.2) = (j, r)}
  let B : Set ({p : Fin a × Fin a // p.1 ≠ p.2} × Fin k) :=
    {q | q.1.1.1 ≠ i ∧ q.1.1.1 ≠ j ∧ q.1.1.2 = i}
  have himg : (subsetComplementGraph a k).closerEdgeSet (.inr (j, r)) (.inl i) =
      f '' (A ∪ B) := by
    ext e
    obtain ⟨⟨⟨⟨i', j'⟩, hi'j'⟩, r'⟩, rfl⟩ := hf.2 e
    rw [hf.1.mem_set_image, mem_closerEdgeSet]
    change (subsetComplementGraph a k).edgeEDist (.inr (j, r)) s(.inl i', .inr (j', r')) <
        (subsetComplementGraph a k).edgeEDist (.inl i) s(.inl i', .inr (j', r')) ↔
      (i' ≠ i ∧ i' ≠ j ∧ (j', r') = (j, r)) ∨ (i' ≠ i ∧ i' ≠ j ∧ j' = i)
    rw [subsetComplementGraph_edgeEDist_inl ha hk i i' j' hi'j' r',
      subsetComplementGraph_edgeEDist_inr ha hk j r i' j' hi'j' r']
    by_cases h1 : i' = i
    · by_cases hp : (j', r') = (j, r) <;> simp [h1, hp, hij]
    · by_cases h2 : i' = j
      · have hp : (j', r') ≠ (j, r) := fun h ↦ hi'j' (h2.trans (congrArg Prod.fst h).symm)
        have hp' : ¬ (i = j ∧ r' = r) := fun ⟨h, _⟩ ↦ hij h
        by_cases hj' : j' = i <;> simp [h2, hp, hj', hij.symm, hp']
      · by_cases hp : (j', r') = (j, r)
        · have hj' : j' ≠ i := fun h ↦ hij (((congrArg Prod.fst hp).symm.trans h).symm)
          simp [h1, h2, hp, hj']
        · have hp' : ¬ (i = j ∧ r' = r) := fun ⟨h, _⟩ ↦ hij h
          by_cases hj' : j' = i <;> simp [h1, h2, hp, hj', hp']
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦
    hij (((congrArg Prod.fst hA.2.2).symm.trans hB.2.2).symm)
  have hA : A.ncard = a - 2 := by
    let g : ({m : Fin a | m ≠ i ∧ m ≠ j} : Set (Fin a)) →
        {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k :=
      fun ⟨m, hm⟩ ↦ (⟨(m, j), hm.2⟩, r)
    have hginj : Function.Injective g := fun ⟨m₁, _⟩ ⟨m₂, _⟩ h ↦
      Subtype.ext (congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.1) h)
    have hAg : A = Set.range g := by
      ext ⟨⟨⟨i', j'⟩, hi'j'⟩, r'⟩
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨i', h1, h2⟩, ?_⟩, ?_⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h3; rfl
      · rintro ⟨⟨m, hm⟩, h⟩
        have h1 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.1) h
        have h2 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.2) h
        have h3 := congrArg Prod.snd h
        dsimp [g] at h1 h2 h3; subst h1 h2 h3; exact ⟨hm.1, hm.2, rfl⟩
    rw [hAg, ← Set.image_univ, Set.ncard_image_of_injective _ hginj, Set.ncard_univ,
      Nat.card_coe_set_eq, ncard_fin_ne_two hij]
  have hB : B.ncard = (a - 2) * k := by
    let g : ({m : Fin a | m ≠ i ∧ m ≠ j} : Set (Fin a)) × Fin k →
        {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k :=
      fun ⟨⟨m, hm⟩, r'⟩ ↦ (⟨(m, i), hm.1⟩, r')
    have hginj : Function.Injective g := fun ⟨⟨m₁, _⟩, r₁⟩ ⟨⟨m₂, _⟩, r₂⟩ h ↦ by
      have h1 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.1) h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) h2
    have hBg : B = Set.range g := by
      ext ⟨⟨⟨i', j'⟩, hi'j'⟩, r'⟩
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(⟨i', h1, h2⟩, r'), ?_⟩, ?_⟩
      · subst h3; rfl
      · rintro ⟨⟨⟨m, hm⟩, r₀⟩, h⟩
        have h1 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.1) h
        have h2 := congrArg (fun x : {p : Fin a × Fin a // p.1 ≠ p.2} × Fin k ↦ x.1.1.2) h
        dsimp [g] at h1 h2; subst h1 h2; exact ⟨hm.1, hm.2, rfl⟩
    rw [hBg, ← Set.image_univ, Set.ncard_image_of_injective _ hginj, Set.ncard_univ,
      Nat.card_prod, Nat.card_coe_set_eq, ncard_fin_ne_two hij,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [closerEdgeCard_def, himg, Set.ncard_image_of_injective _ hf.1,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hA, hB]
  ring

/-- `subsetComplementGraph 4 5` (`G_{4,20}`) is co-oriented generalized `2`-balanced, with edge
closeness `(24, 12)` and vertex closeness `(16, 8)`. -/
theorem isCoorientedGenBalanced_subsetComplementGraph_four_five :
    IsCoorientedGenBalanced (subsetComplementGraph 4 5) 2 := by
  rw [isCoorientedGenBalanced_def]
  rintro (i | ⟨j, r⟩) (i' | ⟨j', r'⟩) hadj
  · simp at hadj
  · rw [subsetComplementGraph_adj_inl_inr] at hadj
    exact Or.inl ⟨by
        rw [closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj,
          closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj],
      by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj,
          closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj]⟩
  · rw [subsetComplementGraph_adj_inr_inl] at hadj
    exact Or.inr ⟨by
        rw [closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj.symm,
          closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj.symm],
      by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj.symm,
          closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj.symm]⟩
  · simp at hadj

/-- `subsetComplementGraph 4 5` (`G_{4,20}`) is nicely generalized `2`-edge distance-balanced with
balance parameter `γ' = 12`. -/
theorem isNicelyGenEdgeDistBalanced_subsetComplementGraph_four_five :
    IsNicelyGenEdgeDistBalanced (subsetComplementGraph 4 5) 2 := by
  rw [isNicelyGenEdgeDistBalanced_def]
  refine ⟨12, by decide, fun u v hadj ↦ ?_⟩
  rcases u with i | ⟨j, r⟩ <;> rcases v with i' | ⟨j', r'⟩
  · simp at hadj
  · rw [subsetComplementGraph_adj_inl_inr] at hadj
    exact Or.inl ⟨by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj],
      by
        rw [closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj]⟩
  · rw [subsetComplementGraph_adj_inr_inl] at hadj
    exact Or.inr ⟨by
        rw [closerEdgeCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj.symm],
      by
        rw [closerEdgeCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj.symm]⟩
  · simp at hadj

/-- `subsetComplementGraph 4 5` (`G_{4,20}`) is nicely generalized `2`-distance-balanced with
balance parameter `γ = 8`. -/
theorem isNicelyGenDistBalanced_subsetComplementGraph_four_five :
    IsNicelyGenDistBalanced (subsetComplementGraph 4 5) 2 := by
  rw [isNicelyGenDistBalanced_def]
  refine ⟨8, by decide, fun u v hadj ↦ ?_⟩
  rcases u with i | ⟨j, r⟩ <;> rcases v with i' | ⟨j', r'⟩
  · simp at hadj
  · rw [subsetComplementGraph_adj_inl_inr] at hadj
    exact Or.inl ⟨by
        rw [closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj],
      by
        rw [closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj]⟩
  · rw [subsetComplementGraph_adj_inr_inl] at hadj
    exact Or.inr ⟨by
        rw [closerVertexCard_subsetComplementGraph_inl_inr (by decide) (by decide) hadj.symm],
      by
        rw [closerVertexCard_subsetComplementGraph_inr_inl (by decide) (by decide) hadj.symm]⟩
  · simp at hadj

/-- `subsetComplementGraph 18 3` (`G_{18,17,3}`, `72` vertices, `918` edges, edge closeness
`(98, 64)`) is not generalized `2`-edge distance-balanced. -/
theorem not_isGenEdgeDistBalanced_subsetComplementGraph_eighteen_three :
    ¬ IsGenEdgeDistBalanced (subsetComplementGraph 18 3) 2 := by
  intro h
  have hadj : (subsetComplementGraph 18 3).Adj (.inl 0) (.inr (1, 0)) := by decide
  have h1 := closerEdgeCard_subsetComplementGraph_inl_inr (a := 18) (k := 3)
    (by decide) (by decide) (by decide : (0 : Fin 18) ≠ 1) (0 : Fin 3)
  have h2 := closerEdgeCard_subsetComplementGraph_inr_inl (a := 18) (k := 3)
    (by decide) (by decide) (by decide : (0 : Fin 18) ≠ 1) (0 : Fin 3)
  rcases (isGenEdgeDistBalanced_def (subsetComplementGraph 18 3) 2).mp h hadj with heq | heq <;>
    omega

/-- `subsetComplementGraph 18 3` (`G_{18,17,3}`, vertex closeness `(52, 20)`) is not generalized
`2`-distance-balanced. -/
theorem not_isGenDistBalanced_subsetComplementGraph_eighteen_three :
    ¬ IsGenDistBalanced (subsetComplementGraph 18 3) 2 := by
  intro h
  have hadj : (subsetComplementGraph 18 3).Adj (.inl 0) (.inr (1, 0)) := by decide
  have h1 := closerVertexCard_subsetComplementGraph_inl_inr (a := 18) (k := 3)
    (by decide) (by decide) (by decide : (0 : Fin 18) ≠ 1) (0 : Fin 3)
  have h2 := closerVertexCard_subsetComplementGraph_inr_inl (a := 18) (k := 3)
    (by decide) (by decide) (by decide : (0 : Fin 18) ≠ 1) (0 : Fin 3)
  rcases (isGenDistBalanced_def (subsetComplementGraph 18 3) 2).mp h hadj with heq | heq <;>
    omega

end Papers.arxiv_2312_14863
