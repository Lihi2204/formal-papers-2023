module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09283.TailDecomposition

/-!
# Spanning-Tree Invariance of Strip Graphs with Tails

This module formalizes degree-$1$ leaf-attachment invariance for spanning trees on induced
subgraphs and deduces $t(S_{n,k,j}) = t(S_{n-2k})$ for $n \ge 5$, $j \in \mathbb{Z}$, and
$0 \le k \le \lceil (n - 2) / 2 \rceil$ from Section 2 of Akihiro Munemasa and Yuuho Tanaka,
*Convex subgraphs and spanning trees of the square cycles* (`arXiv:2302.09283v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09283.spanningTreeCard_stripGraphWithTails`: for $n \ge 5$,
  $j \in \mathbb{Z}$, and $0 \le k \le \lceil (n - 2) / 2 \rceil$,
  `spanningTreeCard (stripGraphWithTails n k j)` equals
  `spanningTreeCard (stripGraph (n - 2 * k.toNat))`.

## Source correspondence

- `arXiv:2302.09283v1`, Section 2 (`\label{sec:2}`, Preliminaries, lines 245–250):
  - `\label{lem:strip_tail}` ($t(S_{n,k,j}) = t(S_{n-2k})$):
    `Papers.arxiv_2302_09283.spanningTreeCard_stripGraphWithTails`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### 1. Degree-One Leaf Attachment for Induced Subgraphs -/

section LeafAttachment

private def finsetInsertEmb {V : Type*} [DecidableEq V] (A : Finset V) (v : V) :
    A ↪ (insert v A : Finset V) where
  toFun x := ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  inj' a b h := Subtype.ext
    (show a.1 = b.1 from congrArg (fun z : (insert v A : Finset V) ↦ z.1) h)

private lemma finsetInsertEmb_ne_leaf {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (hv : v ∉ A) (x : A) :
    finsetInsertEmb A v x ≠ ⟨v, Finset.mem_insert_self v A⟩ := fun h ↦ by
  have hx : x.1 = v := congrArg Subtype.val h
  exact hv (hx ▸ x.2)

private def extendFinsetLeaf {V : Type*} [DecidableEq V] {A : Finset V} {v : V} (uA : A)
    (T₀ : SimpleGraph A) : SimpleGraph (insert v A : Finset V) :=
  T₀.map (finsetInsertEmb A v) ⊔
    edge (finsetInsertEmb A v uA) ⟨v, Finset.mem_insert_self v A⟩

private lemma extendFinsetLeaf_adj {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (hv : v ∉ A) (uA : A) (T₀ : SimpleGraph A) (a b : (insert v A : Finset V)) :
    (extendFinsetLeaf (v := v) uA T₀).Adj a b ↔
      (∃ x y : A, T₀.Adj x y ∧ finsetInsertEmb A v x = a ∧ finsetInsertEmb A v y = b) ∨
        (a = finsetInsertEmb A v uA ∧ b = ⟨v, Finset.mem_insert_self v A⟩) ∨
        (a = ⟨v, Finset.mem_insert_self v A⟩ ∧ b = finsetInsertEmb A v uA) := by
  have hne := finsetInsertEmb_ne_leaf hv uA
  rw [extendFinsetLeaf, sup_adj, map_adj, edge_adj]
  refine or_congr Iff.rfl ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · exact hne.symm

private lemma comap_extendFinsetLeaf {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (hv : v ∉ A) (uA : A) (T₀ : SimpleGraph A) :
    (extendFinsetLeaf (v := v) uA T₀).comap (finsetInsertEmb A v) = T₀ := by
  ext x y
  rw [comap_adj, extendFinsetLeaf_adj hv]
  have hx := finsetInsertEmb_ne_leaf hv x
  have hy := finsetInsertEmb_ne_leaf hv y
  simp only [(finsetInsertEmb A v).injective.eq_iff, hx, hy, and_false, false_and, or_false]
  exact ⟨fun ⟨x', y', h, hx', hy'⟩ ↦ hx' ▸ hy' ▸ h, fun h ↦ ⟨x, y, h, rfl, rfl⟩⟩

private lemma eq_leaf_or_mem_finsetInsertEmb {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (a : (insert v A : Finset V)) :
    a = ⟨v, Finset.mem_insert_self v A⟩ ∨ ∃ x : A, a = finsetInsertEmb A v x := by
  by_cases ha : a.1 = v
  · exact Or.inl (Subtype.ext ha)
  · exact Or.inr ⟨⟨a.1, Finset.mem_of_mem_insert_of_ne a.2 ha⟩, rfl⟩

private lemma extendFinsetLeaf_comap_eq {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (hv : v ∉ A) {uA : A} {T : SimpleGraph (insert v A : Finset V)}
    (huniq : ∀ w : (insert v A : Finset V),
      T.Adj w ⟨v, Finset.mem_insert_self v A⟩ ↔ w = finsetInsertEmb A v uA) :
    extendFinsetLeaf (v := v) uA (T.comap (finsetInsertEmb A v)) = T := by
  ext a b
  rw [extendFinsetLeaf_adj hv]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro (⟨x, y, hxy, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hxy
    · exact (huniq _).mpr rfl
    · exact ((huniq _).mpr rfl).symm
  · rcases eq_leaf_or_mem_finsetInsertEmb a with rfl | ⟨x, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, (huniq b).mp hab.symm⟩)
    · rcases eq_leaf_or_mem_finsetInsertEmb b with rfl | ⟨y, rfl⟩
      · exact Or.inr (Or.inl ⟨(huniq _).mp hab, rfl⟩)
      · exact Or.inl ⟨x, y, hab, rfl, rfl⟩

private lemma ncard_edgeSet_extendFinsetLeaf {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (hv : v ∉ A) (uA : A) (T₀ : SimpleGraph A) :
    (extendFinsetLeaf (v := v) uA T₀).edgeSet.ncard = T₀.edgeSet.ncard + 1 := by
  let vB : (insert v A : Finset V) := ⟨v, Finset.mem_insert_self v A⟩
  have hne : finsetInsertEmb A v uA ≠ vB := finsetInsertEmb_ne_leaf hv uA
  have hdisj : Disjoint (⇑(finsetInsertEmb A v).sym2Map '' T₀.edgeSet)
      ({s(finsetInsertEmb A v uA, vB)} : Set (Sym2 (insert v A : Finset V))) := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨e, _, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact finsetInsertEmb_ne_leaf hv y h2
      · exact finsetInsertEmb_ne_leaf hv x h1
  rw [extendFinsetLeaf, edgeSet_sup, edgeSet_map, edgeSet_edge_of_ne hne,
    Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ (finsetInsertEmb A v).sym2Map.injective,
    Set.ncard_singleton]

private lemma reachable_map_of_adj {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : α → β) (hf : ∀ ⦃a b⦄, G.Adj a b → H.Reachable (f a) (f b)) {u v : α}
    (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (hf hadj).trans ih

private lemma isTree_extendFinsetLeaf {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (hv : v ∉ A) (uA : A) {T₀ : SimpleGraph A} (hT₀ : T₀.IsTree) :
    (extendFinsetLeaf (v := v) uA T₀).IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, ncard_edgeSet_extendFinsetLeaf hv]
  have hcard := (isTree_iff_connected_and_card.mp hT₀).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  have hcardB : Nat.card (insert v A : Finset V) = A.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_insert_of_notMem hv]
  rw [hcardB]
  have hneB : Nonempty (insert v A : Finset V) := ⟨⟨v, Finset.mem_insert_self v A⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, by omega⟩
  have hreach_emb : ∀ x : A,
      (extendFinsetLeaf (v := v) uA T₀).Reachable
        (finsetInsertEmb A v uA) (finsetInsertEmb A v x) := fun x ↦
    reachable_map_of_adj (finsetInsertEmb A v)
      (fun p q hpq ↦ Adj.reachable ((extendFinsetLeaf_adj hv uA T₀ _ _).mpr
        (Or.inl ⟨p, q, hpq, rfl, rfl⟩)))
      (hT₀.connected uA x)
  have hreach_all : ∀ w : (insert v A : Finset V),
      (extendFinsetLeaf (v := v) uA T₀).Reachable (finsetInsertEmb A v uA) w := fun w ↦ by
    rcases eq_leaf_or_mem_finsetInsertEmb w with rfl | ⟨x, rfl⟩
    · exact Adj.reachable ((extendFinsetLeaf_adj hv uA T₀ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact hreach_emb x
  exact (hreach_all a).symm.trans (hreach_all b)

private lemma isTree_comap_of_unique_leaf {V : Type*} [DecidableEq V] {A : Finset V} {v : V}
    (hv : v ∉ A) {uA : A} {T : SimpleGraph (insert v A : Finset V)} (hT : T.IsTree)
    (huniq : ∀ w : (insert v A : Finset V),
      T.Adj w ⟨v, Finset.mem_insert_self v A⟩ ↔ w = finsetInsertEmb A v uA) :
    (T.comap (finsetInsertEmb A v)).IsTree := by
  have hext := extendFinsetLeaf_comap_eq hv huniq
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  have hcard := (isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_coe_set_eq, ← hext, ncard_edgeSet_extendFinsetLeaf hv,
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_insert_of_notMem hv] at hcard
  have hneA : Nonempty A := ⟨uA⟩
  refine ⟨⟨fun x y ↦ ?_⟩, by omega⟩
  let proj (b : (insert v A : Finset V)) : A :=
    if hb : b.1 = v then uA else ⟨b.1, Finset.mem_of_mem_insert_of_ne b.2 hb⟩
  have hproj_emb : ∀ z : A, proj (finsetInsertEmb A v z) = z := fun z ↦ by
    dsimp only [proj, finsetInsertEmb, Function.Embedding.coeFn_mk]
    split_ifs with hb
    · exact False.elim (hv (hb ▸ z.2))
    · rfl
  have hproj_leaf : proj ⟨v, Finset.mem_insert_self v A⟩ = uA := by simp [proj]
  have hproj_adj : ∀ ⦃a b : (insert v A : Finset V)⦄,
      (extendFinsetLeaf (v := v) uA (T.comap (finsetInsertEmb A v))).Adj a b →
        (T.comap (finsetInsertEmb A v)).Reachable (proj a) (proj b) := by
    intro a b hab
    rcases (extendFinsetLeaf_adj hv uA _ a b).mp hab with
      ⟨p, q, hpq, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hproj_emb, hproj_emb]; exact hpq.reachable
    · rw [hproj_emb, hproj_leaf]
    · rw [hproj_leaf, hproj_emb]
  have hreach : (extendFinsetLeaf (v := v) uA (T.comap (finsetInsertEmb A v))).Reachable
      (finsetInsertEmb A v x) (finsetInsertEmb A v y) := by
    rw [hext]; exact hT.connected _ _
  rw [← hproj_emb x, ← hproj_emb y]
  exact reachable_map_of_adj proj hproj_adj hreach

private def induceFinsetIso {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    G.induce (A : Set V) ≃g G.comap (fun x : A ↦ x.1) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe
  map_rel_iff' := Iff.rfl

private lemma spanningTreeCard_induce_insert_of_unique_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {v u : V} (hv : v ∉ A) (hu : u ∈ A)
    (huniq : ∀ w ∈ insert v A, G.Adj w v ↔ w = u) :
    spanningTreeCard (G.induce ((insert v A : Finset V) : Set V)) =
      spanningTreeCard (G.induce (A : Set V)) := by
  rw [spanningTreeCard_eq_of_iso (induceFinsetIso G (insert v A)),
    spanningTreeCard_eq_of_iso (induceFinsetIso G A)]
  let GB : SimpleGraph (insert v A : Finset V) := G.comap (fun x ↦ x.1)
  let GA : SimpleGraph A := G.comap (fun x ↦ x.1)
  let uA : A := ⟨u, hu⟩
  let vB : (insert v A : Finset V) := ⟨v, Finset.mem_insert_self v A⟩
  have hadj_uv : GB.Adj (finsetInsertEmb A v uA) vB :=
    (huniq u (Finset.mem_insert_of_mem hu)).mpr rfl
  have huniq_tree : ∀ {T : SimpleGraph (insert v A : Finset V)}, T ≤ GB → T.IsTree →
      ∀ w : (insert v A : Finset V), T.Adj w vB ↔ w = finsetInsertEmb A v uA := by
    intro T hTG hT
    obtain ⟨p⟩ := hT.connected vB (finsetInsertEmb A v uA)
    have hp_ne : ¬p.Nil := Walk.not_nil_of_ne (finsetInsertEmb_ne_leaf hv uA).symm
    have hw₀ : T.Adj p.snd vB := (p.adj_snd hp_ne).symm
    have hw₀_eq : p.snd = finsetInsertEmb A v uA :=
      Subtype.ext ((huniq p.snd.1 p.snd.2).mp (hTG hw₀))
    exact fun w ↦ ⟨fun hw ↦ Subtype.ext ((huniq w.1 w.2).mp (hTG hw)),
      fun hw ↦ by rw [hw, ← hw₀_eq]; exact hw₀⟩
  let eqv : GB.spanningTrees ≃ GA.spanningTrees :=
    { toFun := fun T ↦ ⟨T.1.comap (finsetInsertEmb A v), by
        obtain ⟨hTG, hT⟩ := mem_spanningTrees_iff.mp T.2
        exact mem_spanningTrees_iff.mpr
          ⟨fun x y hxy ↦ hTG hxy, isTree_comap_of_unique_leaf hv hT (huniq_tree hTG hT)⟩⟩
      invFun := fun T₀ ↦ ⟨extendFinsetLeaf (v := v) uA T₀.1, by
        obtain ⟨hT₀G, hT₀⟩ := mem_spanningTrees_iff.mp T₀.2
        refine mem_spanningTrees_iff.mpr ⟨fun a b hab ↦ ?_, isTree_extendFinsetLeaf hv uA hT₀⟩
        rcases (extendFinsetLeaf_adj hv uA T₀.1 a b).mp hab with
          ⟨x, y, hxy, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hT₀G hxy
        · exact hadj_uv
        · exact hadj_uv.symm⟩
      left_inv := fun T ↦ by
        obtain ⟨hTG, hT⟩ := mem_spanningTrees_iff.mp T.2
        exact Subtype.ext (extendFinsetLeaf_comap_eq hv (huniq_tree hTG hT))
      right_inv := fun T₀ ↦ Subtype.ext (comap_extendFinsetLeaf hv uA T₀.1) }
  rw [spanningTreeCard_def, spanningTreeCard_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr eqv

end LeafAttachment

/-! ### 2. Spanning-Tree Invariance of `stripGraphWithTails` -/

section StripTailsInvariance

/-- For every integer $n \ge 5$, integer $j$, and integer $k$ satisfying
$0 \le k \le \lceil (n - 2) / 2 \rceil$, the number of spanning trees of the strip graph
with tails `stripGraphWithTails n k j` equals the number of spanning trees of the strip graph
`stripGraph (n - 2 * k.toNat)`. -/
theorem spanningTreeCard_stripGraphWithTails {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (j : ℤ) {k : ℤ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ ⌈((n : ℚ) - 2) / 2⌉) :
    spanningTreeCard (stripGraphWithTails n k j) =
      spanningTreeCard (stripGraph (n - 2 * k.toNat)) := by
  rw [ceil_sub_two_div_two_eq (by omega)] at hk₁
  let k₀ : ℕ := k.toNat
  have hk₀_eq : (k₀ : ℤ) = k := Int.toNat_of_nonneg hk₀
  let m : ℕ := n - 2 * k₀
  have hm₁ : 1 ≤ m := by omega
  have hmn : m + 2 * k₀ = n := by omega
  have hmn_z : (m : ℤ) + 2 * k = n := by omega
  let j₀ : ℤ := (m : ℤ) - 1
  have hshift : stripGraphWithTails n k j ≃g stripGraphWithTails n k j₀ := by
    simpa only [add_sub_cancel] using stripGraphWithTailsTranslateIso n k j (j₀ - j)
  rw [spanningTreeCard_eq_of_iso hshift,
    ← spanningTreeCard_eq_of_iso (induceIccIsoStripGraphWithTails hn k j₀),
    ← tailVerts_full hm₁ hmn]
  let H := (stripGraphWithTails n k j₀).comap (fun x : ℕ ↦ (x : ZMod n))
  have hstep : ∀ r : ℕ, r ≤ k₀ →
      spanningTreeCard (H.induce ((tailVerts m n r : Finset ℕ) : Set ℕ)) =
        spanningTreeCard (stripGraph m) := by
    intro r hr
    induction r with
    | zero =>
      rw [tailVerts_zero]
      exact spanningTreeCard_eq_of_iso (induceCoreIsoStripGraph hn hm₁ hk₀ hmn_z)
    | succ r ih =>
      have hr_lt : r < k₀ := Nat.lt_of_succ_le hr
      let mid : Finset ℕ := insert (m + 2 * (r + 1)) (tailVerts m n r)
      have h1 : spanningTreeCard (H.induce ((tailVerts m n (r + 1) : Finset ℕ) : Set ℕ)) =
          spanningTreeCard (H.induce (mid : Set ℕ)) := by
        rw [tailVerts_succ]
        refine spanningTreeCard_induce_insert_of_unique_adj
          (oddTip_notMem_insert_evenTip hmn hr_lt) (oddParent_mem_insert_evenTip hm₁)
          fun w hw ↦ ?_
        rw [← tailVerts_succ] at hw
        exact oddTip_unique_adj hn hm₁ hk₀ hmn_z hmn hr_lt w hw
      have h2 : spanningTreeCard (H.induce (mid : Set ℕ)) =
          spanningTreeCard (H.induce ((tailVerts m n r : Finset ℕ) : Set ℕ)) :=
        spanningTreeCard_induce_insert_of_unique_adj (evenTip_notMem_tailVerts hmn hr_lt)
          (evenParent_mem_tailVerts hm₁) (evenTip_unique_adj hn hm₁ hk₀ hmn_z hmn hr_lt)
      exact (h1.trans h2).trans (ih hr_lt.le)
  exact hstep k₀ le_rfl

end StripTailsInvariance

end Papers.arxiv_2302_09283

end
