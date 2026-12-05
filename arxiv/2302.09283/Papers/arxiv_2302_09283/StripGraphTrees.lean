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

public import Papers.arxiv_2302_09283.StripGraph

/-!
# Spanning-Tree Enumeration of Strip Graphs $S_n$

This module formalizes Kleitman and Golden's Fibonacci formula $t(S_n) = F_{2n - 2}$ for the
number of spanning trees of the strip graph $S_n$ ($n \ge 2$), from Section 2 of Akihiro Munemasa
and Yuuho Tanaka, *Convex subgraphs and spanning trees of the square cycles*
(`arXiv:2302.09283v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_09283.spanningTreeCard_stripGraph`: for every $n \ge 2$,
  `spanningTreeCard (stripGraph n) = Nat.fib (2 * n - 2)`.

## Source correspondence

- `arXiv:2302.09283v1`, Section 2 (`\label{sec:2}`, Preliminaries, lines 197–201):
  - `\label{lem:kleitman1}` ($t(S_n) = F_{2n - 2}$ for $n \ge 2$):
    `Papers.arxiv_2302_09283.spanningTreeCard_stripGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### Combinatorial Enumeration of Spanning Trees of $S_n$ -/

section StripGraphTrees

private abbrev pathSq (k : ℕ) : SimpleGraph (Fin k) :=
  (pathGraph k).graphPower 2

private def castSuccEmb (k : ℕ) : Fin k ↪ Fin (k + 1) :=
  ⟨Fin.castSucc, Fin.castSucc_injective k⟩

private lemma reachable_of_adj_map {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : α → β) (hf : ∀ ⦃a b⦄, G.Adj a b → H.Reachable (f a) (f b)) {u v : α}
    (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (hf hadj).trans ih

private lemma pathSq_adj_castSucc {m : ℕ} {i j : Fin (m + 2)} :
    (pathSq (m + 3)).Adj i.castSucc j.castSucc ↔ (pathSq (m + 2)).Adj i j := by
  simp only [pathSq, pathGraph_graphPower_two_adj_iff, Fin.val_castSucc]

private lemma pathSq_adj_last_iff {m : ℕ} {w : Fin (m + 3)} :
    (pathSq (m + 3)).Adj w (Fin.last (m + 2)) ↔
      w = ⟨m, by omega⟩ ∨ w = ⟨m + 1, by omega⟩ := by
  rw [pathSq, pathGraph_graphPower_two_adj_iff]
  simp only [Fin.val_last, Fin.ext_iff]
  omega

private lemma eq_last_or_eq_castSucc {k : ℕ} (a : Fin (k + 1)) :
    a = Fin.last k ∨ ∃ i : Fin k, a = i.castSucc :=
  Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) a

private def extLeaf {m : ℕ} (u : Fin (m + 2)) (T₀ : SimpleGraph (Fin (m + 2))) :
    SimpleGraph (Fin (m + 3)) :=
  T₀.map (castSuccEmb (m + 2)) ⊔ edge u.castSucc (Fin.last (m + 2))

private lemma extLeaf_adj {m : ℕ} (u : Fin (m + 2)) (T₀ : SimpleGraph (Fin (m + 2)))
    (a b : Fin (m + 3)) :
    (extLeaf u T₀).Adj a b ↔
      (∃ i j : Fin (m + 2), T₀.Adj i j ∧ i.castSucc = a ∧ j.castSucc = b) ∨
        (a = u.castSucc ∧ b = Fin.last (m + 2)) ∨
        (a = Fin.last (m + 2) ∧ b = u.castSucc) := by
  have hne : u.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last u).ne
  rw [extLeaf, sup_adj, map_adj, edge_adj]
  simp only [castSuccEmb, Function.Embedding.coeFn_mk]
  refine or_congr Iff.rfl ?_
  refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · exact hne.symm

private lemma comap_extLeaf {m : ℕ} (u : Fin (m + 2)) (T₀ : SimpleGraph (Fin (m + 2))) :
    (extLeaf u T₀).comap Fin.castSucc = T₀ := by
  ext i j
  rw [comap_adj, extLeaf_adj]
  have hi : i.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last i).ne
  have hj : j.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last j).ne
  simp only [Fin.castSucc_inj, hi, hj, and_false, false_and, or_false]
  exact ⟨fun ⟨i', j', h, hi', hj'⟩ ↦ hi' ▸ hj' ▸ h, fun h ↦ ⟨i, j, h, rfl, rfl⟩⟩

private lemma extLeaf_comap_eq {m : ℕ} {u : Fin (m + 2)} {T : SimpleGraph (Fin (m + 3))}
    (hunique : ∀ w : Fin (m + 3), T.Adj w (Fin.last (m + 2)) ↔ w = u.castSucc) :
    extLeaf u (T.comap Fin.castSucc) = T := by
  ext a b
  rw [extLeaf_adj]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro (⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hij
    · exact (hunique u.castSucc).mpr rfl
    · exact ((hunique u.castSucc).mpr rfl).symm
  · rcases eq_last_or_eq_castSucc a with rfl | ⟨i, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, (hunique b).mp hab.symm⟩)
    · rcases eq_last_or_eq_castSucc b with rfl | ⟨j, rfl⟩
      · exact Or.inr (Or.inl ⟨(hunique i.castSucc).mp hab, rfl⟩)
      · exact Or.inl ⟨i, j, hab, rfl, rfl⟩

private lemma ncard_edgeSet_extLeaf {m : ℕ} (u : Fin (m + 2))
    (T₀ : SimpleGraph (Fin (m + 2))) :
    (extLeaf u T₀).edgeSet.ncard = T₀.edgeSet.ncard + 1 := by
  have hne : u.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last u).ne
  have hdisj : Disjoint (⇑(castSuccEmb (m + 2)).sym2Map '' T₀.edgeSet)
      ({s(u.castSucc, Fin.last (m + 2))} : Set (Sym2 (Fin (m + 3)))) := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨e, _, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Function.Embedding.sym2Map_apply, castSuccEmb, Function.Embedding.coeFn_mk,
        Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (Fin.castSucc_lt_last j).ne h2
      · exact (Fin.castSucc_lt_last i).ne h1
  rw [extLeaf, edgeSet_sup, edgeSet_map, edgeSet_edge_of_ne hne, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ (castSuccEmb (m + 2)).sym2Map.injective,
    Set.ncard_singleton]

private lemma isTree_extLeaf {m : ℕ} (u : Fin (m + 2)) {T₀ : SimpleGraph (Fin (m + 2))}
    (hT₀ : T₀.IsTree) : (extLeaf u T₀).IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, ncard_edgeSet_extLeaf, Nat.card_fin]
  have hcard := (isTree_iff_connected_and_card.mp hT₀).2
  rw [Nat.card_coe_set_eq, Nat.card_fin] at hcard
  refine ⟨⟨fun a b ↦ ?_⟩, by omega⟩
  have hreach_cast : ∀ i : Fin (m + 2), (extLeaf u T₀).Reachable u.castSucc i.castSucc :=
    fun i ↦ reachable_of_adj_map Fin.castSucc
      (fun x y hxy ↦ Adj.reachable ((extLeaf_adj u T₀ _ _).mpr (Or.inl ⟨x, y, hxy, rfl, rfl⟩)))
      (hT₀.connected u i)
  have hreach_all : ∀ w : Fin (m + 3), (extLeaf u T₀).Reachable u.castSucc w :=
    Fin.lastCases
      (Adj.reachable ((extLeaf_adj u T₀ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      hreach_cast
  exact (hreach_all a).symm.trans (hreach_all b)

private lemma isTree_comap_of_unique_last {m : ℕ} {u : Fin (m + 2)}
    {T : SimpleGraph (Fin (m + 3))} (hT : T.IsTree)
    (hunique : ∀ w : Fin (m + 3), T.Adj w (Fin.last (m + 2)) ↔ w = u.castSucc) :
    (T.comap Fin.castSucc).IsTree := by
  have hext := extLeaf_comap_eq hunique
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_fin]
  have hcard := (isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_coe_set_eq, ← hext, ncard_edgeSet_extLeaf, Nat.card_fin] at hcard
  refine ⟨⟨fun i j ↦ ?_⟩, by omega⟩
  let proj : Fin (m + 3) → Fin (m + 2) := Fin.lastCases u id
  have hproj_adj : ∀ ⦃a b : Fin (m + 3)⦄,
      (extLeaf u (T.comap Fin.castSucc)).Adj a b →
        (T.comap Fin.castSucc).Reachable (proj a) (proj b) := by
    intro a b hab
    rcases (extLeaf_adj u _ a b).mp hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [proj] using Adj.reachable hxy
    · simp [proj]
    · simp [proj]
  have hreach : (extLeaf u (T.comap Fin.castSucc)).Reachable i.castSucc j.castSucc := by
    rw [hext]
    exact hT.connected i.castSucc j.castSucc
  simpa [proj] using reachable_of_adj_map proj hproj_adj hreach

private def uniqueLastEquiv {m : ℕ} {u : Fin (m + 2)}
    (hu : (pathSq (m + 3)).Adj u.castSucc (Fin.last (m + 2))) :
    {T : SimpleGraph (Fin (m + 3)) //
      T ∈ (pathSq (m + 3)).spanningTrees ∧
        ∀ w : Fin (m + 3), T.Adj w (Fin.last (m + 2)) ↔ w = u.castSucc} ≃
      (pathSq (m + 2)).spanningTrees where
  toFun T := ⟨T.1.comap Fin.castSucc, by
    obtain ⟨hmem, hunique⟩ := T.2
    obtain ⟨hTG, hTree⟩ := mem_spanningTrees_iff.mp hmem
    refine mem_spanningTrees_iff.mpr
      ⟨fun i j hij ↦ ?_, isTree_comap_of_unique_last hTree hunique⟩
    exact pathSq_adj_castSucc.mp (hTG hij)⟩
  invFun T₀ := ⟨extLeaf u T₀.1, by
    obtain ⟨hT₀G, hTree₀⟩ := mem_spanningTrees_iff.mp T₀.2
    refine ⟨mem_spanningTrees_iff.mpr ⟨fun a b hab ↦ ?_, isTree_extLeaf u hTree₀⟩, fun w ↦ ?_⟩
    · rcases (extLeaf_adj u T₀.1 a b).mp hab with
        ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact pathSq_adj_castSucc.mpr (hT₀G hij)
      · exact hu
      · exact hu.symm
    · rw [extLeaf_adj]
      have hlast : ∀ j : Fin (m + 2), j.castSucc ≠ Fin.last (m + 2) := fun j ↦
        (Fin.castSucc_lt_last j).ne
      have hu_ne : Fin.last (m + 2) ≠ u.castSucc := (Fin.castSucc_lt_last u).ne.symm
      simp [hlast, hu_ne]⟩
  left_inv T := Subtype.ext (extLeaf_comap_eq T.2.2)
  right_inv T₀ := Subtype.ext (comap_extLeaf u T₀.1)

private def subdivEnd {m : ℕ} (T₀ : SimpleGraph (Fin (m + 2))) : SimpleGraph (Fin (m + 3)) :=
  (T₀.deleteEdges {s((⟨m, by omega⟩ : Fin (m + 2)), ⟨m + 1, by omega⟩)}).map
    (castSuccEmb (m + 2)) ⊔
      edge (⟨m, by omega⟩ : Fin (m + 2)).castSucc (Fin.last (m + 2)) ⊔
      edge (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc (Fin.last (m + 2))

private def unsubdivEnd {m : ℕ} (T : SimpleGraph (Fin (m + 3))) : SimpleGraph (Fin (m + 2)) :=
  T.comap Fin.castSucc ⊔ edge (⟨m, by omega⟩ : Fin (m + 2)) ⟨m + 1, by omega⟩

private lemma subdivEnd_adj {m : ℕ} (T₀ : SimpleGraph (Fin (m + 2))) (a b : Fin (m + 3)) :
    (subdivEnd T₀).Adj a b ↔
      (∃ i j : Fin (m + 2),
        T₀.Adj i j ∧ s(i, j) ≠ s((⟨m, by omega⟩ : Fin (m + 2)), ⟨m + 1, by omega⟩) ∧
          i.castSucc = a ∧ j.castSucc = b) ∨
        (a = (⟨m, by omega⟩ : Fin (m + 2)).castSucc ∧ b = Fin.last (m + 2)) ∨
        (a = Fin.last (m + 2) ∧ b = (⟨m, by omega⟩ : Fin (m + 2)).castSucc) ∨
        (a = (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc ∧ b = Fin.last (m + 2)) ∨
        (a = Fin.last (m + 2) ∧ b = (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc) := by
  have hxm : (⟨m, by omega⟩ : Fin (m + 2)).castSucc ≠ Fin.last (m + 2) :=
    (Fin.castSucc_lt_last _).ne
  have hym : (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc ≠ Fin.last (m + 2) :=
    (Fin.castSucc_lt_last _).ne
  rw [subdivEnd, sup_adj, sup_adj, map_adj, edge_adj, edge_adj]
  simp only [deleteEdges_adj, Set.mem_singleton_iff, castSuccEmb, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ((⟨i, j, ⟨hij, hne⟩, rfl, rfl⟩ | ⟨h1, _⟩) | ⟨h2, _⟩)
    · exact Or.inl ⟨i, j, hij, hne, rfl, rfl⟩
    · rcases h1 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · rcases h2 with h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
  · rintro (⟨i, j, hij, hne, rfl, rfl⟩ | h1 | h2 | h3 | h4)
    · exact Or.inl (Or.inl ⟨i, j, ⟨hij, hne⟩, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨Or.inl h1, h1.1 ▸ h1.2 ▸ hxm⟩)
    · exact Or.inl (Or.inr ⟨Or.inr h2, h2.1 ▸ h2.2 ▸ hxm.symm⟩)
    · exact Or.inr ⟨Or.inl h3, h3.1 ▸ h3.2 ▸ hym⟩
    · exact Or.inr ⟨Or.inr h4, h4.1 ▸ h4.2 ▸ hym.symm⟩

private lemma unsubdivEnd_subdivEnd {m : ℕ} {T₀ : SimpleGraph (Fin (m + 2))}
    (hadj : T₀.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩) :
    unsubdivEnd (subdivEnd T₀) = T₀ := by
  have hne_end : (⟨m, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]
  ext i j
  rw [unsubdivEnd, sup_adj, comap_adj, subdivEnd_adj, edge_adj]
  have hi : i.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last i).ne
  have hj : j.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last j).ne
  simp only [Fin.castSucc_inj, hi, hj, and_false, false_and, or_false]
  by_cases hs : s(i, j) = s((⟨m, by omega⟩ : Fin (m + 2)), ⟨m + 1, by omega⟩)
  · rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun _ ↦ hadj, fun _ ↦ Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne_end⟩⟩
    · refine ⟨fun _ ↦ hadj.symm, fun _ ↦ Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne_end.symm⟩⟩
  · refine ⟨?_, fun hij ↦ Or.inl ⟨i, j, hij, hs, rfl, rfl⟩⟩
    rintro (⟨i', j', hij, _, rfl, rfl⟩ | ⟨hp, _⟩)
    · exact hij
    · exact False.elim (hs (Sym2.eq_iff.mpr hp))

private lemma not_adj_end_of_both_last {m : ℕ} {T : SimpleGraph (Fin (m + 3))}
    (hT : T.IsTree)
    (hxz : T.Adj ⟨m, by omega⟩ (Fin.last (m + 2)))
    (hyz : T.Adj ⟨m + 1, by omega⟩ (Fin.last (m + 2))) :
    ¬T.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
  intro hxy
  let p₁ : T.Path ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := Path.singleton hxy
  let w₂ : T.Walk ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := Walk.cons hxz (Walk.cons hyz.symm .nil)
  have hw₂ : w₂.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  have heq : p₁ = ⟨w₂, hw₂⟩ := hT.isAcyclic.subsingleton_path _ _ |>.elim _ _
  have hlen := congrArg (fun p : T.Path _ _ ↦ p.1.length) heq
  simp [p₁, w₂] at hlen

private lemma subdivEnd_unsubdivEnd {m : ℕ} {T : SimpleGraph (Fin (m + 3))}
    (hTG : T ≤ pathSq (m + 3)) (hT : T.IsTree)
    (hxz : T.Adj ⟨m, by omega⟩ (Fin.last (m + 2)))
    (hyz : T.Adj ⟨m + 1, by omega⟩ (Fin.last (m + 2))) :
    subdivEnd (unsubdivEnd T) = T := by
  have hnxy := not_adj_end_of_both_last hT hxz hyz
  ext a b
  rw [subdivEnd_adj]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro (⟨i, j, hij, hne, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [unsubdivEnd, sup_adj, comap_adj, edge_adj] at hij
      exact hij.resolve_right fun ⟨hp, _⟩ ↦ hne (Sym2.eq_iff.mpr hp)
    · exact hxz
    · exact hxz.symm
    · exact hyz
    · exact hyz.symm
  · rcases eq_last_or_eq_castSucc a with rfl | ⟨i, rfl⟩
    · rcases pathSq_adj_last_iff.mp (hTG hab).symm with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · rcases eq_last_or_eq_castSucc b with rfl | ⟨j, rfl⟩
      · rcases pathSq_adj_last_iff.mp (hTG hab) with h | h
        · exact Or.inr (Or.inl ⟨Fin.ext (by simpa [Fin.ext_iff] using h), rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Fin.ext (by simpa [Fin.ext_iff] using h), rfl⟩)))
      · refine Or.inl ⟨i, j, ?_, ?_, rfl, rfl⟩
        · rw [unsubdivEnd, sup_adj, comap_adj]
          exact Or.inl hab
        · intro hs
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnxy hab
          · exact hnxy hab.symm

private lemma ncard_edgeSet_subdivEnd {m : ℕ} {T₀ : SimpleGraph (Fin (m + 2))}
    (hadj : T₀.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩) :
    (subdivEnd T₀).edgeSet.ncard = T₀.edgeSet.ncard + 1 := by
  let x₀ : Fin (m + 2) := ⟨m, by omega⟩
  let y₀ : Fin (m + 2) := ⟨m + 1, by omega⟩
  let x : Fin (m + 3) := x₀.castSucc
  let y : Fin (m + 3) := y₀.castSucc
  let z : Fin (m + 3) := Fin.last (m + 2)
  have hxz_ne : x ≠ z := (Fin.castSucc_lt_last x₀).ne
  have hyz_ne : y ≠ z := (Fin.castSucc_lt_last y₀).ne
  have hpair_ne : (s(x, z) : Sym2 (Fin (m + 3))) ≠ s(y, z) := by
    simp [x, y, x₀, y₀, z, Fin.ext_iff]
  have hnot_img : ∀ w : Fin (m + 3),
      s(w, z) ∉ ⇑(castSuccEmb (m + 2)).sym2Map '' (T₀.deleteEdges {s(x₀, y₀)}).edgeSet := by
    rintro w ⟨e, _, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Function.Embedding.sym2Map_apply, castSuccEmb, Function.Embedding.coeFn_mk,
        Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (Fin.castSucc_lt_last j).ne h2
      · exact (Fin.castSucc_lt_last i).ne h1
  have hdisj₁ : Disjoint
      (⇑(castSuccEmb (m + 2)).sym2Map '' (T₀.deleteEdges {s(x₀, y₀)}).edgeSet)
      ({s(x, z)} : Set (Sym2 (Fin (m + 3)))) :=
    Set.disjoint_singleton_right.mpr (hnot_img x)
  have hdisj₂ : Disjoint
      ((⇑(castSuccEmb (m + 2)).sym2Map '' (T₀.deleteEdges {s(x₀, y₀)}).edgeSet) ∪ {s(x, z)})
      ({s(y, z)} : Set (Sym2 (Fin (m + 3)))) := by
    rw [Set.disjoint_singleton_right, Set.mem_union, Set.mem_singleton_iff]
    exact fun h ↦ h.elim (hnot_img y) hpair_ne.symm
  have hsdiff : (T₀.deleteEdges {s(x₀, y₀)}).edgeSet.ncard + 1 = T₀.edgeSet.ncard := by
    rw [edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one (T₀.mem_edgeSet.mpr hadj)
  have hsub : (subdivEnd T₀).edgeSet =
      ((⇑(castSuccEmb (m + 2)).sym2Map '' (T₀.deleteEdges {s(x₀, y₀)}).edgeSet) ∪ {s(x, z)}) ∪
        {s(y, z)} := by
    rw [subdivEnd, edgeSet_sup, edgeSet_sup, edgeSet_map, edgeSet_edge_of_ne hxz_ne,
      edgeSet_edge_of_ne hyz_ne]
  rw [hsub, Set.ncard_union_eq hdisj₂, Set.ncard_union_eq hdisj₁,
    Set.ncard_image_of_injective _ (castSuccEmb (m + 2)).sym2Map.injective,
    Set.ncard_singleton, Set.ncard_singleton]
  omega

private lemma isTree_subdivEnd {m : ℕ} {T₀ : SimpleGraph (Fin (m + 2))}
    (hT₀ : T₀.IsTree) (hadj : T₀.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩) :
    (subdivEnd T₀).IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, ncard_edgeSet_subdivEnd hadj,
    Nat.card_fin]
  have hcard := (isTree_iff_connected_and_card.mp hT₀).2
  rw [Nat.card_coe_set_eq, Nat.card_fin] at hcard
  refine ⟨⟨fun a b ↦ ?_⟩, by omega⟩
  let x₀ : Fin (m + 2) := ⟨m, by omega⟩
  let y₀ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hxz : (subdivEnd T₀).Adj x₀.castSucc (Fin.last (m + 2)) :=
    (subdivEnd_adj T₀ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hyz : (subdivEnd T₀).Adj y₀.castSucc (Fin.last (m + 2)) :=
    (subdivEnd_adj T₀ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hstep : ∀ ⦃i j : Fin (m + 2)⦄, T₀.Adj i j →
      (subdivEnd T₀).Reachable i.castSucc j.castSucc := by
    intro i j hij
    by_cases hs : s(i, j) = s(x₀, y₀)
    · rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxz.reachable.trans hyz.symm.reachable
      · exact hyz.reachable.trans hxz.symm.reachable
    · exact Adj.reachable ((subdivEnd_adj T₀ _ _).mpr (Or.inl ⟨i, j, hij, hs, rfl, rfl⟩))
  have hreach_all : ∀ w : Fin (m + 3), (subdivEnd T₀).Reachable x₀.castSucc w :=
    Fin.lastCases hxz.reachable fun j ↦
      reachable_of_adj_map Fin.castSucc hstep (hT₀.connected x₀ j)
  exact (hreach_all a).symm.trans (hreach_all b)

private lemma isTree_unsubdivEnd {m : ℕ} {T : SimpleGraph (Fin (m + 3))}
    (hTG : T ≤ pathSq (m + 3)) (hT : T.IsTree)
    (hxz : T.Adj ⟨m, by omega⟩ (Fin.last (m + 2)))
    (hyz : T.Adj ⟨m + 1, by omega⟩ (Fin.last (m + 2))) :
    (unsubdivEnd T).IsTree := by
  let x₀ : Fin (m + 2) := ⟨m, by omega⟩
  let y₀ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hadj_end : (unsubdivEnd T).Adj x₀ y₀ := by
    rw [unsubdivEnd, sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by simp [x₀, y₀, Fin.ext_iff]⟩
  have hround := subdivEnd_unsubdivEnd hTG hT hxz hyz
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_fin]
  have hcard := (isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_coe_set_eq, ← hround, ncard_edgeSet_subdivEnd hadj_end, Nat.card_fin] at hcard
  refine ⟨⟨fun i j ↦ ?_⟩, by omega⟩
  let proj : Fin (m + 3) → Fin (m + 2) := Fin.lastCases x₀ id
  have hproj_adj : ∀ ⦃a b : Fin (m + 3)⦄,
      (subdivEnd (unsubdivEnd T)).Adj a b → (unsubdivEnd T).Reachable (proj a) (proj b) := by
    intro a b hab
    rcases (subdivEnd_adj (unsubdivEnd T) a b).mp hab with
      ⟨u, v, huv, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [proj, Fin.lastCases_castSucc, id_eq] using huv.reachable
    · simp only [proj, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
      exact Reachable.refl x₀
    · simp only [proj, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
      exact Reachable.refl x₀
    · simpa only [proj, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq] using
        hadj_end.symm.reachable
    · simpa only [proj, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq] using
        hadj_end.reachable
  have hreach : (subdivEnd (unsubdivEnd T)).Reachable i.castSucc j.castSucc := by
    rw [hround]
    exact hT.connected i.castSucc j.castSucc
  simpa [proj] using reachable_of_adj_map proj hproj_adj hreach

private def bothLastEquiv (m : ℕ) :
    {T : SimpleGraph (Fin (m + 3)) //
      T ∈ (pathSq (m + 3)).spanningTrees ∧
        T.Adj ⟨m + 1, by omega⟩ (Fin.last (m + 2)) ∧
        T.Adj ⟨m, by omega⟩ (Fin.last (m + 2))} ≃
      {T₀ : SimpleGraph (Fin (m + 2)) //
        T₀ ∈ (pathSq (m + 2)).spanningTrees ∧
          T₀.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩} where
  toFun T := ⟨unsubdivEnd T.1, by
    obtain ⟨hmem, hyz, hxz⟩ := T.2
    obtain ⟨hTG, hTree⟩ := mem_spanningTrees_iff.mp hmem
    have hadj_p : (pathSq (m + 2)).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
      rw [pathSq, pathGraph_graphPower_two_adj_iff]
      simp only
      omega
    refine ⟨mem_spanningTrees_iff.mpr
      ⟨fun i j hij ↦ ?_, isTree_unsubdivEnd hTG hTree hxz hyz⟩, ?_⟩
    · rw [unsubdivEnd, sup_adj, comap_adj, edge_adj] at hij
      rcases hij with hij | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact pathSq_adj_castSucc.mp (hTG hij)
      · exact hadj_p
      · exact hadj_p.symm
    · rw [unsubdivEnd, sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by simp [Fin.ext_iff]⟩⟩
  invFun T₀ := ⟨subdivEnd T₀.1, by
    obtain ⟨hmem, hadj⟩ := T₀.2
    obtain ⟨hT₀G, hTree₀⟩ := mem_spanningTrees_iff.mp hmem
    have hxz_p : (pathSq (m + 3)).Adj (⟨m, by omega⟩ : Fin (m + 2)).castSucc (Fin.last (m + 2)) :=
      pathSq_adj_last_iff.mpr (Or.inl rfl)
    have hyz_p :
        (pathSq (m + 3)).Adj (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc (Fin.last (m + 2)) :=
      pathSq_adj_last_iff.mpr (Or.inr rfl)
    refine ⟨mem_spanningTrees_iff.mpr ⟨fun a b hab ↦ ?_, isTree_subdivEnd hTree₀ hadj⟩,
      (subdivEnd_adj T₀.1 _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      (subdivEnd_adj T₀.1 _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    rcases (subdivEnd_adj T₀.1 a b).mp hab with
      ⟨i, j, hij, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact pathSq_adj_castSucc.mpr (hT₀G hij)
    · exact hxz_p
    · exact hxz_p.symm
    · exact hyz_p
    · exact hyz_p.symm⟩
  left_inv T := by
    obtain ⟨hmem, hyz, hxz⟩ := T.2
    exact Subtype.ext (subdivEnd_unsubdivEnd (mem_spanningTrees_iff.mp hmem).1
      (mem_spanningTrees_iff.mp hmem).2 hxz hyz)
  right_inv T₀ := Subtype.ext (unsubdivEnd_subdivEnd T₀.2.2)

private lemma exists_adj_last_of_spanningTree {m : ℕ} {T : SimpleGraph (Fin (m + 3))}
    (hT : T ∈ (pathSq (m + 3)).spanningTrees) :
    T.Adj ⟨m, by omega⟩ (Fin.last (m + 2)) ∨ T.Adj ⟨m + 1, by omega⟩ (Fin.last (m + 2)) := by
  obtain ⟨hTG, hTree⟩ := mem_spanningTrees_iff.mp hT
  obtain ⟨p⟩ := hTree.connected (Fin.last (m + 2)) ⟨0, by omega⟩
  cases p with
  | @cons _ w _ hadj _ =>
    rcases pathSq_adj_last_iff.mp (hTG hadj).symm with rfl | rfl
    · exact Or.inl hadj.symm
    · exact Or.inr hadj.symm

private lemma spanningTree_pathSq_fib (m : ℕ) :
    Nat.card {T : SimpleGraph (Fin (m + 2)) //
        T ∈ (pathSq (m + 2)).spanningTrees ∧ T.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩} =
      Nat.fib (2 * m + 1) ∧
    spanningTreeCard (pathSq (m + 2)) = Nat.fib (2 * m + 2) := by
  induction m with
  | zero =>
    have htree : (pathSq 2).IsTree :=
      (stripGraphIsoGraphPower 2).isTree_iff.mp isTree_stripGraph_two
    have ha : spanningTreeCard (pathSq 2) = 1 := spanningTreeCard_eq_one_of_isTree htree
    refine ⟨?_, ha⟩
    have hcard_all : Nat.card (pathSq 2).spanningTrees = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← spanningTreeCard_def, ha]
    have heqv : {T : SimpleGraph (Fin 2) //
        T ∈ (pathSq 2).spanningTrees ∧ T.Adj ⟨0, by omega⟩ ⟨1, by omega⟩} ≃
          (pathSq 2).spanningTrees :=
      { toFun := fun T ↦ ⟨T.1, T.2.1⟩
        invFun := fun T ↦ ⟨T.1, T.2, by
          obtain ⟨hTG, hT⟩ := mem_spanningTrees_iff.mp T.2
          have heq : T.1 = pathSq 2 :=
            (isTree_iff_minimal_connected.mp htree).eq_of_le hT.connected hTG
          rw [heq, pathSq, pathGraph_graphPower_two_adj_iff]
          decide⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, hcard_all]
    rfl
  | succ m ih =>
    classical
    obtain ⟨ih_c, ih_a⟩ := ih
    let x : Fin (m + 3) := ⟨m, by omega⟩
    let y : Fin (m + 3) := ⟨m + 1, by omega⟩
    let z : Fin (m + 3) := Fin.last (m + 2)
    have hxz_p : (pathSq (m + 3)).Adj (⟨m, by omega⟩ : Fin (m + 2)).castSucc z :=
      pathSq_adj_last_iff.mpr (Or.inl rfl)
    have hyz_p : (pathSq (m + 3)).Adj (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc z :=
      pathSq_adj_last_iff.mpr (Or.inr rfl)
    let S₁ := (pathSq (m + 3)).spanningTrees.filter fun T ↦ T.Adj y z ∧ ¬T.Adj x z
    let S₂ := (pathSq (m + 3)).spanningTrees.filter fun T ↦ ¬T.Adj y z ∧ T.Adj x z
    let S₃ := (pathSq (m + 3)).spanningTrees.filter fun T ↦ T.Adj y z ∧ T.Adj x z
    let C_next := (pathSq (m + 3)).spanningTrees.filter fun T ↦ T.Adj y z
    have hcard_S₁ : S₁.card = spanningTreeCard (pathSq (m + 2)) := by
      rw [← Fintype.card_coe, spanningTreeCard_def, ← Fintype.card_coe]
      refine Fintype.card_congr
        ((Equiv.subtypeEquivRight fun T ↦ ?_).trans (uniqueLastEquiv hyz_p))
      simp only [S₁, Finset.mem_filter]
      refine and_congr_right fun hmem ↦ ⟨fun ⟨hy, hnx⟩ w ↦ ?_, fun hu ↦ ?_⟩
      · refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hy⟩
        rcases pathSq_adj_last_iff.mp ((mem_spanningTrees_iff.mp hmem).1 hw) with rfl | rfl
        · exact False.elim (hnx hw)
        · rfl
      · exact ⟨(hu y).mpr rfl, fun hx ↦ by
          have h := (hu x).mp hx
          simp [x, Fin.ext_iff] at h⟩
    have hcard_S₂ : S₂.card = spanningTreeCard (pathSq (m + 2)) := by
      rw [← Fintype.card_coe, spanningTreeCard_def, ← Fintype.card_coe]
      refine Fintype.card_congr
        ((Equiv.subtypeEquivRight fun T ↦ ?_).trans (uniqueLastEquiv hxz_p))
      simp only [S₂, Finset.mem_filter]
      refine and_congr_right fun hmem ↦ ⟨fun ⟨hny, hx⟩ w ↦ ?_, fun hu ↦ ?_⟩
      · refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hx⟩
        rcases pathSq_adj_last_iff.mp ((mem_spanningTrees_iff.mp hmem).1 hw) with rfl | rfl
        · rfl
        · exact False.elim (hny hw)
      · exact ⟨fun hy ↦ by
          have h := (hu y).mp hy
          simp [y, Fin.ext_iff] at h, (hu x).mpr rfl⟩
    have hcard_S₃ : S₃.card = Nat.fib (2 * m + 1) := by
      rw [← ih_c, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ((Equiv.subtypeEquivRight fun T ↦ ?_).trans (bothLastEquiv m))
      simp [S₃, y, x, z]
    have hdisj₁₃ : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_filter]
      exact fun _ _ h₁ h₃ ↦ h₁.2 h₃.2
    have hunion_C : C_next = S₁ ∪ S₃ := by
      ext T
      simp only [C_next, S₁, S₃, Finset.mem_union, Finset.mem_filter]
      by_cases hx : T.Adj x z <;> tauto
    have hdisj_CA : Disjoint C_next S₂ := by
      rw [Finset.disjoint_filter]
      exact fun _ _ hc h₂ ↦ h₂.1 hc
    have hunion_A : (pathSq (m + 3)).spanningTrees = C_next ∪ S₂ := by
      ext T
      simp only [C_next, S₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hmem ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hy : T.Adj y z
      · exact Or.inl ⟨hmem, hy⟩
      · rcases exists_adj_last_of_spanningTree hmem with hx | hy'
        · exact Or.inr ⟨hmem, hy, hx⟩
        · exact False.elim (hy hy')
    have hc_card : C_next.card = Nat.fib (2 * m + 3) := by
      have hfib₁ : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * m + 1)
      rw [hunion_C, Finset.card_union_of_disjoint hdisj₁₃, hcard_S₁, hcard_S₃, ih_a, hfib₁,
        add_comm]
    have ha_card : spanningTreeCard (pathSq (m + 3)) = Nat.fib (2 * m + 4) := by
      have hfib₂ : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := 2 * m + 2)
      rw [spanningTreeCard_def, hunion_A, Finset.card_union_of_disjoint hdisj_CA, hc_card,
        hcard_S₂, ih_a, hfib₂, add_comm]
    refine ⟨?_, ha_card⟩
    have heqv_C : {T : SimpleGraph (Fin (m + 3)) //
        T ∈ (pathSq (m + 3)).spanningTrees ∧ T.Adj ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩} ≃
          C_next :=
      Equiv.subtypeEquivRight fun T ↦ by simp [C_next, y, z, Fin.last]
    rw [Nat.card_congr heqv_C, Nat.card_eq_fintype_card, Fintype.card_coe, hc_card]
    congr 1

/-- For every integer `n ≥ 2`, the number of spanning trees of the strip graph `stripGraph n`
equals the Fibonacci number `Nat.fib (2 * n - 2)`. -/
theorem spanningTreeCard_stripGraph {n : ℕ} (hn : 2 ≤ n) :
    spanningTreeCard (stripGraph n) = Nat.fib (2 * n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [spanningTreeCard_eq_of_iso (stripGraphIsoGraphPower (m + 2))]
  have h := (spanningTree_pathSq_fib m).2
  have hidx : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  rwa [hidx]

end StripGraphTrees

end Papers.arxiv_2302_09283

end
