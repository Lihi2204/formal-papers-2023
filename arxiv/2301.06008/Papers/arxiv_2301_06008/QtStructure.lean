module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaocong He, Yongtao Li, Lihua Feng, "Spectral extremal graphs without intersecting triangles as a
minor", arXiv:2301.06008, https://arxiv.org/abs/2301.06008 (published in The Electronic Journal of
Combinatorics, 2024, https://doi.org/10.37236/11808). Original paper copyright (c) 2023-2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_06008.Defs

import Papers.arxiv_2301_06008.Preliminaries

/-!
# Structural Properties of $Q_t$-Minor-Free Graphs

This module formalizes Section 5 of Xiaocong He, Yongtao Li, and Lihua Feng, *Spectral extremal
graphs
without intersecting triangles as a minor* (`arXiv:2301.06008`, EJC 2024), under standard Lean
axioms:

1. **Clique completion `Papers.arxiv_2301_06008.cliqueOn`**: the graph on `V` making a subset
   `A : Set V` into a clique, so that `G ⊔ cliqueOn (A : Set V)` adds all missing edges inside `A`.
2. **Bipartite edge bound for $Q_t$-minor-free graphs**: for `1 ≤ t`,
   there exists `C > 0` depending only on `t` such that every finite $Q_t$-minor-free bipartite
   graph `G` with bipartition `(A, B)` satisfies `#G.edgeFinset ≤ C * #A + t * |V|`.
3. **Neighborhood and $P_3$-free structure**: if a $Q_t$-minor-free graph `G`
   (`1 ≤ t`) contains a complete bipartite subgraph `[A, B]` with `#A = t` and `#B ≥ 2 * t + 1`,
   then `G[B]` is $P_3$-free (maximum degree at most `1`), every connected component of
   `G[V \ (A ∪ B)]` (and hence every vertex `v ∈ V \ (A ∪ B)`) has at most `2` neighbors in `B`,
   and at least `#B - 2 * #(V \ (A ∪ B))` (hence at least `(1 - 3 * δ) * |V|` when
   `(1 - δ) * |V| ≤ #B`) vertices of `B` have no neighbors in `V \ (A ∪ B)`.
4. **Clique completion inside `A` preserves $Q_t$-minor-freeness**: if
   additionally at least `3 * t + 1` vertices of `B` have no neighbors in `V \ (A ∪ B)` (in
   particular, if `(1 - δ) * |V| ≤ #B` and `3 * t + 1 ≤ (1 - 3 * δ) * |V|`), then
   `G ⊔ cliqueOn (A : Set V)` remains $Q_t$-minor-free.

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_06008`:

* `cliqueOn`, `cliqueOn_def`, `instDecidableRelCliqueOnAdj`, `cliqueOn_adj`
* `exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_intersectingC4Graph`
* `eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph`
* `card_filter_adj_le_one_of_not_isMinor_intersectingC4Graph`
* `degree_induce_le_one_of_not_isMinor_intersectingC4Graph`
* `ncard_adj_component_le_two_of_not_isMinor_intersectingC4Graph`
* `card_filter_adj_le_two_of_not_isMinor_intersectingC4Graph`
* `card_le_card_isolated_add_two_mul_of_not_isMinor_intersectingC4Graph`
* `card_isolated_ge_of_not_isMinor_intersectingC4Graph`
* `not_isMinor_intersectingC4Graph_sup_cliqueOn_of_card_isolated`
* `not_isMinor_intersectingC4Graph_sup_cliqueOn`

## Source correspondence

* Section 5, Lemma 5.1:
  `exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_intersectingC4Graph`.
* Section 5, Lemma 5.2: formalized in
  `Papers/arxiv_2301_06008/Defs.lean` as
  `Papers.arxiv_2301_06008.sqrt_mul_le_adjSpectralRadius_of_max_intersectingC4MinorFree`.
* Section 5, Lemma 5.3:
  `Papers.arxiv_2301_06008.eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph`,
  `Papers.arxiv_2301_06008.card_filter_adj_le_one_of_not_isMinor_intersectingC4Graph`,
  `Papers.arxiv_2301_06008.degree_induce_le_one_of_not_isMinor_intersectingC4Graph`,
  `Papers.arxiv_2301_06008.ncard_adj_component_le_two_of_not_isMinor_intersectingC4Graph`,
  `Papers.arxiv_2301_06008.card_filter_adj_le_two_of_not_isMinor_intersectingC4Graph`,
  `Papers.arxiv_2301_06008.card_le_card_isolated_add_two_mul_of_not_isMinor_intersectingC4Graph`,
  `Papers.arxiv_2301_06008.card_isolated_ge_of_not_isMinor_intersectingC4Graph`.
* Section 5, Lemma 5.4:
  `Papers.arxiv_2301_06008.cliqueOn`,
  `Papers.arxiv_2301_06008.not_isMinor_intersectingC4Graph_sup_cliqueOn_of_card_isolated`,
  `Papers.arxiv_2301_06008.not_isMinor_intersectingC4Graph_sup_cliqueOn`.

## Formalization Notes

* Formalization note on Section 5, Lemmas 5.1, 5.3, and 5.4: Lemma 5.1 explicitly assumes `1 ≤
  t` (matching the
  global `t ≥ 1` assumption of Theorem 2). In Lemmas 5.3 and 5.4, the source writes
  `|B| = (1 - \delta)n`, while the lower bound `(1 - \delta)n ≤ |B|` suffices (matching Section 6's
  application); likewise, Claim 2 in the proof of Lemma 5.4 states `|U_i ∩ D| = 1` and
  `|U_j ∩ D| ≤ 1`, whereas the claim holds unconditionally for every adjacent pair `S_i, S_j`
  (`i ≠ j`) by construction of `U`.
-/

@[expose] public section

namespace Papers.arxiv_2301_06008

open SimpleGraph
open scoped Finset

universe u

/-! ### 1. Clique Completion Graph `Papers.arxiv_2301_06008.cliqueOn` -/

section CliqueOn

/-- The simple graph on `V` making `A : Set V` into a clique with no edges outside `A`. -/
def cliqueOn {V : Type*} (A : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ A ∧ y ∈ A
  symm := ⟨fun _ _ ⟨hne, hx, hy⟩ ↦ ⟨hne.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2301_06008.cliqueOn`. -/
theorem cliqueOn_def {V : Type*} (A : Set V) :
    (cliqueOn A).Adj = fun x y ↦ x ≠ y ∧ x ∈ A ∧ y ∈ A := rfl

/-- Decidability of adjacency in `Papers.arxiv_2301_06008.cliqueOn`. -/
instance instDecidableRelCliqueOnAdj {V : Type*} [DecidableEq V] (A : Set V)
    [DecidablePred (· ∈ A)] : DecidableRel (cliqueOn A).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Adjacency characterization for `Papers.arxiv_2301_06008.cliqueOn`. -/
@[simp, grind =]
theorem cliqueOn_adj {V : Type*} {A : Set V} {x y : V} :
    (cliqueOn A).Adj x y ↔ x ≠ y ∧ x ∈ A ∧ y ∈ A := Iff.rfl

end CliqueOn

/-! ### 2. Bipartite Edge Bound for $Q_t$-Minor-Free Graphs -/

section BipartiteQt

/-- Bipartite edge bound for $Q_t$-minor-free graphs: for `1 ≤ t`, there exists `C > 0` depending
only on `t` such that every finite $Q_t$-minor-free bipartite graph `G` with vertex partition
`(A, B)` satisfies `(#G.edgeFinset : ℝ) ≤ C * (#A : ℝ) + (t : ℝ) * (Fintype.card V : ℝ)`. -/
theorem exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_intersectingC4Graph
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V), Disjoint A B → A ∪ B = Finset.univ →
      (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      ¬ IsMinor (intersectingC4Graph t) G →
      (#G.edgeFinset : ℝ) ≤ C * (#A : ℝ) + (t : ℝ) * (Fintype.card V : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph
      (s := t + 1) (t := 2 * t) (by omega) (by omega)
  refine ⟨C, hC_pos, fun {V} _ _ G _ A B hdisj hcov hbip hfree ↦ ?_⟩
  have hKfree : ¬ IsMinor (completeBipartiteGraph (Fin (t + 1)) (Fin (2 * t))) G := fun hK ↦
    hfree ((isMinor_intersectingC4Graph_completeBipartiteGraph t).trans hK)
  simpa only [Nat.add_sub_cancel] using hC G A B hdisj hcov hbip hKfree

end BipartiteQt

/-! ### 3. Neighborhood and $P_3$-Free Structure -/

section LemmaQtStructure

private lemma fin_three_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  rw [connected_iff]
  exact ⟨Preconnected.of_subsingleton, ⟨⟨x, Set.mem_singleton x⟩⟩⟩

private lemma connected_induce_insert {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) {w a : V} (ha : a ∈ S) (hwa : G.Adj w a) :
    (G.induce (insert w S)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨a, Set.mem_insert_of_mem w ha⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  rcases hz with rfl | hzS
  · exact Adj.reachable hwa.symm
  · exact (hS.preconnected ⟨a, ha⟩ ⟨z, hzS⟩).map
      (G.induceHomOfLE (Set.subset_insert w S)).toHom

private lemma isMinor_intersectingC4Graph_of_fork {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : 2 * t + 1 ≤ #B) {u v w : V}
    (huB : u ∈ B) (hvB : v ∈ B) (hwB : w ∈ B) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {M : Set V} (hvM : v ∈ M) (hM_conn : (G.induce M).Connected) (hMA : ∀ x ∈ M, x ∉ A)
    (hMB : ∀ x ∈ M, x ∈ B → x = v)
    (hMu : ∃ m ∈ M, G.Adj m u) (hMw : ∃ m ∈ M, G.Adj m w) :
    IsMinor (intersectingC4Graph t) G := by
  classical
  let B' : Finset V := B \ {u, v, w}
  have hsub : B ⊆ B' ∪ {u, v, w} := fun x hx ↦ by
    by_cases hx3 : x ∈ ({u, v, w} : Finset V) <;> simp [B', hx]
  have hcard3 : #({u, v, w} : Finset V) ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have hB' : 2 * (t - 1) ≤ #B' := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le B' {u, v, w}
    omega
  let eA : Fin t ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  have hleB' : Fintype.card (Fin (2 * (t - 1))) ≤ Fintype.card B' := by simpa using hB'
  obtain ⟨eb⟩ := Function.Embedding.nonempty_of_card_le hleB'
  let a : Fin t → V := fun i ↦ (eA i).1
  let b : Fin (2 * (t - 1)) → V := fun k ↦ (eb k).1
  have haA : ∀ i, a i ∈ A := fun i ↦ (eA i).2
  have ha_inj : Function.Injective a := fun i j hij ↦ eA.injective (Subtype.ext hij)
  have hbB' : ∀ k, b k ∈ B' := fun k ↦ (eb k).2
  have hbB : ∀ k, b k ∈ B := fun k ↦ (Finset.mem_sdiff.mp (hbB' k)).1
  have hb_inj : Function.Injective b := fun k l hkl ↦ eb.injective (Subtype.ext hkl)
  let i₀ : Fin t := ⟨0, ht⟩
  let code : Fin 1 ⊕ (Fin t × Fin 3) → Fin t ⊕ (Fin 3 ⊕ Fin (2 * (t - 1)))
    | .inl _ => .inl i₀
    | .inr (i, j) =>
        if h0 : i.val = 0 then .inr (.inl j)
        else if j = 0 then .inr (.inr ⟨2 * (i.val - 1), by omega⟩)
        else if j = 1 then .inl i
        else .inr (.inr ⟨2 * (i.val - 1) + 1, by omega⟩)
  have hcode_inj : Function.Injective code := by
    rintro (p₁ | ⟨i₁, j₁⟩) (p₂ | ⟨i₂, j₂⟩) h
    · exact congrArg Sum.inl (Subsingleton.elim p₁ p₂)
    · by_cases h0 : i₂.val = 0
      · simp [code, h0] at h
      · rcases fin_three_cases j₂ with rfl | rfl | rfl
        · simp [code, h0] at h
        · simp only [code, h0, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
            Sum.inl.injEq] at h
          exact False.elim (h0 (congrArg Fin.val h).symm)
        · simp [code, h0] at h
    · by_cases h0 : i₁.val = 0
      · simp [code, h0] at h
      · rcases fin_three_cases j₁ with rfl | rfl | rfl
        · simp [code, h0] at h
        · simp only [code, h0, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
            Sum.inl.injEq] at h
          exact False.elim (h0 (congrArg Fin.val h))
        · simp [code, h0] at h
    · by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
      · simp only [code, h1, h2, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq] at h
        have hi : i₁ = i₂ := Fin.ext (h1.trans h2.symm)
        exact congrArg Sum.inr (Prod.ext hi h)
      · rcases fin_three_cases j₂ with rfl | rfl | rfl <;> simp [code, h1, h2] at h
      · rcases fin_three_cases j₁ with rfl | rfl | rfl <;> simp [code, h1, h2] at h
      · rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
          rcases fin_three_cases j₂ with rfl | rfl | rfl <;>
          simp only [code, h1, h2, ↓reduceDIte, Fin.isValue, ↓reduceIte, one_ne_zero,
            Fin.reduceEq, Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h
        · have hi : i₁.val = i₂.val := by omega
          exact congrArg Sum.inr (Prod.ext (Fin.ext hi) rfl)
        · cases h
        · omega
        · cases h
        · exact congrArg Sum.inr (Prod.ext h rfl)
        · cases h
        · omega
        · cases h
        · have hi : i₁.val = i₂.val := by omega
          exact congrArg Sum.inr (Prod.ext (Fin.ext hi) rfl)
  let decode : Fin t ⊕ (Fin 3 ⊕ Fin (2 * (t - 1))) → V
    | .inl i => a i
    | .inr (.inl j) => if j = 0 then u else if j = 1 then v else w
    | .inr (.inr k) => b k
  have hdecode_B : ∀ y, decode (.inr y) ∈ B := by
    rintro (j | k)
    · rcases fin_three_cases j with rfl | rfl | rfl <;> simp [decode, huB, hvB, hwB]
    · exact hbB k
  have hdecode_inj : Function.Injective decode := by
    rintro (i₁ | (j₁ | k₁)) (i₂ | (j₂ | k₂)) h
    · exact congrArg Sum.inl (ha_inj h)
    · dsimp only [decode] at h
      exact False.elim (Finset.disjoint_left.mp hdisj (haA i₁) (h ▸ hdecode_B (.inl j₂)))
    · dsimp only [decode] at h
      exact False.elim (Finset.disjoint_left.mp hdisj (haA i₁) (h ▸ hdecode_B (.inr k₂)))
    · dsimp only [decode] at h
      exact False.elim (Finset.disjoint_left.mp hdisj (haA i₂) (h.symm ▸ hdecode_B (.inl j₁)))
    · rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
        rcases fin_three_cases j₂ with rfl | rfl | rfl <;>
        simp only [decode, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at h
      all_goals first | rfl | exact False.elim (huv h) | exact False.elim (huv h.symm) |
        exact False.elim (huw h) | exact False.elim (huw h.symm) |
        exact False.elim (hvw h) | exact False.elim (hvw h.symm)
    · have hmem : b k₂ ∈ ({u, v, w} : Finset V) := by
        rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
          simp only [decode, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at h <;>
          simp [h]
      exact False.elim ((Finset.mem_sdiff.mp (hbB' k₂)).2 hmem)
    · dsimp only [decode] at h
      exact False.elim (Finset.disjoint_left.mp hdisj (haA i₂) (h.symm ▸ hdecode_B (.inr k₁)))
    · have hmem : b k₁ ∈ ({u, v, w} : Finset V) := by
        rcases fin_three_cases j₂ with rfl | rfl | rfl <;>
          simp [decode] at h <;> simp [h]
      exact False.elim ((Finset.mem_sdiff.mp (hbB' k₁)).2 hmem)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hb_inj h)
  let vert : Fin 1 ⊕ (Fin t × Fin 3) → V := decode ∘ code
  have hvert_inj : Function.Injective vert := hdecode_inj.comp hcode_inj
  let hubMid : Fin 1 ⊕ (Fin t × Fin 3) := .inr (i₀, 1)
  have hvert_hubMid : vert hubMid = v := by simp [vert, hubMid, code, decode, i₀]
  have hvert_notMem_M : ∀ p, p ≠ hubMid → vert p ∉ M := fun p hp hmem ↦ by
    rcases hp_code : code p with i | y
    · have hA_mem : vert p ∈ A := by simp [vert, hp_code, decode, haA]
      exact hMA (vert p) hmem hA_mem
    · have hB_mem : vert p ∈ B := by simp [vert, hp_code, decode, hdecode_B]
      exact hp (hvert_inj (hvert_hubMid.trans (hMB (vert p) hmem hB_mem).symm).symm)
  let S : Fin 1 ⊕ (Fin t × Fin 3) → Set V := fun p ↦
    if p = hubMid then M else {vert p}
  refine (isMinor_iff _ _).mpr ⟨S, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p
    by_cases hp : p = hubMid
    · simp only [S, hp, ↓reduceIte]; exact ⟨v, hvM⟩
    · simp only [S, hp, ↓reduceIte]; exact Set.singleton_nonempty _
  · intro p
    by_cases hp : p = hubMid
    · rw [show S p = M by simp [S, hp]]; exact hM_conn
    · rw [show S p = {vert p} by simp [S, hp]]; exact connected_induce_singleton G (vert p)
  · intro p q hpq
    rw [Set.disjoint_left]
    intro z hzp hzq
    by_cases hp : p = hubMid
    · subst hp
      have hq : q ≠ hubMid := hpq.symm
      simp only [S, ↓reduceIte, hq, Set.mem_singleton_iff] at hzp hzq
      exact hvert_notMem_M q hq (hzq ▸ hzp)
    · by_cases hq : q = hubMid
      · subst hq
        simp only [S, hp, ↓reduceIte, Set.mem_singleton_iff] at hzp hzq
        exact hvert_notMem_M p hp (hzp ▸ hzq)
      · simp only [S, hp, hq, ↓reduceIte, Set.mem_singleton_iff] at hzp hzq
        exact hpq (hvert_inj (hzp.symm.trans hzq))
  · have hvert_A_of_inl : ∀ x : Fin 1, vert (.inl x) ∈ A := fun x ↦ by
      simp [vert, code, decode, haA]
    have hvert_A_of_mid : ∀ i : Fin t, i.val ≠ 0 → vert (.inr (i, 1)) ∈ A := fun i hi ↦ by
      simp [vert, code, decode, hi, haA]
    have hvert_B_of_side : ∀ (i : Fin t) (j : Fin 3), (j = 0 ∨ j = 2) → vert (.inr (i, j)) ∈ B :=
      fun i j hj ↦ by
        by_cases hi : i.val = 0
        · rcases hj with rfl | rfl <;> simp [vert, code, decode, hi, huB, hwB]
        · rcases hj with rfl | rfl <;> simp [vert, code, decode, hi, hbB]
    have hex_adj_hubMid : ∀ (j : Fin 3), (j = 0 ∨ j = 2) →
        ∃ x ∈ S hubMid, ∃ y ∈ S (.inr (i₀, j)), G.Adj x y := fun j hj ↦ by
      have hj_ne : (.inr (i₀, j) : Fin 1 ⊕ (Fin t × Fin 3)) ≠ hubMid := by
        rcases hj with rfl | rfl <;> simp [hubMid]
      simp only [S, ↓reduceIte, hj_ne]
      rcases hj with rfl | rfl
      · obtain ⟨m, hmM, hmu⟩ := hMu
        exact ⟨m, hmM, u, by simp [vert, code, decode, i₀], hmu⟩
      · obtain ⟨m, hmM, hmw⟩ := hMw
        exact ⟨m, hmM, w, by simp [vert, code, decode, i₀], hmw⟩
    rintro (x₁ | ⟨i₁, j₁⟩) (x₂ | ⟨i₂, j₂⟩) hadj
    · simp at hadj
    · rw [intersectingC4Graph_adj_inl_inr] at hadj
      have hne1 : (.inl x₁ : Fin 1 ⊕ (Fin t × Fin 3)) ≠ hubMid := by simp [hubMid]
      have hne2 : (.inr (i₂, j₂) : Fin 1 ⊕ (Fin t × Fin 3)) ≠ hubMid := by
        rcases hadj with rfl | rfl <;> simp [hubMid]
      refine ⟨vert (.inl x₁), by simp [S, hne1], vert (.inr (i₂, j₂)), by simp [S, hne2], ?_⟩
      exact hK _ (hvert_A_of_inl x₁) _ (hvert_B_of_side i₂ j₂ hadj)
    · rw [intersectingC4Graph_adj_inr_inl] at hadj
      have hne1 : (.inr (i₁, j₁) : Fin 1 ⊕ (Fin t × Fin 3)) ≠ hubMid := by
        rcases hadj with rfl | rfl <;> simp [hubMid]
      have hne2 : (.inl x₂ : Fin 1 ⊕ (Fin t × Fin 3)) ≠ hubMid := by simp [hubMid]
      refine ⟨vert (.inr (i₁, j₁)), by simp [S, hne1], vert (.inl x₂), by simp [S, hne2], ?_⟩
      exact (hK _ (hvert_A_of_inl x₂) _ (hvert_B_of_side i₁ j₁ hadj)).symm
    · rw [intersectingC4Graph_adj_inr] at hadj
      rcases hadj with ⟨rfl, hadj⟩
      by_cases hi : i₁ = i₀
      · subst hi
        rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
          rcases fin_three_cases j₂ with rfl | rfl | rfl <;> simp at hadj
        · obtain ⟨x, hx, y, hy, hxy⟩ := hex_adj_hubMid 0 (Or.inl rfl)
          exact ⟨y, hy, x, hx, hxy.symm⟩
        · exact hex_adj_hubMid 0 (Or.inl rfl)
        · exact hex_adj_hubMid 2 (Or.inr rfl)
        · obtain ⟨x, hx, y, hy, hxy⟩ := hex_adj_hubMid 2 (Or.inr rfl)
          exact ⟨y, hy, x, hx, hxy.symm⟩
      · have hi0 : i₁.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        have hex_side : ∀ (j : Fin 3), (j = 0 ∨ j = 2) →
            ∃ x ∈ S (.inr (i₁, 1)), ∃ y ∈ S (.inr (i₁, j)), G.Adj x y := fun j hj ↦ by
          have hne1 : (.inr (i₁, 1) : Fin 1 ⊕ (Fin t × Fin 3)) ≠ hubMid := by simp [hubMid, hi]
          have hnej : (.inr (i₁, j) : Fin 1 ⊕ (Fin t × Fin 3)) ≠ hubMid := by simp [hubMid, hi]
          exact ⟨vert (.inr (i₁, 1)), by simp [S, hne1], vert (.inr (i₁, j)), by simp [S, hnej],
            hK _ (hvert_A_of_mid i₁ hi0) _ (hvert_B_of_side i₁ j hj)⟩
        rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
          rcases fin_three_cases j₂ with rfl | rfl | rfl <;> simp at hadj
        · obtain ⟨x, hx, y, hy, hxy⟩ := hex_side 0 (Or.inl rfl)
          exact ⟨y, hy, x, hx, hxy.symm⟩
        · exact hex_side 0 (Or.inl rfl)
        · exact hex_side 2 (Or.inr rfl)
        · obtain ⟨x, hx, y, hy, hxy⟩ := hex_side 2 (Or.inr rfl)
          exact ⟨y, hy, x, hx, hxy.symm⟩

/-- If `G` is $Q_t$-minor-free (`1 ≤ t`) and contains a complete bipartite subgraph `[A, B]` with
`#A = t` and `2 * t + 1 ≤ #B`, then `G[B]` is $P_3$-free. -/
theorem eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : 2 * t + 1 ≤ #B)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    {u v w : V} (huB : u ∈ B) (hvB : v ∈ B) (hwB : w ∈ B) (huv : G.Adj u v) (hvw : G.Adj v w) :
    u = w := by
  by_contra huw
  exact hfree (isMinor_intersectingC4Graph_of_fork ht hdisj hA hK hB huB hvB hwB huv.ne huw hvw.ne
    (Set.mem_singleton v) (connected_induce_singleton G v)
    (fun x hx hxA ↦ by cases hx; exact Finset.disjoint_left.mp hdisj hxA hvB)
    (fun x hx _ ↦ hx) ⟨v, Set.mem_singleton v, huv.symm⟩ ⟨v, Set.mem_singleton v, hvw⟩)

/-- If `G` is $Q_t$-minor-free (`1 ≤ t`) and contains a complete bipartite subgraph `[A, B]` with
`#A = t` and `2 * t + 1 ≤ #B`, then every vertex of `B` has at most one neighbor in `B`. -/
theorem card_filter_adj_le_one_of_not_isMinor_intersectingC4Graph {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {A B : Finset V} (hdisj : Disjoint A B)
    (hA : #A = t) (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : 2 * t + 1 ≤ #B)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G) {v : V} (hvB : v ∈ B) :
    #(B.filter fun u ↦ G.Adj v u) ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu w hw ↦ ?_
  rw [Finset.mem_filter] at hu hw
  exact eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph ht hdisj hA hK hB hfree
    hu.1 hvB hw.1 hu.2.symm hw.2

/-- If `G` is $Q_t$-minor-free (`1 ≤ t`) and contains a complete bipartite subgraph `[A, B]` with
`#A = t` and `2 * t + 1 ≤ #B`, then every vertex of `G.induce (B : Set V)` has degree at most
`1`. -/
theorem degree_induce_le_one_of_not_isMinor_intersectingC4Graph {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : 2 * t + 1 ≤ #B)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    [Fintype (B : Set V)] [DecidableRel (G.induce (B : Set V)).Adj] (v : (B : Set V)) :
    (G.induce (B : Set V)).degree v ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr fun u hu w hw ↦ ?_
  rw [mem_neighborFinset] at hu hw
  exact Subtype.ext (eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph ht hdisj hA hK hB
    hfree u.2 v.2 w.2 hu.symm hw)

/-- If `G` is $Q_t$-minor-free (`1 ≤ t`) and contains a complete bipartite subgraph `[A, B]` with
`#A = t` and `2 * t + 1 ≤ #B`, then every connected component `c` of `G[V \ (A ∪ B)]` is adjacent
to at most `2` vertices of `B`. -/
theorem ncard_adj_component_le_two_of_not_isMinor_intersectingC4Graph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {A B : Finset V}
    (hdisj : Disjoint A B) (hA : #A = t) (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : 2 * t + 1 ≤ #B)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G)
    (c : (G.induce ((Finset.univ \ (A ∪ B) : Finset V) : Set V)).ConnectedComponent) :
    ({b : V | b ∈ B ∧ ∃ r ∈ c.supp, G.Adj r.1 b}).ncard ≤ 2 := by
  classical
  let R : Finset V := Finset.univ \ (A ∪ B)
  let N : Finset V := B.filter fun b ↦ ∃ r ∈ c.supp, G.Adj r.1 b
  have hN_eq : (N : Set V) = {b : V | b ∈ B ∧ ∃ r ∈ c.supp, G.Adj r.1 b} := by
    ext b; simp [N]
  rw [← hN_eq, Set.ncard_coe_finset]
  by_contra! hgt
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Finset.exists_subset_card_eq hgt
  let e : Fin 3 ≃ S₃ := (Fintype.equivFinOfCardEq (by simp [hS₃_card])).symm
  let u : V := (e 0).1
  let v : V := (e 1).1
  let w : V := (e 2).1
  have huN : u ∈ N := hS₃_sub (e 0).2
  have hvN : v ∈ N := hS₃_sub (e 1).2
  have hwN : w ∈ N := hS₃_sub (e 2).2
  obtain ⟨huB, r_u, hru_supp, hru_adj⟩ := Finset.mem_filter.mp huN
  obtain ⟨hvB, r_v, hrv_supp, hrv_adj⟩ := Finset.mem_filter.mp hvN
  obtain ⟨hwB, r_w, hrw_supp, hrw_adj⟩ := Finset.mem_filter.mp hwN
  have huv : u ≠ v := fun h ↦ by
    have : (0 : Fin 3) = 1 := e.injective (Subtype.ext h)
    omega
  have huw : u ≠ w := fun h ↦ by
    have : (0 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega
  have hvw : v ≠ w := fun h ↦ by
    have : (1 : Fin 3) = 2 := e.injective (Subtype.ext h)
    omega
  let Csupp : Set V := Subtype.val '' c.supp
  have hCsupp_conn : (G.induce Csupp).Connected := by
    let G_R := G.induce (R : Set V)
    let φ : G_R.induce c.supp ≃g G.induce Csupp :=
      { toEquiv := Equiv.Set.image Subtype.val c.supp Subtype.val_injective
        map_rel_iff' := Iff.rfl }
    exact φ.connected_iff.mp c.connected_toSimpleGraph
  let M : Set V := insert v Csupp
  have hM_conn : (G.induce M).Connected :=
    connected_induce_insert hCsupp_conn ⟨r_v, hrv_supp, rfl⟩ hrv_adj.symm
  have hMA : ∀ x ∈ M, x ∉ A := by
    rintro x (rfl | ⟨r, _, rfl⟩) hxA
    · exact Finset.disjoint_left.mp hdisj hxA hvB
    · have hrR : r.1 ∈ R := r.2
      simp only [R, Finset.mem_sdiff, Finset.mem_union] at hrR
      exact hrR.2 (Or.inl hxA)
  have hMB : ∀ x ∈ M, x ∈ B → x = v := by
    rintro x (rfl | ⟨r, _, rfl⟩) hxB
    · rfl
    · have hrR : r.1 ∈ R := r.2
      simp only [R, Finset.mem_sdiff, Finset.mem_union] at hrR
      exact False.elim (hrR.2 (Or.inr hxB))
  exact hfree (isMinor_intersectingC4Graph_of_fork ht hdisj hA hK hB huB hvB hwB huv huw hvw
    (Set.mem_insert v Csupp) hM_conn hMA hMB
    ⟨r_u.1, Set.mem_insert_of_mem v ⟨r_u, hru_supp, rfl⟩, hru_adj⟩
    ⟨r_w.1, Set.mem_insert_of_mem v ⟨r_w, hrw_supp, rfl⟩, hrw_adj⟩)

/-- If `G` is $Q_t$-minor-free (`1 ≤ t`) and contains a complete bipartite subgraph `[A, B]` with
`#A = t` and `2 * t + 1 ≤ #B`, then every vertex `v ∈ V \ (A ∪ B)` has at most `2` neighbors in
`B`. -/
theorem card_filter_adj_le_two_of_not_isMinor_intersectingC4Graph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : 2 * t + 1 ≤ #B)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G) {v : V} (hvR : v ∈ Finset.univ \ (A ∪ B)) :
    #(B.filter fun b ↦ G.Adj v b) ≤ 2 := by
  let R : Finset V := Finset.univ \ (A ∪ B)
  let c := (G.induce (R : Set V)).connectedComponentMk ⟨v, hvR⟩
  have hsub : ((B.filter fun b ↦ G.Adj v b) : Set V) ⊆
      {b : V | b ∈ B ∧ ∃ r ∈ c.supp, G.Adj r.1 b} := by
    intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb
    exact ⟨hb.1, ⟨v, hvR⟩, (c.mem_supp_iff _).mpr rfl, hb.2⟩
  have hle := Set.ncard_le_ncard hsub
    (Set.Finite.subset B.finite_toSet fun _ hb ↦ hb.1)
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans (ncard_adj_component_le_two_of_not_isMinor_intersectingC4Graph
    ht hdisj hA hK hB hfree c)

/-- Natural-number isolated-vertex bound: if `G` is $Q_t$-minor-free (`1 ≤ t`) and contains a
complete bipartite subgraph `[A, B]` with `#A = t` and `2 * t + 1 ≤ #B`, and `D` is the set of
vertices in `B` with no neighbors in `R = V \ (A ∪ B)`, then `#B ≤ #D + 2 * #R`. -/
theorem card_le_card_isolated_add_two_mul_of_not_isMinor_intersectingC4Graph {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hB : 2 * t + 1 ≤ #B)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G) :
    #B ≤ #(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) +
      2 * #(Finset.univ \ (A ∪ B)) := by
  classical
  let R : Finset V := Finset.univ \ (A ∪ B)
  let D : Finset V := B.filter fun b ↦ ∀ r ∈ R, ¬ G.Adj b r
  let C := (G.induce (R : Set V)).ConnectedComponent
  let NB : C → Finset V := fun c ↦ B.filter fun b ↦ ∃ r ∈ c.supp, G.Adj r.1 b
  have hcov : B \ D ⊆ Finset.univ.biUnion NB := by
    intro b hb
    rw [Finset.mem_sdiff] at hb
    have hnot : ¬ ∀ r ∈ R, ¬ G.Adj b r := fun hall ↦
      hb.2 (Finset.mem_filter.mpr ⟨hb.1, hall⟩)
    push Not at hnot
    obtain ⟨r, hrR, hbr⟩ := hnot
    let c : C := (G.induce (R : Set V)).connectedComponentMk ⟨r, hrR⟩
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
      Finset.mem_filter.mpr ⟨hb.1, ⟨r, hrR⟩, (c.mem_supp_iff _).mpr rfl, hbr.symm⟩⟩
  have hNB_le : ∀ c : C, #(NB c) ≤ 2 := fun c ↦ by
    have heq : ((NB c : Finset V) : Set V) = {b : V | b ∈ B ∧ ∃ r ∈ c.supp, G.Adj r.1 b} := by
      ext b; simp [NB]
    rw [← Set.ncard_coe_finset, heq]
    exact ncard_adj_component_le_two_of_not_isMinor_intersectingC4Graph
      ht hdisj hA hK hB hfree c
  have hC_le : Fintype.card C ≤ #R := by
    have hle := Fintype.card_le_of_surjective
      (fun r : (R : Set V) ↦ (G.induce (R : Set V)).connectedComponentMk r)
      fun c ↦ let ⟨r, hr⟩ := c.exists_rep; ⟨r, hr⟩
    simpa [Fintype.card_coe] using hle
  have hsdiff_le : #(B \ D) ≤ 2 * #R := by
    calc #(B \ D)
        ≤ #(Finset.univ.biUnion NB) := Finset.card_le_card hcov
      _ ≤ ∑ c : C, #(NB c) := Finset.card_biUnion_le
      _ ≤ ∑ _c : C, 2 := Finset.sum_le_sum fun c _ ↦ hNB_le c
      _ = 2 * Fintype.card C := by simp [mul_comm]
      _ ≤ 2 * #R := Nat.mul_le_mul_left 2 hC_le
  have hB_split : #B ≤ #D + #(B \ D) := by
    have hsub : B ⊆ D ∪ (B \ D) := fun b hb ↦ by
      by_cases hbD : b ∈ D <;> simp [hb, hbD]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le D (B \ D))
  change #B ≤ #D + 2 * #R
  omega

/-- Real-valued `δ` isolated-vertex bound: if `G` is $Q_t$-minor-free (`1 ≤ t`) and contains a
complete bipartite subgraph `[A, B]` with `#A = t`, `(1 - δ) * |V| ≤ #B`, and `2 * t + 1 ≤ #B`,
then at least `(1 - 3 * δ) * |V|` vertices in `B` have no neighbors in `V \ (A ∪ B)`. -/
theorem card_isolated_ge_of_not_isMinor_intersectingC4Graph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) {δ : ℝ}
    (hB_lo : (1 - δ) * (Fintype.card V : ℝ) ≤ (#B : ℝ)) (hB_ge : 2 * t + 1 ≤ #B)
    (hfree : ¬ IsMinor (intersectingC4Graph t) G) :
    (1 - 3 * δ) * (Fintype.card V : ℝ) ≤
      (#(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) : ℝ) := by
  let R : Finset V := Finset.univ \ (A ∪ B)
  let D : Finset V := B.filter fun b ↦ ∀ r ∈ R, ¬ G.Adj b r
  have hnat := card_le_card_isolated_add_two_mul_of_not_isMinor_intersectingC4Graph
    ht hdisj hA hK hB_ge hfree
  have hcard_R : #R + (#A + #B) = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (A ∪ B)
    rw [Finset.univ_inter, Finset.card_union_of_disjoint hdisj] at h1
    simpa [R] using h1
  have hnat_R : (#B : ℝ) ≤ (#D : ℝ) + 2 * (#R : ℝ) := by exact_mod_cast hnat
  have hsum_R : (#R : ℝ) + (#A : ℝ) + (#B : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : #R + #A + #B = Fintype.card V)
  have hR_le : (#R : ℝ) ≤ δ * (Fintype.card V : ℝ) := by linarith
  linarith

end LemmaQtStructure

/-! ### 4. Clique Completion of `A` Preserves $Q_t$-Minor-Freeness -/

section CliqueCompletionMinorFree

private lemma adj_of_adj_isolated {V : Type*} {G : SimpleGraph V} {A B D : Finset V}
    (hdisj : Disjoint A B) (hD_sub : D ⊆ B)
    (hD_iso : ∀ d ∈ D, ∀ r, r ∉ A → r ∉ B → ¬ G.Adj d r)
    {d x : V} (hd : d ∈ D) (hdx : (G ⊔ cliqueOn (A : Set V)).Adj d x) :
    G.Adj d x ∧ (x ∈ A ∨ x ∈ B) := by
  have hdB : d ∈ B := hD_sub hd
  have hdA : d ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj h hdB
  have hGdx : G.Adj d x := by
    rcases (sup_adj G (cliqueOn (A : Set V)) d x).mp hdx with hG | ⟨_, hA1, _⟩
    · exact hG
    · exact False.elim (hdA hA1)
  refine ⟨hGdx, ?_⟩
  by_contra hnot
  push Not at hnot
  exact hD_iso d hd x hnot.1 hnot.2 hGdx

private lemma adj_sup_of_isolated_fork {V : Type*} {G : SimpleGraph V} {A B D : Finset V}
    (hdisj : Disjoint A B) (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hD_sub : D ⊆ B)
    (hD_iso : ∀ d ∈ D, ∀ r, r ∉ A → r ∉ B → ¬ G.Adj d r)
    (hP3 : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, G.Adj u v → G.Adj v w → u = w)
    {d x y : V} (hd : d ∈ D) (hxy : x ≠ y)
    (hdx : (G ⊔ cliqueOn (A : Set V)).Adj d x)
    (hdy : (G ⊔ cliqueOn (A : Set V)).Adj d y) :
    (G ⊔ cliqueOn (A : Set V)).Adj x y := by
  obtain ⟨hGdx, hxAB⟩ := adj_of_adj_isolated hdisj hD_sub hD_iso hd hdx
  obtain ⟨hGdy, hyAB⟩ := adj_of_adj_isolated hdisj hD_sub hD_iso hd hdy
  have hdB : d ∈ B := hD_sub hd
  rcases hxAB with hxA | hxB <;> rcases hyAB with hyA | hyB
  · exact (sup_adj G (cliqueOn (A : Set V)) x y).mpr (Or.inr ⟨hxy, hxA, hyA⟩)
  · exact (sup_adj G (cliqueOn (A : Set V)) x y).mpr (Or.inl (hK x hxA y hyB))
  · exact (sup_adj G (cliqueOn (A : Set V)) x y).mpr (Or.inl (hK y hyA x hxB).symm)
  · exact False.elim (hxy (hP3 x hxB d hdB y hyB hGdx.symm hGdy))

private lemma reduced_connected_of_walk {V : Type*} {G : SimpleGraph V} {A B D : Finset V}
    (hdisj : Disjoint A B) (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hD_sub : D ⊆ B)
    (hD_iso : ∀ d ∈ D, ∀ r, r ∉ A → r ∉ B → ¬ G.Adj d r)
    (hP3 : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, G.Adj u v → G.Adj v w → u = w)
    {S U : Set V} (hUS : U ⊆ S) (hSU_D : ∀ z ∈ S, z ∉ U → z ∈ D) :
    ∀ (n : ℕ) {x y : S} (p : ((G ⊔ cliqueOn (A : Set V)).induce S).Walk x y),
      p.length ≤ n → ∀ (hxU : x.1 ∈ U) (hyU : y.1 ∈ U),
      ((G ⊔ cliqueOn (A : Set V)).induce U).Reachable ⟨x.1, hxU⟩ ⟨y.1, hyU⟩
  | _, _, _, .nil, _, hxU, hyU => by
      exact (Subtype.ext rfl : (⟨_, hxU⟩ : ↥U) = ⟨_, hyU⟩) ▸ .refl _
  | n + 1, x, y, .cons (v := w) hxw q, hlen, hxU, hyU => by
      classical
      by_cases hwU : w.1 ∈ U
      · exact (Adj.reachable (show ((G ⊔ cliqueOn (A : Set V)).induce U).Adj
            ⟨x.1, hxU⟩ ⟨w.1, hwU⟩ from hxw)).trans
          (reduced_connected_of_walk hdisj hK hD_sub hD_iso hP3 hUS hSU_D
            n q (by simp only [Walk.length_cons] at hlen; omega) hwU hyU)
      · have hwD : w.1 ∈ D := hSU_D w.1 w.2 hwU
        cases q with
        | nil => exact False.elim (hwU hyU)
        | @cons _ z _ hwz q' =>
          by_cases hxz : x.1 = z.1
          · obtain rfl : x = z := Subtype.ext hxz
            exact reduced_connected_of_walk hdisj hK hD_sub hD_iso hP3 hUS hSU_D
              n q' (by simp only [Walk.length_cons] at hlen; omega) hxU hyU
          · have hadj_xz : (G ⊔ cliqueOn (A : Set V)).Adj x.1 z.1 :=
              adj_sup_of_isolated_fork hdisj hK hD_sub hD_iso hP3 hwD hxz hxw.symm hwz
            exact reduced_connected_of_walk hdisj hK hD_sub hD_iso hP3 hUS hSU_D n
              (.cons (show ((G ⊔ cliqueOn (A : Set V)).induce S).Adj x z from hadj_xz) q')
              (by simp only [Walk.length_cons] at hlen ⊢; omega) hxU hyU

private lemma not_exists_adj_reduced_contra {V : Type*} {G : SimpleGraph V} {A B D : Finset V}
    (hdisj : Disjoint A B) (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hD_sub : D ⊆ B)
    (hD_iso : ∀ d ∈ D, ∀ r, r ∉ A → r ∉ B → ¬ G.Adj d r)
    (hP3 : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, G.Adj u v → G.Adj v w → u = w)
    {W : Type*} {S U : W → Set V}
    (hS_conn : ∀ i, ((G ⊔ cliqueOn (A : Set V)).induce (S i)).Connected)
    (hS_disj : ∀ ⦃i j : W⦄, i ≠ j → Disjoint (S i) (S j))
    (hU_sub : ∀ i, U i ⊆ S i)
    (hU_ex : ∀ i, ∀ z ∈ S i, z ∉ U i → z ∈ D ∧ ∃ u ∈ U i ∩ (D : Set V), z ≠ u)
    {i j : W} (hne : i ≠ j) {x y : V} (hxS : x ∈ S i) (hxU : x ∉ U i) (hyS : y ∈ S j)
    (hxy : (G ⊔ cliqueOn (A : Set V)).Adj x y)
    (hno : ¬ ∃ a ∈ U i, ∃ b ∈ U j, (G ⊔ cliqueOn (A : Set V)).Adj a b) : False := by
  obtain ⟨hxD, u_i, ⟨hu_iU, hu_iD⟩, hxu_i⟩ := hU_ex i x hxS hxU
  have hxB : x ∈ B := hD_sub hxD
  have hu_iB : u_i ∈ B := hD_sub hu_iD
  obtain ⟨hGxy, hyAB⟩ := adj_of_adj_isolated hdisj hD_sub hD_iso hxD hxy
  have hyB : y ∈ B := hyAB.resolve_left fun hyA ↦ by
    have hyU : y ∈ U j := by
      by_contra hyU
      obtain ⟨hyD, _⟩ := hU_ex j y hyS hyU
      exact Finset.disjoint_left.mp hdisj hyA (hD_sub hyD)
    have hadj : (G ⊔ cliqueOn (A : Set V)).Adj u_i y :=
      (sup_adj G (cliqueOn (A : Set V)) u_i y).mpr (Or.inl (hK y hyA u_i hu_iB).symm)
    exact hno ⟨u_i, hu_iU, y, hyU, hadj⟩
  have hu_iS : u_i ∈ S i := hU_sub i hu_iU
  obtain ⟨⟨w, hwS⟩, hxw⟩ :=
    ((hS_conn i).preconnected ⟨x, hxS⟩ ⟨u_i, hu_iS⟩).nonempty_neighborSet_left
      (fun h ↦ hxu_i (congrArg Subtype.val h))
  obtain ⟨hGxw, hwAB⟩ := adj_of_adj_isolated hdisj hD_sub hD_iso hxD hxw
  have hwB : w ∈ B := hwAB.resolve_left fun hwA ↦ by
    have hwU : w ∈ U i := by
      by_contra hwU
      obtain ⟨hwD, _⟩ := hU_ex i w hwS hwU
      exact Finset.disjoint_left.mp hdisj hwA (hD_sub hwD)
    by_cases hyU : y ∈ U j
    · exact hno ⟨w, hwU, y, hyU, (sup_adj G _ w y).mpr (Or.inl (hK w hwA y hyB))⟩
    · obtain ⟨_, u_j, ⟨hu_jU, hu_jD⟩, _⟩ := hU_ex j y hyS hyU
      exact hno ⟨w, hwU, u_j, hu_jU,
        (sup_adj G _ w u_j).mpr (Or.inl (hK w hwA u_j (hD_sub hu_jD)))⟩
  have hwy : w = y := hP3 w hwB x hxB y hyB hGxw.symm hGxy
  exact Set.disjoint_left.mp (hS_disj hne) hwS (hwy ▸ hyS)

private lemma G_reachable_of_sup_walk {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) {U : Set V} {w : V} (hwU : w ∈ U) (hwB : w ∈ B) :
    ∀ {x y : U}, ((G ⊔ cliqueOn (A : Set V)).induce U).Walk x y →
      (G.induce U).Reachable x y
  | _, _, .nil => .refl _
  | x, y, .cons (v := z) hxz q => by
      have ih := G_reachable_of_sup_walk hK hwU hwB q
      rcases (sup_adj G (cliqueOn (A : Set V)) x.1 z.1).mp hxz with hG | ⟨_, hxA, hzA⟩
      · exact (Adj.reachable (show (G.induce U).Adj x z from hG)).trans ih
      · have h1 : (G.induce U).Adj x ⟨w, hwU⟩ := hK x.1 hxA w hwB
        have h2 : (G.induce U).Adj ⟨w, hwU⟩ z := (hK z.1 hzA w hwB).symm
        exact (h1.reachable.trans h2.reachable).trans ih

private lemma G_reachable_of_sup_walk_noA {V : Type*} {G : SimpleGraph V} {A : Set V}
    {U : Set V} (hnoA : ∀ z ∈ U, z ∉ A) :
    ∀ {x y : U}, ((G ⊔ cliqueOn A).induce U).Walk x y → (G.induce U).Reachable x y
  | _, _, .nil => .refl _
  | x, _, .cons hxz q => by
      have hGa : G.Adj x.1 _ :=
        (sup_adj G (cliqueOn A) x.1 _).mp hxz |>.resolve_right fun ⟨_, hxA, _⟩ ↦ hnoA x.1 x.2 hxA
      exact (Adj.reachable (show (G.induce U).Adj x _ from hGa)).trans
        (G_reachable_of_sup_walk_noA hnoA q)

/-- Clique-completion stability (isolated-set form): if `G` is $Q_t$-minor-free (`1 ≤ t`) and
contains a complete bipartite subgraph `[A, B]` with `#A = t` such that at least `3 * t + 1`
vertices of `B` have no neighbors in `V \ (A ∪ B)`, then `G ⊔ cliqueOn (A : Set V)` is also
$Q_t$-minor-free. -/
theorem not_isMinor_intersectingC4Graph_sup_cliqueOn_of_card_isolated {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hD : 3 * t + 1 ≤ #(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r))
    (hfree : ¬ IsMinor (intersectingC4Graph t) G) :
    ¬ IsMinor (intersectingC4Graph t) (G ⊔ cliqueOn (A : Set V)) := by
  classical
  let R : Finset V := Finset.univ \ (A ∪ B)
  let D : Finset V := B.filter fun b ↦ ∀ r ∈ R, ¬ G.Adj b r
  have hD_sub : D ⊆ B := Finset.filter_subset _ B
  have hD_iso : ∀ d ∈ D, ∀ r ∈ R, ¬ G.Adj d r := fun d hd ↦ (Finset.mem_filter.mp hd).2
  have hD_iso' : ∀ d ∈ D, ∀ r, r ∉ A → r ∉ B → ¬ G.Adj d r := fun d hd r hrA hrB ↦
    hD_iso d hd r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun h ↦
      (Finset.mem_union.mp h).elim hrA hrB⟩)
  have hB_ge : 2 * t + 1 ≤ #B := by
    have := Finset.card_le_card hD_sub
    change 3 * t + 1 ≤ #D at hD
    omega
  have hP3 : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, G.Adj u v → G.Adj v w → u = w :=
    fun u hu v hv w hw huv hvw ↦
      eq_of_adj_of_adj_mem_of_not_isMinor_intersectingC4Graph ht hdisj hA hK hB_ge hfree
        hu hv hw huv hvw
  let W := Fin 1 ⊕ (Fin t × Fin 3)
  let G_star := G ⊔ cliqueOn (A : Set V)
  let g : (W → Set V) → ℕ := fun S ↦ #(Finset.univ.filter fun i : W ↦ (S i ∩ (D : Set V)).Nonempty)
  intro hminor
  let scores := (Finset.range (Fintype.card W + 1)).filter fun m ↦
    ∃ S : W → Set V, IsMinorModel (intersectingC4Graph t) G_star S ∧ g S = m
  have hscores_ne : scores.Nonempty := by
    obtain ⟨S₀, hS₀⟩ := (isMinor_iff _ _).mp hminor
    refine ⟨g S₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, S₀, hS₀, rfl⟩⟩
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
  obtain ⟨S, hS, hgS⟩ := (Finset.mem_filter.mp (Finset.max'_mem scores hscores_ne)).2
  have hS_max : ∀ S' : W → Set V, IsMinorModel (intersectingC4Graph t) G_star S' → g S' ≤ g S := by
    intro S' hS'
    have hlt : g S' < Fintype.card W + 1 :=
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
    exact hgS ▸ Finset.le_max' scores (g S')
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, S', hS', rfl⟩)
  let U : W → Set V := fun i ↦
    if h : (S i ∩ (D : Set V)).Nonempty then insert h.some (S i \ (D : Set V)) else S i
  have hU_sub : ∀ i, U i ⊆ S i := fun i ↦ by
    by_cases h : (S i ∩ (D : Set V)).Nonempty
    · simp only [U, h, ↓reduceDIte]
      exact Set.insert_subset h.some_mem.1 Set.sdiff_subset
    · simp only [U, h, ↓reduceDIte]; exact Set.Subset.rfl
  have hU_ex : ∀ i, ∀ z ∈ S i, z ∉ U i → z ∈ D ∧ ∃ u ∈ U i ∩ (D : Set V), z ≠ u := by
    intro i z hzS hzU
    by_cases h : (S i ∩ (D : Set V)).Nonempty
    · simp only [U, h, ↓reduceDIte, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, not_or,
        not_and, not_not] at hzU
      exact ⟨hzU.2 hzS, h.some, ⟨by simp [U, h], h.some_mem.2⟩, hzU.1⟩
    · simp only [U, h, ↓reduceDIte] at hzU; exact False.elim (hzU hzS)
  have hU_ne : ∀ i, (U i).Nonempty := fun i ↦ by
    by_cases h : (S i ∩ (D : Set V)).Nonempty
    · simp only [U, h, ↓reduceDIte]; exact ⟨h.some, Set.mem_insert _ _⟩
    · simp only [U, h, ↓reduceDIte]; exact hS.nonempty i
  have hU_conn : ∀ i, (G_star.induce (U i)).Connected := fun i ↦ by
    rw [connected_iff_exists_forall_reachable]
    obtain ⟨x₀, hx₀⟩ := hU_ne i
    refine ⟨⟨x₀, hx₀⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨p⟩ := (hS.connected i).preconnected ⟨x₀, hU_sub i hx₀⟩ ⟨y, hU_sub i hy⟩
    exact reduced_connected_of_walk hdisj hK hD_sub hD_iso' hP3 (hU_sub i)
      (fun z hzS hzU ↦ (hU_ex i z hzS hzU).1) p.length p le_rfl hx₀ hy
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := fun i j hij ↦
    (hS.disjoint hij).mono (hU_sub i) (hU_sub j)
  have hU_adj : ∀ ⦃i j : W⦄, (intersectingC4Graph t).Adj i j →
      ∃ x ∈ U i, ∃ y ∈ U j, G_star.Adj x y := fun i j hij ↦ by
    obtain ⟨x, hxS, y, hyS, hxy⟩ := hS.exists_adj hij
    by_contra hno
    by_cases hxU : x ∈ U i
    · have hyU : y ∉ U j := fun hyU ↦ hno ⟨x, hxU, y, hyU, hxy⟩
      exact not_exists_adj_reduced_contra hdisj hK hD_sub hD_iso' hP3 hS.connected
        (fun _ _ hne ↦ hS.disjoint hne) hU_sub hU_ex hij.ne.symm hyS hyU hxS hxy.symm
        fun ⟨a, ha, b, hb, hab⟩ ↦ hno ⟨b, hb, a, ha, hab.symm⟩
    · exact not_exists_adj_reduced_contra hdisj hK hD_sub hD_iso' hP3 hS.connected
        (fun _ _ hne ↦ hS.disjoint hne) hU_sub hU_ex hij.ne hxS hxU hyS hxy hno
  have hU_model : IsMinorModel (intersectingC4Graph t) G_star U :=
    ⟨hU_ne, hU_conn, hU_disj, hU_adj⟩
  have hgU : g U = g S := by
    dsimp only [g]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ hi.mono (Set.inter_subset_inter_left _ (hU_sub i)), fun hi ↦ ?_⟩
    simpa only [U, hi, ↓reduceDIte] using ⟨hi.some, Set.mem_insert _ _, hi.some_mem.2⟩
  have hU_D_card : ∀ i : W, #(D.filter (· ∈ U i)) ≤ 1 := fun i ↦ by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_filter] at hx hy
    by_cases h : (S i ∩ (D : Set V)).Nonempty
    · have hx' := hx.2
      have hy' := hy.2
      simp only [U, h, ↓reduceDIte, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe] at hx' hy'
      rcases hx' with rfl | ⟨_, hnx⟩ <;> rcases hy' with rfl | ⟨_, hny⟩
      · rfl
      · exact False.elim (hny hy.1)
      · exact False.elim (hnx hx.1)
      · exact False.elim (hnx hx.1)
    · exfalso; exact h ⟨x, hU_sub i hx.2, hx.1⟩
  have hclaim3 : ∀ i : W, (U i ∩ (A : Set V)).Nonempty → (U i ∩ (D : Set V)).Nonempty := by
    intro j ⟨a, haU, haA⟩
    by_contra hjD
    let usedD : Finset V := (Finset.univ.erase j).biUnion fun i : W ↦ D.filter (· ∈ U i)
    have hused_le : #usedD ≤ 3 * t := by
      calc #usedD
          ≤ ∑ i ∈ Finset.univ.erase j, #(D.filter (· ∈ U i)) := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum fun i _ ↦ hU_D_card i
        _ = #(Finset.univ.erase j) := by simp
        _ = 3 * t := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              card_intersectingC4Graph_verts]
            omega
    have hrem : (D \ usedD).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_inter D usedD
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := D) (s₂ := usedD))
      change 3 * t + 1 ≤ #D at hD
      omega
    obtain ⟨w, hw_mem⟩ := hrem
    obtain ⟨hwD, hw_not⟩ := Finset.mem_sdiff.mp hw_mem
    have hw_notU : ∀ i : W, w ∉ U i := fun i hwU ↦ by
      by_cases hij : i = j
      · subst hij; exact hjD ⟨w, hwU, hwD⟩
      · exact hw_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩,
          Finset.mem_filter.mpr ⟨hwD, hwU⟩⟩)
    let V' : W → Set V := fun i ↦ if i = j then insert w (U j) else U i
    have hV'_model : IsMinorModel (intersectingC4Graph t) G_star V' := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_, fun i₁ i₂ hij ↦ ?_⟩
      · by_cases hi : i = j
        · subst hi; simp only [V', ↓reduceIte]; exact ⟨w, Set.mem_insert _ _⟩
        · simp only [V', hi, ↓reduceIte]; exact hU_ne i
      · by_cases hi : i = j
        · subst hi
          rw [show V' i = insert w (U i) by simp [V']]
          exact connected_induce_insert (hU_conn i) haU
            ((sup_adj G _ w a).mpr (Or.inl (hK a haA w (hD_sub hwD)).symm))
        · rw [show V' i = U i by simp [V', hi]]; exact hU_conn i
      · dsimp only
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        by_cases h1 : i₁ = j
        · subst h1
          have h2 : i₂ ≠ i₁ := hne.symm
          simp only [V', ↓reduceIte, h2, Set.mem_insert_iff] at hz₁ hz₂
          rcases hz₁ with rfl | hz₁
          · exact hw_notU i₂ hz₂
          · exact Set.disjoint_left.mp (hU_disj hne) hz₁ hz₂
        · by_cases h2 : i₂ = j
          · subst h2
            simp only [V', h1, ↓reduceIte, Set.mem_insert_iff] at hz₁ hz₂
            rcases hz₂ with rfl | hz₂
            · exact hw_notU i₁ hz₁
            · exact Set.disjoint_left.mp (hU_disj hne) hz₁ hz₂
          · simp only [V', h1, h2, ↓reduceIte] at hz₁ hz₂
            exact Set.disjoint_left.mp (hU_disj hne) hz₁ hz₂
      · obtain ⟨x, hx, y, hy, hxy⟩ := hU_adj hij
        refine ⟨x, ?_, y, ?_, hxy⟩
        · by_cases h1 : i₁ = j
          · subst h1; simp only [V', ↓reduceIte]; exact Set.mem_insert_of_mem w hx
          · simp only [V', h1, ↓reduceIte]; exact hx
        · by_cases h2 : i₂ = j
          · subst h2; simp only [V', ↓reduceIte]; exact Set.mem_insert_of_mem w hy
          · simp only [V', h2, ↓reduceIte]; exact hy
    have hgV' : g V' = g U + 1 := by
      let fU := Finset.univ.filter fun i : W ↦ (U i ∩ (D : Set V)).Nonempty
      let fV' := Finset.univ.filter fun i : W ↦ (V' i ∩ (D : Set V)).Nonempty
      have hj_not : j ∉ fU := by simpa [fU] using hjD
      have hfV'_eq : fV' = insert j fU := by
        ext i
        simp only [fV', fU, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hij : i = j
        · subst hij
          simp only [V', ↓reduceIte, true_or, iff_true]
          exact ⟨w, Set.mem_insert _ _, hwD⟩
        · simp only [V', hij, ↓reduceIte, false_or]
      change #fV' = #fU + 1
      rw [hfV'_eq, Finset.card_insert_of_notMem hj_not]
    have := hS_max V' hV'_model
    omega
  have hG_conn : ∀ i : W, (G.induce (U i)).Connected := fun i ↦ by
    rw [connected_iff_exists_forall_reachable]
    obtain ⟨x₀, hx₀⟩ := hU_ne i
    refine ⟨⟨x₀, hx₀⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨p⟩ := (hU_conn i).preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩
    by_cases hA_ne : (U i ∩ (A : Set V)).Nonempty
    · obtain ⟨w, hwU, hwD⟩ := hclaim3 i hA_ne
      exact G_reachable_of_sup_walk hK hwU (hD_sub hwD) p
    · have hnoA : ∀ z ∈ U i, z ∉ A := fun z hzU hzA ↦ hA_ne ⟨z, hzU, hzA⟩
      exact G_reachable_of_sup_walk_noA hnoA p
  have hG_adj : ∀ ⦃i j : W⦄, (intersectingC4Graph t).Adj i j →
      ∃ x ∈ U i, ∃ y ∈ U j, G.Adj x y := fun i j hij ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hU_adj hij
    rcases (sup_adj G (cliqueOn (A : Set V)) x y).mp hxy with hG | ⟨_, hxA, hyA⟩
    · exact ⟨x, hx, y, hy, hG⟩
    · obtain ⟨w, hwU, hwD⟩ := hclaim3 j ⟨y, hy, hyA⟩
      exact ⟨x, hx, w, hwU, hK x hxA w (hD_sub hwD)⟩
  exact hfree ((isMinor_iff _ _).mpr ⟨U, hU_ne, hG_conn, hU_disj, hG_adj⟩)

/-- Clique-completion stability (real-valued `δ` form): if `G` is $Q_t$-minor-free (`1 ≤ t`) and
contains a complete bipartite subgraph `[A, B]` with `#A = t`, `(1 - δ) * |V| ≤ #B`, and
`3 * t + 1 ≤ (1 - 3 * δ) * |V|`, then `G ⊔ cliqueOn (A : Set V)` is also $Q_t$-minor-free. -/
theorem not_isMinor_intersectingC4Graph_sup_cliqueOn {V : Type*} [Fintype V] {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) {A B : Finset V} (hdisj : Disjoint A B) (hA : #A = t)
    (hK : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) {δ : ℝ}
    (hB_lo : (1 - δ) * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (h_ge : ((3 * t + 1 : ℕ) : ℝ) ≤ (1 - 3 * δ) * (Fintype.card V : ℝ))
    (hfree : ¬ IsMinor (intersectingC4Graph t) G) :
    ¬ IsMinor (intersectingC4Graph t) (G ⊔ cliqueOn (A : Set V)) := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    by_contra! hn0
    have hn_zero : (Fintype.card V : ℝ) = 0 := le_antisymm hn0 (Nat.cast_nonneg _)
    rw [hn_zero, mul_zero] at h_ge
    have hpos : (0 : ℝ) < ((3 * t + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hB_le_n : (#B : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ B
  have hδ_nonneg : 0 ≤ δ := by nlinarith
  have hB_ge : 2 * t + 1 ≤ #B := by
    have h1 : ((2 * t + 1 : ℕ) : ℝ) ≤ ((3 * t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega :
      2 * t + 1 ≤ 3 * t + 1)
    have h2 : (1 - 3 * δ) * (Fintype.card V : ℝ) ≤ (1 - δ) * (Fintype.card V : ℝ) := by
      nlinarith
    exact_mod_cast h1.trans (h_ge.trans (h2.trans hB_lo))
  have hD_real := card_isolated_ge_of_not_isMinor_intersectingC4Graph ht hdisj hA hK hB_lo hB_ge
    hfree
  have hD : 3 * t + 1 ≤ #(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) := by
    exact_mod_cast h_ge.trans hD_real
  exact not_isMinor_intersectingC4Graph_sup_cliqueOn_of_card_isolated ht hdisj hA hK hD hfree

end CliqueCompletionMinorFree

end Papers.arxiv_2301_06008
