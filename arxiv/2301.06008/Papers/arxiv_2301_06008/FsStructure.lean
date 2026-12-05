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
# Structure of Graphs without an Intersecting-Triangle Minor $F_s$ (`arXiv:2301.06008`)

This module formalizes Section 3
of Xiaocong He, Yongtao Li, and Lihua Feng, *Spectral extremal graphs without intersecting
triangles as a minor* (`arXiv:2301.06008`, EJC 2024), under standard Lean axioms:

1. **Asymmetric $F_s$-minor-free bipartite edge bound**: explicit natural
   and real-valued existential bounds `#G.edgeFinset ≤ C * #A + s * Fintype.card V` for bipartite
   graphs `G` on `(A, B)` excluding `SimpleGraph.friendshipGraph s` as a minor.
2. **Structure near a large complete bipartite subgraph $K_{s, |B|}$**:
   whenever `G` is $F_s$-minor-free and contains a complete bipartite subgraph `[A, B]` with
   `#A = s` and `2 * s ≤ #B`, the part `B` is independent, every connected subset disjoint from
   `A ∪ B` (in particular every vertex outside `A ∪ B`) has at most one neighbor in `B`, and at
   least `#B - #(Finset.univ \ (A ∪ B))` (hence at least `(1 - 2 * δ) * n` when
   `(1 - δ) * n ≤ #B`) vertices of `B` have no neighbors outside `A ∪ B`.
3. **Clique completion on the small part $A$**: `completeOn SimpleGraph`
   turns `A` into a clique while preserving $F_s$-minor-freeness whenever at least `2 * s + 1`
   vertices of `B` have no neighbors outside `A ∪ B` (in particular whenever `(1 - δ) * n ≤ #B`
   and `2 * s + 1 ≤ (1 - 2 * δ) * n`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_06008`:

* `bipartite_card_edgeFinset_le_of_not_isMinor_friendshipGraph`
* `exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_friendshipGraph`
* `not_adj_of_completeBipartite_of_not_isMinor_friendshipGraph`
* `eq_of_adj_connected_disjoint_of_not_isMinor_friendshipGraph`
* `card_filter_adj_le_one_of_not_isMinor_friendshipGraph`
* `card_le_card_isolated_add_outside_of_not_isMinor_friendshipGraph`
* `card_isolated_ge_of_not_isMinor_friendshipGraph`
* `completeOn`, `completeOn_def`, `instDecidableRelCompleteOnAdj`,
  `completeOn_adj`, `le_completeOn`, `isClique_completeOn`
* `not_isMinor_friendshipGraph_completeOn_of_card_isolated`
* `not_isMinor_friendshipGraph_completeOn`

## Source correspondence

* Section 3, Lemma 3.1:
  `bipartite_card_edgeFinset_le_of_not_isMinor_friendshipGraph`,
  `exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_friendshipGraph`.
* Section 3, Lemma 3.3:
  `Papers.arxiv_2301_06008.not_adj_of_completeBipartite_of_not_isMinor_friendshipGraph`,
  `Papers.arxiv_2301_06008.eq_of_adj_connected_disjoint_of_not_isMinor_friendshipGraph`,
  `Papers.arxiv_2301_06008.card_filter_adj_le_one_of_not_isMinor_friendshipGraph`,
  `Papers.arxiv_2301_06008.card_le_card_isolated_add_outside_of_not_isMinor_friendshipGraph`,
  `Papers.arxiv_2301_06008.card_isolated_ge_of_not_isMinor_friendshipGraph`.
* Section 3, Lemma 3.4:
  `Papers.arxiv_2301_06008.completeOn`,
  `Papers.arxiv_2301_06008.not_isMinor_friendshipGraph_completeOn_of_card_isolated`,
  `Papers.arxiv_2301_06008.not_isMinor_friendshipGraph_completeOn`.

## Formalization Notes

* Section 3, Lemma 3.1: the source proof remarks that any $K_{s+1, s}$-minor
  contains $F_s$, whereas for $s \ge 1$ the graph $K_{s+1, s}$ is triangle-free on $2s + 1$
  vertices
  (`Papers.arxiv_2301_06008.not_isMinor_friendshipGraph_completeBipartiteGraph_succ_self`). Using
  $F_s \preceq K_{s+1, 2s}$
  (`Papers.arxiv_2301_06008.isMinor_friendshipGraph_completeBipartiteGraph`) yields
  the exact same edge bound $e(G) \le C |A| + s n$.
-/

@[expose] public section

namespace Papers.arxiv_2301_06008

open SimpleGraph
open scoped Finset

universe u

/-! ### 1. Asymmetric Edge Bound for $F_s$-Minor-Free Bipartite Graphs -/

section BipartiteEdgeBound

/-- Explicit natural-number asymmetric edge bound for $F_s$-minor-free bipartite graphs (`1 ≤ s`):
if `G` is bipartite with parts `(A, B)` and excludes `friendshipGraph s` as a minor, then
`#G.edgeFinset ≤ C * #A + s * #B` for an explicit constant `C` depending only on `s`. -/
theorem bipartite_card_edgeFinset_le_of_not_isMinor_friendshipGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (A B : Finset V) {s : ℕ}
    (hs : 1 ≤ s) (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hfree : ¬ IsMinor (friendshipGraph s) G) :
    #G.edgeFinset ≤
      2 ^ (3 * s + 1) *
          (1 + 2 ^ (3 * s + 1) + (2 * s - 1) * (2 * 2 ^ (3 * s + 1)).choose s) * #A +
        s * #B := by
  have hK : ¬ IsMinor (completeBipartiteGraph (Fin (s + 1)) (Fin (2 * s))) G := fun h ↦
    hfree ((isMinor_friendshipGraph_completeBipartiteGraph s).trans h)
  have hbound := bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph
    A B (by omega : 1 ≤ s + 1) (by omega : 1 ≤ 2 * s) hdisj hcov hbip hK
  have hadd : s + 1 + 2 * s = 3 * s + 1 := by omega
  simpa only [hadd, Nat.add_sub_cancel] using hbound

/-- Real-valued asymmetric edge bound for $F_s$-minor-free bipartite graphs (`1 ≤ s`): there exists
`C > 0` depending only on `s` such that every finite bipartite graph `G` with parts `(A, B)`
excluding `friendshipGraph s` as a minor satisfies
`(#G.edgeFinset : ℝ) ≤ C * (#A : ℝ) + (s : ℝ) * (Fintype.card V : ℝ)`. -/
theorem exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_friendshipGraph {s : ℕ}
    (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V), Disjoint A B → A ∪ B = Finset.univ →
      (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      ¬ IsMinor (friendshipGraph s) G →
      (#G.edgeFinset : ℝ) ≤ C * (#A : ℝ) + (s : ℝ) * (Fintype.card V : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_const_bipartite_card_edgeFinset_le_of_not_isMinor_completeBipartiteGraph.{u}
      (by omega : 1 ≤ s + 1) (by omega : 1 ≤ 2 * s)
  refine ⟨C, hCpos, fun {V} _ _ G _ A B hdisj hcov hbip hfree ↦ ?_⟩
  have hK : ¬ IsMinor (completeBipartiteGraph (Fin (s + 1)) (Fin (2 * s))) G := fun h ↦
    hfree ((isMinor_friendshipGraph_completeBipartiteGraph s).trans h)
  simpa only [Nat.add_sub_cancel] using hC G A B hdisj hcov hbip hK

end BipartiteEdgeBound

/-! ### 2. Structure Around a Complete Bipartite Subgraph $K_{s, |B|}$ -/

section CompleteBipartiteStructure

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x, rfl⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  have hxy : y = x := Set.mem_singleton_iff.mp hy
  subst hxy
  exact Reachable.refl _

private lemma connected_induce_pair {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) : (G.induce ({x, y} : Set V)).Connected := by
  let S : Set V := {x, y}
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x, Or.inl rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  rcases hz with hzx | hzy
  · subst hzx; exact Reachable.refl _
  · subst hzy
    exact Adj.reachable (show (G.induce S).Adj ⟨x, Or.inl rfl⟩ ⟨z, Or.inr rfl⟩ from hxy)

/-- Core minor construction for Section 3: if `[A, B]` is a complete bipartite subgraph with
`#A = s ≥ 1` and `2 * s ≤ #B`, and `T` is a connected subset containing `v ∈ B`, disjoint from `A`
and from `B \ {v}`, and having a neighbor of `u ∈ B \ {v}`, then `G` contains `friendshipGraph s`
as a minor. -/
private lemma isMinor_friendshipGraph_of_bipartite_bridge {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {s : ℕ} (hs : 1 ≤ s) (hdisj : Disjoint A B) (hA : #A = s)
    (hB : 2 * s ≤ #B) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    (huv : u ≠ v) {T : Set V} (hvT : v ∈ T) (hT_conn : (G.induce T).Connected)
    (hTA : Disjoint T (A : Set V)) (hTB : ∀ x ∈ T, x ∈ B → x = v)
    (hTu : ∃ t ∈ T, G.Adj u t) :
    IsMinor (friendshipGraph s) G := by
  classical
  let eA : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let a : Fin s → V := fun i ↦ (eA i).1
  have ha_mem : ∀ i, a i ∈ A := fun i ↦ (eA i).2
  have ha_inj : Function.Injective a := fun _ _ h ↦ eA.injective (Subtype.ext h)
  let a₀ : V := a ⟨0, hs⟩
  let B' : Finset V := (B.erase u).erase v
  have hv_er : v ∈ B.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hB'_card : 2 * (s - 1) ≤ #B' := by
    rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem hu]; omega
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq hB'_card
  have hcard_prod : Fintype.card B₀ = Fintype.card (Fin (s - 1) × Fin 2) := by
    simp [hB₀_card, mul_comm]
  let eB : (Fin (s - 1) × Fin 2) ≃ B₀ := (Fintype.equivOfCardEq hcard_prod).symm
  let b : (i : Fin s) → i.val ≠ 0 → Fin 2 → V := fun i hi j ↦
    (eB (⟨i.val - 1, by omega⟩, j)).1
  have hb_B' : ∀ (i : Fin s) (hi : i.val ≠ 0) (j : Fin 2), b i hi j ∈ B' := fun i hi j ↦
    hB₀_sub (eB (⟨i.val - 1, by omega⟩, j)).2
  have hb_B : ∀ (i : Fin s) (hi : i.val ≠ 0) (j : Fin 2), b i hi j ∈ B := fun i hi j ↦
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hb_B' i hi j))
  have hb_ne_u : ∀ (i : Fin s) (hi : i.val ≠ 0) (j : Fin 2), b i hi j ≠ u := fun i hi j ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hb_B' i hi j))).1
  have hb_ne_v : ∀ (i : Fin s) (hi : i.val ≠ 0) (j : Fin 2), b i hi j ≠ v := fun i hi j ↦
    (Finset.mem_erase.mp (hb_B' i hi j)).1
  have hb_not_T : ∀ (i : Fin s) (hi : i.val ≠ 0) (j : Fin 2), b i hi j ∉ T := fun i hi j h ↦
    hb_ne_v i hi j (hTB _ h (hb_B i hi j))
  have hb_inj : ∀ {i₁ i₂ : Fin s} (hi₁ : i₁.val ≠ 0) (hi₂ : i₂.val ≠ 0) {j₁ j₂ : Fin 2},
      b i₁ hi₁ j₁ = b i₂ hi₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ hi₁ hi₂ j₁ j₂ heq
    have hpair := eB.injective (Subtype.ext heq)
    have h1 := congrArg (fun p : Fin (s - 1) × Fin 2 ↦ p.1.val) hpair
    have h2 := congrArg Prod.snd hpair
    exact ⟨Fin.ext (by dsimp at h1; omega), h2⟩
  have hne_AB : ∀ {x y : V}, x ∈ A → y ∈ B → x ≠ y := fun hx hy h ↦
    Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have ha_not_T : ∀ i : Fin s, a i ∉ T := fun i h ↦ Set.disjoint_left.mp hTA h (ha_mem i)
  have hu_not_T : u ∉ T := fun h ↦ huv (hTB u h hu)
  let M : (Fin 1 ⊕ Σ _ : Fin s, Fin 2) → Set V
    | .inl _ => {a₀}
    | .inr ⟨i, j⟩ =>
      if hi : i.val = 0 then
        if j = 0 then {u} else T
      else
        if j = 0 then {b i hi 0} else {a i, b i hi 1}
  have hM_disj : ∀ {p q : Fin 1 ⊕ Σ _ : Fin s, Fin 2} {x : V}, x ∈ M p → x ∈ M q → p = q := by
    intro p q x hp hq
    rcases p with u₁ | ⟨i₁, j₁⟩ <;> rcases q with u₂ | ⟨i₂, j₂⟩
    · exact congrArg Sum.inl (Subsingleton.elim u₁ u₂)
    · rw [Set.mem_singleton_iff] at hp; subst hp
      by_cases hi₂ : i₂.val = 0 <;> rcases fin_two_cases j₂ with rfl | rfl
      · simp only [M, hi₂, ↓reduceDIte, ↓reduceIte, Set.mem_singleton_iff] at hq
        exact (hne_AB (ha_mem _) hu hq).elim
      · simp only [M, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte] at hq
        exact (ha_not_T _ hq).elim
      · simp only [M, hi₂, ↓reduceDIte, ↓reduceIte, Set.mem_singleton_iff] at hq
        exact (hne_AB (ha_mem _) (hb_B i₂ hi₂ 0) hq).elim
      · simp only [M, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hq | hq
        · have hi0 : (⟨0, hs⟩ : Fin s) = i₂ := ha_inj hq
          exact (hi₂ (congrArg Fin.val hi0.symm)).elim
        · exact (hne_AB (ha_mem _) (hb_B i₂ hi₂ 1) hq).elim
    · rw [Set.mem_singleton_iff] at hq; subst hq
      by_cases hi₁ : i₁.val = 0 <;> rcases fin_two_cases j₁ with rfl | rfl
      · simp only [M, hi₁, ↓reduceDIte, ↓reduceIte, Set.mem_singleton_iff] at hp
        exact (hne_AB (ha_mem _) hu hp).elim
      · simp only [M, hi₁, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte] at hp
        exact (ha_not_T _ hp).elim
      · simp only [M, hi₁, ↓reduceDIte, ↓reduceIte, Set.mem_singleton_iff] at hp
        exact (hne_AB (ha_mem _) (hb_B i₁ hi₁ 0) hp).elim
      · simp only [M, hi₁, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with hp | hp
        · have hi0 : (⟨0, hs⟩ : Fin s) = i₁ := ha_inj hp
          exact (hi₁ (congrArg Fin.val hi0.symm)).elim
        · exact (hne_AB (ha_mem _) (hb_B i₁ hi₁ 1) hp).elim
    · congr 1
      by_cases hi₁ : i₁.val = 0 <;> by_cases hi₂ : i₂.val = 0 <;>
        rcases fin_two_cases j₁ with rfl | rfl <;> rcases fin_two_cases j₂ with rfl | rfl
      · exact Sigma.ext (Fin.ext (hi₁.trans hi₂.symm)) (heq_of_eq rfl)
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, ↓reduceIte, one_ne_zero,
          Set.mem_singleton_iff] at hp hq
        exact (hu_not_T (hp ▸ hq)).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_singleton_iff] at hp hq
        exact (hu_not_T (hq ▸ hp)).elim
      · exact Sigma.ext (Fin.ext (hi₁.trans hi₂.symm)) (heq_of_eq rfl)
      · simp only [M, hi₁, hi₂, ↓reduceDIte, ↓reduceIte, Set.mem_singleton_iff] at hp hq
        exact (hb_ne_u i₂ hi₂ 0 (hq.symm.trans hp)).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, ↓reduceIte, one_ne_zero,
          Set.mem_singleton_iff, Set.mem_insert_iff] at hp hq
        rcases hq with hq | hq
        · exact (hne_AB (ha_mem i₂) hu (hq.symm.trans hp)).elim
        · exact (hb_ne_u i₂ hi₂ 1 (hq.symm.trans hp)).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_singleton_iff] at hp hq
        exact (hb_not_T i₂ hi₂ 0 (hq ▸ hp)).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hq with rfl | rfl
        · exact (ha_not_T i₂ hp).elim
        · exact (hb_not_T i₂ hi₂ 1 hp).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, ↓reduceIte, Set.mem_singleton_iff] at hp hq
        exact (hb_ne_u i₁ hi₁ 0 (hp.symm.trans hq)).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, ↓reduceIte, one_ne_zero,
          Set.mem_singleton_iff] at hp hq
        exact (hb_not_T i₁ hi₁ 0 (hp ▸ hq)).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with hp | hp
        · exact (hne_AB (ha_mem i₁) hu (hp.symm.trans hq)).elim
        · exact (hb_ne_u i₁ hi₁ 1 (hp.symm.trans hq)).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl
        · exact (ha_not_T i₁ hq).elim
        · exact (hb_not_T i₁ hi₁ 1 hq).elim
      · simp only [M, hi₁, hi₂, ↓reduceDIte, ↓reduceIte, Set.mem_singleton_iff] at hp hq
        obtain ⟨rfl, _⟩ := hb_inj hi₁ hi₂ (hp.symm.trans hq)
        rfl
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, ↓reduceIte, one_ne_zero,
          Set.mem_singleton_iff, Set.mem_insert_iff] at hp hq
        rcases hq with hq | hq
        · exact (hne_AB (ha_mem i₂) (hb_B i₁ hi₁ 0) (hq.symm.trans hp)).elim
        · obtain ⟨_, h01⟩ := hb_inj hi₁ hi₂ (hp.symm.trans hq)
          exact absurd h01 (by decide)
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with hp | hp
        · exact (hne_AB (ha_mem i₁) (hb_B i₂ hi₂ 0) (hp.symm.trans hq)).elim
        · obtain ⟨_, h10⟩ := hb_inj hi₁ hi₂ (hp.symm.trans hq)
          exact absurd h10 (by decide)
      · simp only [M, hi₁, hi₂, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with hq | hq
        · rw [ha_inj hq]
        · exact (hne_AB (ha_mem i₁) (hb_B i₂ hi₂ 1) hq).elim
        · exact (hne_AB (ha_mem i₂) (hb_B i₁ hi₁ 1) hq.symm).elim
        · obtain ⟨rfl, _⟩ := hb_inj hi₁ hi₂ hq
          rfl
  refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (u₁ | ⟨i, j⟩)
    · exact Set.singleton_nonempty a₀
    · by_cases hi : i.val = 0 <;> rcases fin_two_cases j with rfl | rfl
      · exact ⟨u, by simp [M, hi]⟩
      · exact ⟨v, by simp [M, hi, hvT]⟩
      · exact ⟨b i hi 0, by simp [M, hi]⟩
      · exact ⟨a i, by simp [M, hi]⟩
  · rintro (u₁ | ⟨i, j⟩)
    · exact connected_induce_singleton G a₀
    · by_cases hi : i.val = 0 <;> rcases fin_two_cases j with rfl | rfl
      · rw [show M (.inr ⟨i, 0⟩) = {u} by simp [M, hi]]
        exact connected_induce_singleton G u
      · rw [show M (.inr ⟨i, 1⟩) = T by simp [M, hi]]
        exact hT_conn
      · rw [show M (.inr ⟨i, 0⟩) = {b i hi 0} by simp [M, hi]]
        exact connected_induce_singleton G (b i hi 0)
      · rw [show M (.inr ⟨i, 1⟩) = {a i, b i hi 1} by simp [M, hi]]
        exact connected_induce_pair (hAB (a i) (ha_mem i) (b i hi 1) (hb_B i hi 1))
  · intro p q hpq
    exact Set.disjoint_left.mpr fun x hp hq ↦ hpq (hM_disj hp hq)
  · rintro (u₁ | ⟨i₁, j₁⟩) (u₂ | ⟨i₂, j₂⟩) hadj
    · exact False.elim ((friendshipGraph_adj_inl (l := s)).mp hadj)
    · by_cases hi₂ : i₂.val = 0 <;> rcases fin_two_cases j₂ with rfl | rfl
      · exact ⟨a₀, rfl, u, by simp [M, hi₂], hAB a₀ (ha_mem _) u hu⟩
      · exact ⟨a₀, rfl, v, by simp [M, hi₂, hvT], hAB a₀ (ha_mem _) v hv⟩
      · exact ⟨a₀, rfl, b i₂ hi₂ 0, by simp [M, hi₂], hAB a₀ (ha_mem _) _ (hb_B i₂ hi₂ 0)⟩
      · exact ⟨a₀, rfl, b i₂ hi₂ 1, by simp [M, hi₂], hAB a₀ (ha_mem _) _ (hb_B i₂ hi₂ 1)⟩
    · by_cases hi₁ : i₁.val = 0 <;> rcases fin_two_cases j₁ with rfl | rfl
      · exact ⟨u, by simp [M, hi₁], a₀, rfl, (hAB a₀ (ha_mem _) u hu).symm⟩
      · exact ⟨v, by simp [M, hi₁, hvT], a₀, rfl, (hAB a₀ (ha_mem _) v hv).symm⟩
      · exact ⟨b i₁ hi₁ 0, by simp [M, hi₁], a₀, rfl, (hAB a₀ (ha_mem _) _ (hb_B i₁ hi₁ 0)).symm⟩
      · exact ⟨b i₁ hi₁ 1, by simp [M, hi₁], a₀, rfl, (hAB a₀ (ha_mem _) _ (hb_B i₁ hi₁ 1)).symm⟩
    · rw [friendshipGraph_adj_inr] at hadj
      rcases hadj with ⟨hne, rfl⟩
      by_cases hi : i₁.val = 0 <;>
        rcases fin_two_cases j₁ with rfl | rfl <;> rcases fin_two_cases j₂ with rfl | rfl
      · exact False.elim (hne rfl)
      · obtain ⟨t, htT, hut⟩ := hTu
        exact ⟨u, by simp [M, hi], t, by simp [M, hi, htT], hut⟩
      · obtain ⟨t, htT, hut⟩ := hTu
        exact ⟨t, by simp [M, hi, htT], u, by simp [M, hi], hut.symm⟩
      · exact False.elim (hne rfl)
      · exact False.elim (hne rfl)
      · exact ⟨b i₁ hi 0, by simp [M, hi], a i₁, by simp [M, hi],
          (hAB (a i₁) (ha_mem i₁) (b i₁ hi 0) (hb_B i₁ hi 0)).symm⟩
      · exact ⟨a i₁, by simp [M, hi], b i₁ hi 0, by simp [M, hi],
          hAB (a i₁) (ha_mem i₁) (b i₁ hi 0) (hb_B i₁ hi 0)⟩
      · exact False.elim (hne rfl)

/-- If `G` is $F_s$-minor-free (`1 ≤ s`) and contains a complete bipartite subgraph `[A, B]` with
`#A = s` and `2 * s ≤ #B`, then `B` is an independent set (equivalently `G[B]` is $P_2$-free). -/
theorem not_adj_of_completeBipartite_of_not_isMinor_friendshipGraph {V : Type*}
    {G : SimpleGraph V} {A B : Finset V} {s : ℕ} (hs : 1 ≤ s) (hdisj : Disjoint A B)
    (hA : #A = s) (hB : 2 * s ≤ #B) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hfree : ¬ IsMinor (friendshipGraph s) G) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    ¬ G.Adj u v := fun huv ↦
  hfree (isMinor_friendshipGraph_of_bipartite_bridge hs hdisj hA hB hAB hu hv huv.ne
    (T := {v}) rfl (connected_induce_singleton G v)
    (Set.disjoint_singleton_left.mpr fun hvA ↦ Finset.disjoint_left.mp hdisj hvA hv)
    (fun _ hx _ ↦ Set.mem_singleton_iff.mp hx) ⟨v, rfl, huv⟩)

/-- Component neighborhood bound: if `G` is $F_s$-minor-free (`1 ≤ s`) and contains a complete
bipartite subgraph `[A, B]` with `#A = s` and `2 * s ≤ #B`, then any connected vertex subset `S`
disjoint from `A` and `B` has at most one neighbor in `B`. -/
theorem eq_of_adj_connected_disjoint_of_not_isMinor_friendshipGraph {V : Type*}
    {G : SimpleGraph V} {A B : Finset V} {s : ℕ} (hs : 1 ≤ s) (hdisj : Disjoint A B)
    (hA : #A = s) (hB : 2 * s ≤ #B) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hfree : ¬ IsMinor (friendshipGraph s) G) {S : Set V} (hSA : Disjoint S (A : Set V))
    (hSB : Disjoint S (B : Set V)) (hS : (G.induce S).Connected) {u v : V} (hu : u ∈ B)
    (hv : v ∈ B) (hSu : ∃ r ∈ S, G.Adj r u) (hSv : ∃ r ∈ S, G.Adj r v) : u = v := by
  by_contra huv
  obtain ⟨ru, hruS, hru⟩ := hSu
  obtain ⟨rv, hrvS, hrv⟩ := hSv
  let T : Set V := insert v S
  have hT_conn : (G.induce T).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨v, Or.inl rfl⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases hx with rfl | hxS
    · exact Reachable.refl _
    · have hvr : (G.induce T).Adj ⟨v, Or.inl rfl⟩ ⟨rv, Or.inr hrvS⟩ := hrv.symm
      have hrx : (G.induce T).Reachable ⟨rv, Or.inr hrvS⟩ ⟨x, Or.inr hxS⟩ :=
        (hS.preconnected ⟨rv, hrvS⟩ ⟨x, hxS⟩).map (G.induceHomOfLE (Set.subset_insert v S)).toHom
      exact hvr.reachable.trans hrx
  have hTA : Disjoint T (A : Set V) :=
    Set.disjoint_insert_left.mpr ⟨fun hvA ↦ Finset.disjoint_left.mp hdisj hvA hv, hSA⟩
  have hTB : ∀ x ∈ T, x ∈ B → x = v := fun x hx hxB ↦
    hx.elim id fun hxS ↦ (Set.disjoint_left.mp hSB hxS hxB).elim
  exact hfree (isMinor_friendshipGraph_of_bipartite_bridge hs hdisj hA hB hAB hu hv huv
    (Or.inl rfl) hT_conn hTA hTB ⟨ru, Or.inr hruS, hru.symm⟩)

/-- Single-vertex neighborhood bound: if `G` is $F_s$-minor-free (`1 ≤ s`) and contains a complete
bipartite subgraph `[A, B]` with `#A = s` and `2 * s ≤ #B`, then every vertex `v ∉ A ∪ B` has at
most one neighbor in `B`. -/
theorem card_filter_adj_le_one_of_not_isMinor_friendshipGraph {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s : ℕ} (hs : 1 ≤ s)
    (hdisj : Disjoint A B) (hA : #A = s) (hB : 2 * s ≤ #B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hfree : ¬ IsMinor (friendshipGraph s) G)
    {v : V} (hvA : v ∉ A) (hvB : v ∉ B) :
    #(B.filter fun b ↦ G.Adj v b) ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu w hw ↦ ?_
  obtain ⟨huB, huv⟩ := Finset.mem_filter.mp hu
  obtain ⟨hwB, hwv⟩ := Finset.mem_filter.mp hw
  exact eq_of_adj_connected_disjoint_of_not_isMinor_friendshipGraph hs hdisj hA hB hAB hfree
    (S := {v}) (Set.disjoint_singleton_left.mpr hvA) (Set.disjoint_singleton_left.mpr hvB)
    (connected_induce_singleton G v) huB hwB ⟨v, rfl, huv⟩ ⟨v, rfl, hwv⟩

/-- Exact cardinality lower bound on vertices in `B` with no neighbors outside `A ∪ B`: if `G` is
$F_s$-minor-free (`1 ≤ s`) and contains a complete bipartite subgraph `[A, B]` with `#A = s` and
`2 * s ≤ #B`, then `#B ≤ #D + #R`, where `R = Finset.univ \ (A ∪ B)` and `D` consists of all
vertices of `B` with no neighbor in `R`. -/
theorem card_le_card_isolated_add_outside_of_not_isMinor_friendshipGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s : ℕ}
    (hs : 1 ≤ s) (hdisj : Disjoint A B) (hA : #A = s) (hB : 2 * s ≤ #B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hfree : ¬ IsMinor (friendshipGraph s) G) :
    #B ≤ #(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) +
      #(Finset.univ \ (A ∪ B)) := by
  classical
  let R : Finset V := Finset.univ \ (A ∪ B)
  let D : Finset V := B.filter fun b ↦ ∀ r ∈ R, ¬ G.Adj b r
  have hhex : ∀ b : (B \ D : Finset V), ∃ r ∈ R, G.Adj r b.1 := fun b ↦ by
    have hbB : b.1 ∈ B := (Finset.mem_sdiff.mp b.2).1
    have hbD : b.1 ∉ D := (Finset.mem_sdiff.mp b.2).2
    have hnot : ¬ ∀ r ∈ R, ¬ G.Adj b.1 r := fun h ↦ hbD (Finset.mem_filter.mpr ⟨hbB, h⟩)
    push Not at hnot
    obtain ⟨r, hrR, hbr⟩ := hnot
    exact ⟨r, hrR, hbr.symm⟩
  let f : (B \ D : Finset V) → R := fun b ↦ ⟨(hhex b).choose, (hhex b).choose_spec.1⟩
  have hf_inj : Function.Injective f := fun b₁ b₂ hEq ↦ by
    let r : V := (f b₁).1
    have hrR : r ∈ R := (f b₁).2
    have hrA : r ∉ A := fun h ↦ (Finset.mem_sdiff.mp hrR).2 (Finset.mem_union_left B h)
    have hrB : r ∉ B := fun h ↦ (Finset.mem_sdiff.mp hrR).2 (Finset.mem_union_right A h)
    have h1 : G.Adj r b₁.1 := (hhex b₁).choose_spec.2
    have h2 : G.Adj r b₂.1 := by
      have hr : (f b₂).1 = r := congrArg Subtype.val hEq.symm
      rw [← hr]
      exact (hhex b₂).choose_spec.2
    have hcard := card_filter_adj_le_one_of_not_isMinor_friendshipGraph hs hdisj hA hB hAB hfree
      hrA hrB
    exact Subtype.ext (Finset.card_le_one.mp hcard
      b₁.1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp b₁.2).1, h1⟩)
      b₂.1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp b₂.2).1, h2⟩))
  have hsdiff_le : #(B \ D) ≤ #R := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  have hD_sub : D ⊆ B := Finset.filter_subset _ B
  have hB_eq : #B = #D + #(B \ D) := by
    rw [Finset.card_sdiff_of_subset hD_sub]
    have := Finset.card_le_card hD_sub
    omega
  change #B ≤ #D + #R
  omega

/-- Density lower bound on vertices in `B` with no neighbors outside `A ∪ B`: if `G` is
$F_s$-minor-free (`1 ≤ s`) and contains a complete bipartite subgraph `[A, B]` with `#A = s`,
`2 * s ≤ #B`, and `(1 - δ) * Fintype.card V ≤ #B`, then at least `(1 - 2 * δ) * Fintype.card V`
vertices of `B` have no neighbors in `Finset.univ \ (A ∪ B)`. -/
theorem card_isolated_ge_of_not_isMinor_friendshipGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hdisj : Disjoint A B) (hA : #A = s) (hB : 2 * s ≤ #B)
    (hB_ge : (1 - δ) * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hfree : ¬ IsMinor (friendshipGraph s) G) :
    (1 - 2 * δ) * (Fintype.card V : ℝ) ≤
      (#(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) : ℝ) := by
  have hnat := card_le_card_isolated_add_outside_of_not_isMinor_friendshipGraph hs hdisj hA hB hAB
    hfree
  have hR_card : #(Finset.univ \ (A ∪ B)) = Fintype.card V - (#A + #B) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hdisj]
  have hAB_le : #A + #B ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hnat_R : (#B : ℝ) ≤
      (#(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) : ℝ) +
        (#(Finset.univ \ (A ∪ B)) : ℝ) := by exact_mod_cast hnat
  have hR_real : (#(Finset.univ \ (A ∪ B)) : ℝ) =
      (Fintype.card V : ℝ) - (#A : ℝ) - (#B : ℝ) := by
    rw [hR_card, Nat.cast_sub hAB_le, Nat.cast_add]; ring
  have hA_nonneg : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
  linarith

end CompleteBipartiteStructure

/-! ### 3. Clique Completion on `A` and Minor-Freeness Preservation -/

section CliqueCompletion

/-- The simple graph obtained from `G` by adding all missing edges between distinct vertices of
`A`, turning `A` into a clique. -/
def completeOn {V : Type*} (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ x ∈ A ∧ y ∈ A)
  symm := ⟨fun _ _ h ↦ h.elim (fun hG ↦ Or.inl hG.symm)
    fun ⟨hne, hx, hy⟩ ↦ Or.inr ⟨hne.symm, hy, hx⟩⟩
  loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x) fun ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `completeOn SimpleGraph`. -/
theorem completeOn_def {V : Type*} (G : SimpleGraph V) (A : Set V) :
    (completeOn G A).Adj = fun x y ↦ G.Adj x y ∨ (x ≠ y ∧ x ∈ A ∧ y ∈ A) := rfl

/-- Decidability of adjacency in `completeOn SimpleGraph`. -/
instance instDecidableRelCompleteOnAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Set V) [DecidablePred (· ∈ A)] :
    DecidableRel (completeOn G A).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ (_ ∧ _ ∧ _)))

/-- Adjacency characterization for `completeOn SimpleGraph`. -/
@[simp, grind =]
theorem completeOn_adj {V : Type*} {G : SimpleGraph V} {A : Set V} {x y : V} :
    (completeOn G A).Adj x y ↔ G.Adj x y ∨ (x ≠ y ∧ x ∈ A ∧ y ∈ A) := Iff.rfl

/-- `G` is a spanning subgraph of `completeOn G A`. -/
theorem le_completeOn {V : Type*} (G : SimpleGraph V) (A : Set V) : G ≤ completeOn G A :=
  fun _ _ h ↦ Or.inl h

/-- `A` is a clique in `completeOn G A`. -/
theorem isClique_completeOn {V : Type*} (G : SimpleGraph V) (A : Set V) :
    (completeOn G A).IsClique A :=
  fun _ hx _ hy hne ↦ Or.inr ⟨hne, hx, hy⟩

private lemma completeOn_trim_connected {V : Type*} {G : SimpleGraph V} {A D S U : Set V}
    (hDA : Disjoint D A) (hG'_adj_D : ∀ d ∈ D, ∀ x : V, (completeOn G A).Adj d x ↔ x ∈ A)
    (hS_conn : ((completeOn G A).induce S).Connected) (hU_ne : U.Nonempty) (hU_sub : U ⊆ S)
    (hU_sdiff : S \ D ⊆ U) : ((completeOn G A).induce U).Connected := by
  classical
  let G' := completeOn G A
  have hwalk : ∀ (n : ℕ) {a b : S} (q : (G'.induce S).Walk a b), q.length = n →
      ∀ (ha : a.1 ∈ U) (hb : b.1 ∈ U), (G'.induce U).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b q hlen ha hb
      cases q with
      | nil => exact Reachable.refl _
      | @cons _ w _ h₁ q₁ =>
        by_cases hwU : w.1 ∈ U
        · exact (Adj.reachable (show (G'.induce U).Adj ⟨a.1, ha⟩ ⟨w.1, hwU⟩ from h₁)).trans
            (ih q₁.length (by simp only [Walk.length_cons] at hlen; omega) q₁ rfl hwU hb)
        · have hwD : w.1 ∈ D := by
            by_contra hwD
            exact hwU (hU_sdiff ⟨w.2, hwD⟩)
          have haA : a.1 ∈ A := (hG'_adj_D w.1 hwD a.1).mp h₁.symm
          cases q₁ with
          | nil => exact (hwU hb).elim
          | @cons _ z _ h₂ q₂ =>
            have hzA : z.1 ∈ A := (hG'_adj_D w.1 hwD z.1).mp h₂
            have hzD : z.1 ∉ D := fun h ↦ Set.disjoint_left.mp hDA h hzA
            have hzU : z.1 ∈ U := hU_sdiff ⟨z.2, hzD⟩
            have hrest : (G'.induce U).Reachable ⟨z.1, hzU⟩ ⟨b.1, hb⟩ :=
              ih q₂.length (by simp only [Walk.length_cons] at hlen; omega) q₂ rfl hzU hb
            by_cases haz : a.1 = z.1
            · exact (Subtype.ext haz : (⟨a.1, ha⟩ : U) = ⟨z.1, hzU⟩) ▸ hrest
            · have hadj : (G'.induce U).Adj ⟨a.1, ha⟩ ⟨z.1, hzU⟩ := Or.inr ⟨haz, haA, hzA⟩
              exact hadj.reachable.trans hrest
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hU_ne
  refine ⟨⟨x₀, hx₀⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨p⟩ := hS_conn.preconnected ⟨x₀, hU_sub hx₀⟩ ⟨y, hU_sub hy⟩
  exact hwalk p.length p rfl hx₀ hy

private lemma completeOn_induce_connected_of_mem_D {V : Type*} {G : SimpleGraph V}
    {A D U : Set V} (hG_adj_D : ∀ d ∈ D, ∀ x : V, G.Adj d x ↔ x ∈ A)
    (hA_imp_D : (U ∩ A).Nonempty → (U ∩ D).Nonempty)
    (hconn : ((completeOn G A).induce U).Connected) : (G.induce U).Connected := by
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨x₀⟩ := hconn.nonempty
  refine ⟨x₀, fun y ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected x₀ y
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    have hstep : (G.induce U).Reachable a b := by
      rcases completeOn_adj.mp hab with hG | ⟨_, haA, hbA⟩
      · exact Adj.reachable hG
      · obtain ⟨w, hwU, hwD⟩ := hA_imp_D ⟨a.1, a.2, haA⟩
        have haw : (G.induce U).Adj a ⟨w, hwU⟩ := ((hG_adj_D w hwD a.1).mpr haA).symm
        have hwb : (G.induce U).Adj ⟨w, hwU⟩ b := (hG_adj_D w hwD b.1).mpr hbA
        exact haw.reachable.trans hwb.reachable
    exact hstep.trans ih

/-- Clique completion preserves $F_s$-minor-freeness (isolated-count form): if `G` is
$F_s$-minor-free (`1 ≤ s`) and contains a complete bipartite subgraph `[A, B]` with `#A = s` such
that at least `2 * s + 1` vertices of `B` have no neighbors in `Finset.univ \ (A ∪ B)`, then
`completeOn G (A : Set V)` is also $F_s$-minor-free. -/
theorem not_isMinor_friendshipGraph_completeOn_of_card_isolated {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {s : ℕ}
    (hs : 1 ≤ s) (hdisj : Disjoint A B) (hA : #A = s) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hfree : ¬ IsMinor (friendshipGraph s) G)
    (hD : 2 * s + 1 ≤ #(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r)) :
    ¬ IsMinor (friendshipGraph s) (completeOn G (A : Set V)) := by
  classical
  let R : Finset V := Finset.univ \ (A ∪ B)
  let D : Finset V := B.filter fun b ↦ ∀ r ∈ R, ¬ G.Adj b r
  have hD_ge : 2 * s + 1 ≤ #D := hD
  have hD_sub : D ⊆ B := Finset.filter_subset _ B
  have hB_ge : 2 * s ≤ #B := by have := Finset.card_le_card hD_sub; omega
  have hDA : Disjoint (D : Set V) (A : Set V) :=
    Finset.disjoint_coe.mpr (hdisj.symm.mono_left hD_sub)
  have hG_adj_D : ∀ d ∈ (D : Set V), ∀ x : V, G.Adj d x ↔ x ∈ (A : Set V) := fun d hd x ↦ by
    have hdB : d ∈ B := hD_sub hd
    constructor
    · intro hdx
      by_contra hxA
      by_cases hxB : x ∈ B
      · exact not_adj_of_completeBipartite_of_not_isMinor_friendshipGraph hs hdisj hA hB_ge hAB
          hfree hdB hxB hdx
      · have hxR : x ∈ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h ↦ (Finset.mem_union.mp h).elim hxA hxB⟩
        exact (Finset.mem_filter.mp hd).2 x hxR hdx
    · intro hxA
      exact (hAB x hxA d hdB).symm
  let G' : SimpleGraph V := completeOn G (A : Set V)
  have hG'_adj_D : ∀ d ∈ (D : Set V), ∀ x : V, G'.Adj d x ↔ x ∈ (A : Set V) := fun d hd x ↦ by
    have hdA : d ∉ (A : Set V) := fun h ↦ Set.disjoint_left.mp hDA hd h
    simp only [G', completeOn_adj, hdA, false_and, and_false, or_false]
    exact hG_adj_D d hd x
  rintro ⟨S₀, hS₀⟩
  let W := Fin 1 ⊕ Σ _ : Fin s, Fin 2
  let score : (W → Set V) → ℕ := fun M ↦
    #(Finset.univ.filter fun i : W ↦ (M i ∩ (D : Set V)).Nonempty)
  have hcardW : Fintype.card W = 2 * s + 1 := card_friendshipGraph_verts s
  have hscore_le : ∀ M : W → Set V, score M ≤ 2 * s + 1 := fun M ↦ by
    have hle := Finset.card_filter_le (Finset.univ : Finset W)
      fun i : W ↦ (M i ∩ (D : Set V)).Nonempty
    simpa only [Finset.card_univ, hcardW] using hle
  let scores : Finset ℕ := (Finset.range (2 * s + 2)).filter fun m ↦
    ∃ M : W → Set V, IsMinorModel (friendshipGraph s) G' M ∧ score M = m
  have hscores_ne : scores.Nonempty := ⟨score S₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le S₀)), S₀, hS₀, rfl⟩⟩
  obtain ⟨S, hS, hS_score⟩ := (Finset.mem_filter.mp (Finset.max'_mem scores hscores_ne)).2
  have hS_max : ∀ M : W → Set V, IsMinorModel (friendshipGraph s) G' M → score M ≤ score S :=
    fun M hM ↦ hS_score ▸ Finset.le_max' scores (score M) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le M)), M, hM, rfl⟩)
  let U : W → Set V := fun i ↦
    if h : (S i ∩ (D : Set V)).Nonempty then (S i \ (D : Set V)) ∪ {h.some} else S i
  have hU_sub : ∀ i, U i ⊆ S i := fun i ↦ by
    dsimp only [U]
    split_ifs with h
    · exact Set.union_subset Set.sdiff_subset (Set.singleton_subset_iff.mpr h.some_mem.1)
    · exact le_rfl
  have hU_sdiff : ∀ i, S i \ (D : Set V) ⊆ U i := fun i ↦ by
    dsimp only [U]
    split_ifs with h
    · exact Set.subset_union_left
    · exact Set.sdiff_subset
  have hU_ne : ∀ i, (U i).Nonempty := fun i ↦ by
    dsimp only [U]
    split_ifs with h
    · exact ⟨h.some, Or.inr rfl⟩
    · exact hS.nonempty i
  have hU_inter_iff : ∀ i, (U i ∩ (D : Set V)).Nonempty ↔ (S i ∩ (D : Set V)).Nonempty :=
    fun i ↦ ⟨fun ⟨x, hxU, hxD⟩ ↦ ⟨x, hU_sub i hxU, hxD⟩, fun h ↦ by
      refine ⟨h.some, ?_, h.some_mem.2⟩
      simp only [U, h, ↓reduceDIte, Set.mem_union, Set.mem_singleton_iff, or_true]⟩
  have hU_score : score U = score S := by
    simp only [score, hU_inter_iff]
  have hU_D_card : ∀ i, #(D.filter fun d ↦ d ∈ U i) ≤ 1 := fun i ↦ by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    obtain ⟨hxD, hxU⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyD, hyU⟩ := Finset.mem_filter.mp hy
    dsimp only [U] at hxU hyU
    split_ifs at hxU hyU with h
    · rcases hxU with ⟨_, hxn⟩ | rfl
      · exact (hxn hxD).elim
      · rcases hyU with ⟨_, hyn⟩ | rfl
        · exact (hyn hyD).elim
        · rfl
    · exact (h ⟨x, hxU, hxD⟩).elim
  have hU_conn_G' : ∀ i, (G'.induce (U i)).Connected := fun i ↦
    completeOn_trim_connected hDA hG'_adj_D (hS.connected i) (hU_ne i) (hU_sub i) (hU_sdiff i)
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := fun i j hij ↦
    (hS.disjoint hij).mono (hU_sub i) (hU_sub j)
  have hU_adj_G' : ∀ ⦃i j : W⦄, (friendshipGraph s).Adj i j →
      ∃ x ∈ U i, ∃ y ∈ U j, G'.Adj x y := fun i j hij ↦ by
    obtain ⟨x, hxS, y, hyS, hxy⟩ := hS.exists_adj hij
    by_cases hxU : x ∈ U i
    · by_cases hyU : y ∈ U j
      · exact ⟨x, hxU, y, hyU, hxy⟩
      · have hyD : y ∈ (D : Set V) := by
          by_contra hyD; exact hyU (hU_sdiff j ⟨hyS, hyD⟩)
        have hjD : (S j ∩ (D : Set V)).Nonempty := ⟨y, hyS, hyD⟩
        have hxA : x ∈ (A : Set V) := (hG'_adj_D y hyD x).mp hxy.symm
        refine ⟨x, hxU, hjD.some, ?_, ((hG'_adj_D hjD.some hjD.some_mem.2 x).mpr hxA).symm⟩
        simp only [U, hjD, ↓reduceDIte, Set.mem_union, Set.mem_singleton_iff, or_true]
    · have hxD : x ∈ (D : Set V) := by
        by_contra hxD; exact hxU (hU_sdiff i ⟨hxS, hxD⟩)
      have hiD : (S i ∩ (D : Set V)).Nonempty := ⟨x, hxS, hxD⟩
      have hyA : y ∈ (A : Set V) := (hG'_adj_D x hxD y).mp hxy
      have hyD : y ∉ (D : Set V) := fun h ↦ Set.disjoint_left.mp hDA h hyA
      refine ⟨hiD.some, ?_, y, hU_sdiff j ⟨hyS, hyD⟩,
        (hG'_adj_D hiD.some hiD.some_mem.2 y).mpr hyA⟩
      simp only [U, hiD, ↓reduceDIte, Set.mem_union, Set.mem_singleton_iff, or_true]
  have hU_A_imp_D : ∀ i : W, (U i ∩ (A : Set V)).Nonempty → (U i ∩ (D : Set V)).Nonempty := by
    intro i₀ ⟨a, haU, haA⟩
    by_contra hno
    let used : Finset V := (Finset.univ.erase i₀).biUnion fun i ↦ D.filter fun d ↦ d ∈ U i
    have hused_lt : #used < #D := by
      have h1 : #used ≤ ∑ i ∈ Finset.univ.erase i₀, #(D.filter fun d ↦ d ∈ U i) :=
        Finset.card_biUnion_le
      have h2 : ∑ i ∈ Finset.univ.erase i₀, #(D.filter fun d ↦ d ∈ U i) ≤
          #(Finset.univ.erase i₀) :=
        (Finset.sum_le_sum fun i _ ↦ hU_D_card i).trans_eq (by simp)
      have h3 : #(Finset.univ.erase i₀) = 2 * s := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcardW]; omega
      omega
    obtain ⟨w, hwD, hw_not_used⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    have hw_not_U : ∀ i : W, w ∉ U i := fun i hwU ↦ by
      by_cases hi : i = i₀
      · subst hi; exact hno ⟨w, hwU, hwD⟩
      · exact hw_not_used (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, Finset.mem_filter.mpr ⟨hwD, hwU⟩⟩)
    let V' : W → Set V := fun i ↦ if i = i₀ then insert w (U i₀) else U i
    have hV'_model : IsMinorModel (friendshipGraph s) G' V' := by
      refine (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = i₀
        · subst hi; exact ⟨w, by simp [V']⟩
        · simpa only [V', hi, ↓reduceIte] using hU_ne i
      · intro i
        by_cases hi : i = i₀
        · subst hi
          rw [show V' i = insert w (U i) by simp [V'], connected_iff_exists_forall_reachable]
          refine ⟨⟨a, Or.inr haU⟩, fun ⟨x, hx⟩ ↦ ?_⟩
          rcases hx with hxw | hxU
          · subst hxw
            exact Adj.reachable (show (G'.induce (insert x (U i))).Adj ⟨a, Or.inr haU⟩
              ⟨x, Or.inl rfl⟩ from ((hG'_adj_D x hwD a).mpr haA).symm)
          · exact ((hU_conn_G' i).preconnected ⟨a, haU⟩ ⟨x, hxU⟩).map
              (G'.induceHomOfLE (Set.subset_insert w (U i))).toHom
        · rw [show V' i = U i by simp [V', hi]]
          exact hU_conn_G' i
      · intro i j hij
        refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i := hij.symm
          simp only [V', ↓reduceIte, hj, Set.mem_insert_iff] at hxi hxj
          rcases hxi with rfl | hxi
          · exact hw_not_U j hxj
          · exact Set.disjoint_left.mp (hU_disj hij) hxi hxj
        · by_cases hj : j = i₀
          · subst hj
            simp only [V', hi, ↓reduceIte, Set.mem_insert_iff] at hxi hxj
            rcases hxj with rfl | hxj
            · exact hw_not_U i hxi
            · exact Set.disjoint_left.mp (hU_disj hij) hxi hxj
          · simp only [V', hi, hj, ↓reduceIte] at hxi hxj
            exact Set.disjoint_left.mp (hU_disj hij) hxi hxj
      · intro i j hij
        obtain ⟨x, hxU, y, hyU, hxy⟩ := hU_adj_G' hij
        refine ⟨x, ?_, y, ?_, hxy⟩
        · by_cases hi : i = i₀
          · subst hi; simp only [V', ↓reduceIte]; exact Or.inr hxU
          · simp only [V', hi, ↓reduceIte]; exact hxU
        · by_cases hj : j = i₀
          · subst hj; simp only [V', ↓reduceIte]; exact Or.inr hyU
          · simp only [V', hj, ↓reduceIte]; exact hyU
    have hfilt_eq : (Finset.univ.filter fun i : W ↦ (V' i ∩ (D : Set V)).Nonempty) =
        insert i₀ (Finset.univ.filter fun i : W ↦ (U i ∩ (D : Set V)).Nonempty) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = i₀
      · subst hi
        simp only [V', ↓reduceIte, true_or, iff_true]
        exact ⟨w, Or.inl rfl, hwD⟩
      · simp only [V', hi, ↓reduceIte, false_or]
    have hi₀_notMem : i₀ ∉ Finset.univ.filter fun i : W ↦ (U i ∩ (D : Set V)).Nonempty := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hno
    have hV'_score : score V' = score S + 1 := by
      dsimp only [score]
      rw [hfilt_eq, Finset.card_insert_of_notMem hi₀_notMem]
      exact congrArg (· + 1) hU_score
    have hle := hS_max V' hV'_model
    omega
  have hU_conn_G : ∀ i : W, (G.induce (U i)).Connected := fun i ↦
    completeOn_induce_connected_of_mem_D hG_adj_D (hU_A_imp_D i) (hU_conn_G' i)
  have hU_adj_G : ∀ ⦃i j : W⦄, (friendshipGraph s).Adj i j →
      ∃ x ∈ U i, ∃ y ∈ U j, G.Adj x y := fun i j hij ↦ by
    obtain ⟨x, hxU, y, hyU, hxy⟩ := hU_adj_G' hij
    rcases completeOn_adj.mp hxy with hG | ⟨_, hxA, hyA⟩
    · exact ⟨x, hxU, y, hyU, hG⟩
    · obtain ⟨w, hwU, hwD⟩ := hU_A_imp_D j ⟨y, hyU, hyA⟩
      exact ⟨x, hxU, w, hwU, ((hG_adj_D w hwD x).mpr hxA).symm⟩
  exact hfree ⟨U, hU_ne, hU_conn_G, hU_disj, hU_adj_G⟩

/-- Clique completion preserves $F_s$-minor-freeness: if `G` is an $n$-vertex $F_s$-minor-free
graph (`1 ≤ s`) containing a complete bipartite subgraph `[A, B]` with `#A = s`,
`(1 - δ) * n ≤ #B`, and `2 * s + 1 ≤ (1 - 2 * δ) * n`, then `completeOn G (A : Set V)` is also
$F_s$-minor-free. -/
theorem not_isMinor_friendshipGraph_completeOn {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B : Finset V} {s : ℕ} {δ : ℝ} (hs : 1 ≤ s) (hdisj : Disjoint A B) (hA : #A = s)
    (hB_ge : (1 - δ) * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hδ : (2 * s + 1 : ℝ) ≤ (1 - 2 * δ) * (Fintype.card V : ℝ))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) (hfree : ¬ IsMinor (friendshipGraph s) G) :
    ¬ IsMinor (friendshipGraph s) (completeOn G (A : Set V)) := by
  classical
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    by_contra hle
    have hn0 : (Fintype.card V : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    have hδ0 : (2 * s + 1 : ℝ) ≤ 0 := by rw [hn0, mul_zero] at hδ; exact hδ
    have hs_pos : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hB_le : (#B : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ B
  have hδ_nonneg : 0 ≤ δ := by nlinarith
  have h2s_le_B : 2 * s ≤ #B := by
    have hreal : (2 * s : ℝ) ≤ (#B : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hD_real := card_isolated_ge_of_not_isMinor_friendshipGraph hs hdisj hA h2s_le_B hB_ge hAB
    hfree
  have hD_nat : 2 * s + 1 ≤ #(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) := by
    have hreal : ((2 * s + 1 : ℕ) : ℝ) ≤
        (#(B.filter fun b ↦ ∀ r ∈ Finset.univ \ (A ∪ B), ¬ G.Adj b r) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  exact not_isMinor_friendshipGraph_completeOn_of_card_isolated hs hdisj hA hAB hfree hD_nat

end CliqueCompletion

end Papers.arxiv_2301_06008
