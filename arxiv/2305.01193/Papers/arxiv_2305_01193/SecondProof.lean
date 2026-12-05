module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozsef Solymosi, "Wickets in 3-uniform
   hypergraphs", arXiv:2305.01193, https://arxiv.org/abs/2305.01193, DOI:
   https://doi.org/10.1016/j.disc.2024.114029. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01193.Partition
public import Papers.arxiv_2305_01193.Patterns
public import Papers.arxiv_2305_01193.Witnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Second Proof of the Wicket Theorem via Edge-Disjoint Tetrahedron Supersaturation

This module formalizes Solymosi's second proof that dense linear `3`-uniform hypergraphs contain
wickets (`main.tex`, Section 2.2 and Section 3), without any
divisibility hypothesis on `|V|`:

1. **Auxiliary `4`-partite `3`-uniform hypergraph**: starting from the six-part equipartite
   extraction `exists_sixPart_many_isSixThreeQuad_of_dense`, each partitioned `(6, 3)`-quadruple
   `q = (u₁, u₃, w₁, w₃)` spans a `4`-element vertex set `quadFinset q` whose four `3`-subsets form
   a `K_4^{(3)}` clique in an auxiliary `4`-partite `3`-uniform hypergraph `auxHypergraph`. By
   linearity uniqueness (`IsSixThreeQuad.eq_first_of_eq` through `eq_fourth_of_eq`), distinct base
   quadruples share at most `2` vertices, so `baseTetrahedra` is a family of `Ω(|V| ^ 3)` pairwise
   edge-disjoint `K_4^{(3)}` cliques while `#baseTetrahedra ≤ |V| ^ 3`.
2. **Supersaturation and nine-edge extraction**: applying Frankl–Rödl edge-disjoint
   `K_4^{(3)}` supersaturation (`exists_tetrahedron3_supersaturation_of_edgeDisjoint`) yields at
   least `c₄ * |V| ^ 4` non-base `K_4^{(3)}` cliques `T ∈ auxHypergraph.tetrahedraFinset \
   baseTetrahedra`. Every such `T` has one vertex in each of `V' 0, V' 2, V'' 0, V'' 2` and four
   distinct witnessing `(6, 3)`-quadruples on its faces, producing an embedding of either
   `secondUnavoidable` (`13` vertices, `9` edges) or `secondUnavoidableMerged` (`12` vertices, `9`
   edges) mapping `{0, 2, 3, 5}` onto `T` (`exists_many_secondUnavoidable_or_merged_of_dense`).
3. **Consequences for seven-edge configurations, wickets, and `ex_L(n, W)`**: containment of
   `secondSevenEdge` / `secondSevenEdgeMerged` and `wicket` yields
   `exists_secondUnavoidable_or_merged_of_dense`, `exists_secondSevenEdge_or_merged_of_dense`,
   `exists_wicket_of_dense_second`, and the asymptotic linear Turán bound
   `tendsto_linearExtremalNumber_wicket_div_sq_second`.

## Main declarations

- `Papers.arxiv_2305_01193.instDecidableIsEmbed`
- `Papers.arxiv_2305_01193.exists_many_secondUnavoidable_or_merged_of_dense`
- `Papers.arxiv_2305_01193.exists_secondUnavoidable_or_merged_of_dense`
- `Papers.arxiv_2305_01193.exists_secondSevenEdge_or_merged_of_dense`
- `Papers.arxiv_2305_01193.exists_wicket_of_dense_second`
- `Papers.arxiv_2305_01193.tendsto_linearExtremalNumber_wicket_div_sq_second`
- `Papers.arxiv_2305_01193.isLittleO_linearExtremalNumber_wicket_sq_second`
- `Papers.arxiv_2305_01193.tendsto_linearTuranNumber_secondUnavoidable_div_sq`
- `Papers.arxiv_2305_01193.exists_sumZeroHypergraph_embeds_secondUnavoidable_or_merged`
- `Papers.arxiv_2305_01193.not_embeds_secondUnavoidable_fanoUnion`
- `Papers.arxiv_2305_01193.not_exists_secondUnavoidable_of_dense_without_isLinear`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01193v1`):
- Section 2.2 (`\label{FranklRodl}`, and second proof of `\label{Main}`):
  `exists_many_secondUnavoidable_or_merged_of_dense`,
  `exists_secondSevenEdge_or_merged_of_dense`, `exists_wicket_of_dense_second`,
  `tendsto_linearExtremalNumber_wicket_div_sq_second`,
  `isLittleO_linearExtremalNumber_wicket_sq_second`.
- Section 3: `exists_secondUnavoidable_or_merged_of_dense`,
  `tendsto_linearTuranNumber_secondUnavoidable_div_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2305_01193

/-- Decidability of `F.IsEmbed H f` on a finite source vertex type. -/
scoped instance instDecidableIsEmbed {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq V]
    (F : UniformHypergraph r U) (H : UniformHypergraph r V) : DecidablePred (F.IsEmbed H) :=
  fun _ ↦ decidable_of_iff' _ isEmbed_iff

/-! ### 1. Auxiliary Four-Partite Hypergraph and Disjoint Base Tetrahedra -/

section AuxHypergraph

private lemma ne_of_mem_disjoint {V : Type*} {A B : Finset V} (hAB : Disjoint A B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)

private lemma triple_comm13 {V : Type*} [DecidableEq V] (a b c : V) :
    ({a, b, c} : Finset V) = {c, b, a} := by
  rw [insert_comm a b, pair_comm a c, insert_comm b c]

private def quadFinset {V : Type*} [DecidableEq V] (q : V × V × V × V) : Finset V :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private lemma card_quadFinset_of_mem {V : Type*} [DecidableEq V] {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {q : V × V × V × V} (h0 : q.1 ∈ V' 0) (h1 : q.2.1 ∈ V' 2)
    (h2 : q.2.2.1 ∈ V'' 0) (h3 : q.2.2.2 ∈ V'' 2) :
    #(quadFinset q) = 4 := by
  have hne01 := ne_of_mem_disjoint (hV' 0 2 (by decide)) h0 h1
  have hne02 := ne_of_mem_disjoint (hV'V'' 0 0) h0 h2
  have hne03 := ne_of_mem_disjoint (hV'V'' 0 2) h0 h3
  have hne12 := ne_of_mem_disjoint (hV'V'' 2 0) h1 h2
  have hne13 := ne_of_mem_disjoint (hV'V'' 2 2) h1 h3
  have hne23 := ne_of_mem_disjoint (hV'' 0 2 (by decide)) h2 h3
  dsimp only [quadFinset]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hne23]
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne12, hne13⟩
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne01, hne02, hne03⟩

private lemma eq_coord_of_mem_quadFinset {V : Type*} [DecidableEq V] {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {q : V × V × V × V} (h0 : q.1 ∈ V' 0) (h1 : q.2.1 ∈ V' 2)
    (h2 : q.2.2.1 ∈ V'' 0) (h3 : q.2.2.2 ∈ V'' 2)
    {x : V} (hx : x ∈ quadFinset q) :
    (x ∈ V' 0 → x = q.1) ∧ (x ∈ V' 2 → x = q.2.1) ∧
    (x ∈ V'' 0 → x = q.2.2.1) ∧ (x ∈ V'' 2 → x = q.2.2.2) := by
  dsimp only [quadFinset] at hx
  simp only [mem_insert, mem_singleton] at hx
  refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_, fun hx2 ↦ ?_, fun hx3 ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx0 (Finset.disjoint_left.mp (hV' 2 0 (by decide)) h1)
    · exact absurd hx0 (Finset.disjoint_left.mp (hV'V'' 0 0).symm h2)
    · exact absurd hx0 (Finset.disjoint_left.mp (hV'V'' 0 2).symm h3)
  · rcases hx with rfl | rfl | rfl | rfl
    · exact absurd hx1 (Finset.disjoint_left.mp (hV' 0 2 (by decide)) h0)
    · rfl
    · exact absurd hx1 (Finset.disjoint_left.mp (hV'V'' 2 0).symm h2)
    · exact absurd hx1 (Finset.disjoint_left.mp (hV'V'' 2 2).symm h3)
  · rcases hx with rfl | rfl | rfl | rfl
    · exact absurd hx2 (Finset.disjoint_left.mp (hV'V'' 0 0) h0)
    · exact absurd hx2 (Finset.disjoint_left.mp (hV'V'' 2 0) h1)
    · rfl
    · exact absurd hx2 (Finset.disjoint_left.mp (hV'' 2 0 (by decide)) h3)
  · rcases hx with rfl | rfl | rfl | rfl
    · exact absurd hx3 (Finset.disjoint_left.mp (hV'V'' 0 2) h0)
    · exact absurd hx3 (Finset.disjoint_left.mp (hV'V'' 2 2) h1)
    · exact absurd hx3 (Finset.disjoint_left.mp (hV'' 0 2 (by decide)) h2)
    · rfl

private lemma three_of_four_mem_of_card_inter {V : Type*} [DecidableEq V]
    {a₀ a₁ a₂ a₃ : V} (hcard : #({a₀, a₁, a₂, a₃} : Finset V) = 4)
    {S : Finset V} (hinter : 3 ≤ #(({a₀, a₁, a₂, a₃} : Finset V) ∩ S)) :
    (a₁ ∈ S ∧ a₂ ∈ S ∧ a₃ ∈ S) ∨ (a₀ ∈ S ∧ a₂ ∈ S ∧ a₃ ∈ S) ∨
    (a₀ ∈ S ∧ a₁ ∈ S ∧ a₃ ∈ S) ∨ (a₀ ∈ S ∧ a₁ ∈ S ∧ a₂ ∈ S) := by
  let Q : Finset V := {a₀, a₁, a₂, a₃}
  have hQ4 : #Q = 4 := hcard
  have h0_rest : a₀ ∉ ({a₁, a₂, a₃} : Finset V) := fun h ↦ by
    have hle : #Q ≤ 3 := by
      dsimp only [Q]; rw [insert_eq_of_mem h]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    omega
  have h1_rest : a₁ ∉ ({a₂, a₃} : Finset V) := fun h ↦ by
    have hle : #Q ≤ 3 := by
      dsimp only [Q]; rw [insert_eq_of_mem h]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    omega
  have h23 : a₂ ≠ a₃ := fun h ↦ by
    have hle : #Q ≤ 3 := by
      dsimp only [Q]; rw [h, pair_eq_singleton]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    omega
  simp only [mem_insert, mem_singleton, not_or] at h0_rest h1_rest
  have hsdiff_le : #(Q \ S) ≤ 1 := by
    have hsum := card_inter_add_card_sdiff Q S
    change #(Q ∩ S) + #(Q \ S) = #Q at hsum
    change 3 ≤ #(Q ∩ S) at hinter
    omega
  have mem_of_ne {x y : V} (hxQ : x ∈ Q) (hyD : y ∈ Q \ S) (hxy : x ≠ y) : x ∈ S := by
    by_contra hxS
    exact hxy (card_le_one.mp hsdiff_le x (mem_sdiff.mpr ⟨hxQ, hxS⟩) y hyD)
  by_cases ha0 : a₀ ∈ S
  · by_cases ha1 : a₁ ∈ S
    · by_cases ha2 : a₂ ∈ S
      · exact Or.inr (Or.inr (Or.inr ⟨ha0, ha1, ha2⟩))
      · have hd2 : a₂ ∈ Q \ S := mem_sdiff.mpr ⟨by simp [Q], ha2⟩
        exact Or.inr (Or.inr (Or.inl ⟨ha0, ha1, mem_of_ne (by simp [Q]) hd2 h23.symm⟩))
    · have hd1 : a₁ ∈ Q \ S := mem_sdiff.mpr ⟨by simp [Q], ha1⟩
      exact Or.inr (Or.inl ⟨ha0, mem_of_ne (by simp [Q]) hd1 (Ne.symm h1_rest.1),
        mem_of_ne (by simp [Q]) hd1 (Ne.symm h1_rest.2)⟩)
  · have hd0 : a₀ ∈ Q \ S := mem_sdiff.mpr ⟨by simp [Q], ha0⟩
    exact Or.inl ⟨mem_of_ne (by simp [Q]) hd0 (Ne.symm h0_rest.1),
      mem_of_ne (by simp [Q]) hd0 (Ne.symm h0_rest.2.1),
      mem_of_ne (by simp [Q]) hd0 (Ne.symm h0_rest.2.2)⟩

private def goodQuads {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (V' V'' : Fin 3 → Finset V) : Finset (V × V × V × V) :=
  (V' 0 ×ˢ V' 2 ×ˢ V'' 0 ×ˢ V'' 2).filter
    fun q ↦ IsSixThreeQuad H V' V'' q.1 q.2.1 q.2.2.1 q.2.2.2

private def auxHypergraph {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (V' V'' : Fin 3 → Finset V) : UniformHypergraph 3 V where
  edges := (goodQuads H V' V'').biUnion fun q ↦ (quadFinset q).powersetCard 3
  edge_card _ he := by
    rcases mem_biUnion.mp he with ⟨_, _, hpow⟩
    exact (mem_powersetCard.mp hpow).2

private def baseTetrahedra {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (V' V'' : Fin 3 → Finset V) : Finset (Finset V) :=
  (goodQuads H V' V'').image quadFinset

private lemma mem_goodQuads_quad {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {V' V'' : Fin 3 → Finset V} {q : V × V × V × V} (hq : q ∈ goodQuads H V' V'') :
    IsSixThreeQuad H V' V'' q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (mem_filter.mp hq).2

private lemma baseTetrahedra_subset {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j)) :
    baseTetrahedra H V' V'' ⊆ (auxHypergraph H V' V'').tetrahedraFinset := by
  intro T hT
  rcases mem_image.mp hT with ⟨q, hq, rfl⟩
  have hquad := isSixThreeQuad_iff.mp (mem_goodQuads_quad hq)
  refine mem_tetrahedraFinset_iff.mpr
    ⟨card_quadFinset_of_mem hV' hV'' hV'V'' hquad.1 hquad.2.1 hquad.2.2.1 hquad.2.2.2.1, ?_⟩
  intro e he
  exact mem_biUnion.mpr ⟨q, hq, he⟩

private lemma card_baseTetrahedra_eq {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j)) :
    #(baseTetrahedra H V' V'') = #(goodQuads H V' V'') := by
  refine card_image_of_injOn fun q₁ hq₁ q₂ hq₂ hEq ↦ ?_
  have hs₁ := isSixThreeQuad_iff.mp (mem_goodQuads_quad (mem_coe.mp hq₁))
  have hs₂ := isSixThreeQuad_iff.mp (mem_goodQuads_quad (mem_coe.mp hq₂))
  have ec (x : V) (hx : x ∈ quadFinset q₁) :=
    eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₂.1 hs₂.2.1 hs₂.2.2.1 hs₂.2.2.2.1 (hEq ▸ hx)
  have e0 : q₁.1 = q₂.1 := (ec q₁.1 (by simp [quadFinset])).1 hs₁.1
  have e1 : q₁.2.1 = q₂.2.1 := (ec q₁.2.1 (by simp [quadFinset])).2.1 hs₁.2.1
  have e2 : q₁.2.2.1 = q₂.2.2.1 := (ec q₁.2.2.1 (by simp [quadFinset])).2.2.1 hs₁.2.2.1
  have e3 : q₁.2.2.2 = q₂.2.2.2 := (ec q₁.2.2.2 (by simp [quadFinset])).2.2.2 hs₁.2.2.2.1
  exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))

private lemma card_goodQuads_le_pow_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {V' V'' : Fin 3 → Finset V}
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j)) :
    #(goodQuads H V' V'') ≤ Fintype.card V ^ 3 := by
  have hle : #(goodQuads H V' V'') ≤ #(univ : Finset (V × V × V)) := by
    refine card_le_card_of_injOn (fun q ↦ (q.1, q.2.1, q.2.2.1)) (fun _ _ ↦ mem_univ _) ?_
    intro q₁ hq₁ q₂ hq₂ hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨e0, e1, e2⟩
    have hs₁ := mem_goodQuads_quad (mem_coe.mp hq₁)
    have hs₂ := mem_goodQuads_quad (mem_coe.mp hq₂)
    have e3 : q₁.2.2.2 = q₂.2.2.2 :=
      hs₁.eq_fourth_of_eq hH hV'' hV'V'' (e0 ▸ e1 ▸ e2 ▸ hs₂)
    exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  calc #(goodQuads H V' V'')
      ≤ #(univ : Finset (V × V × V)) := hle
    _ = Fintype.card V ^ 3 := by
        rw [card_univ, Fintype.card_prod, Fintype.card_prod]
        ring

private lemma pairwiseDisjoint_baseTetrahedra {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j)) :
    ((baseTetrahedra H V' V'' : Set (Finset V))).PairwiseDisjoint (·.powersetCard 3) := by
  intro T₁ hT₁ T₂ hT₂ hne
  change Disjoint (T₁.powersetCard 3) (T₂.powersetCard 3)
  rw [disjoint_powersetCard_three_iff_card_inter_le_two]
  rcases mem_image.mp (mem_coe.mp hT₁) with ⟨q₁, hq₁, rfl⟩
  rcases mem_image.mp (mem_coe.mp hT₂) with ⟨q₂, hq₂, rfl⟩
  by_contra! hgt
  have hs₁ := mem_goodQuads_quad hq₁
  have hs₂ := mem_goodQuads_quad hq₂
  have h1 := isSixThreeQuad_iff.mp hs₁
  have h2 := isSixThreeQuad_iff.mp hs₂
  have hcard1 := card_quadFinset_of_mem hV' hV'' hV'V'' h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
  have ec (x : V) (hx : x ∈ quadFinset q₂) :=
    eq_coord_of_mem_quadFinset hV' hV'' hV'V'' h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 hx
  have hqeq : q₁ = q₂ := by
    rcases three_of_four_mem_of_card_inter hcard1 hgt with
      ⟨m1, m2, m3⟩ | ⟨m0, m2, m3⟩ | ⟨m0, m1, m3⟩ | ⟨m0, m1, m2⟩
    · have e1 : q₁.2.1 = q₂.2.1 := (ec _ m1).2.1 h1.2.1
      have e2 : q₁.2.2.1 = q₂.2.2.1 := (ec _ m2).2.2.1 h1.2.2.1
      have e3 : q₁.2.2.2 = q₂.2.2.2 := (ec _ m3).2.2.2 h1.2.2.2.1
      have e0 : q₁.1 = q₂.1 := hs₁.eq_first_of_eq hH hV'' hV'V'' (e1 ▸ e2 ▸ e3 ▸ hs₂)
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    · have e0 : q₁.1 = q₂.1 := (ec _ m0).1 h1.1
      have e2 : q₁.2.2.1 = q₂.2.2.1 := (ec _ m2).2.2.1 h1.2.2.1
      have e3 : q₁.2.2.2 = q₂.2.2.2 := (ec _ m3).2.2.2 h1.2.2.2.1
      have e1 : q₁.2.1 = q₂.2.1 := hs₁.eq_second_of_eq hH hV'' hV'V'' (e0 ▸ e2 ▸ e3 ▸ hs₂)
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    · have e0 : q₁.1 = q₂.1 := (ec _ m0).1 h1.1
      have e1 : q₁.2.1 = q₂.2.1 := (ec _ m1).2.1 h1.2.1
      have e3 : q₁.2.2.2 = q₂.2.2.2 := (ec _ m3).2.2.2 h1.2.2.2.1
      have e2 : q₁.2.2.1 = q₂.2.2.1 := hs₁.eq_third_of_eq hH hV'' hV'V'' (e0 ▸ e1 ▸ e3 ▸ hs₂)
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    · have e0 : q₁.1 = q₂.1 := (ec _ m0).1 h1.1
      have e1 : q₁.2.1 = q₂.2.1 := (ec _ m1).2.1 h1.2.1
      have e2 : q₁.2.2.1 = q₂.2.2.1 := (ec _ m2).2.2.1 h1.2.2.1
      have e3 : q₁.2.2.2 = q₂.2.2.2 := hs₁.eq_fourth_of_eq hH hV'' hV'V'' (e0 ▸ e1 ▸ e2 ▸ hs₂)
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  exact hne (congrArg quadFinset hqeq)

private lemma mem_tetrahedraFinset_auxHypergraph_coords {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {T : Finset V} (hT : T ∈ (auxHypergraph H V' V'').tetrahedraFinset) :
    ∃ w₁' ∈ V' 0, ∃ w₃' ∈ V' 2, ∃ w₁'' ∈ V'' 0, ∃ w₃'' ∈ V'' 2,
      T = {w₁', w₃', w₁'', w₃''} := by
  rcases mem_tetrahedraFinset_iff.mp hT with ⟨hT4, hTsub⟩
  let P : Fin 4 → Finset V := ![V' 0, V' 2, V'' 0, V'' 2]
  have hquadP : ∀ q ∈ goodQuads H V' V'', ∀ k : Fin 4, #(quadFinset q ∩ P k) ≤ 1 := by
    intro q hq k
    have hs := isSixThreeQuad_iff.mp (mem_goodQuads_quad hq)
    refine card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_inter.mp hx with ⟨hxq, hxk⟩
    rcases mem_inter.mp hy with ⟨hyq, hyk⟩
    have ecx := eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hxq
    have ecy := eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hyq
    fin_cases k
    · exact (ecx.1 hxk).trans (ecy.1 hyk).symm
    · exact (ecx.2.1 hxk).trans (ecy.2.1 hyk).symm
    · exact (ecx.2.2.1 hxk).trans (ecy.2.2.1 hyk).symm
    · exact (ecx.2.2.2 hxk).trans (ecy.2.2.2 hyk).symm
  have hTP_le : ∀ k : Fin 4, #(T ∩ P k) ≤ 1 := by
    intro k
    by_contra! hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    have hxyT : {x, y} ⊆ T :=
      insert_subset (mem_inter.mp hx).1 (singleton_subset_iff.mpr (mem_inter.mp hy).1)
    have hsdiff_pos : 0 < #(T \ {x, y}) := by
      rw [card_sdiff_of_subset hxyT, hT4, card_pair hxy]; omega
    obtain ⟨z, hz⟩ := card_pos.mp hsdiff_pos
    rcases mem_sdiff.mp hz with ⟨hzT, hznot⟩
    simp only [mem_insert, mem_singleton, not_or] at hznot
    have he_mem : ({z, x, y} : Finset V) ∈ T.powersetCard 3 :=
      mem_powersetCard.mpr ⟨insert_subset hzT hxyT, by
        rw [card_insert_of_notMem, card_pair hxy]; simp [hznot.1, hznot.2]⟩
    rcases mem_biUnion.mp (hTsub he_mem) with ⟨q, hq, hqpow⟩
    have hesub : ({z, x, y} : Finset V) ⊆ quadFinset q := (mem_powersetCard.mp hqpow).1
    have h2 : 2 ≤ #(quadFinset q ∩ P k) := by
      have hsub2 : ({x, y} : Finset V) ⊆ quadFinset q ∩ P k :=
        insert_subset (mem_inter.mpr ⟨hesub (by simp), (mem_inter.mp hx).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hesub (by simp), (mem_inter.mp hy).2⟩))
      exact (card_pair hxy).symm.trans_le (card_le_card hsub2)
    have h1 := hquadP q hq k
    omega
  have hT_cov : T ⊆ P 0 ∪ P 1 ∪ P 2 ∪ P 3 := by
    intro x hx
    have herase : 2 ≤ #(T.erase x) := by rw [card_erase_of_mem hx, hT4]; omega
    obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq herase
    have hxnotS₂ : x ∉ S₂ := fun h ↦ notMem_erase x T (hS₂sub h)
    have he : insert x S₂ ∈ T.powersetCard 3 :=
      mem_powersetCard.mpr ⟨insert_subset hx (hS₂sub.trans (erase_subset x T)), by
        rw [card_insert_of_notMem hxnotS₂, hS₂card]⟩
    rcases mem_biUnion.mp (hTsub he) with ⟨q, hq, hqpow⟩
    have hs := isSixThreeQuad_iff.mp (mem_goodQuads_quad hq)
    have hxq : x ∈ quadFinset q := (mem_powersetCard.mp hqpow).1 (mem_insert_self x S₂)
    dsimp only [quadFinset] at hxq
    simp only [mem_insert, mem_singleton] at hxq
    rcases hxq with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hs.1))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hs.2.1))
    · exact mem_union_left _ (mem_union_right _ hs.2.2.1)
    · exact mem_union_right _ hs.2.2.2.1
  have hT_union : T = (T ∩ P 0) ∪ (T ∩ P 1) ∪ (T ∩ P 2) ∪ (T ∩ P 3) := by
    ext x
    simp only [mem_union, mem_inter]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩ <;>
      exact hx⟩
    have hc := hT_cov hx
    simp only [mem_union] at hc
    rcases hc with ((h0 | h1) | h2) | h3
    · exact Or.inl (Or.inl (Or.inl ⟨hx, h0⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hx, h1⟩))
    · exact Or.inl (Or.inr ⟨hx, h2⟩)
    · exact Or.inr ⟨hx, h3⟩
  have hsum_ge : 4 ≤ #(T ∩ P 0) + #(T ∩ P 1) + #(T ∩ P 2) + #(T ∩ P 3) := by
    calc 4 = #T := hT4.symm
      _ = #((T ∩ P 0) ∪ (T ∩ P 1) ∪ (T ∩ P 2) ∪ (T ∩ P 3)) := congrArg card hT_union
      _ ≤ #((T ∩ P 0) ∪ (T ∩ P 1) ∪ (T ∩ P 2)) + #(T ∩ P 3) := card_union_le _ _
      _ ≤ #((T ∩ P 0) ∪ (T ∩ P 1)) + #(T ∩ P 2) + #(T ∩ P 3) :=
          Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ #(T ∩ P 0) + #(T ∩ P 1) + #(T ∩ P 2) + #(T ∩ P 3) :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
  have hc0 : #(T ∩ P 0) = 1 := by have := hTP_le 0; have := hTP_le 1; have := hTP_le 2
                                  have := hTP_le 3; omega
  have hc1 : #(T ∩ P 1) = 1 := by have := hTP_le 0; have := hTP_le 1; have := hTP_le 2
                                  have := hTP_le 3; omega
  have hc2 : #(T ∩ P 2) = 1 := by have := hTP_le 0; have := hTP_le 1; have := hTP_le 2
                                  have := hTP_le 3; omega
  have hc3 : #(T ∩ P 3) = 1 := by have := hTP_le 0; have := hTP_le 1; have := hTP_le 2
                                  have := hTP_le 3; omega
  obtain ⟨w₁', hw₁'⟩ := card_eq_one.mp hc0
  obtain ⟨w₃', hw₃'⟩ := card_eq_one.mp hc1
  obtain ⟨w₁'', hw₁''⟩ := card_eq_one.mp hc2
  obtain ⟨w₃'', hw₃''⟩ := card_eq_one.mp hc3
  have m0 : w₁' ∈ T ∩ V' 0 := hw₁' ▸ mem_singleton_self w₁'
  have m1 : w₃' ∈ T ∩ V' 2 := hw₃' ▸ mem_singleton_self w₃'
  have m2 : w₁'' ∈ T ∩ V'' 0 := hw₁'' ▸ mem_singleton_self w₁''
  have m3 : w₃'' ∈ T ∩ V'' 2 := hw₃'' ▸ mem_singleton_self w₃''
  refine ⟨w₁', (mem_inter.mp m0).2, w₃', (mem_inter.mp m1).2,
    w₁'', (mem_inter.mp m2).2, w₃'', (mem_inter.mp m3).2, ?_⟩
  rw [hT_union, hw₁', hw₃', hw₁'', hw₃'']
  ext x; simp only [mem_union, mem_insert, mem_singleton, or_assoc]

end AuxHypergraph

/-! ### 2. Extracting `secondUnavoidable` or `secondUnavoidableMerged` from Non-Base Cliques -/

section Extraction

private def sixPart {V : Type*} (V' V'' : Fin 3 → Finset V) : Fin 6 → Finset V
  | 0 => V' 0
  | 1 => V' 1
  | 2 => V' 2
  | 3 => V'' 0
  | 4 => V'' 1
  | 5 => V'' 2

private lemma disjoint_sixPart {V : Type*} {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {a b : Fin 6} (hab : a ≠ b) : Disjoint (sixPart V' V'' a) (sixPart V' V'' b) := by
  fin_cases a <;> fin_cases b <;> dsimp only [sixPart]
  all_goals first
    | exact absurd rfl hab
    | exact hV' _ _ (by decide)
    | exact hV'' _ _ (by decide)
    | exact hV'V'' _ _
    | exact (hV'V'' _ _).symm

private lemma eq_first_of_edges_disjoint {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hH : H.IsLinear) {A X B : Finset V}
    (hXB : Disjoint X B) (hAX : Disjoint A X) (hAB : Disjoint A B)
    {a₁ a₂ x b : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hx : x ∈ X) (hb : b ∈ B)
    (he₁ : {a₁, x, b} ∈ H.edges) (he₂ : {a₂, x, b} ∈ H.edges) : a₁ = a₂ := by
  have hxb : x ≠ b := ne_of_mem_disjoint hXB hx hb
  have heq : ({a₁, x, b} : Finset V) = {a₂, x, b} :=
    hH.eq_of_pair_subset he₁ he₂ hxb (by simp) (by simp) (by simp) (by simp)
  have hmem : a₁ ∈ ({a₂, x, b} : Finset V) := heq ▸ (by simp)
  have hax : a₁ ≠ x := ne_of_mem_disjoint hAX ha₁ hx
  have hab : a₁ ≠ b := ne_of_mem_disjoint hAB ha₁ hb
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · rfl
  · exact absurd rfl hax
  · exact absurd rfl hab

private lemma card_triple_of_disjoint {V : Type*} [DecidableEq V] {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    #({a, b, c} : Finset V) = 3 := by
  rw [card_insert_of_notMem, card_pair (ne_of_mem_disjoint hBC hb hc)]
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨ne_of_mem_disjoint hAB ha hb, ne_of_mem_disjoint hAC ha hc⟩

private lemma injective_of_sixPart {V : Type*} {k : ℕ} {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    (c : Fin k → Fin 6) (f : Fin k → V)
    (hmem : ∀ i, f i ∈ sixPart V' V'' (c i))
    (hsame : ∀ i j, c i = c j → f i = f j → i = j) :
    Function.Injective f := by
  intro i j hij
  by_cases hc : c i = c j
  · exact hsame i j hc hij
  · exact absurd (hij ▸ hmem i)
      (Finset.disjoint_left.mp (disjoint_sixPart hV' hV'' hV'V'' (Ne.symm hc)) (hmem j))

private def partIndex12 : Fin 12 → Fin 6 :=
  ![0, 5, 2, 3, 3, 5, 2, 0, 4, 4, 1, 1]

private def partIndex13 : Fin 13 → Fin 6 :=
  ![0, 5, 2, 3, 3, 5, 2, 0, 4, 4, 1, 1, 1]

private lemma injective_twelve_of_parts {V : Type*} {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {w₁' v₃'' w₃' w₁'' v₁'' w₃'' v₃' v₁' mR mL u₄ u₁ : V}
    (hw₁' : w₁' ∈ V' 0) (hv₃'' : v₃'' ∈ V'' 2) (hw₃' : w₃' ∈ V' 2)
    (hw₁'' : w₁'' ∈ V'' 0) (hv₁'' : v₁'' ∈ V'' 0) (hw₃'' : w₃'' ∈ V'' 2)
    (hv₃' : v₃' ∈ V' 2) (hv₁' : v₁' ∈ V' 0) (hmR : mR ∈ V'' 1)
    (hmL : mL ∈ V'' 1) (hu₄ : u₄ ∈ V' 1) (hu₁ : u₁ ∈ V' 1)
    (hne0 : v₁' ≠ w₁') (hne2 : v₃' ≠ w₃') (hne3 : v₁'' ≠ w₁'')
    (hne5 : v₃'' ≠ w₃'') (hneM : mR ≠ mL) (hneU : u₄ ≠ u₁) :
    Function.Injective ![w₁', v₃'', w₃', w₁'', v₁'', w₃'', v₃', v₁', mR, mL, u₄, u₁] := by
  refine injective_of_sixPart hV' hV'' hV'V'' partIndex12
    ![w₁', v₃'', w₃', w₁'', v₁'', w₃'', v₃', v₁', mR, mL, u₄, u₁]
    (fun i ↦ by fin_cases i <;> exact (by assumption)) fun i j hc hij ↦ ?_
  fin_cases i <;> fin_cases j <;>
    dsimp only [partIndex12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc hij
  all_goals first
    | rfl | contradiction
    | exact absurd hij hne0.symm | exact absurd hij hne2.symm
    | exact absurd hij hne3.symm | exact absurd hij hne5.symm
    | exact absurd hij hneM.symm | exact absurd hij hneU.symm

private lemma injective_thirteen_of_parts {V : Type*} {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {w₁' v₃'' w₃' w₁'' v₁'' w₃'' v₃' v₁' mR mL u₄ u₁ u₃ : V}
    (hw₁' : w₁' ∈ V' 0) (hv₃'' : v₃'' ∈ V'' 2) (hw₃' : w₃' ∈ V' 2)
    (hw₁'' : w₁'' ∈ V'' 0) (hv₁'' : v₁'' ∈ V'' 0) (hw₃'' : w₃'' ∈ V'' 2)
    (hv₃' : v₃' ∈ V' 2) (hv₁' : v₁' ∈ V' 0) (hmR : mR ∈ V'' 1)
    (hmL : mL ∈ V'' 1) (hu₄ : u₄ ∈ V' 1) (hu₁ : u₁ ∈ V' 1) (hu₃ : u₃ ∈ V' 1)
    (hne0 : v₁' ≠ w₁') (hne2 : v₃' ≠ w₃') (hne3 : v₁'' ≠ w₁'')
    (hne5 : v₃'' ≠ w₃'') (hneM : mR ≠ mL)
    (hneU41 : u₄ ≠ u₁) (hneU31 : u₃ ≠ u₁) (hneU34 : u₃ ≠ u₄) :
    Function.Injective ![w₁', v₃'', w₃', w₁'', v₁'', w₃'', v₃', v₁', mR, mL, u₄, u₁, u₃] := by
  refine injective_of_sixPart hV' hV'' hV'V'' partIndex13
    ![w₁', v₃'', w₃', w₁'', v₁'', w₃'', v₃', v₁', mR, mL, u₄, u₁, u₃]
    (fun i ↦ by fin_cases i <;> exact (by assumption)) fun i j hc hij ↦ ?_
  fin_cases i <;> fin_cases j <;>
    dsimp only [partIndex13, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc hij
  all_goals first
    | rfl | contradiction
    | exact absurd hij hne0.symm | exact absurd hij hne2.symm
    | exact absurd hij hne3.symm | exact absurd hij hne5.symm
    | exact absurd hij hneM.symm | exact absurd hij hneU41.symm
    | exact absurd hij hneU31.symm | exact absurd hij hneU34.symm

private lemma exists_embed_of_mem_sdiff_tetrahedra {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsLinear) {V' V'' : Fin 3 → Finset V}
    (hV' : ∀ i j, i ≠ j → Disjoint (V' i) (V' j))
    (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
    (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))
    {T : Finset V}
    (hT : T ∈ (auxHypergraph H V' V'').tetrahedraFinset \ baseTetrahedra H V' V'') :
    (∃ f : Fin 13 → V, secondUnavoidable.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5}) ∨
    (∃ f : Fin 12 → V, secondUnavoidableMerged.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5}) := by
  rcases mem_sdiff.mp hT with ⟨hTtet, hTnot⟩
  rcases mem_tetrahedraFinset_auxHypergraph_coords hV' hV'' hV'V'' hTtet with
    ⟨w₁', hw₁', w₃', hw₃', w₁'', hw₁'', w₃'', hw₃'', rfl⟩
  have hTsub := (mem_tetrahedraFinset_iff.mp hTtet).2
  have hnot_quad : ¬ IsSixThreeQuad H V' V'' w₁' w₃' w₁'' w₃'' := fun hq ↦
    hTnot (mem_image.mpr ⟨(w₁', w₃', w₁'', w₃''),
      mem_filter.mpr ⟨mem_product.mpr ⟨hw₁', mem_product.mpr ⟨hw₃',
        mem_product.mpr ⟨hw₁'', hw₃''⟩⟩⟩, hq⟩, rfl⟩)
  have get_face {e : Finset V} (hesub : e ⊆ {w₁', w₃', w₁'', w₃''}) (he3 : #e = 3) :
      ∃ q ∈ goodQuads H V' V'', e ⊆ quadFinset q := by
    rcases mem_biUnion.mp (hTsub (mem_powersetCard.mpr ⟨hesub, he3⟩)) with ⟨q, hq, hpow⟩
    exact ⟨q, hq, (mem_powersetCard.mp hpow).1⟩
  obtain ⟨q₁, hq₁_mem, hsub₁⟩ := get_face (e := {w₃', w₁'', w₃''})
    (subset_insert w₁' _)
    (card_triple_of_disjoint (hV'V'' 2 0) (hV'V'' 2 2) (hV'' 0 2 (by decide)) hw₃' hw₁'' hw₃'')
  obtain ⟨q₂, hq₂_mem, hsub₂⟩ := get_face (e := {w₁', w₁'', w₃''})
    (insert_subset_insert w₁' (subset_insert w₃' _))
    (card_triple_of_disjoint (hV'V'' 0 0) (hV'V'' 0 2) (hV'' 0 2 (by decide)) hw₁' hw₁'' hw₃'')
  obtain ⟨q₃, hq₃_mem, hsub₃⟩ := get_face (e := {w₁', w₃', w₃''})
    (insert_subset_insert w₁' (insert_subset_insert w₃' (subset_insert w₁'' _)))
    (card_triple_of_disjoint (hV' 0 2 (by decide)) (hV'V'' 0 2) (hV'V'' 2 2) hw₁' hw₃' hw₃'')
  obtain ⟨q₄, hq₄_mem, hsub₄⟩ := get_face (e := {w₁', w₃', w₁''})
    (insert_subset (mem_insert_self _ _)
      (insert_subset (by simp) (singleton_subset_iff.mpr (by simp))))
    (card_triple_of_disjoint (hV' 0 2 (by decide)) (hV'V'' 0 0) (hV'V'' 2 0) hw₁' hw₃' hw₁'')
  have hs₁ := isSixThreeQuad_iff.mp (mem_goodQuads_quad hq₁_mem)
  have hs₂ := isSixThreeQuad_iff.mp (mem_goodQuads_quad hq₂_mem)
  have hs₃ := isSixThreeQuad_iff.mp (mem_goodQuads_quad hq₃_mem)
  have hs₄ := isSixThreeQuad_iff.mp (mem_goodQuads_quad hq₄_mem)
  let v₁' : V := q₁.1
  let v₃' : V := q₂.2.1
  let v₁'' : V := q₃.2.2.1
  let v₃'' : V := q₄.2.2.2
  have hq₁ : IsSixThreeQuad H V' V'' v₁' w₃' w₁'' w₃'' := by
    have c1 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₁.1 hs₁.2.1 hs₁.2.2.1 hs₁.2.2.2.1
      (hsub₁ (by simp))).2.1 hw₃'
    have c2 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₁.1 hs₁.2.1 hs₁.2.2.1 hs₁.2.2.2.1
      (hsub₁ (by simp))).2.2.1 hw₁''
    have c3 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₁.1 hs₁.2.1 hs₁.2.2.1 hs₁.2.2.2.1
      (hsub₁ (by simp))).2.2.2 hw₃''
    simpa only [v₁', ← c1, ← c2, ← c3] using mem_goodQuads_quad hq₁_mem
  have hq₂ : IsSixThreeQuad H V' V'' w₁' v₃' w₁'' w₃'' := by
    have c0 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₂.1 hs₂.2.1 hs₂.2.2.1 hs₂.2.2.2.1
      (hsub₂ (by simp))).1 hw₁'
    have c2 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₂.1 hs₂.2.1 hs₂.2.2.1 hs₂.2.2.2.1
      (hsub₂ (by simp))).2.2.1 hw₁''
    have c3 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₂.1 hs₂.2.1 hs₂.2.2.1 hs₂.2.2.2.1
      (hsub₂ (by simp))).2.2.2 hw₃''
    simpa only [v₃', ← c0, ← c2, ← c3] using mem_goodQuads_quad hq₂_mem
  have hq₃ : IsSixThreeQuad H V' V'' w₁' w₃' v₁'' w₃'' := by
    have c0 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₃.1 hs₃.2.1 hs₃.2.2.1 hs₃.2.2.2.1
      (hsub₃ (by simp))).1 hw₁'
    have c1 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₃.1 hs₃.2.1 hs₃.2.2.1 hs₃.2.2.2.1
      (hsub₃ (by simp))).2.1 hw₃'
    have c3 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₃.1 hs₃.2.1 hs₃.2.2.1 hs₃.2.2.2.1
      (hsub₃ (by simp))).2.2.2 hw₃''
    simpa only [v₁'', ← c0, ← c1, ← c3] using mem_goodQuads_quad hq₃_mem
  have hq₄ : IsSixThreeQuad H V' V'' w₁' w₃' w₁'' v₃'' := by
    have c0 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₄.1 hs₄.2.1 hs₄.2.2.1 hs₄.2.2.2.1
      (hsub₄ (by simp))).1 hw₁'
    have c1 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₄.1 hs₄.2.1 hs₄.2.2.1 hs₄.2.2.2.1
      (hsub₄ (by simp))).2.1 hw₃'
    have c2 := (eq_coord_of_mem_quadFinset hV' hV'' hV'V'' hs₄.1 hs₄.2.1 hs₄.2.2.1 hs₄.2.2.2.1
      (hsub₄ (by simp))).2.2.1 hw₁''
    simpa only [v₃'', ← c0, ← c1, ← c2] using mem_goodQuads_quad hq₄_mem
  have hv₁'_ne : v₁' ≠ w₁' := fun h ↦ hnot_quad (h ▸ hq₁)
  have hv₃'_ne : v₃' ≠ w₃' := fun h ↦ hnot_quad (h ▸ hq₂)
  have hv₁''_ne : v₁'' ≠ w₁'' := fun h ↦ hnot_quad (h ▸ hq₃)
  have hv₃''_ne : v₃'' ≠ w₃'' := fun h ↦ hnot_quad (h ▸ hq₄)
  have hmR_eq : hq₁.w₂ = hq₄.w₂ := hq₁.w₂_eq_of_eq_second_third hH hV'' hV'V'' hq₄
  have hmL_eq : hq₂.w₂ = hq₃.w₂ := hq₂.w₂_eq_of_eq_first_fourth hH hV'' hV'V'' hq₃
  have hm_ne : hq₁.w₂ ≠ hq₂.w₂ := fun hEq ↦ hv₁'_ne <|
    eq_first_of_edges_disjoint hH (hV'' 1 2 (by decide)) (hV'V'' 0 1) (hV'V'' 0 2)
      hs₁.1 hw₁' hq₁.w₂_mem hw₃'' hq₁.edge₁_mem (hEq ▸ hq₂.edge₁_mem)
  have hu_ne₄ : hq₄.u₂ ≠ hq₁.u₂ := fun hEq ↦ hv₃''_ne <|
    eq_first_of_edges_disjoint hH (hV'V'' 1 0) (hV'V'' 1 2).symm (hV'' 2 0 (by decide))
      hs₄.2.2.2.1 hw₃'' hq₁.u₂_mem hw₁''
      (by rw [triple_comm13, ← hEq]; exact hq₄.edge₃_mem)
      (by rw [triple_comm13]; exact hq₁.edge₃_mem)
  have hu_ne₃ : hq₃.u₂ ≠ hq₁.u₂ := fun hEq ↦ hv₁''_ne <|
    eq_first_of_edges_disjoint hH (hV'V'' 1 2) (hV'V'' 1 0).symm (hV'' 0 2 (by decide))
      hs₃.2.2.1 hw₁'' hq₁.u₂_mem hw₃'' (hEq ▸ hq₃.edge₃_mem) hq₁.edge₃_mem
  by_cases hmerge : hq₃.u₂ = hq₄.u₂
  · let f₁₂ : Fin 12 → V :=
      ![w₁', v₃'', w₃', w₁'', v₁'', w₃'', v₃', v₁', hq₁.w₂, hq₂.w₂, hq₄.u₂, hq₁.u₂]
    have hf₁₂_inj : Function.Injective f₁₂ :=
      injective_twelve_of_parts hV' hV'' hV'V'' hw₁' hs₄.2.2.2.1 hw₃' hw₁'' hs₃.2.2.1 hw₃''
        hs₂.2.1 hs₁.1 hq₁.w₂_mem hq₂.w₂_mem hq₄.u₂_mem hq₁.u₂_mem
        hv₁'_ne hv₃'_ne hv₁''_ne hv₃''_ne hm_ne hu_ne₄
    refine Or.inr ⟨f₁₂, isEmbed_secondUnavoidableMerged_of hf₁₂_inj
      hq₁.edge₁_mem
      (by dsimp only [f₁₂]; rw [hmR_eq]; exact hq₄.edge₁_mem)
      (by dsimp only [f₁₂]; rw [triple_comm13]; exact hq₁.edge₂_mem)
      hq₂.edge₁_mem
      (by dsimp only [f₁₂]; rw [triple_comm13, hmL_eq]; exact hq₃.edge₂_mem)
      hq₂.edge₂_mem hq₄.edge₃_mem hq₁.edge₃_mem
      (by dsimp only [f₁₂]; rw [← hmerge]; exact hq₃.edge₃_mem), rfl⟩
  · let f₁₃ : Fin 13 → V :=
      ![w₁', v₃'', w₃', w₁'', v₁'', w₃'', v₃', v₁', hq₁.w₂, hq₂.w₂, hq₄.u₂, hq₁.u₂, hq₃.u₂]
    have hf₁₃_inj : Function.Injective f₁₃ :=
      injective_thirteen_of_parts hV' hV'' hV'V'' hw₁' hs₄.2.2.2.1 hw₃' hw₁'' hs₃.2.2.1 hw₃''
        hs₂.2.1 hs₁.1 hq₁.w₂_mem hq₂.w₂_mem hq₄.u₂_mem hq₁.u₂_mem hq₃.u₂_mem
        hv₁'_ne hv₃'_ne hv₁''_ne hv₃''_ne hm_ne hu_ne₄ hu_ne₃ hmerge
    refine Or.inl ⟨f₁₃, isEmbed_secondUnavoidable_of hf₁₃_inj
      hq₁.edge₁_mem
      (by dsimp only [f₁₃]; rw [hmR_eq]; exact hq₄.edge₁_mem)
      (by dsimp only [f₁₃]; rw [triple_comm13]; exact hq₁.edge₂_mem)
      hq₂.edge₁_mem
      (by dsimp only [f₁₃]; rw [triple_comm13, hmL_eq]; exact hq₃.edge₂_mem)
      hq₂.edge₂_mem hq₄.edge₃_mem hq₁.edge₃_mem hq₃.edge₃_mem, rfl⟩

end Extraction

/-! ### 3. Main Theorems of the Second Proof -/

section MainTheorems

/-- **Quantitative Second Unavoidable Hypergraph Theorem (`K_4^{(3)}` Supersaturation)**:
for every `c > 0`, there exist `c₄ > 0` and `N₀ : ℕ` such that every linear `3`-uniform hypergraph
`H` on a finite vertex type `V` with `N₀ ≤ |V|` and `c * |V| ^ 2 ≤ #H.edges` has at least
`c₄ * |V| ^ 4` distinct `4`-element vertex subsets `{f 0, f 2, f 3, f 5}` supporting an embedding
of `secondUnavoidable` or `secondUnavoidableMerged`. -/
theorem exists_many_secondUnavoidable_or_merged_of_dense.{u} {c : ℝ} (hc : 0 < c) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      c₄ * (Fintype.card V : ℝ) ^ 4 ≤
        (#((Finset.univ : Finset V).powersetCard 4 |>.filter fun T ↦
          (∃ f : Fin 13 → V, secondUnavoidable.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5}) ∨
          (∃ f : Fin 12 → V,
            secondUnavoidableMerged.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5})) : ℝ) := by
  obtain ⟨δ₁, hδ₁, N_part, hN_part30, hpart⟩ := exists_sixPart_many_isSixThreeQuad_of_dense.{u} hc
  obtain ⟨δ₄, hδ₄, hsup4⟩ :=
    exists_tetrahedron3_supersaturation_of_edgeDisjoint.{u} (c := δ₁ / 343) (by positivity)
  refine ⟨δ₄ / 2, by positivity, max N_part (⌈(2 : ℝ) / δ₄⌉₊ + 1), ?_⟩
  intro V _ _ hN H hH hdens
  have hN_part : N_part ≤ Fintype.card V := (le_max_left _ _).trans hN
  have hN_ceil : ⌈(2 : ℝ) / δ₄⌉₊ + 1 ≤ Fintype.card V := (le_max_right _ _).trans hN
  have hN30 : 30 ≤ Fintype.card V := hN_part30.trans hN_part
  obtain ⟨V', V'', _, _, hV'disj, hV''disj, hV'V''disj, hgood_s⟩ := hpart hN_part H hH hdens
  let s : ℕ := Fintype.card V / 6
  have hN_le_7s : Fintype.card V ≤ 7 * s := by dsimp only [s]; omega
  have hN3_le : (Fintype.card V : ℝ) ^ 3 ≤ 343 * (s : ℝ) ^ 3 := by
    have hR : (Fintype.card V : ℝ) ≤ 7 * (s : ℝ) := by exact_mod_cast hN_le_7s
    calc (Fintype.card V : ℝ) ^ 3
        ≤ (7 * (s : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR 3
      _ = 343 * (s : ℝ) ^ 3 := by ring
  have h𝒯_sub : baseTetrahedra H V' V'' ⊆ (auxHypergraph H V' V'').tetrahedraFinset :=
    baseTetrahedra_subset hV'disj hV''disj hV'V''disj
  have h𝒯_card : #(baseTetrahedra H V' V'') = #(goodQuads H V' V'') :=
    card_baseTetrahedra_eq hV'disj hV''disj hV'V''disj
  have h𝒯_ge : (δ₁ / 343) * (Fintype.card V : ℝ) ^ 3 ≤ (#(baseTetrahedra H V' V'') : ℝ) := by
    rw [h𝒯_card]
    calc (δ₁ / 343) * (Fintype.card V : ℝ) ^ 3
        ≤ (δ₁ / 343) * (343 * (s : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hN3_le (by positivity)
      _ = δ₁ * (s : ℝ) ^ 3 := by ring
      _ ≤ (#(goodQuads H V' V'') : ℝ) := hgood_s
  have htet_ge : δ₄ * (Fintype.card V : ℝ) ^ 4 ≤ (#(auxHypergraph H V' V'').tetrahedraFinset : ℝ) :=
    hsup4 (auxHypergraph H V' V'') (baseTetrahedra H V' V'') h𝒯_sub
      (pairwiseDisjoint_baseTetrahedra hH hV'disj hV''disj hV'V''disj) h𝒯_ge
  have h𝒯_le : (#(baseTetrahedra H V' V'') : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
    rw [h𝒯_card]
    exact_mod_cast card_goodQuads_le_pow_three hH hV''disj hV'V''disj
  have h2_le_δn : (2 : ℝ) ≤ δ₄ * (Fintype.card V : ℝ) := by
    have hc1 : (2 : ℝ) / δ₄ ≤ (⌈(2 : ℝ) / δ₄⌉₊ : ℝ) := Nat.le_ceil _
    have hc2 : (⌈(2 : ℝ) / δ₄⌉₊ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hN_ceil
    exact ((div_le_iff₀ hδ₄).mp (hc1.trans hc2)).trans_eq (mul_comm _ _)
  have h𝒯_half : (#(baseTetrahedra H V' V'') : ℝ) ≤ (δ₄ / 2) * (Fintype.card V : ℝ) ^ 4 := by
    calc (#(baseTetrahedra H V' V'') : ℝ)
        ≤ (Fintype.card V : ℝ) ^ 3 := h𝒯_le
      _ = ((2 : ℝ) / 2) * (Fintype.card V : ℝ) ^ 3 := by ring
      _ ≤ ((δ₄ * (Fintype.card V : ℝ)) / 2) * (Fintype.card V : ℝ) ^ 3 := by gcongr
      _ = (δ₄ / 2) * (Fintype.card V : ℝ) ^ 4 := by ring
  have hsdiff_add : (#((auxHypergraph H V' V'').tetrahedraFinset \ baseTetrahedra H V' V'') : ℝ) +
      (#(baseTetrahedra H V' V'') : ℝ) = (#(auxHypergraph H V' V'').tetrahedraFinset : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card h𝒯_sub
  have hsdiff_ge : (δ₄ / 2) * (Fintype.card V : ℝ) ^ 4 ≤
      (#((auxHypergraph H V' V'').tetrahedraFinset \ baseTetrahedra H V' V'') : ℝ) := by
    linarith
  have hsub_target : (auxHypergraph H V' V'').tetrahedraFinset \ baseTetrahedra H V' V'' ⊆
      ((Finset.univ : Finset V).powersetCard 4 |>.filter fun T ↦
        (∃ f : Fin 13 → V, secondUnavoidable.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5}) ∨
        (∃ f : Fin 12 → V,
          secondUnavoidableMerged.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5})) := by
    intro T hT
    have hT4 : #T = 4 := (mem_tetrahedraFinset_iff.mp (mem_sdiff.mp hT).1).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT4⟩,
      exists_embed_of_mem_sdiff_tetrahedra hH hV'disj hV''disj hV'V''disj hT⟩
  exact hsdiff_ge.trans (by exact_mod_cast card_le_card hsub_target)

/-- **Second Unavoidable Hypergraph Theorem**: for every `c > 0`, there exists `N₀ : ℕ` such that
every linear `3`-uniform hypergraph `H` on a finite vertex type `V` with `N₀ ≤ |V|` and
`c * |V| ^ 2 ≤ #H.edges` embeds `secondUnavoidable` or `secondUnavoidableMerged`. -/
theorem exists_secondUnavoidable_or_merged_of_dense.{u} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      secondUnavoidable.Embeds H ∨ secondUnavoidableMerged.Embeds H := by
  obtain ⟨c₄, hc₄, N₀, hmany⟩ := exists_many_secondUnavoidable_or_merged_of_dense.{u} hc
  refine ⟨max N₀ 1, fun {V} _ _ hN H hH hdens ↦ ?_⟩
  have hbound := hmany ((le_max_left N₀ 1).trans hN) H hH hdens
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (le_max_right N₀ 1).trans hN
  have hcard_pos : 0 < #((Finset.univ : Finset V).powersetCard 4 |>.filter fun T ↦
      (∃ f : Fin 13 → V, secondUnavoidable.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5}) ∨
      (∃ f : Fin 12 → V,
        secondUnavoidableMerged.IsEmbed H f ∧ T = {f 0, f 2, f 3, f 5})) :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hbound)
  obtain ⟨_, hmem⟩ := card_pos.mp hcard_pos
  rcases (mem_filter.mp hmem).2 with ⟨_, hf, _⟩ | ⟨_, hf, _⟩
  · exact Or.inl hf.embeds
  · exact Or.inr hf.embeds

/-- **Second Seven-Edge Configuration Theorem**: for every `c > 0`, there exists `N₀ : ℕ` such that
every linear `3`-uniform hypergraph `H` on a finite vertex type `V` with `N₀ ≤ |V|` and
`c * |V| ^ 2 ≤ #H.edges` embeds `secondSevenEdge` or `secondSevenEdgeMerged`. -/
theorem exists_secondSevenEdge_or_merged_of_dense.{u} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      secondSevenEdge.Embeds H ∨ secondSevenEdgeMerged.Embeds H := by
  obtain ⟨N₀, hN₀⟩ := exists_secondUnavoidable_or_merged_of_dense.{u} hc
  refine ⟨N₀, fun hN H hH hdens ↦ ?_⟩
  rcases hN₀ hN H hH hdens with h1 | h2
  · exact Or.inl (embeds_trans secondSevenEdge_embeds_secondUnavoidable h1)
  · exact Or.inr (embeds_trans secondSevenEdgeMerged_embeds_secondUnavoidableMerged h2)

/-- **Second Proof of the Dense Wicket Theorem**: for every `c > 0`, there exists `N₀ : ℕ` such
that every linear `3`-uniform hypergraph `H` on a finite vertex type `V` with `N₀ ≤ |V|` and
`c * |V| ^ 2 ≤ #H.edges` embeds `wicket`. -/
theorem exists_wicket_of_dense_second.{u} {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      wicket.Embeds H := by
  obtain ⟨N₀, hN₀⟩ := exists_secondSevenEdge_or_merged_of_dense.{u} hc
  refine ⟨N₀, fun hN H hH hdens ↦ ?_⟩
  rcases hN₀ hN H hH hdens with h1 | h2
  · exact embeds_trans wicket_embeds_secondSevenEdge h1
  · exact embeds_trans wicket_embeds_secondSevenEdgeMerged h2

/-- **Second Proof of `ex_L(n, W) = o(n^2)`**: the quadratic-normalized linear Turán number
`(linearExtremalNumber wicket n : ℝ) / (n : ℝ) ^ 2` tends to `0` as `n → ∞`. -/
theorem tendsto_linearExtremalNumber_wicket_div_sq_second :
    Filter.Tendsto (fun n : ℕ ↦ (linearExtremalNumber wicket n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_wicket_of_dense_second.{0} (half_pos hε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnot_empty : ¬ wicket.Embeds (empty 3 (Fin n)) := by
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have he0 : ({0, 1, 2} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
    have himg := (isEmbed_iff.mp hf).2.image_mem he0
    rw [edges_empty] at himg
    exact Finset.notMem_empty _ himg
  obtain ⟨H, hHlin, hHfree, hHcard⟩ :=
    exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty
  have hlt : (linearExtremalNumber wicket n : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by
    rw [← hHcard]
    by_contra! hge
    exact hHfree (hN₀ (by simpa only [Fintype.card_fin] using hnN₀) H hHlin
      (by simpa only [Fintype.card_fin] using hge))
  have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  have hdiv_lt : (linearExtremalNumber wicket n : ℝ) / (n : ℝ) ^ 2 < ε / 2 :=
    (div_lt_iff₀ hn_sq_pos).mpr hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-- **Little-`o` sparsity of `wicket`-free linear `3`-uniform hypergraphs (Second Proof)**:
`ex_L(n, wicket) = o(n ^ 2)`. -/
theorem isLittleO_linearExtremalNumber_wicket_sq_second :
    (fun n : ℕ ↦ (linearExtremalNumber wicket n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isLittleO_linearExtremalNumber_sq_of_tendsto tendsto_linearExtremalNumber_wicket_div_sq_second

/-- **Second unavoidable pair linear Turán bound**: forbidding both `secondUnavoidable` (`13`
vertices, `9` edges) and `secondUnavoidableMerged` (`12` vertices, `9` edges) yields `o(n ^ 2)`
edges in any linear `3`-uniform hypergraph. -/
theorem tendsto_linearTuranNumber_secondUnavoidable_div_sq :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linearTuranNumber 3 ({⟨13, secondUnavoidable⟩, ⟨12, secondUnavoidableMerged⟩} :
          Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) :=
  tendsto_linearTuranNumber_pair_div_sq_of_dense
    ⟨{0, 8, 1}, by rw [secondUnavoidable_edges_def]; decide⟩
    ⟨{0, 8, 1}, by rw [secondUnavoidableMerged_edges_def]; decide⟩
    exists_secondUnavoidable_or_merged_of_dense.{0}

end MainTheorems

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section WitnessesAndSharpness

/-- **Intended-domain joint non-vacuity**: there exists `m : ℕ` for which the `3`-partite linear
`3`-uniform hypergraph `sumZeroHypergraph m` has quadratic edge density `(1 / 9) * |V| ^ 2` and
embeds `secondUnavoidable` or `secondUnavoidableMerged`. -/
theorem exists_sumZeroHypergraph_embeds_secondUnavoidable_or_merged :
    ∃ m : ℕ, (sumZeroHypergraph m).IsLinear ∧
      (1 / 9 : ℝ) * (Fintype.card (Fin 3 × Fin (m + 1)) : ℝ) ^ 2 ≤
        (#(sumZeroHypergraph m).edges : ℝ) ∧
      (secondUnavoidable.Embeds (sumZeroHypergraph m) ∨
        secondUnavoidableMerged.Embeds (sumZeroHypergraph m)) := by
  obtain ⟨N₀, hN₀⟩ := exists_secondUnavoidable_or_merged_of_dense.{0} (c := 1 / 9) (by positivity)
  let m : ℕ := N₀
  have hcard : N₀ ≤ Fintype.card (Fin 3 × Fin (m + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hdens : (1 / 9 : ℝ) * (Fintype.card (Fin 3 × Fin (m + 1)) : ℝ) ^ 2 ≤
      (#(sumZeroHypergraph m).edges : ℝ) := by
    rw [card_edges_sumZeroHypergraph, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    exact (by ring : (1 / 9 : ℝ) * (3 * ((m : ℝ) + 1)) ^ 2 = ((m : ℝ) + 1) ^ 2).le
  exact ⟨m, isLinear_sumZeroHypergraph m, hdens, hN₀ hcard (sumZeroHypergraph m)
    (isLinear_sumZeroHypergraph m) hdens⟩

/-- **Quadratic-density sharpness on linear hypergraphs**: for every `k : ℕ`, `fanoUnion k` is
linear with `7 * k` hyperedges (`|V| = 7 * k`) yet embeds neither `secondUnavoidable` nor
`secondUnavoidableMerged`. -/
theorem not_embeds_secondUnavoidable_fanoUnion (k : ℕ) :
    (fanoUnion k).IsLinear ∧ ¬ secondUnavoidable.Embeds (fanoUnion k) ∧
      ¬ secondUnavoidableMerged.Embeds (fanoUnion k) := by
  refine ⟨isLinear_fanoUnion k, ?_, ?_⟩
  · exact fun h ↦ not_embeds_wicket_fanoUnion k (embeds_trans wicket_embeds_secondUnavoidable h)
  · exact fun h ↦ not_embeds_wicket_fanoUnion k
      (embeds_trans wicket_embeds_secondUnavoidableMerged h)

/-- **Sharpness of `H.IsLinear`**: without the linearity hypothesis, `starHypergraph n` achieves
quadratic edge density `(1 / 4) * |V| ^ 2 ≤ #H.edges` for arbitrarily large `n` yet embeds neither
`secondUnavoidable` nor `secondUnavoidableMerged`. -/
theorem not_exists_secondUnavoidable_of_dense_without_isLinear :
    ¬ ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ Fintype.card (Fin (n + 1)) →
      ∀ H : UniformHypergraph 3 (Fin (n + 1)),
        (1 / 4 : ℝ) * (Fintype.card (Fin (n + 1)) : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
        secondUnavoidable.Embeds H ∨ secondUnavoidableMerged.Embeds H := by
  rintro ⟨N₀, hN₀⟩
  obtain ⟨n, hcard, hdens, hnoW⟩ := exists_dense_starHypergraph_not_embeds_wicket N₀
  rcases hN₀ hcard (starHypergraph n) hdens with h1 | h2
  · exact hnoW (embeds_trans wicket_embeds_secondUnavoidable h1)
  · exact hnoW (embeds_trans wicket_embeds_secondUnavoidableMerged h2)

end WitnessesAndSharpness

end Papers.arxiv_2305_01193
