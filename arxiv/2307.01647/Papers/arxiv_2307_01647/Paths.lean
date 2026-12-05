module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "The degree and
   codegree threshold for generalized triangle and some trees covering", arXiv:2307.01647,
   https://arxiv.org/abs/2307.01647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01647.Defs

import Mathlib.Tactic.FinCases
import Papers.arxiv_2307_01647.Stars

/-!
# Linear Path Covering Degree and Codegree Thresholds (`arXiv:2307.01647`)

Formalization of the linear path ($P_k$) covering theorems from Section 1 (`document.tex:326-376`)
and Section 3.2 (`document.tex:821-961`) of Ran Gu and Shuaichao Wang (2023), *The degree and
codegree threshold for generalized triangle and some trees covering* (`arXiv:2307.01647`,
`CC BY 4.0`).

## Main declarations & source correspondence

- Construction 7 and Observation `\ref{p2lower bound}` (`document.tex:823-845`):
  `constG7_minCodegree_eq_one`, `constG7_minDegree_eq`, `constG7_not_hasCoveringAt_linearPath`,
  `constG7_not_hasCoveringAt_three`, `one_le_coveringCodegThreshold_linearPath`,
  `sub_two_le_coveringDegThreshold_linearPath`.
- Construction 9 and Observation `\ref{k2kob}` (`document.tex:866-879`): `constG9_minDegree_eq`,
  `constG9_not_hasCoveringAt`, `constG9_not_hasCovering`,
  `choose_le_coveringDegThreshold_linearPath`.
- Theorem `\ref{p32 exact}` (`document.tex:356-358, 881-888`):
  `hasCovering_linearPathThree_of_two_le_minCodegree`,
  `coveringCodegThreshold_linearPathThree_eq_one`.
- Lemma `\ref{c1 p2 center}` and Theorem `\ref{p31}` (`document.tex:359-361, 890-928`):
  `hasStarCenterCoveringAt_two_of_minDegree_ge`,
  `hasCovering_linearPathThree_of_minDegree_ge`, `coveringDegThreshold_linearPathThree_bounds`.
- Theorem `\ref{p32 position 2}` (`document.tex:363-365, 931-935`):
  `hasLinearPathPos2At_of_minCodegree_ge_three`.
- Proposition `\ref{pk2}` (i) upper bound and (ii) (`document.tex:368-376, 941-961`):
  `hasCovering_linearPath_of_minCodegree_ge`, `coveringCodegThreshold_linearPath_le`,
  `hasCovering_linearPath_of_minDegree_ge`, `coveringDegThreshold_linearPath_bounds`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2307_01647/Errata.lean` for the
refutation and sharp repair of Construction 8 / Observation `\ref{lower pk2}` and the lower
bound in Proposition `\ref{pk2}`(i) (`document.tex:371, 846-865`).
-/

public section

namespace Papers.arxiv_2307_01647

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 0. Shared Path-Covering and Degree-Counting Helpers -/

section Helpers

private lemma mem_triple_23 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {a, c, b} ∈ H.edges := by
  convert h using 1; ext w; simp; tauto

private lemma mem_triple_12 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {b, a, c} ∈ H.edges := by
  convert h using 1; ext w; simp; tauto

private lemma mem_triple_13 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {c, b, a} ∈ H.edges := by
  convert h using 1; ext w; simp; tauto

private lemma mem_triple_231 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {b, c, a} ∈ H.edges := by
  convert h using 1; ext w; simp; tauto

private lemma mem_triple_312 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {c, a, b} ∈ H.edges := by
  convert h using 1; ext w; simp; tauto

private lemma exists_mem_of_sdiff_nonempty {V : Type*} [Fintype V] {S : Finset V}
    (hcard : #S < Fintype.card V) : ∃ x : V, x ∉ S := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [card_compl]; omega : 0 < #Sᶜ)
  exact ⟨x, mem_compl.mp hx⟩

private lemma degree_eq_card_image_erase {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (v : V) :
    H.degree v = #((H.incEdges v).image (·.erase v)) := by
  rw [degree_def, card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ by
    rw [mem_coe, mem_incEdges_iff] at he₁ he₂
    rw [← insert_erase he₁.2, ← insert_erase he₂.2, heq]]

private lemma hasCoveringAt_linearPathThree_of_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u x₀ x₁ x₂ x₃ x₄ x₅ x₆ : V}
    (he₀ : {x₀, x₁, x₂} ∈ H.edges) (he₁ : {x₂, x₃, x₄} ∈ H.edges)
    (he₂ : {x₄, x₅, x₆} ∈ H.edges)
    (hu : u ∈ ({x₀, x₁, x₂, x₃, x₄, x₅, x₆} : Finset V))
    (hnd : ([x₀, x₁, x₂, x₃, x₄, x₅, x₆] : List V).Nodup) :
    HasCoveringAt (linearPath 3) H u := by
  let l : List V := [x₀, x₁, x₂, x₃, x₄, x₅, x₆]
  let g : Fin 7 → V := fun i ↦ l[i]
  have hginj : Function.Injective g := fun i j hij ↦ by
    rw [Fin.ext_iff]
    exact (List.Nodup.getElem_inj_iff hnd).mp hij
  refine hasCoveringAt_iff.mpr ⟨g, hginj, fun e he ↦ ?_, ?_⟩
  · rcases mem_linearPath_edges_iff.mp he with ⟨j, rfl⟩
    fin_cases j
    · convert he₀ using 1; ext w; simp [g, l]
    · convert he₁ using 1; ext w; simp [g, l]
    · convert he₂ using 1; ext w; simp [g, l]
  · simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩

private lemma nodup_getElem_of_list {V : Type*} (n : ℕ) {l : List V} (hl : l.Nodup)
    (hn : l.length = n) (idx : List (Fin n)) (hidx : idx.Nodup) :
    (idx.map fun i ↦ l[i.1]'(hn ▸ i.2)).Nodup :=
  hidx.map fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hl).mp h)

private lemma nodup_five_add_two {V : Type*} [DecidableEq V] {u v₁ v₂ v₃ v₄ a b : V}
    (hnd5 : ([u, v₁, v₂, v₃, v₄] : List V).Nodup)
    (ha : a ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hb : b ∉ ({u, v₁, v₂, v₃, v₄} : Finset V)) (hab : a ≠ b) :
    ([u, v₁, v₂, v₃, v₄, a, b] : List V).Nodup := by
  change ([u, v₁, v₂, v₃, v₄] ++ [a, b]).Nodup
  refine List.nodup_append.mpr ⟨hnd5, List.nodup_cons.mpr ⟨by simp [hab],
    List.nodup_singleton b⟩, fun x hx y hy heq ↦ ?_⟩
  subst heq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hy with rfl | rfl
  · exact ha (by simpa [mem_insert, mem_singleton] using hx)
  · exact hb (by simpa [mem_insert, mem_singleton] using hx)

private lemma nodup_five_add_three {V : Type*} [DecidableEq V] {u v₁ v₂ v₃ v₄ a b c : V}
    (hnd5 : ([u, v₁, v₂, v₃, v₄] : List V).Nodup)
    (ha : a ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hb : b ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hc : c ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ([u, v₁, v₂, v₃, v₄, a, b, c] : List V).Nodup := by
  change ([u, v₁, v₂, v₃, v₄] ++ [a, b, c]).Nodup
  refine List.nodup_append.mpr ⟨hnd5, List.nodup_cons.mpr ⟨by simp [hab, hac],
    List.nodup_cons.mpr ⟨by simp [hbc], List.nodup_singleton c⟩⟩, fun x hx y hy heq ↦ ?_⟩
  subst heq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hy with rfl | rfl | rfl
  · exact ha (by simpa [mem_insert, mem_singleton] using hx)
  · exact hb (by simpa [mem_insert, mem_singleton] using hx)
  · exact hc (by simpa [mem_insert, mem_singleton] using hx)

private lemma nodup_five_add_four {V : Type*} [DecidableEq V] {u v₁ v₂ v₃ v₄ a b c d : V}
    (hnd5 : ([u, v₁, v₂, v₃, v₄] : List V).Nodup)
    (ha : a ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hb : b ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hc : c ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hd : d ∉ ({u, v₁, v₂, v₃, v₄} : Finset V))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([u, v₁, v₂, v₃, v₄, a, b, c, d] : List V).Nodup := by
  change ([u, v₁, v₂, v₃, v₄] ++ [a, b, c, d]).Nodup
  refine List.nodup_append.mpr ⟨hnd5, List.nodup_cons.mpr ⟨by simp [hab, hac, had],
    List.nodup_cons.mpr ⟨by simp [hbc, hbd],
      List.nodup_cons.mpr ⟨by simp [hcd], List.nodup_singleton d⟩⟩⟩, fun x hx y hy heq ↦ ?_⟩
  subst heq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact ha (by simpa [mem_insert, mem_singleton] using hx)
  · exact hb (by simpa [mem_insert, mem_singleton] using hx)
  · exact hc (by simpa [mem_insert, mem_singleton] using hx)
  · exact hd (by simpa [mem_insert, mem_singleton] using hx)

private lemma extract_starTwo {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {u : V}
    (h : HasStarCenterCoveringAt 2 H u) :
    ∃ v₁ v₂ v₃ v₄ : V, ([u, v₁, v₂, v₃, v₄] : List V).Nodup ∧
      {u, v₁, v₂} ∈ H.edges ∧ {u, v₃, v₄} ∈ H.edges := by
  obtain ⟨f, hf, hf0⟩ := (hasStarCenterCoveringAt_def 2 H u).mp h
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hnd : ([u, f 1, f 2, f 3, f 4] : List V).Nodup := by
    rw [← hf0]
    exact (by decide : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup).map hfinj
  have he12 : {u, f 1, f 2} ∈ H.edges := by
    have he := isHom_iff.mp hfhom (starHypergraphEdge 2 0)
      (mem_starHypergraph_edges.mpr ⟨0, (starHypergraphEdge_def 2 0).symm⟩)
    rw [starHypergraphEdge_def, image_insert, image_insert, image_singleton, hf0] at he
    exact he
  have he34 : {u, f 3, f 4} ∈ H.edges := by
    have he := isHom_iff.mp hfhom (starHypergraphEdge 2 1)
      (mem_starHypergraph_edges.mpr ⟨1, (starHypergraphEdge_def 2 1).symm⟩)
    rw [starHypergraphEdge_def, image_insert, image_insert, image_singleton, hf0] at he
    exact he
  exact ⟨f 1, f 2, f 3, f 4, hnd, he12, he34⟩

private lemma extract_starThree {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {u : V}
    (h : HasStarCenterCoveringAt 3 H u) :
    ∃ v₁ v₂ v₃ v₄ v₅ v₆ : V, ([u, v₁, v₂, v₃, v₄, v₅, v₆] : List V).Nodup ∧
      {u, v₁, v₂} ∈ H.edges ∧ {u, v₃, v₄} ∈ H.edges ∧ {u, v₅, v₆} ∈ H.edges := by
  obtain ⟨f, hf, hf0⟩ := (hasStarCenterCoveringAt_def 3 H u).mp h
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hnd : ([u, f 1, f 2, f 3, f 4, f 5, f 6] : List V).Nodup := by
    rw [← hf0]
    exact (by decide : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).Nodup).map hfinj
  have he12 : {u, f 1, f 2} ∈ H.edges := by
    have he := isHom_iff.mp hfhom (starHypergraphEdge 3 0)
      (mem_starHypergraph_edges.mpr ⟨0, (starHypergraphEdge_def 3 0).symm⟩)
    rw [starHypergraphEdge_def, image_insert, image_insert, image_singleton, hf0] at he
    exact he
  have he34 : {u, f 3, f 4} ∈ H.edges := by
    have he := isHom_iff.mp hfhom (starHypergraphEdge 3 1)
      (mem_starHypergraph_edges.mpr ⟨1, (starHypergraphEdge_def 3 1).symm⟩)
    rw [starHypergraphEdge_def, image_insert, image_insert, image_singleton, hf0] at he
    exact he
  have he56 : {u, f 5, f 6} ∈ H.edges := by
    have he := isHom_iff.mp hfhom (starHypergraphEdge 3 2)
      (mem_starHypergraph_edges.mpr ⟨2, (starHypergraphEdge_def 3 2).symm⟩)
    rw [starHypergraphEdge_def, image_insert, image_insert, image_singleton, hf0] at he
    exact he
  exact ⟨f 1, f 2, f 3, f 4, f 5, f 6, hnd, he12, he34, he56⟩

private lemma exists_linearPath_step {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {k : ℕ} (u : V)
    (hstep : ∀ (i : ℕ) (_ : i < k) (g : Fin (1 + 2 * i) → V),
      Function.Injective g → g 0 = u →
      ∃ w y : V, w ≠ y ∧ w ∉ Finset.univ.image g ∧ y ∉ Finset.univ.image g ∧
        ({g ⟨2 * i, by omega⟩, w, y} : Finset V) ∈ H.edges) :
    HasCoveringAt (linearPath k) H u := by
  have hbuild : ∀ m ≤ k, ∃ g : Fin (1 + 2 * m) → V, Function.Injective g ∧ g 0 = u ∧
      ∀ j : Fin m, ({g ⟨2 * j.1, by omega⟩, g ⟨2 * j.1 + 1, by omega⟩,
        g ⟨2 * j.1 + 2, by omega⟩} : Finset V) ∈ H.edges := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ u, fun a b _ ↦ Fin.ext (by omega), rfl, fun j ↦ j.elim0⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, hginj, hg0, hgedges⟩ := ih (by omega)
      obtain ⟨w, y, hwy, hwS, hyS, hedge⟩ := hstep i (by omega) g hginj hg0
      let g' : Fin (1 + 2 * (i + 1)) → V := fun t ↦
        if ht : t.1 < 1 + 2 * i then g ⟨t.1, ht⟩
        else if t.1 = 1 + 2 * i then w else y
      have hg'_lt : ∀ t : Fin (1 + 2 * i), g' ⟨t.1, by omega⟩ = g t := fun t ↦ by
        have := t.isLt; dsimp only [g']; split_ifs; rfl
      refine ⟨g', fun t₁ t₂ heq ↦ ?_, by simpa [g'] using hg0, fun j ↦ ?_⟩
      · by_cases h1 : t₁.1 < 1 + 2 * i <;> by_cases h2 : t₂.1 < 1 + 2 * i <;>
          simp only [g', h1, h2, ↓reduceDIte] at heq
        · exact Fin.ext (congrArg (Fin.val : Fin (1 + 2 * i) → ℕ) (hginj heq))
        · split_ifs at heq
          · exact absurd (heq ▸ mem_image_of_mem g (mem_univ _)) hwS
          · exact absurd (heq ▸ mem_image_of_mem g (mem_univ _)) hyS
        · split_ifs at heq
          · exact absurd (heq.symm ▸ mem_image_of_mem g (mem_univ _)) hwS
          · exact absurd (heq.symm ▸ mem_image_of_mem g (mem_univ _)) hyS
        · by_cases e1 : t₁.1 = 1 + 2 * i <;> by_cases e2 : t₂.1 = 1 + 2 * i <;>
            simp only [e1, e2, ↓reduceIte] at heq
          · exact Fin.ext (e1.trans e2.symm)
          · exact absurd heq hwy
          · exact absurd heq.symm hwy
          · exact Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega)
      · by_cases hj : j.1 < i
        · rw [hg'_lt ⟨2 * j.1, by omega⟩, hg'_lt ⟨2 * j.1 + 1, by omega⟩,
            hg'_lt ⟨2 * j.1 + 2, by omega⟩]
          exact hgedges ⟨j.1, hj⟩
        · have hji : j.1 = i := by have := j.isLt; omega
          rw [show g' ⟨2 * j.1, by omega⟩ = g ⟨2 * i, by omega⟩ by
              simpa [hji] using hg'_lt ⟨2 * i, by omega⟩,
            show g' ⟨2 * j.1 + 1, by omega⟩ = w by
              dsimp only [g']; split_ifs <;> first | rfl | omega,
            show g' ⟨2 * j.1 + 2, by omega⟩ = y by
              dsimp only [g']; split_ifs <;> first | rfl | omega]
          exact hedge
  obtain ⟨g, hginj, hg0, hgedges⟩ := hbuild k (le_refl k)
  refine hasCoveringAt_iff.mpr ⟨g, hginj, fun e he ↦ ?_, 0, hg0⟩
  rcases mem_linearPath_edges_iff.mp he with ⟨j, rfl⟩
  rw [image_insert, image_insert, image_singleton]
  exact hgedges j

end Helpers

/-! ### 1. Construction 7 and Observation `\ref{p2lower bound}` -/

section ConstG7

private lemma constG7_codegree_of_notMem {n : ℕ} {u : Fin n} {S : Finset (Fin n)}
    (hS : #S = 2) (huS : u ∉ S) : (constG7 n u).codegree S = 1 := by
  rw [codegree_def]
  have hfilter : (constG7 n u).edges.filter (S ⊆ ·) = {insert u S} := by
    ext e; simp only [mem_filter, mem_constG1_edges, mem_singleton]
    exact ⟨fun ⟨⟨he3, hue⟩, hSe⟩ ↦ (eq_of_subset_of_card_le (insert_subset hue hSe)
        (by rw [card_insert_of_notMem huS, hS, he3])).symm,
      fun h ↦ h ▸ ⟨⟨by rw [card_insert_of_notMem huS, hS], mem_insert_self u S⟩,
        subset_insert u S⟩⟩
  rw [hfilter, card_singleton]

/-- For `n ≥ 3` and any vertex `u : Fin n`, Construction 7 (`constG7 n u`) has minimum codegree
`1`. -/
theorem constG7_minCodegree_eq_one {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (constG7 n u).minCodegree = 1 := by
  have hle : 2 ≤ Fintype.card (Fin n) := by simpa using by omega
  refine le_antisymm ?_ ((le_minCodegree_iff hle).mpr fun S hS ↦ ?_)
  · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (by
      rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega :
      2 ≤ #(Finset.univ.erase u))
    exact ((constG7 n u).minCodegree_le_codegree hScard).trans_eq
      (constG7_codegree_of_notMem hScard fun h ↦ (mem_erase.mp (hSsub h)).1 rfl)
  · by_cases huS : u ∈ S
    · obtain ⟨w, hw⟩ := exists_mem_of_sdiff_nonempty (S := S) (by simp [hS]; omega)
      rw [codegree_def]
      exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨insert w S, mem_filter.mpr
        ⟨mem_constG1_edges.mpr ⟨by rw [card_insert_of_notMem hw, hS], mem_insert_of_mem huS⟩,
          subset_insert w S⟩⟩)
    · rw [constG7_codegree_of_notMem hS huS]

/-- For `n ≥ 3` and any vertex `u : Fin n`, Construction 7 (`constG7 n u`) has minimum degree
`n - 2`. -/
theorem constG7_minDegree_eq {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (constG7 n u).minDegree = n - 2 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hdeg_ne : ∀ v : Fin n, v ≠ u → (constG7 n u).degree v = n - 2 := fun v hvu ↦ by
    have hneigh : (constG7 n u).neighborhood {u, v} = (univ.erase u).erase v := by
      ext w; rw [mem_neighborhood_iff_insert (by omega) (card_pair hvu.symm)]
      simp only [mem_insert, mem_singleton, not_or, mem_constG1_edges, mem_erase,
        mem_univ, and_true]
      refine ⟨fun ⟨⟨hwu, hwv⟩, _⟩ ↦ ⟨hwv, hwu⟩, fun ⟨hwv, hwu⟩ ↦ ⟨⟨hwu, hwv⟩, ?_, by simp⟩⟩
      rw [card_insert_of_notMem (by simp [hwu, hwv]), card_pair hvu.symm]
    have hfilt : (constG7 n u).edges.filter ({v} ⊆ ·) =
        (constG7 n u).edges.filter ({u, v} ⊆ ·) := by
      ext e; simp only [mem_filter, mem_constG1_edges, singleton_subset_iff,
        insert_subset_iff]
      exact ⟨fun ⟨h, hv⟩ ↦ ⟨h, h.2, hv⟩, fun ⟨h, _, hv⟩ ↦ ⟨h, hv⟩⟩
    rw [← codegree_singleton, codegree_def, hfilt, ← codegree_def,
      ← (constG7 n u).card_neighborhood_eq_codegree (by omega) (card_pair hvu.symm), hneigh,
      card_erase_of_mem (mem_erase.mpr ⟨hvu, mem_univ v⟩), card_erase_of_mem (mem_univ u),
      card_univ, Fintype.card_fin]
    omega
  obtain ⟨v₀, hv₀⟩ : (univ.erase u).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]; omega
  refine le_antisymm
    (((constG7 n u).minDegree_le_degree v₀).trans_eq (hdeg_ne v₀ (mem_erase.mp hv₀).1))
    (le_minDegree_of_forall_le_degree fun v ↦ ?_)
  by_cases hvu : v = u
  · subst hvu; refine (hdeg_ne v₀ (mem_erase.mp hv₀).1).ge.trans ?_
    rw [degree_def, degree_def]
    exact card_le_card fun e he ↦ mem_incEdges_iff.mpr
      ⟨(mem_incEdges_iff.mp he).1, (mem_constG1_edges.mp (mem_incEdges_iff.mp he).1).2⟩
  · exact (hdeg_ne v hvu).ge

/-- For `k ≥ 3`, Construction 7 (`constG7 n u`) contains no linear `k`-path covering `u`, since
every hyperedge of `constG7 n u` contains `u` while `linearPath k` has two disjoint edges. -/
theorem constG7_not_hasCoveringAt_linearPath {n k : ℕ} (hk : 3 ≤ k) (u : Fin n) :
    ¬ HasCoveringAt (linearPath k) (constG7 n u) u := by
  intro hcov
  rcases hasCoveringAt_iff.mp hcov with ⟨f, hfinj, hfhom, _⟩
  let e₀ : Finset (Fin (1 + 2 * k)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let e₂ : Finset (Fin (1 + 2 * k)) := {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}
  have hu₀ : u ∈ e₀.image f := (mem_constG1_edges.mp
    (hfhom e₀ (mem_linearPath_edges_iff.mpr ⟨⟨0, by omega⟩, by rfl⟩))).2
  have hu₂ : u ∈ e₂.image f := (mem_constG1_edges.mp
    (hfhom e₂ (mem_linearPath_edges_iff.mpr ⟨⟨2, by omega⟩, by rfl⟩))).2
  rcases mem_image.mp hu₀ with ⟨a, ha, rfl⟩
  rcases mem_image.mp hu₂ with ⟨b, hb, hba⟩
  have hab : a = b := hfinj hba.symm
  subst hab
  simp only [e₀, e₂, mem_insert, mem_singleton, Fin.ext_iff] at ha hb
  omega

/-- Construction 7 (`constG7 n u`) contains no linear `3`-path covering `u`. -/
theorem constG7_not_hasCoveringAt_three {n : ℕ} (u : Fin n) :
    ¬ HasCoveringAt (linearPath 3) (constG7 n u) u :=
  constG7_not_hasCoveringAt_linearPath (by omega) u

/-- For `n ≥ 3` and `k ≥ 3`, `1 ≤ coveringCodegThreshold n (linearPath k)`. -/
theorem one_le_coveringCodegThreshold_linearPath {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k) :
    1 ≤ coveringCodegThreshold n (linearPath k) := by
  let u : Fin n := ⟨0, by omega⟩
  have hno : ¬ HasCovering (linearPath k) (constG7 n u) := fun hc ↦
    constG7_not_hasCoveringAt_linearPath hk u (hasCovering_iff.mp hc u)
  calc 1 = (constG7 n u).minCodegree := (constG7_minCodegree_eq_one hn u).symm
    _ ≤ coveringCodegThreshold n (linearPath k) :=
        minCodegree_le_coveringCodegThreshold (Fintype.card_fin n) hno

/-- For `n ≥ 4` and `k ≥ 3`, `n - 2 ≤ coveringDegThreshold n (linearPath k)`. -/
theorem sub_two_le_coveringDegThreshold_linearPath {n k : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k) :
    n - 2 ≤ coveringDegThreshold n (linearPath k) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let u : Fin n := ⟨0, by omega⟩
  have hno : ¬ HasCovering (linearPath k) (constG7 n u) := fun hc ↦
    constG7_not_hasCoveringAt_linearPath hk u (hasCovering_iff.mp hc u)
  calc n - 2 = (constG7 n u).minDegree := (constG7_minDegree_eq (by omega) u).symm
    _ ≤ coveringDegThreshold n (linearPath k) :=
        minDegree_le_coveringDegThreshold (Fintype.card_fin n) hno

end ConstG7

/-! ### 2. Construction 9 and Observation `\ref{k2kob}` -/

section ConstG9

private lemma constG9_degree_lt {n k : ℕ} (hn : 2 * k ≤ n) {v : Fin n} (hv : v.1 < 2 * k) :
    (constG9 n k).degree v = (2 * k - 1).choose 2 := by
  let A : Finset (Fin n) := Finset.univ.filter fun w ↦ w.1 < 2 * k
  have hAcard : #A = 2 * k := (card_bij (fun w hw ↦ (⟨w.1, (mem_filter.mp hw).2⟩ : Fin (2 * k)))
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩)).trans (by simp)
  have hvA : v ∈ A := mem_filter.mpr ⟨mem_univ _, hv⟩
  have himg : ((constG9 n k).incEdges v).image (·.erase v) = (A.erase v).powersetCard 2 := by
    ext p; simp only [mem_image, mem_incEdges_iff, mem_constG9_edges, mem_powersetCard,
      subset_erase]
    constructor
    · rintro ⟨e, ⟨⟨he3, hside⟩, hve⟩, rfl⟩
      have hA_sub : ∀ w ∈ e, w.1 < 2 * k :=
        hside.resolve_right fun hge ↦ by have := hge v hve; omega
      exact ⟨⟨fun w hw ↦ mem_filter.mpr ⟨mem_univ _, hA_sub w (erase_subset _ _ hw)⟩,
        notMem_erase v e⟩, by rw [card_erase_of_mem hve, he3]⟩
    · rintro ⟨⟨hpA, hvp⟩, hp2⟩
      refine ⟨insert v p, ⟨⟨by rw [card_insert_of_notMem hvp, hp2], Or.inl fun w hw ↦ ?_⟩,
        mem_insert_self v p⟩, erase_insert hvp⟩
      rcases mem_insert.mp hw with rfl | hwp
      · exact hv
      · exact (mem_filter.mp (hpA hwp)).2
  rw [degree_eq_card_image_erase, himg, card_powersetCard, card_erase_of_mem hvA, hAcard]

private lemma constG9_degree_ge {n k : ℕ} (hn : 2 * k ≤ n) {v : Fin n} (hv : 2 * k ≤ v.1) :
    (constG9 n k).degree v = (n - 2 * k - 1).choose 2 := by
  let A : Finset (Fin n) := Finset.univ.filter fun w ↦ w.1 < 2 * k
  let B : Finset (Fin n) := Finset.univ \ A
  have hAcard : #A = 2 * k := (card_bij (fun w hw ↦ (⟨w.1, (mem_filter.mp hw).2⟩ : Fin (2 * k)))
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩)).trans (by simp)
  have hBcard : #B = n - 2 * k := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hAcard]
  have hvB : v ∈ B := mem_sdiff.mpr ⟨mem_univ _, by simp [A, hv]⟩
  have himg : ((constG9 n k).incEdges v).image (·.erase v) = (B.erase v).powersetCard 2 := by
    ext p; simp only [mem_image, mem_incEdges_iff, mem_constG9_edges, mem_powersetCard,
      subset_erase]
    constructor
    · rintro ⟨e, ⟨⟨he3, hside⟩, hve⟩, rfl⟩
      have hB_sub : ∀ w ∈ e, 2 * k ≤ w.1 :=
        hside.resolve_left fun hlt ↦ by have := hlt v hve; omega
      exact ⟨⟨fun w hw ↦ mem_sdiff.mpr ⟨mem_univ _, by
        simpa [A] using hB_sub w (erase_subset _ _ hw)⟩, notMem_erase v e⟩,
        by rw [card_erase_of_mem hve, he3]⟩
    · rintro ⟨⟨hpB, hvp⟩, hp2⟩
      refine ⟨insert v p, ⟨⟨by rw [card_insert_of_notMem hvp, hp2], Or.inr fun w hw ↦ ?_⟩,
        mem_insert_self v p⟩, erase_insert hvp⟩
      rcases mem_insert.mp hw with rfl | hwp
      · exact hv
      · have := (mem_sdiff.mp (hpB hwp)).2; simp only [A, mem_filter, mem_univ, true_and] at this
        omega
  rw [degree_eq_card_image_erase, himg, card_powersetCard, card_erase_of_mem hvB, hBcard]

/-- For `k ≥ 3` and `n ≥ 4k`, Construction 9 (`constG9 n k = K_{2k}^3 ∪ K_{n-2k}^3`) has minimum
degree `(2k - 1).choose 2`. -/
theorem constG9_minDegree_eq {n k : ℕ} (hk : 3 ≤ k) (hn : 4 * k ≤ n) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (constG9 n k).minDegree = (2 * k - 1).choose 2 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hv0 : (⟨0, by omega⟩ : Fin n).1 < 2 * k := by dsimp; omega
  refine le_antisymm
    (((constG9 n k).minDegree_le_degree ⟨0, by omega⟩).trans_eq (constG9_degree_lt (by omega) hv0))
    (le_minDegree_of_forall_le_degree fun v ↦ ?_)
  by_cases hv : v.1 < 2 * k
  · exact (constG9_degree_lt (by omega) hv).ge
  · rw [constG9_degree_ge (by omega) (by omega)]
    exact Nat.choose_le_choose 2 (by omega)

/-- In Construction 9 (`constG9 n k`), no vertex `v` in the `2k`-vertex clique (`v.1 < 2k`) is
covered by a linear `k`-path `linearPath k` (`k ≥ 3`). -/
theorem constG9_not_hasCoveringAt {n k : ℕ} (hk : 3 ≤ k) {v : Fin n} (hv : v.1 < 2 * k) :
    ¬ HasCoveringAt (linearPath k) (constG9 n k) v := by
  intro hcov
  rcases hasCoveringAt_iff.mp hcov with ⟨f, hfinj, hfhom, a, ha⟩
  have hedge : ∀ j : Fin k,
      ({f ⟨2 * j.1, by omega⟩, f ⟨2 * j.1 + 1, by omega⟩,
        f ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin n)) ∈ (constG9 n k).edges := fun j ↦ by
    simpa [image_insert, image_singleton] using
      hfhom _ (mem_linearPath_edges_iff.mpr ⟨j, rfl⟩)
  have hstep : ∀ j : Fin k,
      ((f ⟨2 * j.1, by omega⟩).1 < 2 * k ↔ (f ⟨2 * j.1 + 1, by omega⟩).1 < 2 * k) ∧
      ((f ⟨2 * j.1, by omega⟩).1 < 2 * k ↔ (f ⟨2 * j.1 + 2, by omega⟩).1 < 2 * k) := fun j ↦ by
    rcases (mem_constG9_edges.mp (hedge j)).2 with hlt | hge
    · constructor <;> constructor <;> intro _ <;> apply hlt <;> simp
    · have h0 := hge _ (by simp : f ⟨2 * j.1, by omega⟩ ∈ _)
      have h1 := hge _ (by simp : f ⟨2 * j.1 + 1, by omega⟩ ∈ _)
      have h2 := hge _ (by simp : f ⟨2 * j.1 + 2, by omega⟩ ∈ _)
      constructor <;> constructor <;> intro h <;> omega
  have heven : ∀ m : ℕ, (hm : m ≤ k) →
      ((f ⟨2 * m, by omega⟩).1 < 2 * k ↔ (f ⟨0, by omega⟩).1 < 2 * k) := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h1 := (hstep ⟨i, by omega⟩).2
      have h2 := ih (by omega)
      have heq : (⟨2 * (i + 1), by omega⟩ : Fin (1 + 2 * k)) = ⟨2 * i + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]; exact h1.symm.trans h2
  have hall_iff : ∀ x : Fin (1 + 2 * k),
      ((f x).1 < 2 * k ↔ (f ⟨0, by omega⟩).1 < 2 * k) := fun x ↦ by
    have hx := x.isLt
    by_cases hlt : x.1 < 2 * k
    · let j : Fin k := ⟨x.1 / 2, by omega⟩
      have hhe := heven j.1 (by omega)
      have hhs := (hstep j).1
      rcases Nat.even_or_odd x.1 with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hxj : x = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hxj]; exact hhe
      · have hxj : x = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hxj]; exact hhs.symm.trans hhe
    · have hx2k : x = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hx2k]; exact heven k (le_refl k)
  have hf0 : (f ⟨0, by omega⟩).1 < 2 * k := (hall_iff a).mp (ha ▸ hv)
  have hall : ∀ x : Fin (1 + 2 * k), (f x).1 < 2 * k := fun x ↦ (hall_iff x).mpr hf0
  have hle := Fintype.card_le_of_injective
    (fun x : Fin (1 + 2 * k) ↦ (⟨(f x).1, hall x⟩ : Fin (2 * k)))
    fun x y hxy ↦ hfinj (Fin.ext (by simpa [Fin.ext_iff] using hxy))
  simp only [Fintype.card_fin] at hle
  omega

/-- For `k ≥ 3` and `n ≥ 4k`, Construction 9 (`constG9 n k`) has no `linearPath k`-covering. -/
theorem constG9_not_hasCovering {n k : ℕ} (hk : 3 ≤ k) (hn : 4 * k ≤ n) :
    ¬ HasCovering (linearPath k) (constG9 n k) := fun hcov ↦
  constG9_not_hasCoveringAt hk (by dsimp; omega : (⟨0, by omega⟩ : Fin n).1 < 2 * k)
    (hasCovering_iff.mp hcov ⟨0, by omega⟩)

/-- For `k ≥ 3` and `n ≥ 4k`, `(2k - 1).choose 2 ≤ coveringDegThreshold n (linearPath k)`. -/
theorem choose_le_coveringDegThreshold_linearPath {n k : ℕ} (hk : 3 ≤ k) (hn : 4 * k ≤ n) :
    (2 * k - 1).choose 2 ≤ coveringDegThreshold n (linearPath k) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  calc (2 * k - 1).choose 2 = (constG9 n k).minDegree := (constG9_minDegree_eq hk hn).symm
    _ ≤ coveringDegThreshold n (linearPath k) :=
        minDegree_le_coveringDegThreshold (Fintype.card_fin n) (constG9_not_hasCovering hk hn)

end ConstG9

/-! ### 3. Codegree Threshold for Linear 3-Path (`Thm \ref{p32 exact}`) -/

section LinearPathThreeCodegree

/-- Every `3`-uniform hypergraph on `n ≥ 8` vertices with `δ₂(H) ≥ 2` admits a covering by
`linearPath 3`. -/
theorem hasCovering_linearPathThree_of_two_le_minCodegree {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 8 ≤ Fintype.card V) (hδ : 2 ≤ H.minCodegree) :
    HasCovering (linearPath 3) H := by
  rw [hasCovering_iff]; intro u; by_contra hno
  obtain ⟨v₁, v₂, v₃, v₄, hnd5, he12, he34⟩ := extract_starTwo
    (hasStarCenterCoveringAt_two_of_minCodegree_ge_two (by omega) hδ u)
  let B : Finset V := {u, v₁, v₂, v₃, v₄}
  let A : Finset V := Finset.univ \ B
  have hBcard : #B ≤ 5 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))))
  have hAcard : 3 ≤ #A := by rw [card_sdiff_of_subset (subset_univ B), card_univ]; omega
  have hno_A_pair : ∀ {a b : V}, a ∈ A → b ∈ A → a ≠ b →
      {a, b, v₁} ∉ H.edges ∧ {a, b, v₂} ∉ H.edges ∧
      {a, b, v₃} ∉ H.edges ∧ {a, b, v₄} ∉ H.edges := fun {a b} ha hb hab ↦ by
    have hnd := nodup_getElem_of_list 7
      (nodup_five_add_two hnd5 (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 hab) rfl
    refine ⟨fun h ↦ hno (hasCoveringAt_linearPathThree_of_edges (mem_triple_231 he34)
        (mem_triple_23 he12) (mem_triple_312 h) (by simp) (hnd [3, 4, 0, 2, 1, 5, 6] (by decide))),
      fun h ↦ hno (hasCoveringAt_linearPathThree_of_edges (mem_triple_231 he34) he12
        (mem_triple_312 h) (by simp) (hnd [3, 4, 0, 1, 2, 5, 6] (by decide))),
      fun h ↦ hno (hasCoveringAt_linearPathThree_of_edges (mem_triple_231 he12)
        (mem_triple_23 he34) (mem_triple_312 h) (by simp) (hnd [1, 2, 0, 4, 3, 5, 6] (by decide))),
      fun h ↦ hno (hasCoveringAt_linearPathThree_of_edges (mem_triple_231 he12) he34
        (mem_triple_312 h) (by simp) (hnd [1, 2, 0, 3, 4, 5, 6] (by decide)))⟩
  obtain ⟨v₅, hv5A, v₆, hv6A, h56⟩ := Finset.one_lt_card.mp (by omega : 1 < #A)
  have hv56_sub : H.neighborhood {v₅, v₆} ⊆ insert u A := fun w hw ↦ by
    rw [mem_neighborhood_iff_insert (by omega) (card_pair h56)] at hw
    by_contra hw_not
    have hwB : w ∈ B := by
      by_contra hwB'
      exact hw_not (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hwB'⟩))
    have hwu : w ≠ u := fun h ↦ hw_not (mem_insert.mpr (Or.inl h))
    have hno' := hno_A_pair hv5A hv6A h56
    simp only [B, mem_insert, mem_singleton] at hwB
    rcases hwB with rfl | rfl | rfl | rfl | rfl
    · exact hwu rfl
    · exact hno'.1 (mem_triple_231 hw.2)
    · exact hno'.2.1 (mem_triple_231 hw.2)
    · exact hno'.2.2.1 (mem_triple_231 hw.2)
    · exact hno'.2.2.2 (mem_triple_231 hw.2)
  have h56_pos : 0 < #(H.neighborhood {v₅, v₆} \ {u}) := by
    have hge : 2 ≤ #(H.neighborhood {v₅, v₆}) := by
      rw [card_neighborhood_eq_codegree (by omega) (card_pair h56)]
      exact hδ.trans (H.minCodegree_le_codegree (card_pair h56))
    have hle := card_le_card (s := H.neighborhood {v₅, v₆})
      (t := insert u (H.neighborhood {v₅, v₆} \ {u})) fun w hw ↦
        if hwu : w = u then mem_insert.mpr (Or.inl hwu)
        else mem_insert_of_mem (mem_sdiff.mpr ⟨hw, by simp [hwu]⟩)
    have := card_insert_le u (H.neighborhood {v₅, v₆} \ {u})
    omega
  obtain ⟨v₇, hv7_mem⟩ := Finset.card_pos.mp h56_pos
  rcases mem_sdiff.mp hv7_mem with ⟨hv7_nh, hv7_u⟩
  have hv7u : v₇ ≠ u := by simpa using hv7_u
  have hv7A : v₇ ∈ A := (mem_insert.mp (hv56_sub hv7_nh)).resolve_left hv7u
  rw [mem_neighborhood_iff_insert (by omega) (card_pair h56)] at hv7_nh
  simp only [mem_insert, mem_singleton, not_or] at hv7_nh
  have he567 : {v₅, v₆, v₇} ∈ H.edges := mem_triple_231 hv7_nh.2
  have hv45 : v₄ ≠ v₅ := fun h ↦ (mem_sdiff.mp hv5A).2 (h ▸ by simp [B])
  have h45_sub : H.neighborhood {v₄, v₅} ⊆ {v₁, v₂, v₃, u} := fun w hw ↦ by
    rw [mem_neighborhood_iff_insert (by omega) (card_pair hv45)] at hw
    by_contra hw_not
    have hwA : w ∈ A := mem_sdiff.mpr ⟨mem_univ _, fun h ↦ by
      simp only [B, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact hw_not (by simp)
      · exact hw_not (by simp)
      · exact hw_not (by simp)
      · exact hw_not (by simp)
      · exact hw.1 (by simp)⟩
    have hw5 : v₅ ≠ w := fun h ↦ hw.1 (by simp [h])
    exact (hno_A_pair hv5A hwA hw5).2.2.2 (mem_triple_312 hw.2)
  have h45_ge : 2 ≤ #(H.neighborhood {v₄, v₅}) := by
    rw [card_neighborhood_eq_codegree (by omega) (card_pair hv45)]
    exact hδ.trans (H.minCodegree_le_codegree (card_pair hv45))
  have hnd8 := nodup_getElem_of_list 8 (nodup_five_add_three hnd5 (mem_sdiff.mp hv5A).2
    (mem_sdiff.mp hv6A).2 (mem_sdiff.mp hv7A).2 h56
    (Ne.symm hv7_nh.1.1) (Ne.symm hv7_nh.1.2)) rfl
  by_cases hv1 : v₁ ∈ H.neighborhood {v₄, v₅}
  · have he145 : {v₁, v₄, v₅} ∈ H.edges :=
      (mem_neighborhood_iff_insert (by omega) (card_pair hv45)).mp hv1 |>.2
    exact hno (hasCoveringAt_linearPathThree_of_edges (mem_triple_312 he12) he145 he567
      (by simp) (hnd8 [2, 0, 1, 4, 5, 6, 7] (by decide)))
  by_cases hv2 : v₂ ∈ H.neighborhood {v₄, v₅}
  · have he245 : {v₂, v₄, v₅} ∈ H.edges :=
      (mem_neighborhood_iff_insert (by omega) (card_pair hv45)).mp hv2 |>.2
    exact hno (hasCoveringAt_linearPathThree_of_edges (mem_triple_12 he12) he245 he567
      (by simp) (hnd8 [1, 0, 2, 4, 5, 6, 7] (by decide)))
  have h45_sub2 : H.neighborhood {v₄, v₅} ⊆ {v₃, u} := fun w hw ↦ by
    have hmem := h45_sub hw
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact absurd hw hv1
    · exact absurd hw hv2
    · simp
    · simp
  have hu45 : u ∈ H.neighborhood {v₄, v₅} := by
    by_contra hu_not
    have hsub1 : H.neighborhood {v₄, v₅} ⊆ {v₃} := fun w hw ↦ by
      rcases (by simpa using h45_sub2 hw : w = v₃ ∨ w = u) with rfl | rfl
      · simp
      · exact absurd hw hu_not
    have hle1 := (card_le_card hsub1).trans (by simp : #({v₃} : Finset V) ≤ 1)
    omega
  have heu45 : {u, v₄, v₅} ∈ H.edges :=
    (mem_neighborhood_iff_insert (by omega) (card_pair hv45)).mp hu45 |>.2
  exact hno (hasCoveringAt_linearPathThree_of_edges (mem_triple_231 he12) heu45 he567
    (by simp) (hnd8 [1, 2, 0, 4, 5, 6, 7] (by decide)))

/-- Exact codegree threshold `c_2(n, P_3) = 1` for `n ≥ 8`. -/
theorem coveringCodegThreshold_linearPathThree_eq_one {n : ℕ} (hn : 8 ≤ n) :
    coveringCodegThreshold n (linearPath 3) = 1 :=
  le_antisymm
    (coveringCodegThreshold_le_of_forall fun _ hδ ↦
      hasCovering_linearPathThree_of_two_le_minCodegree (by simpa using hn) hδ)
    (one_le_coveringCodegThreshold_linearPath (by omega) (by omega))

end LinearPathThreeCodegree

/-! ### 4. Center `P_2` Lemma and Degree Threshold for Linear 3-Path (`Thm \ref{p31}`) -/

section LinearPathThreeDegree

/-- For `n ≥ 5`, every `n`-vertex `3`-graph with `δ₁(H) ≥ n - 1` covers every vertex as the
center of a `2`-star (`P_2`). -/
theorem hasStarCenterCoveringAt_two_of_minDegree_ge {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph 3 V} (hcard : 5 ≤ Fintype.card V)
    (hδ : Fintype.card V - 1 ≤ H.minDegree) (u : V) :
    HasStarCenterCoveringAt 2 H u := by
  by_contra hno
  have hno2 : ¬ (linkGraph H u).HasMatchingOfSize 2 := fun hm ↦
    hno (hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph hm)
  have hle := erdosGallai_noMatching_card_edgeFinset_le (G := linkGraph H u) (by omega) hno2
  have hcard_u : Fintype.card {x : V // x ≠ u} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard_u, card_edgeFinset_linkGraph_eq_degree] at hle
  set n := Fintype.card V
  have h3 : (2 * 2 - 1).choose 2 = 3 := by decide
  have hm' : n - 1 - 2 + 1 = n - 2 := by omega
  have hm : n - 1 = (n - 2) + 1 := by omega
  have hch : (n - 1).choose 2 - (n - 1 - 2 + 1).choose 2 = n - 2 := by
    rw [hm', hm, Nat.choose_succ_succ, Nat.choose_one_right, add_tsub_cancel_right]
  rw [h3, hch] at hle
  have := hδ.trans (H.minDegree_le_degree u)
  omega

private lemma degree_le_add_four_of_no_edges_in_A {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v₁ v₂ v₃ v₄ z : V}
    (hnd5 : ([u, v₁, v₂, v₃, v₄] : List V).Nodup)
    (hz : z ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄})
    (hno_B : ∀ {a b : V}, a ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} →
      b ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} → a ≠ b →
      {a, b, v₁} ∉ H.edges ∧ {a, b, v₂} ∉ H.edges ∧
      {a, b, v₃} ∉ H.edges ∧ {a, b, v₄} ∉ H.edges)
    (hno_A : ∀ {w₁ w₂ : V}, w₁ ∈ (Finset.univ \ {u, v₁, v₂, v₃, v₄}).erase z →
      w₂ ∈ (Finset.univ \ {u, v₁, v₂, v₃, v₄}).erase z → w₁ ≠ w₂ →
      {z, w₁, w₂} ∉ H.edges) :
    H.degree z ≤ Fintype.card V + 4 := by
  let B : Finset V := {u, v₁, v₂, v₃, v₄}
  let A : Finset V := Finset.univ \ B
  have hB5 : #B = 5 := by
    have hBeq : B = ([u, v₁, v₂, v₃, v₄] : List V).toFinset := by ext w; simp [B]
    rw [hBeq, List.toFinset_card_of_nodup hnd5]; rfl
  have hzA : z ∈ A := hz
  have hAcard : #A = Fintype.card V - 5 := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, hB5]
  have hsub : (H.incEdges z).image (·.erase z) ⊆
      B.powersetCard 2 ∪ (A.erase z).image (fun a ↦ {u, a}) := by
    intro p hp
    rcases mem_image.mp hp with ⟨e, he, rfl⟩
    rw [mem_incEdges_iff] at he
    have hp2 : #(e.erase z) = 2 := by rw [card_erase_of_mem he.2, H.edge_card e he.1]
    rcases card_eq_two.mp hp2 with ⟨w₁, w₂, hw12, hpair⟩
    have hw1_z : w₁ ≠ z := (mem_erase.mp (hpair ▸ mem_insert_self w₁ {w₂})).1
    have hw2_z : w₂ ≠ z := (mem_erase.mp (hpair ▸ mem_insert_of_mem (mem_singleton_self w₂))).1
    have he_eq : ({z, w₁, w₂} : Finset V) = e := by rw [← insert_erase he.2, hpair]
    have hezw : {z, w₁, w₂} ∈ H.edges := he_eq ▸ he.1
    by_cases hw1A : w₁ ∈ A <;> by_cases hw2A : w₂ ∈ A
    · exact absurd hezw (hno_A (mem_erase.mpr ⟨hw1_z, hw1A⟩) (mem_erase.mpr ⟨hw2_z, hw2A⟩) hw12)
    · have hw2B : w₂ ∈ B := by
        by_contra h; exact hw2A (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hno' := hno_B hzA hw1A hw1_z.symm
      simp only [B, mem_insert, mem_singleton] at hw2B
      rcases hw2B with rfl | rfl | rfl | rfl | rfl
      · refine mem_union_right _ (mem_image.mpr ⟨w₁, mem_erase.mpr ⟨hw1_z, hw1A⟩, ?_⟩)
        rw [hpair, pair_comm]
      · exact absurd hezw hno'.1
      · exact absurd hezw hno'.2.1
      · exact absurd hezw hno'.2.2.1
      · exact absurd hezw hno'.2.2.2
    · have hw1B : w₁ ∈ B := by
        by_contra h; exact hw1A (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hno' := hno_B hzA hw2A hw2_z.symm
      simp only [B, mem_insert, mem_singleton] at hw1B
      rcases hw1B with rfl | rfl | rfl | rfl | rfl
      · exact mem_union_right _ (mem_image.mpr ⟨w₂, mem_erase.mpr ⟨hw2_z, hw2A⟩, hpair.symm⟩)
      · exact absurd (mem_triple_23 hezw) hno'.1
      · exact absurd (mem_triple_23 hezw) hno'.2.1
      · exact absurd (mem_triple_23 hezw) hno'.2.2.1
      · exact absurd (mem_triple_23 hezw) hno'.2.2.2
    · refine mem_union_left _ (mem_powersetCard.mpr ⟨fun t ht ↦ ?_, hp2⟩)
      rw [hpair] at ht
      rcases (by simpa using ht : t = w₁ ∨ t = w₂) with rfl | rfl <;>
        exact by_contra fun h ↦ by simp_all [A]
  have hle1 : #(B.powersetCard 2) = 10 := by rw [card_powersetCard, hB5]; decide
  have hle2 : #((A.erase z).image (fun a ↦ ({u, a} : Finset V))) ≤ Fintype.card V - 6 :=
    card_image_le.trans (by rw [card_erase_of_mem hzA, hAcard]; omega)
  have hApos : 0 < #A := Finset.card_pos.mpr ⟨z, hzA⟩
  rw [degree_eq_card_image_erase]
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

private lemma exists_edge_in_A_erase {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hδ : Fintype.card V + 5 ≤ H.minDegree)
    {u v₁ v₂ v₃ v₄ z : V} (hnd5 : ([u, v₁, v₂, v₃, v₄] : List V).Nodup)
    (hz : z ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄})
    (hno_B : ∀ {a b : V}, a ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} →
      b ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} → a ≠ b →
      {a, b, v₁} ∉ H.edges ∧ {a, b, v₂} ∉ H.edges ∧
      {a, b, v₃} ∉ H.edges ∧ {a, b, v₄} ∉ H.edges) :
    ∃ w₁ ∈ (Finset.univ \ {u, v₁, v₂, v₃, v₄}).erase z,
      ∃ w₂ ∈ (Finset.univ \ {u, v₁, v₂, v₃, v₄}).erase z,
        w₁ ≠ w₂ ∧ {z, w₁, w₂} ∈ H.edges := by
  by_contra hnone; push Not at hnone
  have hdeg := degree_le_add_four_of_no_edges_in_A hnd5 hz hno_B
    (fun {w₁ w₂} h1 h2 h12 ↦ hnone w₁ h1 w₂ h2 h12)
  have := hδ.trans (H.minDegree_le_degree z)
  omega

private lemma linearPathThree_subcase2a_v8 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hδ : Fintype.card V + 5 ≤ H.minDegree) {u : V}
    (hno : ∀ {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : V}, {x₀, x₁, x₂} ∈ H.edges → {x₂, x₃, x₄} ∈ H.edges →
      {x₄, x₅, x₆} ∈ H.edges → u ∈ ({x₀, x₁, x₂, x₃, x₄, x₅, x₆} : Finset V) →
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆] : List V).Nodup → False)
    {v₁ v₂ v₃ v₄ v₈ v₉ : V} (hnd5 : ([u, v₁, v₂, v₃, v₄] : List V).Nodup)
    (he12 : {u, v₁, v₂} ∈ H.edges) (he34 : {u, v₃, v₄} ∈ H.edges)
    (heu89 : {u, v₈, v₉} ∈ H.edges) (h184 : {v₁, v₈, v₄} ∈ H.edges)
    (hv8A : v₈ ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄})
    (hv9A : v₉ ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄}) (h89 : v₈ ≠ v₉)
    (hno_B : ∀ {a b : V}, a ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} →
      b ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} → a ≠ b →
      {a, b, v₁} ∉ H.edges ∧ {a, b, v₂} ∉ H.edges ∧
      {a, b, v₃} ∉ H.edges ∧ {a, b, v₄} ∉ H.edges) : False := by
  obtain ⟨v₁₀, hv10_er, v₁₁, hv11_er, h1011, he81011⟩ :=
    exists_edge_in_A_erase hδ hnd5 hv8A hno_B
  rcases mem_erase.mp hv10_er with ⟨h108, hv10A⟩
  rcases mem_erase.mp hv11_er with ⟨h118, hv11A⟩
  by_cases h910 : v₉ = v₁₀
  · subst h910
    have hnd8 := nodup_getElem_of_list 8 (nodup_five_add_three hnd5 (mem_sdiff.mp hv8A).2
      (mem_sdiff.mp hv9A).2 (mem_sdiff.mp hv11A).2 h89 h118.symm h1011) rfl
    exact hno (mem_triple_13 he81011) (mem_triple_12 h184) (mem_triple_13 he34) (by simp)
      (hnd8 [7, 6, 5, 1, 4, 3, 0] (by decide))
  by_cases h911 : v₉ = v₁₁
  · subst h911
    have hnd8 := nodup_getElem_of_list 8 (nodup_five_add_three hnd5 (mem_sdiff.mp hv8A).2
      (mem_sdiff.mp hv9A).2 (mem_sdiff.mp hv10A).2 h89 h108.symm h1011.symm) rfl
    exact hno (mem_triple_231 he81011) (mem_triple_12 h184) (mem_triple_13 he34)
      (by simp) (hnd8 [7, 6, 5, 1, 4, 3, 0] (by decide))
  have hnd9 := nodup_getElem_of_list 9 (nodup_five_add_four hnd5 (mem_sdiff.mp hv8A).2
    (mem_sdiff.mp hv9A).2 (mem_sdiff.mp hv10A).2 (mem_sdiff.mp hv11A).2
    h89 h108.symm h118.symm h910 h911 h1011) rfl
  exact hno (mem_triple_13 he12) (mem_triple_23 heu89) he81011 (by simp)
    (hnd9 [2, 1, 0, 6, 5, 7, 8] (by decide))

private lemma linearPathThree_subcase2a {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hδ : Fintype.card V + 5 ≤ H.minDegree) {u : V}
    (hno : ∀ {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : V}, {x₀, x₁, x₂} ∈ H.edges → {x₂, x₃, x₄} ∈ H.edges →
      {x₄, x₅, x₆} ∈ H.edges → u ∈ ({x₀, x₁, x₂, x₃, x₄, x₅, x₆} : Finset V) →
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆] : List V).Nodup → False)
    {v₁ v₂ v₃ v₄ v₈ v₉ a : V} (hnd5 : ([u, v₁, v₂, v₃, v₄] : List V).Nodup)
    (he12 : {u, v₁, v₂} ∈ H.edges) (he34 : {u, v₃, v₄} ∈ H.edges)
    (heu89 : {u, v₈, v₉} ∈ H.edges) (h1a4 : {v₁, a, v₄} ∈ H.edges)
    (hv8A : v₈ ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄})
    (hv9A : v₉ ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄})
    (haA : a ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄}) (h89 : v₈ ≠ v₉)
    (hno_B : ∀ {x y : V}, x ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} →
      y ∈ Finset.univ \ {u, v₁, v₂, v₃, v₄} → x ≠ y →
      {x, y, v₁} ∉ H.edges ∧ {x, y, v₂} ∉ H.edges ∧
      {x, y, v₃} ∉ H.edges ∧ {x, y, v₄} ∉ H.edges) : False := by
  by_cases ha8 : a = v₈
  · exact linearPathThree_subcase2a_v8 hδ hno hnd5 he12 he34 heu89 (ha8 ▸ h1a4)
      hv8A hv9A h89 hno_B
  by_cases ha9 : a = v₉
  · exact linearPathThree_subcase2a_v8 hδ hno hnd5 he12 he34 (mem_triple_23 heu89) (ha9 ▸ h1a4)
      hv9A hv8A h89.symm hno_B
  have hnd8 := nodup_getElem_of_list 8 (nodup_five_add_three hnd5 (mem_sdiff.mp hv8A).2
    (mem_sdiff.mp hv9A).2 (mem_sdiff.mp haA).2 h89 (Ne.symm ha8) (Ne.symm ha9)) rfl
  exact hno (mem_triple_12 h1a4) (mem_triple_13 he34) heu89 (by simp)
    (hnd8 [7, 1, 4, 3, 0, 5, 6] (by decide))

/-- Every `3`-uniform hypergraph on `n ≥ 8` vertices with `δ₁(H) ≥ n + 5` admits a covering by
`linearPath 3`. -/
theorem hasCovering_linearPathThree_of_minDegree_ge {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph 3 V} (hcard : 8 ≤ Fintype.card V)
    (hδ : Fintype.card V + 5 ≤ H.minDegree) :
    HasCovering (linearPath 3) H := by
  rw [hasCovering_iff]; intro u; by_contra hno
  obtain ⟨v₁, v₂, v₃, v₄, hnd5, he12, he34⟩ := extract_starTwo
    (hasStarCenterCoveringAt_two_of_minDegree_ge (H := H) (by omega) (by omega) u)
  let B : Finset V := {u, v₁, v₂, v₃, v₄}
  let A : Finset V := Finset.univ \ B
  have hno_edge : ∀ {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : V}, {x₀, x₁, x₂} ∈ H.edges →
      {x₂, x₃, x₄} ∈ H.edges → {x₄, x₅, x₆} ∈ H.edges →
      u ∈ ({x₀, x₁, x₂, x₃, x₄, x₅, x₆} : Finset V) →
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆] : List V).Nodup → False := fun h0 h1 h2 hu hnd ↦
    hno (hasCoveringAt_linearPathThree_of_edges h0 h1 h2 hu hnd)
  have hno_B : ∀ {a b : V}, a ∈ A → b ∈ A → a ≠ b →
      {a, b, v₁} ∉ H.edges ∧ {a, b, v₂} ∉ H.edges ∧
      {a, b, v₃} ∉ H.edges ∧ {a, b, v₄} ∉ H.edges := fun {a b} ha hb hab ↦ by
    have hnd := nodup_getElem_of_list 7
      (nodup_five_add_two hnd5 (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 hab) rfl
    refine ⟨fun h ↦ hno_edge h (mem_triple_231 he12) he34 (by simp)
        (hnd [5, 6, 1, 2, 0, 3, 4] (by decide)),
      fun h ↦ hno_edge h (mem_triple_13 he12) he34 (by simp)
        (hnd [5, 6, 2, 1, 0, 3, 4] (by decide)),
      fun h ↦ hno_edge h (mem_triple_231 he34) he12 (by simp)
        (hnd [5, 6, 3, 4, 0, 1, 2] (by decide)),
      fun h ↦ hno_edge h (mem_triple_13 he34) he12 (by simp)
        (hnd [5, 6, 4, 3, 0, 1, 2] (by decide))⟩
  by_cases hcase1 : ∃ a ∈ A, {u, v₁, a} ∈ H.edges ∨ {u, v₂, a} ∈ H.edges ∨
      {u, v₃, a} ∈ H.edges ∨ {u, v₄, a} ∈ H.edges
  · rcases hcase1 with ⟨v₅, hv5A, h15 | h25 | h35 | h45⟩ <;>
      obtain ⟨v₆, hv6_er, v₇, hv7_er, h67, he567⟩ :=
        exists_edge_in_A_erase hδ hnd5 hv5A hno_B <;>
      rcases mem_erase.mp hv6_er with ⟨h65, hv6A⟩ <;>
      rcases mem_erase.mp hv7_er with ⟨h75, hv7A⟩ <;>
      have hnd8 := nodup_getElem_of_list 8 (nodup_five_add_three hnd5 (mem_sdiff.mp hv5A).2
        (mem_sdiff.mp hv6A).2 (mem_sdiff.mp hv7A).2 h65.symm h75.symm h67) rfl
    · exact hno_edge (mem_triple_231 he34) h15 he567 (by simp)
        (hnd8 [3, 4, 0, 1, 5, 6, 7] (by decide))
    · exact hno_edge (mem_triple_231 he34) h25 he567 (by simp)
        (hnd8 [3, 4, 0, 2, 5, 6, 7] (by decide))
    · exact hno_edge (mem_triple_231 he12) h35 he567 (by simp)
        (hnd8 [1, 2, 0, 3, 5, 6, 7] (by decide))
    · exact hno_edge (mem_triple_231 he12) h45 he567 (by simp)
        (hnd8 [1, 2, 0, 4, 5, 6, 7] (by decide))
  · push Not at hcase1
    have hex_u : ∃ v₈ ∈ A, ∃ v₉ ∈ A, v₈ ≠ v₉ ∧ {u, v₈, v₉} ∈ H.edges := by
      by_contra hnone; push Not at hnone
      have hsub : (H.incEdges u).image (·.erase u) ⊆
          ({v₁, v₂, v₃, v₄} : Finset V).powersetCard 2 := by
        intro p hp; rcases mem_image.mp hp with ⟨e, he, rfl⟩; rw [mem_incEdges_iff] at he
        have hp2 : #(e.erase u) = 2 := by rw [card_erase_of_mem he.2, H.edge_card e he.1]
        rcases card_eq_two.mp hp2 with ⟨x, y, hxy, hpair⟩
        have hxu : x ≠ u := (mem_erase.mp (hpair ▸ mem_insert_self x {y})).1
        have hyu : y ≠ u := (mem_erase.mp (hpair ▸ mem_insert_of_mem (mem_singleton_self y))).1
        have heuxy : {u, x, y} ∈ H.edges :=
          (by rw [← insert_erase he.2, hpair] : {u, x, y} = e) ▸ he.1
        refine mem_powersetCard.mpr ⟨fun t ht ↦ ?_, hp2⟩
        rw [hpair] at ht
        by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
        · exact absurd heuxy (hnone x hxA y hyA hxy)
        · have hyB : y ∈ ({v₁, v₂, v₃, v₄} : Finset V) := by
            by_contra hy_not
            exact hyA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hyu, hy_not]⟩)
          simp only [mem_insert, mem_singleton] at hyB
          rcases hyB with rfl | rfl | rfl | rfl
          · exact absurd (mem_triple_23 heuxy) (hcase1 x hxA).1
          · exact absurd (mem_triple_23 heuxy) (hcase1 x hxA).2.1
          · exact absurd (mem_triple_23 heuxy) (hcase1 x hxA).2.2.1
          · exact absurd (mem_triple_23 heuxy) (hcase1 x hxA).2.2.2
        · have hxB : x ∈ ({v₁, v₂, v₃, v₄} : Finset V) := by
            by_contra hx_not
            exact hxA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hxu, hx_not]⟩)
          simp only [mem_insert, mem_singleton] at hxB
          rcases hxB with rfl | rfl | rfl | rfl
          · exact absurd heuxy (hcase1 y hyA).1
          · exact absurd heuxy (hcase1 y hyA).2.1
          · exact absurd heuxy (hcase1 y hyA).2.2.1
          · exact absurd heuxy (hcase1 y hyA).2.2.2
        · rcases (by simpa using ht : t = x ∨ t = y) with rfl | rfl
          · by_contra ht_not; exact hxA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hxu, ht_not]⟩)
          · by_contra ht_not; exact hyA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hyu, ht_not]⟩)
      have hle : H.degree u ≤ 6 := by
        rw [degree_eq_card_image_erase]
        refine (card_le_card hsub).trans ?_
        rw [card_powersetCard]
        exact (Nat.choose_le_choose 2 ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))))).trans (by decide)
      have := hδ.trans (H.minDegree_le_degree u); omega
    rcases hex_u with ⟨v₈, hv8A, v₉, hv9A, h89, heu89⟩
    by_cases h2a : ∃ a ∈ A, {v₁, a, v₃} ∈ H.edges ∨ {v₁, a, v₄} ∈ H.edges
    · rcases h2a with ⟨a, haA, h1a3 | h1a4⟩
      · have hB_eq : ({u, v₁, v₂, v₄, v₃} : Finset V) = B := by ext w; simp [B]; tauto
        have hnd5' : ([u, v₁, v₂, v₄, v₃] : List V).Nodup :=
          nodup_getElem_of_list 5 hnd5 rfl [0, 1, 2, 4, 3] (by decide)
        exact linearPathThree_subcase2a hδ hno_edge hnd5' he12 (mem_triple_23 he34) heu89 h1a3
          (by rw [hB_eq]; exact hv8A) (by rw [hB_eq]; exact hv9A) (by rw [hB_eq]; exact haA) h89
          fun {x y} hx hy hxy ↦ by
            have h := hno_B (by dsimp [A]; rw [← hB_eq]; exact hx)
              (by dsimp [A]; rw [← hB_eq]; exact hy) hxy
            exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
      · exact linearPathThree_subcase2a hδ hno_edge hnd5 he12 he34 heu89 h1a4
          hv8A hv9A haA h89 hno_B
    · push Not at h2a
      have hAcard : #A = Fintype.card V - 5 := by
        have hBeq : B = ([u, v₁, v₂, v₃, v₄] : List V).toFinset := by ext w; simp [B]
        have hB5 : #B = 5 := by rw [hBeq, List.toFinset_card_of_nodup hnd5]; rfl
        rw [card_sdiff_of_subset (subset_univ B), card_univ, hB5]
      have hsub : (H.incEdges v₁).image (·.erase v₁) ⊆
          ({u, v₂, v₃, v₄} : Finset V).powersetCard 2 ∪
            A.image (fun a ↦ ({v₂, a} : Finset V)) := by
        intro p hp; rcases mem_image.mp hp with ⟨e, he, rfl⟩; rw [mem_incEdges_iff] at he
        have hp2 : #(e.erase v₁) = 2 := by rw [card_erase_of_mem he.2, H.edge_card e he.1]
        rcases card_eq_two.mp hp2 with ⟨x, y, hxy, hpair⟩
        have hx1 : x ≠ v₁ := (mem_erase.mp (hpair ▸ mem_insert_self x {y})).1
        have hy1 : y ≠ v₁ := (mem_erase.mp (hpair ▸ mem_insert_of_mem (mem_singleton_self y))).1
        have he1xy : {v₁, x, y} ∈ H.edges :=
          (by rw [← insert_erase he.2, hpair] : {v₁, x, y} = e) ▸ he.1
        by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
        · exact absurd (mem_triple_231 he1xy) (hno_B hxA hyA hxy).1
        · have hyB : y ∈ ({u, v₂, v₃, v₄} : Finset V) := by
            by_contra hy_not
            simp only [mem_insert, mem_singleton, not_or] at hy_not
            exact hyA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hy1, hy_not]⟩)
          simp only [mem_insert, mem_singleton] at hyB
          rcases hyB with rfl | rfl | rfl | rfl
          · exact absurd (mem_triple_312 he1xy) (hcase1 x hxA).1
          · exact mem_union_right _ (mem_image.mpr ⟨x, hxA, by rw [hpair, pair_comm]⟩)
          · exact absurd he1xy (h2a x hxA).1
          · exact absurd he1xy (h2a x hxA).2
        · have hxB : x ∈ ({u, v₂, v₃, v₄} : Finset V) := by
            by_contra hx_not
            simp only [mem_insert, mem_singleton, not_or] at hx_not
            exact hxA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hx1, hx_not]⟩)
          simp only [mem_insert, mem_singleton] at hxB
          rcases hxB with rfl | rfl | rfl | rfl
          · exact absurd (mem_triple_12 he1xy) (hcase1 y hyA).1
          · exact mem_union_right _ (mem_image.mpr ⟨y, hyA, hpair.symm⟩)
          · exact absurd (mem_triple_23 he1xy) (h2a y hyA).1
          · exact absurd (mem_triple_23 he1xy) (h2a y hyA).2
        · refine mem_union_left _ (mem_powersetCard.mpr ⟨fun t ht ↦ ?_, hp2⟩)
          rw [hpair] at ht
          rcases (by simpa using ht : t = x ∨ t = y) with rfl | rfl
          · by_contra ht_not
            simp only [mem_insert, mem_singleton, not_or] at ht_not
            exact hxA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hx1, ht_not]⟩)
          · by_contra ht_not
            simp only [mem_insert, mem_singleton, not_or] at ht_not
            exact hyA (mem_sdiff.mpr ⟨mem_univ _, by simp [B, hy1, ht_not]⟩)
      have hle1 : #(({u, v₂, v₃, v₄} : Finset V).powersetCard 2) ≤ 6 := by
        rw [card_powersetCard]
        exact (Nat.choose_le_choose 2 ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))))).trans (by decide)
      have hle2 : #(A.image (fun a ↦ ({v₂, a} : Finset V))) ≤ Fintype.card V - 5 :=
        card_image_le.trans (by rw [hAcard])
      have hdeg1 : H.degree v₁ ≤ Fintype.card V + 1 := by
        rw [degree_eq_card_image_erase]
        have := (card_le_card hsub).trans (card_union_le _ _)
        omega
      have := hδ.trans (H.minDegree_le_degree v₁)
      omega

/-- For `n ≥ 8`, `n - 2 ≤ coveringDegThreshold n (linearPath 3) ≤ n + 4`. -/
theorem coveringDegThreshold_linearPathThree_bounds {n : ℕ} (hn : 8 ≤ n) :
    n - 2 ≤ coveringDegThreshold n (linearPath 3) ∧
      coveringDegThreshold n (linearPath 3) ≤ n + 4 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  exact ⟨sub_two_le_coveringDegThreshold_linearPath (by omega) (by omega),
    coveringDegThreshold_le_of_forall (by omega) fun _ hδ ↦
      hasCovering_linearPathThree_of_minDegree_ge (by simpa using hn)
        (by simpa using by omega)⟩

end LinearPathThreeDegree

/-! ### 5. Position-2 Linear 3-Path Covering (`Thm \ref{p32 position 2}`) -/

section LinearPathPos2

/-- Every `3`-graph on `n ≥ 8` vertices with `δ₂(H) ≥ 3` covers every vertex `u` in the
position-2 `linearPath 3` configuration (`{{u, v₁, v₂}, {u, v₃, v₄}, {v₄, v₅, v₆}}`). -/
theorem hasLinearPathPos2At_of_minCodegree_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 8 ≤ Fintype.card V) (hδ : 3 ≤ H.minCodegree) (u : V) :
    HasLinearPathPos2At H u := by
  rw [hasLinearPathPos2At_def]
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, hnd7, he12, he34, he56⟩ := extract_starThree
    (hasStarCenterCoveringAt_three_of_minCodegree_ge_three (by omega) hδ u)
  let S7 : Finset V := {u, v₁, v₂, v₃, v₄, v₅, v₆}
  have hS7_le : #S7 ≤ 7 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (Nat.succ_le_succ card_le_two)))))))))
  obtain ⟨v₇, hv7⟩ := exists_mem_of_sdiff_nonempty (S := S7) (by omega)
  have hv67 : v₆ ≠ v₇ := fun h ↦ hv7 (h ▸ by simp [S7])
  have hco67 : 3 ≤ #(H.neighborhood {v₆, v₇}) := by
    rw [card_neighborhood_eq_codegree (by omega) (card_pair hv67)]
    exact hδ.trans (H.minCodegree_le_codegree (card_pair hv67))
  have hex_w : ∃ w ∈ H.neighborhood {v₆, v₇}, w ≠ u ∧ w ≠ v₅ := by
    by_contra hnone; push Not at hnone
    have hsub : H.neighborhood {v₆, v₇} ⊆ ({u, v₅} : Finset V) := fun w hw ↦ by
      by_cases hwu : w = u
      · simp [hwu]
      · simp [hnone w hw hwu]
    have := (card_le_card hsub).trans card_le_two
    omega
  rcases hex_w with ⟨w, hw_nh, hwu, hw5⟩
  have hw_mem := (mem_neighborhood_iff_insert (by omega) (card_pair hv67)).mp hw_nh
  simp only [mem_insert, mem_singleton, not_or] at hw_mem
  have he67w : {v₆, v₇, w} ∈ H.edges := mem_triple_231 hw_mem.2
  have hnd8 : ([u, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : List V).Nodup := by
    change ([u, v₁, v₂, v₃, v₄, v₅, v₆] ++ [v₇]).Nodup
    refine List.nodup_append.mpr ⟨hnd7, List.nodup_singleton v₇, fun x hx y hy heq ↦ ?_⟩
    subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [← hy] at hv7; exact hv7 (by simpa [S7, mem_insert, mem_singleton] using hx)
  have hnd_list := nodup_getElem_of_list 8 hnd8 rfl
  by_cases hw1 : w = v₁
  · rw [hw1] at he67w
    exact ⟨v₃, v₄, v₅, v₆, v₇, v₁, hnd_list [0, 3, 4, 5, 6, 7, 1] (by decide), he34, he56, he67w⟩
  by_cases hw2 : w = v₂
  · rw [hw2] at he67w
    exact ⟨v₃, v₄, v₅, v₆, v₇, v₂, hnd_list [0, 3, 4, 5, 6, 7, 2] (by decide), he34, he56, he67w⟩
  by_cases hw3 : w = v₃
  · rw [hw3] at he67w
    exact ⟨v₁, v₂, v₅, v₆, v₇, v₃, hnd_list [0, 1, 2, 5, 6, 7, 3] (by decide), he12, he56, he67w⟩
  by_cases hw4 : w = v₄
  · rw [hw4] at he67w
    exact ⟨v₁, v₂, v₅, v₆, v₇, v₄, hnd_list [0, 1, 2, 5, 6, 7, 4] (by decide), he12, he56, he67w⟩
  have hnd9 : ([u, v₁, v₂, v₃, v₄, v₅, v₆, v₇, w] : List V).Nodup := by
    change ([u, v₁, v₂, v₃, v₄, v₅, v₆, v₇] ++ [w]).Nodup
    refine List.nodup_append.mpr ⟨hnd8, List.nodup_singleton w, fun x hx y hy heq ↦ ?_⟩
    subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [hy] at hx
    rcases hx with h | h | h | h | h | h | h | h
    · exact hwu h
    · exact hw1 h
    · exact hw2 h
    · exact hw3 h
    · exact hw4 h
    · exact hw5 h
    · exact hw_mem.1.1 h
    · exact hw_mem.1.2 h
  exact ⟨v₁, v₂, v₅, v₆, v₇, w,
    nodup_getElem_of_list 9 hnd9 rfl [0, 1, 2, 5, 6, 7, 8] (by decide), he12, he56, he67w⟩

end LinearPathPos2

/-! ### 6. General Linear `k`-Path Bounds (`Prop \ref{pk2}`) -/

section LinearPathGeneral

/-- Every `n`-vertex `3`-graph (`n ≥ 2k + 1`) with `δ₂(H) ≥ 2k - 1` admits a covering by
`linearPath k`. -/
theorem hasCovering_linearPath_of_minCodegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {k : ℕ} (hcard : 2 * k + 1 ≤ Fintype.card V)
    (hδ : 2 * k - 1 ≤ H.minCodegree) : HasCovering (linearPath k) H := by
  rw [hasCovering_iff]; intro u
  refine exists_linearPath_step u fun i hi g hginj _ ↦ ?_
  let S : Finset V := Finset.univ.image g
  have hScard : #S = 1 + 2 * i := (card_image_of_injective _ hginj).trans (by simp)
  obtain ⟨w, hwS⟩ := exists_mem_of_sdiff_nonempty (S := S) (by omega)
  let x : V := g ⟨2 * i, by omega⟩
  have hxS : x ∈ S := mem_image_of_mem g (mem_univ _)
  have hxw : x ≠ w := fun h ↦ hwS (h ▸ hxS)
  have hnh_ge : 2 * k - 1 ≤ #(H.neighborhood {x, w}) := by
    rw [card_neighborhood_eq_codegree (by omega) (card_pair hxw)]
    exact hδ.trans (H.minCodegree_le_codegree (card_pair hxw))
  have hinter_le : #(H.neighborhood {x, w} ∩ S) ≤ 2 * k - 2 := by
    have hsub : H.neighborhood {x, w} ∩ S ⊆ S.erase x := fun t ht ↦ by
      rcases mem_inter.mp ht with ⟨ht_nh, htS⟩
      have hne := ((mem_neighborhood_iff_insert (by omega) (card_pair hxw)).mp ht_nh).1
      exact mem_erase.mpr ⟨fun h ↦ hne (by simp [h]), htS⟩
    have := (card_le_card hsub).trans_eq (card_erase_of_mem hxS)
    omega
  have hdiff_pos : 0 < #(H.neighborhood {x, w} \ S) := by
    have := card_inter_add_card_sdiff (H.neighborhood {x, w}) S
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff_pos
  rcases mem_sdiff.mp hy with ⟨hy_nh, hyS⟩
  have hy_mem := (mem_neighborhood_iff_insert (by omega) (card_pair hxw)).mp hy_nh
  simp only [mem_insert, mem_singleton, not_or] at hy_mem
  exact ⟨w, y, Ne.symm hy_mem.1.2, hwS, hyS, mem_triple_231 hy_mem.2⟩

/-- For `n ≥ 2k + 1`, `coveringCodegThreshold n (linearPath k) ≤ 2k - 2`. -/
theorem coveringCodegThreshold_linearPath_le {n k : ℕ} (hn : 2 * k + 1 ≤ n) :
    coveringCodegThreshold n (linearPath k) ≤ 2 * k - 2 :=
  coveringCodegThreshold_le_of_forall fun _ hδ ↦
    hasCovering_linearPath_of_minCodegree_ge (by simpa using hn)
      (by omega : 2 * k - 1 ≤ _)

/-- Every `n`-vertex `3`-graph (`n ≥ 2k + 1`) with
`δ₁(H) ≥ (n - 1).choose 2 - (n - 2k + 1).choose 2 + 1` admits a covering by `linearPath k`. -/
theorem hasCovering_linearPath_of_minDegree_ge {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {k : ℕ} (hcard : 2 * k + 1 ≤ Fintype.card V)
    (hδ : (Fintype.card V - 1).choose 2 - (Fintype.card V - 2 * k + 1).choose 2 + 1 ≤
      H.minDegree) : HasCovering (linearPath k) H := by
  rw [hasCovering_iff]; intro u
  refine exists_linearPath_step u fun i hi g hginj _ ↦ ?_
  let S : Finset V := Finset.univ.image g
  have hScard : #S = 1 + 2 * i := (card_image_of_injective _ hginj).trans (by simp)
  let x : V := g ⟨2 * i, by omega⟩
  have hxS : x ∈ S := mem_image_of_mem g (mem_univ _)
  have hex : ∃ p ∈ (H.incEdges x).image (·.erase x), p ⊆ Finset.univ \ S := by
    by_contra hnone; push Not at hnone
    have hsub : (H.incEdges x).image (·.erase x) ⊆
        (Finset.univ.erase x).powersetCard 2 \ (Finset.univ \ S).powersetCard 2 := by
      intro p hp
      rcases mem_image.mp hp with ⟨e, he, rfl⟩
      rw [mem_incEdges_iff] at he
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨fun t ht ↦
          mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_univ _⟩,
          by rw [card_erase_of_mem he.2, H.edge_card e he.1]⟩, fun hp2 ↦ ?_⟩
      exact hnone (e.erase x) (mem_image.mpr ⟨e, mem_incEdges_iff.mpr he, rfl⟩)
        (mem_powersetCard.mp hp2).1
    have hpow_sub : (Finset.univ \ S).powersetCard 2 ⊆ (Finset.univ.erase x).powersetCard 2 :=
      powersetCard_mono fun t ht ↦ mem_erase.mpr ⟨fun h ↦ (mem_sdiff.mp ht).2 (h ▸ hxS), mem_univ _⟩
    have hdeg_le : H.degree x ≤
        (Fintype.card V - 1).choose 2 - (Fintype.card V - (1 + 2 * i)).choose 2 := by
      rw [degree_eq_card_image_erase]
      refine (card_le_card hsub).trans_eq ?_
      rw [card_sdiff_of_subset hpow_sub, card_powersetCard, card_powersetCard,
        card_erase_of_mem (mem_univ x), card_sdiff_of_subset (subset_univ S), card_univ, hScard]
    have hch_le : Fintype.card V - 2 * k + 1 ≤ Fintype.card V - (1 + 2 * i) := by omega
    have hdeg_le' : H.degree x ≤
        (Fintype.card V - 1).choose 2 - (Fintype.card V - 2 * k + 1).choose 2 :=
      hdeg_le.trans (Nat.sub_le_sub_left (Nat.choose_le_choose 2 hch_le) _)
    have := hδ.trans (H.minDegree_le_degree x)
    omega
  rcases hex with ⟨p, hp_img, hp_sub⟩
  rcases mem_image.mp hp_img with ⟨e, he, rfl⟩
  rw [mem_incEdges_iff] at he
  have hp2 : #(e.erase x) = 2 := by rw [card_erase_of_mem he.2, H.edge_card e he.1]
  rcases card_eq_two.mp hp2 with ⟨w, y, hwy, hpair⟩
  have hwS : w ∉ S := (mem_sdiff.mp (hp_sub (hpair ▸ mem_insert_self w {y}))).2
  have hyS : y ∉ S := (mem_sdiff.mp (hp_sub (hpair ▸ mem_insert_of_mem (mem_singleton_self y)))).2
  have hexwy : {x, w, y} ∈ H.edges := (by rw [← insert_erase he.2, hpair] : {x, w, y} = e) ▸ he.1
  exact ⟨w, y, hwy, hwS, hyS, hexwy⟩

/-- For `k ≥ 4` and `n ≥ 4k`, `coveringDegThreshold n (linearPath k)` satisfies
`max (n - 2) ((2k - 1).choose 2) ≤ coveringDegThreshold n (linearPath k)` and
`coveringDegThreshold n (linearPath k) ≤ (n - 1).choose 2 - (n - 2k + 1).choose 2`. -/
theorem coveringDegThreshold_linearPath_bounds {n k : ℕ} (hk : 4 ≤ k) (hn : 4 * k ≤ n) :
    max (n - 2) ((2 * k - 1).choose 2) ≤ coveringDegThreshold n (linearPath k) ∧
      coveringDegThreshold n (linearPath k) ≤
        (n - 1).choose 2 - (n - 2 * k + 1).choose 2 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  exact ⟨max_le (sub_two_le_coveringDegThreshold_linearPath (by omega) (by omega))
      (choose_le_coveringDegThreshold_linearPath (by omega) hn),
    coveringDegThreshold_le_of_forall (by omega) fun _ hδ ↦
      hasCovering_linearPath_of_minDegree_ge (by simpa using by omega) (by simpa using hδ)⟩

end LinearPathGeneral

end Papers.arxiv_2307_01647
