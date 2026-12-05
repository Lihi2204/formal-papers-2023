module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John S. Caughman, Ari J. Herman, Taiyo S.
   Terada, "The girth, odd girth, distance function, and diameter of generalized Johnson
   graphs", arXiv:2304.02864, https://arxiv.org/abs/2304.02864, DOI:
   https://doi.org/10.1016/j.disc.2017.08.022. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02864.CommonNeighbor
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Data.Finset.Fin

/-!
# Girth Bounds and Odd-Graph Girth Helpers for Generalized Johnson Graphs

This module formalizes the girth-`3` characterization, the girth-`≤ 4` bound outside the odd-graph
and `1`-regular matching regimes, and the girth helpers for odd graphs `J(2k + 1, k, 0)` in
`SimpleGraph.generalizedJohnsonGraph V k i`.

Under the standing parameter conditions `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`:

1. **Girth `3` characterization**: `(generalizedJohnsonGraph V k i).egirth = 3` (and equally
   `girth = 3`) holds if and only if `3 * (k - i) ≤ Fintype.card V`.
2. **Girth `≤ 4` bound**: whenever also `¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`,
   `generalizedJohnsonGraph V k i` contains a simple `4`-cycle, hence is not acyclic, has
   extended girth at most `4`, and has natural-number girth in `{3, 4}`.
3. **Odd-graph girth helpers**: for `2 ≤ k` and `Fintype.card V = 2 * k + 1`, the odd graph
   `generalizedJohnsonGraph V k 0` has extended girth at least `5` and at most `6` (with an
   explicit `6`-cycle), and when `Fintype.card V = 5` and `k = 2` (the Petersen graph), its
   extended girth and girth both equal `5`.

## Main declarations

- `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph_eq_three_iff`
- `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph_eq_three_iff`
- `Papers.arxiv_2304_02864.exists_four_cycle_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.not_isAcyclic_generalizedJohnsonGraph_of_ne`
- `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph_le_four`
- `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph_le_four`
- `Papers.arxiv_2304_02864.five_le_egirth_oddGraph`
- `Papers.arxiv_2304_02864.egirth_petersen_eq_five`
- `Papers.arxiv_2304_02864.egirth_oddGraph_le_six`

## Source correspondence

Corresponds to `arXiv:2304.02864` (*The girth, odd girth, distance function, and diameter of
generalized Johnson graphs* by J. S. Caughman, A. J. Herman, and T. S. Terada),
`main.tex`:
- Lemma `\label{girth3-lem}` (lines 196–202):
  `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph_eq_three_iff`,
  `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph_eq_three_iff`.
- Lemma `\label{girth4-lem}` (lines 208–235):
  `Papers.arxiv_2304_02864.exists_four_cycle_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.not_isAcyclic_generalizedJohnsonGraph_of_ne`,
  `Papers.arxiv_2304_02864.egirth_generalizedJohnsonGraph_le_four`,
  `Papers.arxiv_2304_02864.girth_generalizedJohnsonGraph_le_four`.
- Theorem `\label{girth-thm}` (lines 241–255, odd-graph girth helpers):
  `Papers.arxiv_2304_02864.five_le_egirth_oddGraph`,
  `Papers.arxiv_2304_02864.egirth_petersen_eq_five`,
  `Papers.arxiv_2304_02864.egirth_oddGraph_le_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02864

open SimpleGraph Finset

/-! ### 1. Walk and Vertex Construction Helpers -/

section Helpers

private lemma natCast_girth_eq_egirth {α : Type*} {G : SimpleGraph α} (h : ¬ G.IsAcyclic) :
    (G.girth : ℕ∞) = G.egirth := by
  refine le_antisymm natCast_girth_le_egirth ?_
  obtain ⟨_, w, hw, hlen⟩ := exists_girth_eq_length.mpr h
  exact hlen ▸ hw.egirth_le_length

private lemma threeCycleOfVertices {α : Type*} {G : SimpleGraph α} {v₀ v₁ v₂ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h20 : G.Adj v₂ v₀) :
    ∃ (a : α) (c : G.Walk a a), c.IsCycle ∧ c.length = 3 := by
  let c : G.Walk v₀ v₀ := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  refine ⟨v₀, c, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [c]⟩
  rw [Walk.isPath_def]
  simp [c, h01.ne.symm, h12.ne, h20.ne]

private lemma fourCycleOfVertices {α : Type*} {G : SimpleGraph α} {v₀ v₁ v₂ v₃ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃) :
    ∃ (a : α) (c : G.Walk a a), c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk v₀ v₀ :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  refine ⟨v₀, c, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [c]⟩
  rw [Walk.isPath_def]
  simp [c, h01.ne.symm, h12.ne, h23.ne, h30.ne, h02.symm, h13]

private lemma fiveCycleOfVertices {α : Type*} {G : SimpleGraph α} {v₀ v₁ v₂ v₃ v₄ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h40 : G.Adj v₄ v₀) (hnodup : [v₀, v₁, v₂, v₃, v₄].Nodup) :
    ∃ (a : α) (c : G.Walk a a), c.IsCycle ∧ c.length = 5 := by
  let c : G.Walk v₀ v₀ :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h40 Walk.nil))))
  refine ⟨v₀, c, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [c]⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by simp [c])]
  simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup ⊢
  tauto

private lemma sixCycleOfVertices {α : Type*} {G : SimpleGraph α} {v₀ v₁ v₂ v₃ v₄ v₅ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀) (hnodup : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup) :
    ∃ (a : α) (c : G.Walk a a), c.IsCycle ∧ c.length = 6 := by
  let c : G.Walk v₀ v₀ :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23
      (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))
  refine ⟨v₀, c, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [c]⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by simp [c])]
  simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup ⊢
  tauto

private def finVertex {n k : ℕ} (S : Finset ℕ) (hS : ∀ m ∈ S, m < n) (hk : S.card = k) :
    {s : Finset (Fin n) // s.card = k} :=
  ⟨S.attachFin hS, by simp [hk]⟩

private lemma finVertex_adj_of_inter {n k i : ℕ} (hne : k ≠ i) {S T : Finset ℕ}
    {hS : ∀ m ∈ S, m < n} {hT : ∀ m ∈ T, m < n} {hkS : S.card = k} {hkT : T.card = k}
    (hinter : (S ∩ T).card = i) :
    (generalizedJohnsonGraph (Fin n) k i).Adj (finVertex S hS hkS) (finVertex T hT hkT) := by
  rw [generalizedJohnsonGraph_adj_iff_of_ne hne]
  have hcard : ((finVertex S hS hkS).1 ∩ (finVertex T hT hkT).1).card = (S ∩ T).card := by
    change (S.attachFin hS ∩ T.attachFin hT).card = (S ∩ T).card
    rw [← Finset.card_map Fin.valEmbedding, Finset.map_inter,
      Finset.map_valEmbedding_attachFin, Finset.map_valEmbedding_attachFin]
  exact hcard.trans hinter

private lemma finVertex_ne_of_mem_notMem {n k : ℕ} {S T : Finset ℕ}
    {hS : ∀ m ∈ S, m < n} {hT : ∀ m ∈ T, m < n} {hkS : S.card = k} {hkT : T.card = k}
    {x : ℕ} (hxS : x ∈ S) (hxT : x ∉ T) :
    finVertex S hS hkS ≠ finVertex T hT hkT := by
  intro heq
  apply hxT
  have hval : S.attachFin hS = T.attachFin hT := congrArg Subtype.val heq
  have hmap : S = T := by
    simpa only [Finset.map_valEmbedding_attachFin] using
      congrArg (Finset.map Fin.valEmbedding) hval
  exact hmap ▸ hxS

end Helpers

/-! ### 2. Girth `3` Characterization -/

section GirthThree

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
extended girth of `generalizedJohnsonGraph V k i` equals `3` if and only if
`3 * (k - i) ≤ Fintype.card V`. -/
theorem egirth_generalizedJohnsonGraph_eq_three_iff (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).egirth = 3 ↔ 3 * (k - i) ≤ Fintype.card V := by
  have hki : k ≠ i := by omega
  constructor
  · intro heg
    have hnot : ¬ (generalizedJohnsonGraph V k i).IsAcyclic :=
      fun h ↦ by simp [h.egirth_eq_top] at heg
    obtain ⟨A, w, hw, hlen⟩ := exists_egirth_eq_length.mpr hnot
    have hwlen : w.length = 3 := by
      have hcast : (3 : ℕ∞) = (w.length : ℕ∞) := heg.symm.trans hlen
      exact (ENat.natCast_inj.mp hcast).symm
    have ⟨B, C, hAB, hAC, hBC⟩ : ∃ B C,
        (generalizedJohnsonGraph V k i).Adj A B ∧
        (generalizedJohnsonGraph V k i).Adj A C ∧
        (generalizedJohnsonGraph V k i).Adj B C := by
      match w with
      | .nil => simp at hwlen
      | .cons _ .nil => simp at hwlen
      | .cons _ (.cons _ .nil) => simp at hwlen
      | .cons h1 (.cons h2 (.cons h3 .nil)) => exact ⟨_, _, h1, h3.symm, h2⟩
      | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp at hwlen
    have hABi : (A.1 ∩ B.1).card = i :=
      (generalizedJohnsonGraph_adj_iff_of_ne hki A B).mp hAB
    have hcn := (exists_commonNeighbor_generalizedJohnsonGraph_iff hik h2k hne A B).mp
      ⟨C, hAC, hBC⟩
    omega
  · intro h3
    obtain ⟨A⟩ := gjVertices_nonempty (V := V) h2k
    obtain ⟨B, hABi⟩ := exists_finset_card_inter_eq hik.le (by omega) A
    have hAB : (generalizedJohnsonGraph V k i).Adj A B :=
      (generalizedJohnsonGraph_adj_iff_of_ne hki A B).mpr hABi
    have hbound : max ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) (2 * (i : ℤ) - k) ≤
        ((A.1 ∩ B.1).card : ℤ) := by
      omega
    obtain ⟨C, hAC, hBC⟩ :=
      (exists_commonNeighbor_generalizedJohnsonGraph_iff hik h2k hne A B).mpr hbound
    obtain ⟨a, c, hc, hclen⟩ := threeCycleOfVertices hAB hBC hAC.symm
    refine le_antisymm ?_ three_le_egirth
    have hle := hc.egirth_le_length
    rw [hclen] at hle
    exact hle

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
natural-number girth of `generalizedJohnsonGraph V k i` equals `3` if and only if
`3 * (k - i) ≤ Fintype.card V`. -/
theorem girth_generalizedJohnsonGraph_eq_three_iff (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).girth = 3 ↔ 3 * (k - i) ≤ Fintype.card V := by
  rw [← egirth_generalizedJohnsonGraph_eq_three_iff hik h2k hne]
  constructor
  · intro hg
    have hnot : ¬ (generalizedJohnsonGraph V k i).IsAcyclic :=
      fun h ↦ by simp [h.girth_eq_zero] at hg
    rw [← natCast_girth_eq_egirth hnot, hg]
    rfl
  · intro heg
    have hnot : ¬ (generalizedJohnsonGraph V k i).IsAcyclic :=
      fun h ↦ by simp [h.egirth_eq_top] at heg
    have hcast : ((generalizedJohnsonGraph V k i).girth : ℕ∞) = 3 :=
      (natCast_girth_eq_egirth hnot).trans heg
    exact ENat.natCast_inj.mp hcast

end GirthThree

/-! ### 3. Girth `≤ 4` Bound -/

section GirthFour

private lemma exists_four_cycle_case_one {n k i : ℕ} (hik : i < k)
    (hbound : 2 * k - i + 2 ≤ n) :
    ∃ (a : {s : Finset (Fin n) // s.card = k})
      (c : (generalizedJohnsonGraph (Fin n) k i).Walk a a), c.IsCycle ∧ c.length = 4 := by
  have hki : k ≠ i := by omega
  set m := k - i - 1
  set B₁ := Finset.Ico 4 (4 + m)
  set B₂ := Finset.Ico (4 + m) (4 + 2 * m)
  set C := Finset.Ico (4 + 2 * m) (4 + 2 * m + i)
  set S₀ := insert 0 (B₁ ∪ C)
  set S₁ := insert 1 (B₂ ∪ C)
  set S₂ := insert 2 (B₁ ∪ C)
  set S₃ := insert 3 (B₂ ∪ C)
  have hlt : ∀ S ∈ [S₀, S₁, S₂, S₃], ∀ x ∈ S, x < n := by
    intro S hS x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl <;>
      simp only [S₀, S₁, S₂, S₃, B₁, B₂, C, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Ico] at hx <;>
      omega
  have hdisj₁ : Disjoint B₁ C :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [B₁, C, Finset.mem_Ico] at hx1 hx2
      omega
  have hdisj₂ : Disjoint B₂ C :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [B₂, C, Finset.mem_Ico] at hx1 hx2
      omega
  have hk0 : S₀.card = k := by
    have hmem : 0 ∉ B₁ ∪ C := by
      simp only [B₁, C, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [Finset.card_insert_of_notMem hmem, Finset.card_union_of_disjoint hdisj₁]
    simp only [B₁, C, Nat.card_Ico]
    omega
  have hk1 : S₁.card = k := by
    have hmem : 1 ∉ B₂ ∪ C := by
      simp only [B₂, C, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [Finset.card_insert_of_notMem hmem, Finset.card_union_of_disjoint hdisj₂]
    simp only [B₂, C, Nat.card_Ico]
    omega
  have hk2 : S₂.card = k := by
    have hmem : 2 ∉ B₁ ∪ C := by
      simp only [B₁, C, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [Finset.card_insert_of_notMem hmem, Finset.card_union_of_disjoint hdisj₁]
    simp only [B₁, C, Nat.card_Ico]
    omega
  have hk3 : S₃.card = k := by
    have hmem : 3 ∉ B₂ ∪ C := by
      simp only [B₂, C, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [Finset.card_insert_of_notMem hmem, Finset.card_union_of_disjoint hdisj₂]
    simp only [B₂, C, Nat.card_Ico]
    omega
  have h01 : (S₀ ∩ S₁).card = i := by
    have hinter : S₀ ∩ S₁ = C := by
      ext x
      simp only [S₀, S₁, B₁, B₂, C, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hinter]
    simp [C]
  have h12 : (S₁ ∩ S₂).card = i := by
    have hinter : S₁ ∩ S₂ = C := by
      ext x
      simp only [S₁, S₂, B₁, B₂, C, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hinter]
    simp [C]
  have h23 : (S₂ ∩ S₃).card = i := by
    have hinter : S₂ ∩ S₃ = C := by
      ext x
      simp only [S₂, S₃, B₁, B₂, C, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hinter]
    simp [C]
  have h30 : (S₃ ∩ S₀).card = i := by
    have hinter : S₃ ∩ S₀ = C := by
      ext x
      simp only [S₃, S₀, B₁, B₂, C, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hinter]
    simp [C]
  let v₀ := finVertex S₀ (hlt S₀ (by simp)) hk0
  let v₁ := finVertex S₁ (hlt S₁ (by simp)) hk1
  let v₂ := finVertex S₂ (hlt S₂ (by simp)) hk2
  let v₃ := finVertex S₃ (hlt S₃ (by simp)) hk3
  have ha01 : (generalizedJohnsonGraph (Fin n) k i).Adj v₀ v₁ := finVertex_adj_of_inter hki h01
  have ha12 : (generalizedJohnsonGraph (Fin n) k i).Adj v₁ v₂ := finVertex_adj_of_inter hki h12
  have ha23 : (generalizedJohnsonGraph (Fin n) k i).Adj v₂ v₃ := finVertex_adj_of_inter hki h23
  have ha30 : (generalizedJohnsonGraph (Fin n) k i).Adj v₃ v₀ := finVertex_adj_of_inter hki h30
  have hne02 : v₀ ≠ v₂ := finVertex_ne_of_mem_notMem (x := 0) (by simp [S₀])
    (by simp only [S₂, B₁, C, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega)
  have hne13 : v₁ ≠ v₃ := finVertex_ne_of_mem_notMem (x := 1) (by simp [S₁])
    (by simp only [S₃, B₂, C, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]; omega)
  exact fourCycleOfVertices ha01 ha12 ha23 ha30 hne02 hne13

private lemma exists_four_cycle_case_two {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k ≤ n) :
    ∃ (a : {s : Finset (Fin n) // s.card = k})
      (c : (generalizedJohnsonGraph (Fin n) k 1).Walk a a), c.IsCycle ∧ c.length = 4 := by
  have hk1 : k ≠ 1 := by omega
  set m := k - 2
  set B₁ := Finset.Ico 4 (4 + m)
  set B₂ := Finset.Ico (4 + m) (4 + 2 * m)
  set S₀ := insert 0 (insert 1 B₁)
  set S₁ := insert 1 (insert 2 B₂)
  set S₂ := insert 2 (insert 3 B₁)
  set S₃ := insert 3 (insert 0 B₂)
  have hlt : ∀ S ∈ [S₀, S₁, S₂, S₃], ∀ x ∈ S, x < n := by
    intro S hS x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl <;>
      simp only [S₀, S₁, S₂, S₃, B₁, B₂, Finset.mem_insert, Finset.mem_Ico] at hx <;>
      omega
  have hk0 : S₀.card = k := by
    have h0 : 0 ∉ insert 1 B₁ := by simp [B₁]
    have h1 : 1 ∉ B₁ := by simp [B₁]
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1]
    simp only [B₁, Nat.card_Ico]
    omega
  have hk1_card : S₁.card = k := by
    have h1 : 1 ∉ insert 2 B₂ := by
      simp only [B₂, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h2 : 2 ∉ B₂ := by
      simp only [B₂, Finset.mem_Ico]
      omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
    simp only [B₂, Nat.card_Ico]
    omega
  have hk2 : S₂.card = k := by
    have h2 : 2 ∉ insert 3 B₁ := by simp [B₁]
    have h3 : 3 ∉ B₁ := by simp [B₁]
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3]
    simp only [B₁, Nat.card_Ico]
    omega
  have hk3 : S₃.card = k := by
    have h3 : 3 ∉ insert 0 B₂ := by
      simp only [B₂, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0 : 0 ∉ B₂ := by
      simp only [B₂, Finset.mem_Ico]
      omega
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h0]
    simp only [B₂, Nat.card_Ico]
    omega
  have h01 : (S₀ ∩ S₁).card = 1 := by
    have hinter : S₀ ∩ S₁ = {1} := by
      ext x
      simp only [S₀, S₁, B₁, B₂, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hinter, Finset.card_singleton]
  have h12 : (S₁ ∩ S₂).card = 1 := by
    have hinter : S₁ ∩ S₂ = {2} := by
      ext x
      simp only [S₁, S₂, B₁, B₂, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hinter, Finset.card_singleton]
  have h23 : (S₂ ∩ S₃).card = 1 := by
    have hinter : S₂ ∩ S₃ = {3} := by
      ext x
      simp only [S₂, S₃, B₁, B₂, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hinter, Finset.card_singleton]
  have h30 : (S₃ ∩ S₀).card = 1 := by
    have hinter : S₃ ∩ S₀ = {0} := by
      ext x
      simp only [S₃, S₀, B₁, B₂, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hinter, Finset.card_singleton]
  let v₀ := finVertex S₀ (hlt S₀ (by simp)) hk0
  let v₁ := finVertex S₁ (hlt S₁ (by simp)) hk1_card
  let v₂ := finVertex S₂ (hlt S₂ (by simp)) hk2
  let v₃ := finVertex S₃ (hlt S₃ (by simp)) hk3
  have ha01 : (generalizedJohnsonGraph (Fin n) k 1).Adj v₀ v₁ := finVertex_adj_of_inter hk1 h01
  have ha12 : (generalizedJohnsonGraph (Fin n) k 1).Adj v₁ v₂ := finVertex_adj_of_inter hk1 h12
  have ha23 : (generalizedJohnsonGraph (Fin n) k 1).Adj v₂ v₃ := finVertex_adj_of_inter hk1 h23
  have ha30 : (generalizedJohnsonGraph (Fin n) k 1).Adj v₃ v₀ := finVertex_adj_of_inter hk1 h30
  have hne02 : v₀ ≠ v₂ := finVertex_ne_of_mem_notMem (x := 0) (by simp [S₀])
    (by simp only [S₂, B₁, Finset.mem_insert, Finset.mem_Ico]; omega)
  have hne13 : v₁ ≠ v₃ := finVertex_ne_of_mem_notMem (x := 1) (by simp [S₁])
    (by simp only [S₃, B₂, Finset.mem_insert, Finset.mem_Ico]; omega)
  exact fourCycleOfVertices ha01 ha12 ha23 ha30 hne02 hne13

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, `¬ (Fintype.card V = 2 * k ∧ i = 0)`, and
`¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`, `generalizedJohnsonGraph V k i` contains a simple
`4`-cycle. -/
theorem exists_four_cycle_generalizedJohnsonGraph (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hodd : ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)) :
    ∃ (a : {s : Finset V // s.card = k})
      (c : (generalizedJohnsonGraph V k i).Walk a a), c.IsCycle ∧ c.length = 4 := by
  let iso := generalizedJohnsonGraphIso (Fintype.equivFin V).symm k i
  suffices hfin : ∃ (a : {s : Finset (Fin (Fintype.card V)) // s.card = k})
      (c : (generalizedJohnsonGraph (Fin (Fintype.card V)) k i).Walk a a),
      c.IsCycle ∧ c.length = 4 by
    obtain ⟨a, c, hc, hlen⟩ := hfin
    exact ⟨iso a, c.map iso.toHom, hc.map iso.injective, by simp [hlen]⟩
  by_cases hcase1 : 2 ≤ i ∨ 2 * k + 1 < Fintype.card V
  · exact exists_four_cycle_case_one hik (by omega)
  · have hi1 : i = 1 := by omega
    subst hi1
    exact exists_four_cycle_case_two (by omega) h2k

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, `¬ (Fintype.card V = 2 * k ∧ i = 0)`, and
`¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`, `generalizedJohnsonGraph V k i` is not acyclic. -/
theorem not_isAcyclic_generalizedJohnsonGraph_of_ne (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hodd : ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)) :
    ¬ (generalizedJohnsonGraph V k i).IsAcyclic := by
  intro hacyc
  obtain ⟨a, c, hc, _⟩ := exists_four_cycle_generalizedJohnsonGraph hik h2k hne hodd
  exact hacyc c hc

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, `¬ (Fintype.card V = 2 * k ∧ i = 0)`, and
`¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`, the extended girth of `generalizedJohnsonGraph V k i`
is at most `4`. -/
theorem egirth_generalizedJohnsonGraph_le_four (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hodd : ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).egirth ≤ 4 := by
  obtain ⟨_, c, hc, hlen⟩ := exists_four_cycle_generalizedJohnsonGraph hik h2k hne hodd
  have hle := hc.egirth_le_length
  rw [hlen] at hle
  exact hle

/-- Under `i < k`, `2 * k ≤ Fintype.card V`, `¬ (Fintype.card V = 2 * k ∧ i = 0)`, and
`¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)`, `generalizedJohnsonGraph V k i` is not acyclic and its
natural-number girth satisfies `3 ≤ girth ≤ 4`. -/
theorem girth_generalizedJohnsonGraph_le_four (hik : i < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0))
    (hodd : ¬ (Fintype.card V = 2 * k + 1 ∧ i = 0)) :
    ¬ (generalizedJohnsonGraph V k i).IsAcyclic ∧
      3 ≤ (generalizedJohnsonGraph V k i).girth ∧
      (generalizedJohnsonGraph V k i).girth ≤ 4 := by
  have hnot := not_isAcyclic_generalizedJohnsonGraph_of_ne hik h2k hne hodd
  have h4 := egirth_generalizedJohnsonGraph_le_four hik h2k hne hodd
  rw [← natCast_girth_eq_egirth hnot] at h4
  exact ⟨hnot, three_le_girth hnot, ENat.natCast_le_natCast.mp h4⟩

end GirthFour

/-! ### 4. Odd-Graph Girth Helpers -/

section OddGraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `2 ≤ k` and `Fintype.card V = 2 * k + 1`, the odd graph `generalizedJohnsonGraph V k 0`
has extended girth at least `5`. -/
theorem five_le_egirth_oddGraph {k : ℕ} (hk : 2 ≤ k) (hcard : Fintype.card V = 2 * k + 1) :
    5 ≤ (generalizedJohnsonGraph V k 0).egirth := by
  rw [le_egirth]
  intro A₀ w hw
  have h3le : 3 ≤ w.length := hw.three_le_length
  have hne3 : w.length ≠ 3 := by
    intro h3
    have hle : (generalizedJohnsonGraph V k 0).egirth ≤ 3 := by
      have hle' := hw.egirth_le_length
      rw [h3] at hle'
      exact hle'
    have heq : (generalizedJohnsonGraph V k 0).egirth = 3 := le_antisymm hle three_le_egirth
    have h3k := (egirth_generalizedJohnsonGraph_eq_three_iff (V := V) (k := k) (i := 0)
      (by omega) (by omega) (by omega)).mp heq
    omega
  have hne4 : w.length ≠ 4 := by
    intro h4
    have ⟨A₁, A₂, A₃, h01, h12, h23, h30, h13, h02⟩ : ∃ A₁ A₂ A₃,
        (generalizedJohnsonGraph V k 0).Adj A₀ A₁ ∧
        (generalizedJohnsonGraph V k 0).Adj A₁ A₂ ∧
        (generalizedJohnsonGraph V k 0).Adj A₂ A₃ ∧
        (generalizedJohnsonGraph V k 0).Adj A₃ A₀ ∧
        A₁ ≠ A₃ ∧ A₀ ≠ A₂ := by
      match w with
      | .nil => simp at h4
      | .cons _ .nil => simp at h4
      | .cons _ (.cons _ .nil) => simp at h4
      | .cons _ (.cons _ (.cons _ .nil)) => simp at h4
      | .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))) =>
        have hnodup := hw.support_nodup
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
        exact ⟨_, _, _, h01, h12, h23, h30, hnodup.1.2.1, fun h ↦ hnodup.2.1.2 h.symm⟩
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at h4
    have hki : k ≠ 0 := by omega
    rw [generalizedJohnsonGraph_adj_iff_of_ne hki] at h01 h12 h23 h30
    have hunion_gt : k + 1 ≤ (A₀.1 ∪ A₂.1).card := by
      by_contra! hle
      have hsub : A₀.1 ⊆ A₀.1 ∪ A₂.1 := Finset.subset_union_left
      have heq0 : A₀.1 = A₀.1 ∪ A₂.1 := Finset.eq_of_subset_of_card_le hsub (by rw [A₀.2]; omega)
      have hsub2 : A₂.1 ⊆ A₀.1 := heq0 ▸ Finset.subset_union_right
      have heq02 : A₂.1 = A₀.1 := Finset.eq_of_subset_of_card_le hsub2 (by rw [A₀.2, A₂.2])
      exact h02 (Subtype.ext heq02.symm)
    have hcompl_le : (A₀.1 ∪ A₂.1)ᶜ.card ≤ k := by
      rw [Finset.card_compl, hcard]
      omega
    have hA1_sub : A₁.1 ⊆ (A₀.1 ∪ A₂.1)ᶜ := by
      intro x hx1
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (hx0 | hx2)
      · exact Finset.notMem_empty x
          (Finset.card_eq_zero.mp h01 ▸ Finset.mem_inter.mpr ⟨hx0, hx1⟩)
      · exact Finset.notMem_empty x
          (Finset.card_eq_zero.mp h12 ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩)
    have hA3_sub : A₃.1 ⊆ (A₀.1 ∪ A₂.1)ᶜ := by
      intro x hx3
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (hx0 | hx2)
      · exact Finset.notMem_empty x
          (Finset.card_eq_zero.mp h30 ▸ Finset.mem_inter.mpr ⟨hx3, hx0⟩)
      · exact Finset.notMem_empty x
          (Finset.card_eq_zero.mp h23 ▸ Finset.mem_inter.mpr ⟨hx2, hx3⟩)
    have hA1_eq : A₁.1 = (A₀.1 ∪ A₂.1)ᶜ :=
      Finset.eq_of_subset_of_card_le hA1_sub (by rw [A₁.2]; exact hcompl_le)
    have hA3_eq : A₃.1 = (A₀.1 ∪ A₂.1)ᶜ :=
      Finset.eq_of_subset_of_card_le hA3_sub (by rw [A₃.2]; exact hcompl_le)
    exact h13 (Subtype.ext (hA1_eq.trans hA3_eq.symm))
  exact_mod_cast (by omega : 5 ≤ w.length)

/-- When `Fintype.card V = 5`, the Petersen graph `generalizedJohnsonGraph V 2 0` is not acyclic
and has extended girth `5` and natural-number girth `5`. -/
theorem egirth_petersen_eq_five (hcard : Fintype.card V = 5) :
    ¬ (generalizedJohnsonGraph V 2 0).IsAcyclic ∧
      (generalizedJohnsonGraph V 2 0).egirth = 5 ∧
      (generalizedJohnsonGraph V 2 0).girth = 5 := by
  let iso := generalizedJohnsonGraphIso (Fintype.equivFinOfCardEq hcard) 2 0
  have hc5 : ∃ (a : {s : Finset (Fin 5) // s.card = 2})
      (c : (generalizedJohnsonGraph (Fin 5) 2 0).Walk a a), c.IsCycle ∧ c.length = 5 := by
    let v₀ : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let v₁ : {s : Finset (Fin 5) // s.card = 2} := ⟨{2, 3}, by decide⟩
    let v₂ : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 4}, by decide⟩
    let v₃ : {s : Finset (Fin 5) // s.card = 2} := ⟨{1, 2}, by decide⟩
    let v₄ : {s : Finset (Fin 5) // s.card = 2} := ⟨{3, 4}, by decide⟩
    have h01 : (generalizedJohnsonGraph (Fin 5) 2 0).Adj v₀ v₁ :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by decide) v₀ v₁).mpr (by decide)
    have h12 : (generalizedJohnsonGraph (Fin 5) 2 0).Adj v₁ v₂ :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by decide) v₁ v₂).mpr (by decide)
    have h23 : (generalizedJohnsonGraph (Fin 5) 2 0).Adj v₂ v₃ :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by decide) v₂ v₃).mpr (by decide)
    have h34 : (generalizedJohnsonGraph (Fin 5) 2 0).Adj v₃ v₄ :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by decide) v₃ v₄).mpr (by decide)
    have h40 : (generalizedJohnsonGraph (Fin 5) 2 0).Adj v₄ v₀ :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by decide) v₄ v₀).mpr (by decide)
    have hnodup : [v₀, v₁, v₂, v₃, v₄].Nodup := by
      have hmap : ([v₀, v₁, v₂, v₃, v₄].map Subtype.val).Nodup := by decide
      exact List.Nodup.of_map Subtype.val hmap
    exact fiveCycleOfVertices h01 h12 h23 h34 h40 hnodup
  obtain ⟨a, c, hc, hlen⟩ := hc5
  have hnot_fin : ¬ (generalizedJohnsonGraph (Fin 5) 2 0).IsAcyclic := fun h ↦ h c hc
  have hnot : ¬ (generalizedJohnsonGraph V 2 0).IsAcyclic :=
    fun h ↦ hnot_fin (iso.isAcyclic_iff.mp h)
  have hle_fin : (generalizedJohnsonGraph (Fin 5) 2 0).egirth ≤ 5 := by
    have hle' := hc.egirth_le_length
    rw [hlen] at hle'
    exact hle'
  have hle : (generalizedJohnsonGraph V 2 0).egirth ≤ 5 := by
    rw [iso.egirth_eq]
    exact hle_fin
  have hge : 5 ≤ (generalizedJohnsonGraph V 2 0).egirth :=
    five_le_egirth_oddGraph (V := V) (k := 2) (by decide) hcard
  have heg : (generalizedJohnsonGraph V 2 0).egirth = 5 := le_antisymm hle hge
  have hg : (generalizedJohnsonGraph V 2 0).girth = 5 := by
    have hcast : ((generalizedJohnsonGraph V 2 0).girth : ℕ∞) = 5 :=
      (natCast_girth_eq_egirth hnot).trans heg
    exact ENat.natCast_inj.mp hcast
  exact ⟨hnot, heg, hg⟩

private def oddS (k : ℕ) : Fin 6 → Finset ℕ
  | 0 => Finset.Ico 0 k
  | 1 => Finset.Ico k (2 * k)
  | 2 => insert (2 * k) (Finset.Ico 0 (k - 1))
  | 3 => insert (k - 1) (Finset.Ico (k + 1) (2 * k))
  | 4 => insert k (Finset.Ico 0 (k - 1))
  | 5 => Finset.Ico (k + 1) (2 * k + 1)

private lemma oddS_lt {k : ℕ} (j : Fin 6) {x : ℕ} (hx : x ∈ oddS k j) : x < 2 * k + 1 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [oddS, Finset.mem_insert, Finset.mem_Ico] at hx
    omega

private lemma oddS_card {k : ℕ} (hk : 2 ≤ k) (j : Fin 6) : (oddS k j).card = k := by
  match j with
  | 0 => simp [oddS]
  | 1 => simp only [oddS, Nat.card_Ico]; omega
  | 2 =>
    have hm : 2 * k ∉ Finset.Ico 0 (k - 1) := by simp only [Finset.mem_Ico]; omega
    simp only [oddS, Finset.card_insert_of_notMem hm, Nat.card_Ico]; omega
  | 3 =>
    have hm : k - 1 ∉ Finset.Ico (k + 1) (2 * k) := by simp only [Finset.mem_Ico]; omega
    simp only [oddS, Finset.card_insert_of_notMem hm, Nat.card_Ico]; omega
  | 4 =>
    have hm : k ∉ Finset.Ico 0 (k - 1) := by simp only [Finset.mem_Ico]; omega
    simp only [oddS, Finset.card_insert_of_notMem hm, Nat.card_Ico]; omega
  | 5 => simp only [oddS, Nat.card_Ico]; omega

private lemma oddS_inter_next {k : ℕ} (hk : 2 ≤ k) (j : Fin 6) :
    (oddS k j ∩ oddS k (j + 1)).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_)
  match j with
  | 0 =>
    change x ∈ oddS k 0 ∩ oddS k 1 at hx
    simp only [oddS, Finset.mem_inter, Finset.mem_Ico] at hx; omega
  | 1 =>
    change x ∈ oddS k 1 ∩ oddS k 2 at hx
    simp only [oddS, Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico] at hx; omega
  | 2 =>
    change x ∈ oddS k 2 ∩ oddS k 3 at hx
    simp only [oddS, Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico] at hx; omega
  | 3 =>
    change x ∈ oddS k 3 ∩ oddS k 4 at hx
    simp only [oddS, Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico] at hx; omega
  | 4 =>
    change x ∈ oddS k 4 ∩ oddS k 5 at hx
    simp only [oddS, Finset.mem_inter, Finset.mem_insert, Finset.mem_Ico] at hx; omega
  | 5 =>
    change x ∈ oddS k 5 ∩ oddS k 0 at hx
    simp only [oddS, Finset.mem_inter, Finset.mem_Ico] at hx; omega

private def oddV {k : ℕ} (hk : 2 ≤ k) (j : Fin 6) :
    {s : Finset (Fin (2 * k + 1)) // s.card = k} :=
  finVertex (oddS k j) (fun _ hx ↦ oddS_lt j hx) (oddS_card hk j)

private lemma oddV_adj_next {k : ℕ} (hk : 2 ≤ k) (j : Fin 6) :
    (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).Adj (oddV hk j) (oddV hk (j + 1)) :=
  finVertex_adj_of_inter (by omega) (oddS_inter_next hk j)

private lemma oddV_inj {k : ℕ} (hk : 2 ≤ k) : Function.Injective (oddV hk) := by
  let tag : Fin 6 → Bool × Bool × Bool × Bool
    | 0 => (true, true, false, false)
    | 1 => (false, false, true, false)
    | 2 => (true, false, false, true)
    | 3 => (false, true, false, false)
    | 4 => (true, false, true, false)
    | 5 => (false, false, false, true)
  have hspec : ∀ a : Fin 6,
      (0 ∈ oddS k a ↔ (tag a).1 = true) ∧
      (k - 1 ∈ oddS k a ↔ (tag a).2.1 = true) ∧
      (k ∈ oddS k a ↔ (tag a).2.2.1 = true) ∧
      (2 * k ∈ oddS k a ↔ (tag a).2.2.2 = true) := by
    intro a
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp [oddS, tag]
      omega
  have htag_inj : ∀ a b : Fin 6, tag a = tag b → a = b := by decide
  intro a b hab
  have hval : (oddV hk a).1 = (oddV hk b).1 := congrArg Subtype.val hab
  have hS : oddS k a = oddS k b := by
    simpa only [oddV, finVertex, Finset.map_valEmbedding_attachFin] using
      congrArg (Finset.map Fin.valEmbedding) hval
  apply htag_inj
  have ha := hspec a
  have hb := hspec b
  rw [hS] at ha
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact Bool.eq_iff_iff.mpr (ha.1.symm.trans hb.1)
  · exact Bool.eq_iff_iff.mpr (ha.2.1.symm.trans hb.2.1)
  · exact Bool.eq_iff_iff.mpr (ha.2.2.1.symm.trans hb.2.2.1)
  · exact Bool.eq_iff_iff.mpr (ha.2.2.2.symm.trans hb.2.2.2)

private lemma exists_six_cycle_oddGraph {k : ℕ} (hk : 2 ≤ k) :
    ∃ (a : {s : Finset (Fin (2 * k + 1)) // s.card = k})
      (c : (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).Walk a a),
      c.IsCycle ∧ c.length = 6 := by
  have hnodup : [oddV hk 0, oddV hk 1, oddV hk 2, oddV hk 3, oddV hk 4, oddV hk 5].Nodup := by
    change ([0, 1, 2, 3, 4, 5].map (oddV hk)).Nodup
    exact List.Nodup.map (oddV_inj hk) (by decide)
  exact sixCycleOfVertices
    (oddV_adj_next hk 0) (oddV_adj_next hk 1) (oddV_adj_next hk 2)
    (oddV_adj_next hk 3) (oddV_adj_next hk 4) (oddV_adj_next hk 5) hnodup

/-- For `2 ≤ k` and `Fintype.card V = 2 * k + 1`, the odd graph `generalizedJohnsonGraph V k 0`
is not acyclic and has extended girth at most `6`. -/
theorem egirth_oddGraph_le_six {k : ℕ} (hk : 2 ≤ k) (hcard : Fintype.card V = 2 * k + 1) :
    ¬ (generalizedJohnsonGraph V k 0).IsAcyclic ∧
      (generalizedJohnsonGraph V k 0).egirth ≤ 6 := by
  let iso := generalizedJohnsonGraphIso (Fintype.equivFinOfCardEq hcard) k 0
  obtain ⟨_, c, hc, hlen⟩ := exists_six_cycle_oddGraph hk
  have hnot_fin : ¬ (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).IsAcyclic := fun h ↦ h c hc
  have hnot : ¬ (generalizedJohnsonGraph V k 0).IsAcyclic :=
    fun h ↦ hnot_fin (iso.isAcyclic_iff.mp h)
  have hle_fin : (generalizedJohnsonGraph (Fin (2 * k + 1)) k 0).egirth ≤ 6 := by
    have hle' := hc.egirth_le_length
    rw [hlen] at hle'
    exact hle'
  have hle : (generalizedJohnsonGraph V k 0).egirth ≤ 6 := by
    rw [iso.egirth_eq]
    exact hle_fin
  exact ⟨hnot, hle⟩

end OddGraphHelpers

end Papers.arxiv_2304_02864
