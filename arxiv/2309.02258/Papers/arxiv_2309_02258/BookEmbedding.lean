module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Patrick Bachmann, Ignaz Rutter, Peter
   Stumpf, "On 3-Coloring Circle Graphs", arXiv:2309.02258, https://arxiv.org/abs/2309.02258.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02258.Defs

import Mathlib.Order.Prod.Lex.Basic

/-!
# Book Embeddings, Circle Graphs, and Cycle Graph Placements (Section 1)

This module formalizes the Section 1 equivalence between `k`-page book embeddings with a fixed
spine ordering and `k`-colorings of circle graphs (`main.tex:88-98`), together with explicit
chord-diagram placements and 3-colorability of all cycle graphs $C_k$ ($k \ge 3$).

## Main results

- `bookEmbeddingEquivColoring`: explicit bijection between `k`-page book embeddings of `G` with
  fixed spine placement `pos` and `k`-colorings of `edgeCrossingGraph G pos` (`main.tex:95-97`).
- `exists_bookEmbedding_iff_colorable`: `G` admits a `k`-page book embedding with placement `pos`
  if and only if `edgeCrossingGraph G pos` is `k`-colorable (`main.tex:88-90`).
- `edgeCrossingGraph_isCircleChordGraph`: for any finite graph `G` and injective spine placement
  `pos`, `edgeCrossingGraph G pos` is a circle graph (`main.tex:97-98`).
- `cycleGraph_isCircleChordGraph`, `cycleGraph_colorable_three`: every cycle graph $C_k$
  ($k \ge 3$) is a 3-colorable circle graph (used in Section 4 and Appendix C).
- `bookEmbedding_completeGraph_fin5`: explicit 3-page book embedding witness for $K_5$
  (Figure 1, `main.tex:99-104`).
-/

public section

namespace Papers.arxiv_2309_02258

open SimpleGraph

section BookEmbeddingEquivalence

variable {V α : Type*} [LinearOrder α]

/-- Bijection between `k`-page book embeddings of `G` with fixed spine placement `pos` and
`k`-colorings of `edgeCrossingGraph G pos` (`main.tex:88-97`). -/
def bookEmbeddingEquivColoring (G : SimpleGraph V) (pos : V → α) (k : ℕ) :
    BookEmbedding G pos k ≃ (edgeCrossingGraph G pos).Coloring (Fin k) where
  toFun b := SimpleGraph.Coloring.mk b.page (fun h ↦
    isBookEmbedding_iff.mp b.noncrossing (edgeCrossingGraph_adj.mp h))
  invFun c := ⟨fun e ↦ c e, isBookEmbedding_iff.mpr (fun _ _ h ↦
    c.valid (edgeCrossingGraph_adj.mpr h))⟩
  left_inv _ := rfl
  right_inv c := by
    ext e
    rfl

/-- `G` admits a `k`-page book embedding with fixed spine placement `pos` if and only if
`edgeCrossingGraph G pos` is `k`-colorable (`main.tex:88-90`). -/
theorem exists_bookEmbedding_iff_colorable (G : SimpleGraph V) (pos : V → α) (k : ℕ) :
    Nonempty (BookEmbedding G pos k) ↔ (edgeCrossingGraph G pos).Colorable k :=
  (bookEmbeddingEquivColoring G pos k).nonempty_congr

private lemma chordLo_lt_chordHi_of_mem_edgeSet {G : SimpleGraph V} {pos : V → α}
    (hpos : Function.Injective pos) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    chordLo pos e < chordHi pos e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := G.ne_of_adj he
    have hne' : pos u ≠ pos v := hpos.ne hne
    rw [chordLo_mk, chordHi_mk]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
    · rwa [min_eq_right hgt.le, max_eq_left hgt.le]

private lemma edge_eq_of_chordLo_chordHi_eq {pos : V → α} (hpos : Function.Injective pos)
    {e₁ e₂ : Sym2 V} (hlo : chordLo pos e₁ = chordLo pos e₂)
    (hhi : chordHi pos e₁ = chordHi pos e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      simp only [chordLo_mk, chordHi_mk] at hlo hhi
      rcases le_total (pos u₁) (pos v₁) with h₁ | h₁ <;>
        rcases le_total (pos u₂) (pos v₂) with h₂ | h₂
      · rw [min_eq_left h₁, min_eq_left h₂] at hlo
        rw [max_eq_right h₁, max_eq_right h₂] at hhi
        rw [hpos hlo, hpos hhi]
      · rw [min_eq_left h₁, min_eq_right h₂] at hlo
        rw [max_eq_right h₁, max_eq_left h₂] at hhi
        rw [hpos hlo, hpos hhi, Sym2.eq_swap]
      · rw [min_eq_right h₁, min_eq_left h₂] at hlo
        rw [max_eq_left h₁, max_eq_right h₂] at hhi
        rw [hpos hlo, hpos hhi, Sym2.eq_swap]
      · rw [min_eq_right h₁, min_eq_right h₂] at hlo
        rw [max_eq_left h₁, max_eq_left h₂] at hhi
        rw [hpos hlo, hpos hhi]

private lemma lex_lt_fst_le {β : Type*} [LinearOrder β] {a₁ a₂ : α} {b₁ b₂ : β}
    (h : toLex (a₁, b₁) < toLex (a₂, b₂)) : a₁ ≤ a₂ := by
  rw [Prod.Lex.lt_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- For any finite graph `G` with an injective spine placement `pos : V → α`, the edge-crossing
graph `edgeCrossingGraph G pos` is a circle graph (`main.tex:97-98`). -/
theorem edgeCrossingGraph_isCircleChordGraph [Finite V] (G : SimpleGraph V) (pos : V → α)
    (hpos : Function.Injective pos) :
    IsCircleChordGraph (edgeCrossingGraph G pos) := by
  let L : G.edgeSet → α ×ₗ Bool ×ₗ αᵒᵈ := fun e ↦
    toLex (chordLo pos e.1, toLex (true, OrderDual.toDual (chordHi pos e.1)))
  let R : G.edgeSet → α ×ₗ Bool ×ₗ αᵒᵈ := fun e ↦
    toLex (chordHi pos e.1, toLex (false, OrderDual.toDual (chordLo pos e.1)))
  have hplace : IsCircleChordPlacement (edgeCrossingGraph G pos) L R := by
    rw [isCircleChordPlacement_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro e
      rw [Prod.Lex.lt_iff]
      exact Or.inl (chordLo_lt_chordHi_of_mem_edgeSet hpos e.2)
    · rintro (e₁ | e₁) (e₂ | e₂) heq
      · simp only [Sum.elim_inl, L, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] at heq
        exact congrArg Sum.inl (Subtype.ext (edge_eq_of_chordLo_chordHi_eq hpos heq.1 heq.2))
      · simp only [Sum.elim_inl, Sum.elim_inr, L, R, EmbeddingLike.apply_eq_iff_eq,
          Prod.mk.injEq] at heq
        exact absurd heq.2.1 (by decide)
      · simp only [Sum.elim_inl, Sum.elim_inr, L, R, EmbeddingLike.apply_eq_iff_eq,
          Prod.mk.injEq] at heq
        exact absurd heq.2.1 (by decide)
      · simp only [Sum.elim_inr, R, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] at heq
        exact congrArg Sum.inr (Subtype.ext (edge_eq_of_chordLo_chordHi_eq hpos heq.2 heq.1))
    · intro e₁ e₂ _
      rw [edgeCrossingGraph_adj, isChordCrossing_iff, chordsAlternate_iff, chordsAlternate_iff]
      have hdir : ∀ x y : G.edgeSet,
          (chordLo pos x.1 < chordLo pos y.1 ∧ chordLo pos y.1 < chordHi pos x.1 ∧
            chordHi pos x.1 < chordHi pos y.1) ↔
            (L x < L y ∧ L y < R x ∧ R x < R y) := by
        intro x y
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Prod.Lex.lt_iff.mpr (Or.inl h1), Prod.Lex.lt_iff.mpr (Or.inl h2),
            Prod.Lex.lt_iff.mpr (Or.inl h3)⟩
        · rintro ⟨h1, h2, h3⟩
          have ha : chordLo pos x.1 ≤ chordLo pos y.1 := lex_lt_fst_le h1
          have hm : chordLo pos y.1 ≤ chordHi pos x.1 := lex_lt_fst_le h2
          have hb : chordHi pos x.1 ≤ chordHi pos y.1 := lex_lt_fst_le h3
          refine ⟨lt_of_le_of_ne ha ?_, lt_of_le_of_ne hm ?_, lt_of_le_of_ne hb ?_⟩
          · intro heq
            simp only [L, Prod.Lex.lt_iff] at h1
            rcases h1 with hlt | ⟨_, h1'⟩
            · exact lt_irrefl _ (heq ▸ hlt)
            · rcases h1' with hlt | ⟨_, h1''⟩
              · exact lt_irrefl _ hlt
              · exact not_lt_of_ge hb (OrderDual.toDual_lt_toDual.mp h1'')
          · intro heq
            simp only [L, R, Prod.Lex.lt_iff] at h2
            rcases h2 with hlt | ⟨_, h2'⟩
            · exact lt_irrefl _ (heq ▸ hlt)
            · rcases h2' with hlt | ⟨heqb, _⟩
              · simp only [ofLex_toLex] at hlt
                exact absurd hlt (by decide)
              · simp only [ofLex_toLex] at heqb
                exact absurd heqb (by decide)
          · intro heq
            simp only [R, Prod.Lex.lt_iff] at h3
            rcases h3 with hlt | ⟨_, h3'⟩
            · exact lt_irrefl _ (heq ▸ hlt)
            · rcases h3' with hlt | ⟨_, h3''⟩
              · exact lt_irrefl _ hlt
              · exact not_lt_of_ge ha (OrderDual.toDual_lt_toDual.mp h3'')
      exact or_congr (hdir e₁ e₂) (hdir e₂ e₁)
  exact isCircleChordGraph_of_placement_linearOrder hplace

/-- Non-vacuity witness matching Figure 1 (`main.tex:99-104`): $K_5$ with its canonical spine order
admits a 3-page book embedding and its edge-crossing graph is a circle graph. -/
theorem bookEmbedding_completeGraph_fin5 :
    Nonempty (BookEmbedding (completeGraph (Fin 5)) (id : Fin 5 → Fin 5) 3) ∧
      IsCircleChordGraph (edgeCrossingGraph (completeGraph (Fin 5)) (id : Fin 5 → Fin 5)) := by
  let colPair : Fin 5 → Fin 5 → Fin 3 := fun a b ↦
    let lo := min a b
    let hi := max a b
    if (lo = 0 ∧ hi = 2) ∨ (lo = 2 ∧ hi = 4) then 0
    else if (lo = 1 ∧ hi = 3) ∨ (lo = 0 ∧ hi = 3) then 1
    else 2
  have hsymm : ∀ a b, colPair a b = colPair b a := by decide
  have hvalid : ∀ a b c d : Fin 5,
      ((min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
       (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)) →
      colPair a b ≠ colPair c d := by decide
  refine ⟨⟨⟨fun e ↦ Sym2.lift ⟨colPair, hsymm⟩ e.1, ?_⟩⟩,
    edgeCrossingGraph_isCircleChordGraph (completeGraph (Fin 5)) id Function.injective_id⟩
  rw [isBookEmbedding_iff]
  rintro ⟨e₁, _⟩ ⟨e₂, _⟩ hcross
  rw [isChordCrossing_iff, chordsAlternate_iff] at hcross
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      exact hvalid u₁ v₁ u₂ v₂ (by simpa only [chordLo_mk, chordHi_mk, id_eq] using hcross)

end BookEmbeddingEquivalence

section CycleCircleGraphs

private lemma fin_sub_val_eq_one_iff {k : ℕ} (hk : 2 ≤ k) {a b : Fin k} :
    (a - b).1 = 1 ↔ b.1 + 1 = a.1 ∨ (a.1 = 0 ∧ b.1 + 1 = k) := by
  have ha : a.1 < k := a.2
  have hb : b.1 < k := b.2
  have hsub : (a - b).1 = (k - b.1 + a.1) % k := by
    rw [Fin.sub_def]
  rw [hsub]
  by_cases hle : b.1 ≤ a.1
  · have hmod : (k - b.1 + a.1) % k = a.1 - b.1 := by
      have heq : k - b.1 + a.1 = k + (a.1 - b.1) := by lia
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by lia)]
    rw [hmod]
    constructor <;> intro h <;> lia
  · have hmod : (k - b.1 + a.1) % k = k - b.1 + a.1 := Nat.mod_eq_of_lt (by lia)
    rw [hmod]
    constructor <;> intro h <;> lia

/-- Left endpoint of the explicit circle-chord placement of `cycleGraph k` into `ℕ` for `k ≥ 4`:
vertex `k - 1` has chord `(1, 2k - 2)` and vertex `i < k - 1` has chord `(2i, 2i + 3)`. -/
def cycleChordL (k : ℕ) (i : Fin k) : ℕ :=
  if i.1 + 1 = k then 1 else 2 * i.1

/-- Right endpoint of the explicit circle-chord placement of `cycleGraph k` for `k ≥ 4`. -/
def cycleChordR (k : ℕ) (i : Fin k) : ℕ :=
  if i.1 + 1 = k then 2 * k - 2 else 2 * i.1 + 3

/-- The explicit chord placement `(cycleChordL k, cycleChordR k)` represents `cycleGraph k` for
every `k ≥ 4`. -/
theorem cycleGraph_isCircleChordPlacement {k : ℕ} (hk : 4 ≤ k) :
    IsCircleChordPlacement (SimpleGraph.cycleGraph k) (cycleChordL k) (cycleChordR k) := by
  rw [isCircleChordPlacement_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [cycleChordL, cycleChordR]
    split_ifs <;> lia
  · rintro (i | i) (j | j) heq <;>
      simp only [Sum.elim_inl, Sum.elim_inr, cycleChordL, cycleChordR] at heq
    · congr 1; apply Fin.ext; split_ifs at heq <;> lia
    · exfalso; split_ifs at heq <;> lia
    · exfalso; split_ifs at heq <;> lia
    · congr 1; apply Fin.ext; split_ifs at heq <;> lia
  · intro i j hne
    rw [SimpleGraph.cycleGraph_adj', fin_sub_val_eq_one_iff (by lia),
      fin_sub_val_eq_one_iff (by lia), chordsAlternate_iff]
    simp only [cycleChordL, cycleChordR]
    have hi : i.1 < k := i.2
    have hj : j.1 < k := j.2
    have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    split_ifs <;> lia

/-- In the cycle chord placement `(cycleChordL k, cycleChordR k)` (`k ≥ 4`), chord `u` encases
chord `v` if and only if `u` is the closing chord `k - 1` and `1 ≤ v.1` with `v.1 + 2 < k`. -/
theorem encases_cycleChord_iff {k : ℕ} (hk : 4 ≤ k) (u v : Fin k) :
    Encases (cycleChordL k) (cycleChordR k) u v ↔
      u.1 + 1 = k ∧ 1 ≤ v.1 ∧ v.1 + 2 < k := by
  rw [encases_iff]
  simp only [cycleChordL, cycleChordR]
  have hu : u.1 < k := u.2
  have hv : v.1 < k := v.2
  split_ifs <;> lia

/-- Every cycle graph `cycleGraph k` with `k ≥ 3` is a circle graph. -/
theorem cycleGraph_isCircleChordGraph {k : ℕ} (hk : 3 ≤ k) :
    IsCircleChordGraph (SimpleGraph.cycleGraph k) := by
  by_cases hk4 : 4 ≤ k
  · exact isCircleChordGraph_of_placement_linearOrder (cycleGraph_isCircleChordPlacement hk4)
  · have hk3 : k = 3 := by lia
    subst hk3
    have hplace : IsCircleChordPlacement (SimpleGraph.cycleGraph 3)
        (fun i : Fin 3 ↦ i.1) (fun i : Fin 3 ↦ i.1 + 3) := by
      rw [isCircleChordPlacement_iff]
      refine ⟨fun _ ↦ by lia, ?_, ?_⟩
      · rintro (u | u) (v | v) h <;> fin_cases u <;> fin_cases v <;>
          simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
          first | rfl | exact absurd h (by decide)
      · intro u v hne
        rw [chordsAlternate_iff]
        fin_cases u <;> fin_cases v <;>
          first | exact (hne rfl).elim | decide
    exact isCircleChordGraph_of_placement_linearOrder hplace

/-- Every cycle graph `cycleGraph k` with `k ≥ 3` is 3-colorable. -/
theorem cycleGraph_colorable_three {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk (fun i : Fin k ↦
    if i.1 + 1 = k then (2 : Fin 3) else if i.1 % 2 = 0 then 0 else 1) ?_⟩
  intro u v huv
  rw [SimpleGraph.cycleGraph_adj', fin_sub_val_eq_one_iff (by lia),
    fin_sub_val_eq_one_iff (by lia)] at huv
  have hu : u.1 < k := u.2
  have hv : v.1 < k := v.2
  split_ifs with h1 h2 h3 h4 h5 h6 <;>
    first | decide | lia

end CycleCircleGraphs

end Papers.arxiv_2309_02258
