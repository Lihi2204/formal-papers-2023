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

public import Papers.arxiv_2309_02258.SmallSubgraphs

import Mathlib.Data.Finset.Sort

/-!
# Main Counterexample to Unger's Claim (1) — Extended Abstract Version (Section 3, Appendix A)

This module formalizes the 8-vertex circle graph `counterexample1` ($v_1, \dots, v_8$ indexed as
`0..7`) from Section 3 and Appendix A of Bachmann, Rutter, and Stumpf (`arXiv:2309.02258`,
`main.tex:228-347, 457-573`), together with its 16-endpoint chord diagram `(extChordL, extChordR)`.

## Main definitions

- `extChordL`, `extChordR`: the 16-endpoint chord diagram on `Fin 8 → Fin 16`.
- `counterexample1`: the 8-vertex, 14-edge circle graph represented by `(extChordL, extChordR)`.
- `extAssign`: the Table 2 Boolean assignment (`main.tex:336-346`) on `Sym2 (Fin 8)`.

## Main results

- `counterexample1_isCircleChordPlacement`, `counterexample1_isCircleChordGraph`: `counterexample1`
  is a circle graph with explicit chord diagram `(extChordL, extChordR)`.
- `counterexample1_connected`, `counterexample1_cliqueFree_four`: `counterexample1` satisfies the
  paper's standing assumptions (connected and $K_4$-free, `main.tex:120-123`).
- `counterexample1_not_colorable_three`: `counterexample1` is not 3-colorable (`main.tex:242-244`).
- `counterexample1_peelingLevel_iff`, `counterexample1_literalLevel_iff`: exact computation of both
  peeling levels (`{0,2}`, `{1,3,4}`, `{5,6,7}`) and literal recursive levels (`{0,2}`,
  `{1,3,4,5,6}`, `{5,6,7}`), together with the coincidence of their important-subgraph families.
- `counterexample1_exists_consistent_literal`, `counterexample1_exists_consistent_peeling`,
  `counterexample1_cnf_satisfiable`: `extAssign` is consistent for every important subgraph under
  both level definitions and satisfies the 2-SAT CNF formula $\Phi(\mathcal{G})$.
- `refutation_unger_claim1_extended_abstract`: headline refutation of Unger's Claim (1)
  (`main.tex:221-223, 231, 275-276`).
- Witness theorems for `README.md` `## Formalization Notes`: `counterexample1_adj_v2_v5`,
  `counterexample1_literalLevel_two_not_clique`, `counterexample1_paw_v1_v4_v6_v8_important`,
  `counterexample1_paw_v1_v4_v7_v8_important`, and `counterexample1_unrestricted_inconsistent`.
-/

public section

namespace Papers.arxiv_2309_02258

open SimpleGraph
open Cslib.Logic.PL

section Counterexample1Graph

/-- Left endpoints of the 8 chords (`0..7` representing $v_1, \dots, v_8$) in the Section 3
counterexample chord diagram (`main.tex:235-240, 475-506`). -/
@[expose] def extChordL : Fin 8 → Fin 16
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 8

/-- Right endpoints of the 8 chords (`0..7` representing $v_1, \dots, v_8$) in the Section 3
counterexample chord diagram (`main.tex:235-240, 475-506`). -/
@[expose] def extChordR : Fin 8 → Fin 16
  | 0 => 11
  | 1 => 7
  | 2 => 15
  | 3 => 12
  | 4 => 14
  | 5 => 9
  | 6 => 10
  | 7 => 13

/-- The 8-vertex counterexample circle graph $G$ from Section 3 (`main.tex:232-240`), with
vertices `0..7` corresponding to $v_1, \dots, v_8$. -/
@[expose] def counterexample1 : SimpleGraph (Fin 8) where
  Adj u v := ChordsAlternate (extChordL u) (extChordR u) (extChordL v) (extChordR v)
  symm := ⟨fun _ _ h ↦ chordsAlternate_symm h⟩
  loopless := ⟨fun u h ↦ by
    rw [chordsAlternate_iff] at h
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

/-- Decidable adjacency for `counterexample1`. -/
instance instDecidableRelCounterexample1Adj : DecidableRel counterexample1.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (ChordsAlternate (extChordL u) (extChordR u) (extChordL v) (extChordR v)))

/-- `(extChordL, extChordR)` is a valid circle-chord placement of `counterexample1`. -/
theorem counterexample1_isCircleChordPlacement :
    IsCircleChordPlacement counterexample1 extChordL extChordR := by
  rw [isCircleChordPlacement_iff]
  refine ⟨by decide, ?_, fun _ _ _ ↦ Iff.rfl⟩
  rintro (u | u) (v | v) h <;> fin_cases u <;> fin_cases v <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
    first | rfl | exact absurd h (by decide)

/-- `counterexample1` is a circle graph (`main.tex:233-234`). -/
theorem counterexample1_isCircleChordGraph : IsCircleChordGraph counterexample1 :=
  isCircleChordGraph_of_placement_linearOrder counterexample1_isCircleChordPlacement

/-- `counterexample1` is connected (`main.tex:122`). -/
theorem counterexample1_connected : counterexample1.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ w : Fin 8, counterexample1.Reachable 1 w := by
    intro w
    fin_cases w
    · exact (SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 1 3)).trans
        (SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 3 0))
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 1 2)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 1 3)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 1 4)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 1 5)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 1 6)
    · exact (SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 1 5)).trans
        (SimpleGraph.Adj.reachable (by decide : counterexample1.Adj 5 7))
  exact (hreach u).symm.trans (hreach v)

private lemma counterexample1_no_ordered_k4 :
    ∀ a b c d : Fin 8, a < b → b < c → c < d →
      counterexample1.Adj a b → counterexample1.Adj a c → counterexample1.Adj a d →
      counterexample1.Adj b c → counterexample1.Adj b d → counterexample1.Adj c d → False := by
  decide

/-- `counterexample1` contains no induced $K_4$ (`main.tex:122-123`). -/
theorem counterexample1_cliqueFree_four : counterexample1.CliqueFree 4 := by
  intro s hs
  have hcard : s.card = 4 := hs.2
  let e : Fin 4 ≃o s := s.orderIsoOfFin hcard
  have hlt : ∀ i j : Fin 4, i < j → (e i : Fin 8) < (e j : Fin 8) := fun i j hij ↦
    e.strictMono hij
  have hadj : ∀ i j : Fin 4, i ≠ j → counterexample1.Adj (e i) (e j) := fun i j hij ↦
    hs.1 (e i).2 (e j).2 (fun heq ↦ hij (e.injective (Subtype.ext heq)))
  exact counterexample1_no_ordered_k4 (e 0) (e 1) (e 2) (e 3)
    (hlt 0 1 (by decide)) (hlt 1 2 (by decide)) (hlt 2 3 (by decide))
    (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 0 3 (by decide))
    (hadj 1 2 (by decide)) (hadj 1 3 (by decide)) (hadj 2 3 (by decide))

/-- `counterexample1` is not 3-colorable: `{v₁, v₂, v₄, v₅}` forces `col v₁ = col v₂` and
`{v₂, v₆, v₇, v₈}` forces `col v₂ = col v₈`, contradicting `v₁ ~ v₈` (`main.tex:242-244`). -/
theorem counterexample1_not_colorable_three : ¬ counterexample1.Colorable 3 := by
  rintro ⟨col⟩
  have h01 : col 0 = col 1 := eq_color_of_diamond col (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 : col 1 = col 7 := eq_color_of_diamond col (c := 5) (d := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact col.valid (by decide : counterexample1.Adj 0 7) (h01.trans h17)

end Counterexample1Graph

section Counterexample1Levels

/-- Exact characterization of `peelingLevel extChordL extChordR`:
level 1 is `{0, 2}`, level 2 is `{1, 3, 4}`, level 3 is `{5, 6, 7}`, and higher levels are empty
(`main.tex:250-252, 471, 530`). -/
theorem counterexample1_peelingLevel_iff (k : ℕ) (v : Fin 8) :
    v ∈ peelingLevel extChordL extChordR k ↔
      (k = 1 ∧ (v = 0 ∨ v = 2)) ∨
      (k = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
      (k = 3 ∧ (v = 5 ∨ v = 6 ∨ v = 7)) := by
  have hp1 : ∀ x : Fin 8, x ∈ peeledUpTo extChordL extChordR 1 ↔ x = 0 ∨ x = 2 := by
    intro x
    rw [mem_peeledUpTo_succ, peeledUpTo_zero]
    simp only [Set.mem_empty_iff_false, false_or, imp_false]
    fin_cases x <;> decide
  have hp2 : ∀ x : Fin 8, x ∈ peeledUpTo extChordL extChordR 2 ↔
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    intro x
    rw [mem_peeledUpTo_succ]
    simp only [hp1]
    fin_cases x <;> decide
  have hp3 : ∀ x : Fin 8, x ∈ peeledUpTo extChordL extChordR 3 := by
    intro x
    rw [mem_peeledUpTo_succ]
    simp only [hp2]
    fin_cases x <;> decide
  have hp_ge3 : ∀ m ≥ 3, ∀ x : Fin 8, x ∈ peeledUpTo extChordL extChordR m :=
    fun m hm x ↦ peeledUpTo_mono extChordL extChordR hm (hp3 x)
  match k with
  | 0 => simp
  | 1 =>
    rw [mem_peelingLevel_succ, peeledUpTo_zero, hp1]
    simp
  | 2 =>
    rw [mem_peelingLevel_succ, hp2, hp1]
    fin_cases v <;> decide
  | 3 =>
    rw [mem_peelingLevel_succ, hp2]
    have hv3 := hp3 v
    simp only [hv3, true_and]
    fin_cases v <;> decide
  | k + 4 =>
    rw [mem_peelingLevel_succ]
    have hprev := hp_ge3 (k + 3) (by lia) v
    simp [hprev]

/-- Exact characterization of `inLiteralLevel extChordL extChordR` (`main.tex:209-213`):
level 1 is `{0, 2}`, level 2 is `{1, 3, 4, 5, 6}`, level 3 is `{5, 6, 7}`, and higher levels are
empty. -/
theorem counterexample1_literalLevel_iff (k : ℕ) (v : Fin 8) :
    v ∈ inLiteralLevel extChordL extChordR k ↔
      (k = 1 ∧ (v = 0 ∨ v = 2)) ∨
      (k = 2 ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
      (k = 3 ∧ (v = 5 ∨ v = 6 ∨ v = 7)) := by
  have hl1 : ∀ x : Fin 8, x ∈ inLiteralLevel extChordL extChordR 1 ↔ x = 0 ∨ x = 2 := by
    intro x
    rw [mem_inLiteralLevel_one]
    fin_cases x <;> decide
  have hl2 : ∀ x : Fin 8, x ∈ inLiteralLevel extChordL extChordR 2 ↔
      x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
    intro x
    rw [mem_inLiteralLevel_add_two]
    simp only [hl1]
    fin_cases x <;> decide
  have hl3 : ∀ x : Fin 8, x ∈ inLiteralLevel extChordL extChordR 3 ↔
      x = 5 ∨ x = 6 ∨ x = 7 := by
    intro x
    rw [mem_inLiteralLevel_add_two]
    simp only [hl2]
    fin_cases x <;> decide
  have hl4 : ∀ x : Fin 8, x ∉ inLiteralLevel extChordL extChordR 4 := by
    intro x hx
    rw [mem_inLiteralLevel_add_two] at hx
    rcases hx with ⟨u, hu, hdir⟩
    rw [hl3] at hu
    have hno : ∀ a b : Fin 8, (a = 5 ∨ a = 6 ∨ a = 7) → ¬ DirectlyEncases extChordL extChordR a b :=
      by decide
    exact hno u x hu hdir
  have hl_ge4 : ∀ d : ℕ, ∀ x : Fin 8, x ∉ inLiteralLevel extChordL extChordR (4 + d) := by
    intro d
    induction d with
    | zero => exact hl4
    | succ d ih =>
      intro x hx
      rw [show 4 + (d + 1) = (3 + d) + 2 by lia, mem_inLiteralLevel_add_two] at hx
      rcases hx with ⟨u, hu, _⟩
      exact ih u (by simpa only [show 4 + d = 3 + d + 1 by lia] using hu)
  match k with
  | 0 => simp
  | 1 => simp [hl1]
  | 2 => simp [hl2]
  | 3 => simp [hl3]
  | k + 4 =>
    have hnone := hl_ge4 k v
    rw [show 4 + k = k + 4 by lia] at hnone
    simp [hnone]

/-- Both `peelingLevel` and `inLiteralLevel` yield the exact same pair-allowance condition on
non-adjacent pairs of `counterexample1`. -/
theorem counterexample1_allowedPair_iff (u v : Fin 8) (hnadj : ¬ counterexample1.Adj u v) :
    ((∃ i ≥ 1, u ∈ inLiteralLevel extChordL extChordR i ∧
        v ∈ inLiteralLevel extChordL extChordR i) ∨
      DirectlyEncases extChordL extChordR u v ∨ DirectlyEncases extChordL extChordR v u) ↔
    ((∃ i ≥ 1, u ∈ peelingLevel extChordL extChordR i ∧
        v ∈ peelingLevel extChordL extChordR i) ∨
      DirectlyEncases extChordL extChordR u v ∨ DirectlyEncases extChordL extChordR v u) := by
  have hl : (∃ i ≥ 1, u ∈ inLiteralLevel extChordL extChordR i ∧
      v ∈ inLiteralLevel extChordL extChordR i) ↔
      ((u = 0 ∨ u = 2) ∧ (v = 0 ∨ v = 2)) ∨
      ((u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
      ((u = 5 ∨ u = 6 ∨ u = 7) ∧ (v = 5 ∨ v = 6 ∨ v = 7)) := by
    constructor
    · rintro ⟨i, _, hu, hv⟩
      rw [counterexample1_literalLevel_iff] at hu hv
      rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;>
        rcases hv with ⟨hi, hv⟩ | ⟨hi, hv⟩ | ⟨hi, hv⟩ <;>
        first | exact Or.inl ⟨hu, hv⟩ | exact Or.inr (Or.inl ⟨hu, hv⟩)
              | exact Or.inr (Or.inr ⟨hu, hv⟩) | lia
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨1, by lia, (counterexample1_literalLevel_iff 1 u).mpr (Or.inl ⟨rfl, hu⟩),
          (counterexample1_literalLevel_iff 1 v).mpr (Or.inl ⟨rfl, hv⟩)⟩
      · exact ⟨2, by lia, (counterexample1_literalLevel_iff 2 u).mpr (Or.inr (Or.inl ⟨rfl, hu⟩)),
          (counterexample1_literalLevel_iff 2 v).mpr (Or.inr (Or.inl ⟨rfl, hv⟩))⟩
      · exact ⟨3, by lia, (counterexample1_literalLevel_iff 3 u).mpr (Or.inr (Or.inr ⟨rfl, hu⟩)),
          (counterexample1_literalLevel_iff 3 v).mpr (Or.inr (Or.inr ⟨rfl, hv⟩))⟩
  have hp : (∃ i ≥ 1, u ∈ peelingLevel extChordL extChordR i ∧
      v ∈ peelingLevel extChordL extChordR i) ↔
      ((u = 0 ∨ u = 2) ∧ (v = 0 ∨ v = 2)) ∨
      ((u = 1 ∨ u = 3 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨
      ((u = 5 ∨ u = 6 ∨ u = 7) ∧ (v = 5 ∨ v = 6 ∨ v = 7)) := by
    constructor
    · rintro ⟨i, _, hu, hv⟩
      rw [counterexample1_peelingLevel_iff] at hu hv
      rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;>
        rcases hv with ⟨hi, hv⟩ | ⟨hi, hv⟩ | ⟨hi, hv⟩ <;>
        first | exact Or.inl ⟨hu, hv⟩ | exact Or.inr (Or.inl ⟨hu, hv⟩)
              | exact Or.inr (Or.inr ⟨hu, hv⟩) | lia
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact ⟨1, by lia, (counterexample1_peelingLevel_iff 1 u).mpr (Or.inl ⟨rfl, hu⟩),
          (counterexample1_peelingLevel_iff 1 v).mpr (Or.inl ⟨rfl, hv⟩)⟩
      · exact ⟨2, by lia, (counterexample1_peelingLevel_iff 2 u).mpr (Or.inr (Or.inl ⟨rfl, hu⟩)),
          (counterexample1_peelingLevel_iff 2 v).mpr (Or.inr (Or.inl ⟨rfl, hv⟩))⟩
      · exact ⟨3, by lia, (counterexample1_peelingLevel_iff 3 u).mpr (Or.inr (Or.inr ⟨rfl, hu⟩)),
          (counterexample1_peelingLevel_iff 3 v).mpr (Or.inr (Or.inr ⟨rfl, hv⟩))⟩
  rw [hl, hp]
  revert hnadj
  fin_cases u <;> fin_cases v <;> decide

/-- A cycle graph `cycleGraph k` with `k ≥ 5` contains no triangle. -/
theorem cycleGraph_no_triangle {k : ℕ} (hk : 5 ≤ k) (a b c : Fin k)
    (hab : (SimpleGraph.cycleGraph k).Adj a b)
    (hbc : (SimpleGraph.cycleGraph k).Adj b c)
    (hca : (SimpleGraph.cycleGraph k).Adj c a) : False := by
  have hstep : ∀ x y : Fin k, (SimpleGraph.cycleGraph k).Adj x y →
      y.1 + 1 = x.1 ∨ x.1 + 1 = y.1 ∨ (x.1 = 0 ∧ y.1 + 1 = k) ∨ (y.1 = 0 ∧ x.1 + 1 = k) := by
    intro x y h
    rw [SimpleGraph.cycleGraph_adj'] at h
    have hsub : ∀ p q : Fin k, (p - q).1 = 1 → q.1 + 1 = p.1 ∨ (p.1 = 0 ∧ q.1 + 1 = k) := by
      intro p q hpq
      have hp := p.2; have hq := q.2
      rw [Fin.sub_def] at hpq
      by_cases hle : q.1 ≤ p.1
      · have : (k - q.1 + p.1) % k = p.1 - q.1 := by
          rw [show k - q.1 + p.1 = k + (p.1 - q.1) by lia, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by lia)]
        lia
      · have : (k - q.1 + p.1) % k = k - q.1 + p.1 := Nat.mod_eq_of_lt (by lia)
        lia
    rcases h with h1 | h2
    · rcases hsub x y h1 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases hsub y x h2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h'))
  have h1 := hstep a b hab
  have h2 := hstep b c hbc
  have h3 := hstep c a hca
  have ha := a.2; have hb := b.2; have hc := c.2
  lia

/-- Every vertex of `cycleGraph k` (`k ≥ 5`) has two distinct neighbors. -/
theorem cycleGraph_exists_two_neighbors {k : ℕ} (hk : 5 ≤ k) (v : Fin k) :
    ∃ w₁ w₂ : Fin k, w₁ ≠ w₂ ∧
      (SimpleGraph.cycleGraph k).Adj v w₁ ∧ (SimpleGraph.cycleGraph k).Adj v w₂ := by
  have := NeZero.of_pos (show 0 < k by lia)
  have hv := v.2
  let w₁ : Fin k := ⟨(v.1 + 1) % k, Nat.mod_lt _ (by lia)⟩
  let w₂ : Fin k := ⟨(v.1 + k - 1) % k, Nat.mod_lt _ (by lia)⟩
  refine ⟨w₁, w₂, ?_, ?_, ?_⟩
  · intro heq
    have hval := congrArg Fin.val heq
    simp only [w₁, w₂] at hval
    by_cases hv0 : v.1 = 0
    · rw [hv0] at hval
      simp only [zero_add, Nat.mod_eq_of_lt (by lia : 1 < k),
        Nat.mod_eq_of_lt (by lia : k - 1 < k)] at hval
      lia
    · by_cases hvk : v.1 + 1 = k
      · rw [hvk, Nat.mod_self] at hval
        have : (v.1 + k - 1) % k = v.1 - 1 := by
          rw [show v.1 + k - 1 = k + (v.1 - 1) by lia, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by lia)]
        lia
      · have hL : (v.1 + 1) % k = v.1 + 1 := Nat.mod_eq_of_lt (by lia)
        have hR : (v.1 + k - 1) % k = v.1 - 1 := by
          rw [show v.1 + k - 1 = k + (v.1 - 1) by lia, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by lia)]
        lia
  · rw [SimpleGraph.cycleGraph_adj']
    right
    rw [Fin.sub_def]
    simp only [w₁]
    by_cases hvk : v.1 + 1 = k
    · rw [hvk, Nat.mod_self, add_zero, Nat.mod_eq_of_lt (by lia)]
      lia
    · rw [Nat.mod_eq_of_lt (by lia : v.1 + 1 < k),
        show k - v.1 + (v.1 + 1) = k + 1 by lia, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by lia)]
  · rw [SimpleGraph.cycleGraph_adj']
    left
    rw [Fin.sub_def]
    simp only [w₂]
    by_cases hv0 : v.1 = 0
    · rw [hv0, zero_add, Nat.mod_eq_of_lt (by lia : k - 1 < k),
        show k - (k - 1) + 0 = 1 by lia, Nat.mod_eq_of_lt (by lia)]
    · have : (v.1 + k - 1) % k = v.1 - 1 := by
        rw [show v.1 + k - 1 = k + (v.1 - 1) by lia, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by lia)]
      rw [this, show k - (v.1 - 1) + v.1 = k + 1 by lia, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by lia)]

private lemma counterexample1_adj_2 :
    ∀ w : Fin 8, counterexample1.Adj 2 w → w = 0 ∨ w = 1 := by decide

private lemma counterexample1_adj_4 :
    ∀ w : Fin 8, counterexample1.Adj 4 w → w = 0 ∨ w = 1 ∨ w = 3 := by decide

private lemma counterexample1_adj_5 :
    ∀ w : Fin 8, counterexample1.Adj 5 w → w = 1 ∨ w = 6 ∨ w = 7 := by decide

private lemma counterexample1_adj_6 :
    ∀ w : Fin 8, counterexample1.Adj 6 w → w = 1 ∨ w = 5 ∨ w = 7 := by decide

/-- Every induced cycle of length `k ≥ 5` in `counterexample1` contains both `0` ($v_1$) and
`7` ($v_8$) (`main.tex:569-572`). -/
theorem counterexample1_induced_cycle_ge5_mem_zero_and_seven {S : Set (Fin 8)} {k : ℕ}
    (hk : 5 ≤ k) (e : counterexample1.induce S ≃g SimpleGraph.cycleGraph k) :
    (0 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S := by
  classical
  have hcard : S.toFinset.card = k := by
    have h1 := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at h1
    simpa only [Set.toFinset_card] using h1
  have hdeg2 : ∀ v ∈ S, ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ ≠ w₂ ∧
      counterexample1.Adj v w₁ ∧ counterexample1.Adj v w₂ := by
    intro v hv
    obtain ⟨u₁, u₂, hne, hu1, hu2⟩ := cycleGraph_exists_two_neighbors hk (e ⟨v, hv⟩)
    refine ⟨(e.symm u₁ : Fin 8), (e.symm u₁).2, (e.symm u₂ : Fin 8), (e.symm u₂).2,
      fun h ↦ hne (e.symm.injective (Subtype.ext h)), ?_, ?_⟩
    · have : (counterexample1.induce S).Adj ⟨v, hv⟩ (e.symm u₁) := by
        rw [← e.map_adj_iff, e.apply_symm_apply]; exact hu1
      exact this
    · have : (counterexample1.induce S).Adj ⟨v, hv⟩ (e.symm u₂) := by
        rw [← e.map_adj_iff, e.apply_symm_apply]; exact hu2
      exact this
  have hnotri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      counterexample1.Adj a b → counterexample1.Adj b c → counterexample1.Adj c a → False := by
    intro a ha b hb c hc hab hbc hca
    exact cycleGraph_no_triangle hk (e ⟨a, ha⟩) (e ⟨b, hb⟩) (e ⟨c, hc⟩)
      (e.map_adj_iff.mpr hab) (e.map_adj_iff.mpr hbc) (e.map_adj_iff.mpr hca)
  constructor
  · by_contra h0
    have h2 : (2 : Fin 8) ∉ S := by
      intro h2s
      obtain ⟨w₁, hw1, w₂, hw2, hne, ha1, ha2⟩ := hdeg2 2 h2s
      rcases counterexample1_adj_2 w₁ ha1 with rfl | rfl
      · exact h0 hw1
      · rcases counterexample1_adj_2 w₂ ha2 with rfl | rfl
        · exact h0 hw2
        · exact hne rfl
    by_cases h1 : (1 : Fin 8) ∈ S
    · have h34 : ¬ ((3 : Fin 8) ∈ S ∧ (4 : Fin 8) ∈ S) := fun ⟨h3, h4⟩ ↦
        hnotri 1 h1 3 h3 4 h4 (by decide) (by decide) (by decide)
      have h56 : ¬ ((5 : Fin 8) ∈ S ∧ (6 : Fin 8) ∈ S) := fun ⟨h5, h6⟩ ↦
        hnotri 1 h1 5 h5 6 h6 (by decide) (by decide) (by decide)
      have h5s : S.toFinset.card ≤ 4 := by
        have hsub : S.toFinset ⊆
            (({1, 7} : Finset (Fin 8)) ∪ (S.toFinset ∩ {3, 4}) ∪ (S.toFinset ∩ {5, 6})) := by
          intro x hx
          have hxS := Set.mem_toFinset.mp hx
          simp only [Finset.mem_union, Finset.mem_inter, Set.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          fin_cases x
          · exact (h0 hxS).elim
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact (h2 hxS).elim
          · exact Or.inl (Or.inr ⟨hxS, Or.inl rfl⟩)
          · exact Or.inl (Or.inr ⟨hxS, Or.inr rfl⟩)
          · exact Or.inr ⟨hxS, Or.inl rfl⟩
          · exact Or.inr ⟨hxS, Or.inr rfl⟩
          · exact Or.inl (Or.inl (Or.inr rfl))
        have hpair_le : ∀ p q : Fin 8, ¬ (p ∈ S ∧ q ∈ S) →
            (S.toFinset ∩ ({p, q} : Finset (Fin 8))).card ≤ 1 := by
          intro p q hpq
          by_cases hp : p ∈ S
          · have hq : q ∉ S := fun hq ↦ hpq ⟨hp, hq⟩
            have hsub' : S.toFinset ∩ {p, q} ⊆ {p} := by
              intro x hx
              simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_insert,
                Finset.mem_singleton] at hx ⊢
              rcases hx.2 with rfl | rfl
              · rfl
              · exact (hq hx.1).elim
            exact (Finset.card_le_card hsub').trans (by simp)
          · have hsub' : S.toFinset ∩ {p, q} ⊆ {q} := by
              intro x hx
              simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_insert,
                Finset.mem_singleton] at hx ⊢
              rcases hx.2 with rfl | rfl
              · exact (hp hx.1).elim
              · rfl
            exact (Finset.card_le_card hsub').trans (by simp)
        have hc1 := hpair_le 3 4 h34
        have hc2 := hpair_le 5 6 h56
        have hle := Finset.card_le_card hsub
        have hu1 := Finset.card_union_le
          (({1, 7} : Finset (Fin 8)) ∪ (S.toFinset ∩ {3, 4})) (S.toFinset ∩ {5, 6})
        have hu2 := Finset.card_union_le ({1, 7} : Finset (Fin 8)) (S.toFinset ∩ {3, 4})
        have h17 : ({1, 7} : Finset (Fin 8)).card = 2 := by decide
        lia
      lia
    · have h4 : (4 : Fin 8) ∉ S := by
        intro h4s
        obtain ⟨w₁, hw1, w₂, hw2, hne, ha1, ha2⟩ := hdeg2 4 h4s
        rcases counterexample1_adj_4 w₁ ha1 with rfl | rfl | rfl
        · exact h0 hw1
        · exact h1 hw1
        · rcases counterexample1_adj_4 w₂ ha2 with rfl | rfl | rfl
          · exact h0 hw2
          · exact h1 hw2
          · exact hne rfl
      have hsub : S.toFinset ⊆ {3, 5, 6, 7} := by
        intro x hx
        have hxS := Set.mem_toFinset.mp hx
        fin_cases x
        · exact (h0 hxS).elim
        · exact (h1 hxS).elim
        · exact (h2 hxS).elim
        · decide
        · exact (h4 hxS).elim
        · decide
        · decide
        · decide
      have hle := Finset.card_le_card hsub
      have hc : ({3, 5, 6, 7} : Finset (Fin 8)).card = 4 := by decide
      lia
  · by_contra h7
    have h5 : (5 : Fin 8) ∉ S := by
      intro h5s
      obtain ⟨w₁, hw1, w₂, hw2, hne, ha1, ha2⟩ := hdeg2 5 h5s
      rcases counterexample1_adj_5 w₁ ha1 with rfl | rfl | rfl
      · rcases counterexample1_adj_5 w₂ ha2 with rfl | rfl | rfl
        · exact hne rfl
        · exact hnotri 1 hw1 5 h5s 6 hw2 (by decide) (by decide) (by decide)
        · exact h7 hw2
      · rcases counterexample1_adj_5 w₂ ha2 with rfl | rfl | rfl
        · exact hnotri 1 hw2 5 h5s 6 hw1 (by decide) (by decide) (by decide)
        · exact hne rfl
        · exact h7 hw2
      · exact h7 hw1
    have h6 : (6 : Fin 8) ∉ S := by
      intro h6s
      obtain ⟨w₁, hw1, w₂, hw2, hne, ha1, ha2⟩ := hdeg2 6 h6s
      rcases counterexample1_adj_6 w₁ ha1 with rfl | rfl | rfl
      · rcases counterexample1_adj_6 w₂ ha2 with rfl | rfl | rfl
        · exact hne rfl
        · exact h5 hw2
        · exact h7 hw2
      · exact h5 hw1
      · exact h7 hw1
    have hsub : S.toFinset ⊆ {0, 1, 2, 3, 4} := by
      intro x hx
      have hxS := Set.mem_toFinset.mp hx
      fin_cases x
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact (h5 hxS).elim
      · exact (h6 hxS).elim
      · exact (h7 hxS).elim
    have heq : S.toFinset = {0, 1, 2, 3, 4} := by
      apply Finset.eq_of_subset_of_card_le hsub
      have hc : ({0, 1, 2, 3, 4} : Finset (Fin 8)).card = 5 := by decide
      lia
    have h0S : (0 : Fin 8) ∈ S :=
      Set.mem_toFinset.mp (heq ▸ (by decide : (0 : Fin 8) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))))
    have h3S : (3 : Fin 8) ∈ S :=
      Set.mem_toFinset.mp (heq ▸ (by decide : (3 : Fin 8) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))))
    have h4S : (4 : Fin 8) ∈ S :=
      Set.mem_toFinset.mp (heq ▸ (by decide : (4 : Fin 8) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8))))
    exact hnotri 0 h0S 3 h3S 4 h4S (by decide) (by decide) (by decide)

/-- Under both `inLiteralLevel` and `peelingLevel`, `counterexample1` contains no induced cycle
of length `k ≥ 5` lying in two adjacent levels (`main.tex:252-254, 568-572`). -/
theorem counterexample1_no_important_cycle_ge5 {S : Set (Fin 8)} {k : ℕ} (hk : 5 ≤ k)
    (e : counterexample1.induce S ≃g SimpleGraph.cycleGraph k) :
    (∀ i ≥ 1, ¬ S ⊆ inLiteralLevel extChordL extChordR i ∪
        inLiteralLevel extChordL extChordR (i + 1)) ∧
    (∀ i ≥ 1, ¬ S ⊆ peelingLevel extChordL extChordR i ∪
        peelingLevel extChordL extChordR (i + 1)) := by
  obtain ⟨h0, h7⟩ := counterexample1_induced_cycle_ge5_mem_zero_and_seven hk e
  constructor
  · intro i _ hsub
    have h0' := hsub h0
    have h7' := hsub h7
    simp only [Set.mem_union, counterexample1_literalLevel_iff] at h0' h7'
    rcases h0' with (⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
      first | exact absurd h (by decide) | (
        rcases h7' with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨h', _⟩) | (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨h', _⟩) <;>
          first | exact absurd h' (by decide) | lia)
  · intro i _ hsub
    have h0' := hsub h0
    have h7' := hsub h7
    simp only [Set.mem_union, counterexample1_peelingLevel_iff] at h0' h7'
    rcases h0' with (⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;>
      first | exact absurd h (by decide) | (
        rcases h7' with (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨h', _⟩) | (⟨_, h'⟩ | ⟨_, h'⟩ | ⟨h', _⟩) <;>
          first | exact absurd h' (by decide) | lia)

/-- The literal recursive levels (`main.tex:209-213`) and the peeling levels produce the exact same
family of extended-abstract important subgraphs on `counterexample1`. -/
theorem counterexample1_importantSubgraphsExt_eq :
    importantSubgraphsExt counterexample1 extChordL extChordR
      (inLiteralLevel extChordL extChordR) =
    importantSubgraphsExt counterexample1 extChordL extChordR
      (peelingLevel extChordL extChordR) := by
  ext S
  simp only [mem_importantSubgraphsExt_iff]
  constructor
  · rintro (⟨⟨k, hk, ⟨e⟩⟩, i, hi, hsub⟩ | ⟨hsmall, hall⟩)
    · exact ((counterexample1_no_important_cycle_ge5 hk e).1 i hi hsub).elim
    · refine Or.inr ⟨hsmall, fun u v huv ↦ ?_⟩
      have hnadj : ¬ counterexample1.Adj u v := (mem_inducedCommonNeighborPairs_mk.mp huv).2.2.2.1
      exact (counterexample1_allowedPair_iff u v hnadj).mp (hall u v huv)
  · rintro (⟨⟨k, hk, ⟨e⟩⟩, i, hi, hsub⟩ | ⟨hsmall, hall⟩)
    · exact ((counterexample1_no_important_cycle_ge5 hk e).2 i hi hsub).elim
    · refine Or.inr ⟨hsmall, fun u v huv ↦ ?_⟩
      have hnadj : ¬ counterexample1.Adj u v := (mem_inducedCommonNeighborPairs_mk.mp huv).2.2.2.1
      exact (counterexample1_allowedPair_iff u v hnadj).mpr (hall u v huv)

end Counterexample1Levels

section Counterexample1Consistency

/-- The Table 2 satisfying truth assignment (`main.tex:336-346`) extended to `Sym2 (Fin 8)`:
true on `{v₁,v₂}`, `{v₁,v₇}`, `{v₃,v₄}`, `{v₄,v₆}`, `{v₅,v₇}`, `{v₅,v₈}` (and false elsewhere). -/
def extAssign : Sym2 (Fin 8) → Bool :=
  Sym2.lift ⟨fun u v ↦
    let a := min u v
    let b := max u v
    decide ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 6) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 6) ∨ (a = 4 ∧ b = 7)),
    fun u v ↦ by simp only [min_comm u v, max_comm u v]⟩

private def extAllowedPair (u v : Fin 8) : Bool :=
  let a := min u v
  let b := max u v
  decide ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 5) ∨ (a = 0 ∧ b = 6) ∨
    (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨
    (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 5) ∨ (a = 3 ∧ b = 6) ∨ (a = 4 ∧ b = 5) ∨
    (a = 4 ∧ b = 6) ∨ (a = 4 ∧ b = 7) ∨ (a = 5 ∧ b = 6) ∨ (a = 5 ∧ b = 7) ∨
    (a = 6 ∧ b = 7) ∨ a = b)

private lemma extAllowedPair_of_peeling {u v : Fin 8}
    (h : (∃ i ≥ 1, u ∈ peelingLevel extChordL extChordR i ∧
        v ∈ peelingLevel extChordL extChordR i) ∨
      DirectlyEncases extChordL extChordR u v ∨ DirectlyEncases extChordL extChordR v u) :
    extAllowedPair u v = true := by
  have hcheck : ∀ x y : Fin 8,
      (((x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2)) ∨
       ((x = 1 ∨ x = 3 ∨ x = 4) ∧ (y = 1 ∨ y = 3 ∨ y = 4)) ∨
       ((x = 5 ∨ x = 6 ∨ x = 7) ∧ (y = 5 ∨ y = 6 ∨ y = 7)) ∨
       DirectlyEncases extChordL extChordR x y ∨
       DirectlyEncases extChordL extChordR y x) →
      extAllowedPair x y = true := by
    decide
  apply hcheck u v
  rcases h with ⟨i, _, hu, hv⟩ | hdir | hdir
  · rw [counterexample1_peelingLevel_iff] at hu hv
    rcases hu with ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;>
      rcases hv with ⟨hi, hv⟩ | ⟨hi, hv⟩ | ⟨hi, hv⟩ <;>
      first | exact Or.inl ⟨hu, hv⟩ | exact Or.inr (Or.inl ⟨hu, hv⟩)
            | exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)) | lia
  · exact Or.inr (Or.inr (Or.inr (Or.inl hdir)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hdir)))

private def extAdjB (u v : Fin 8) : Bool :=
  decide (counterexample1.Adj u v)

private def extAssignB (u v : Fin 8) : Bool :=
  let a := min u v
  let b := max u v
  decide ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 6) ∨ (a = 2 ∧ b = 3) ∨
    (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 6) ∨ (a = 4 ∧ b = 7))

private lemma extAssign_eq_B (u v : Fin 8) : extAssign s(u, v) = extAssignB u v := rfl

private lemma extAssign_paw_check :
    ∀ a c d : Fin 8, c < d →
      extAdjB a c = false → extAdjB a d = false → extAdjB c d = true →
      extAllowedPair a c = true → extAllowedPair a d = true →
      (∃ b : Fin 8, extAdjB a b = true ∧ extAdjB b c = true ∧ extAdjB b d = true) →
      extAssignB a c ≠ extAssignB a d := by
  decide

private lemma extAssign_diamond_check :
    ∀ a d : Fin 8, a < d →
      extAdjB a d = false → extAllowedPair a d = true →
      (∃ b c : Fin 8, b < c ∧ extAdjB a b = true ∧ extAdjB a c = true ∧
        extAdjB b c = true ∧ extAdjB b d = true ∧ extAdjB c d = true) →
      extAssignB a d = true := by
  decide

private lemma extAssign_square_check :
    ∀ a c : Fin 8, a < c → extAdjB a c = false → extAllowedPair a c = true →
      ∀ b d : Fin 8, b < d → extAdjB b d = false → extAllowedPair b d = true →
      extAdjB a b = true → extAdjB b c = true → extAdjB c d = true → extAdjB d a = true →
      extAssignB a c = true ∨ extAssignB b d = true := by
  decide

/-- `extAssign` is realizable on every important subgraph of `counterexample1` under peeling
levels (`main.tex:246-276`). -/
theorem counterexample1_extAssign_realizable_peeling :
    ∀ S ∈ importantSubgraphsExt counterexample1 extChordL extChordR
        (peelingLevel extChordL extChordR),
      IsRealizable (counterexample1.induce S)
        (commonNeighborPairs (counterexample1.induce S))
        (fun p ↦ extAssign (p.1.map Subtype.val)) := by
  intro S hS
  rw [mem_importantSubgraphsExt_iff] at hS
  rcases hS with ⟨⟨k, hk, ⟨e⟩⟩, i, hi, hsub⟩ | ⟨hsmall, hall⟩
  · exact ((counterexample1_no_important_cycle_ge5 hk e).2 i hi hsub).elim
  · rcases hsmall with h | h | h
    · obtain ⟨e⟩ := h
      rw [isRealizable_induce_of_iso_paw e extAssign, pawCNF_eval_eq_true_iff]
      let a : Fin 8 := e.symm 0
      let b : Fin 8 := e.symm 1
      let c : Fin 8 := e.symm 2
      let d : Fin 8 := e.symm 3
      have hadj : ∀ x y : Fin 4, pawGraph.Adj x y ↔
          counterexample1.Adj (e.symm x : Fin 8) (e.symm y : Fin 8) :=
        fun x y ↦ (e.symm.map_adj_iff (v := x) (w := y)).symm
      have hac_mem : s(a, c) ∈ inducedCommonNeighborPairs counterexample1 S := by
        rw [mem_inducedCommonNeighborPairs_mk]
        exact ⟨(e.symm 0).2, (e.symm 2).2,
          fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h)),
          fun h ↦ (by decide : ¬ pawGraph.Adj 0 2) ((hadj 0 2).mpr h),
          b, (e.symm 1).2, (hadj 0 1).mp (by decide), (hadj 2 1).mp (by decide)⟩
      have had_mem : s(a, d) ∈ inducedCommonNeighborPairs counterexample1 S := by
        rw [mem_inducedCommonNeighborPairs_mk]
        exact ⟨(e.symm 0).2, (e.symm 3).2,
          fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h)),
          fun h ↦ (by decide : ¬ pawGraph.Adj 0 3) ((hadj 0 3).mpr h),
          b, (e.symm 1).2, (hadj 0 1).mp (by decide), (hadj 3 1).mp (by decide)⟩
      have hcd_ne : c ≠ d :=
        fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h))
      have hab : extAdjB a b = true := decide_eq_true ((hadj 0 1).mp (by decide))
      have hac : extAdjB a c = false :=
        decide_eq_false (fun h ↦ (by decide : ¬ pawGraph.Adj 0 2) ((hadj 0 2).mpr h))
      have had : extAdjB a d = false :=
        decide_eq_false (fun h ↦ (by decide : ¬ pawGraph.Adj 0 3) ((hadj 0 3).mpr h))
      have hbc : extAdjB b c = true := decide_eq_true ((hadj 1 2).mp (by decide))
      have hbd : extAdjB b d = true := decide_eq_true ((hadj 1 3).mp (by decide))
      have hcd : extAdjB c d = true := decide_eq_true ((hadj 2 3).mp (by decide))
      have hdc : extAdjB d c = true := decide_eq_true ((hadj 3 2).mp (by decide))
      have halc := extAllowedPair_of_peeling (hall a c hac_mem)
      have hald := extAllowedPair_of_peeling (hall a d had_mem)
      simp only [extAssign_eq_B]
      rcases lt_or_gt_of_ne hcd_ne with hlt | hgt
      · exact extAssign_paw_check a c d hlt hac had hcd halc hald ⟨b, hab, hbc, hbd⟩
      · exact (extAssign_paw_check a d c hgt had hac hdc hald halc ⟨b, hab, hbd, hbc⟩).symm
    · obtain ⟨e⟩ := h
      rw [isRealizable_induce_of_iso_diamond e extAssign, diamondCNF_eval_eq_true_iff]
      let a : Fin 8 := e.symm 0
      let b : Fin 8 := e.symm 1
      let c : Fin 8 := e.symm 2
      let d : Fin 8 := e.symm 3
      have hadj : ∀ x y : Fin 4, diamondGraph.Adj x y ↔
          counterexample1.Adj (e.symm x : Fin 8) (e.symm y : Fin 8) :=
        fun x y ↦ (e.symm.map_adj_iff (v := x) (w := y)).symm
      have had_mem : s(a, d) ∈ inducedCommonNeighborPairs counterexample1 S := by
        rw [mem_inducedCommonNeighborPairs_mk]
        exact ⟨(e.symm 0).2, (e.symm 3).2,
          fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h)),
          fun h ↦ (by decide : ¬ diamondGraph.Adj 0 3) ((hadj 0 3).mpr h),
          b, (e.symm 1).2, (hadj 0 1).mp (by decide), (hadj 3 1).mp (by decide)⟩
      have had_ne : a ≠ d :=
        fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h))
      have hbc_ne : b ≠ c :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h))
      have h_ad : extAdjB a d = false :=
        decide_eq_false (fun h ↦ (by decide : ¬ diamondGraph.Adj 0 3) ((hadj 0 3).mpr h))
      have h_da : extAdjB d a = false :=
        decide_eq_false (fun h ↦ (by decide : ¬ diamondGraph.Adj 3 0) ((hadj 3 0).mpr h))
      have h_ab : extAdjB a b = true := decide_eq_true ((hadj 0 1).mp (by decide))
      have h_ac : extAdjB a c = true := decide_eq_true ((hadj 0 2).mp (by decide))
      have h_bc : extAdjB b c = true := decide_eq_true ((hadj 1 2).mp (by decide))
      have h_cb : extAdjB c b = true := decide_eq_true ((hadj 2 1).mp (by decide))
      have h_bd : extAdjB b d = true := decide_eq_true ((hadj 1 3).mp (by decide))
      have h_cd : extAdjB c d = true := decide_eq_true ((hadj 2 3).mp (by decide))
      have h_db : extAdjB d b = true := decide_eq_true ((hadj 3 1).mp (by decide))
      have h_dc : extAdjB d c = true := decide_eq_true ((hadj 3 2).mp (by decide))
      have h_ba : extAdjB b a = true := decide_eq_true ((hadj 1 0).mp (by decide))
      have h_ca : extAdjB c a = true := decide_eq_true ((hadj 2 0).mp (by decide))
      have hald := extAllowedPair_of_peeling (hall a d had_mem)
      have hald' : extAllowedPair d a = true := by
        simpa only [extAllowedPair, min_comm, max_comm, eq_comm] using hald
      rcases lt_or_gt_of_ne had_ne with hlt | hgt <;> rcases lt_or_gt_of_ne hbc_ne with hbc' | hcb'
      · exact extAssign_diamond_check a d hlt h_ad hald ⟨b, c, hbc', h_ab, h_ac, h_bc, h_bd, h_cd⟩
      · exact extAssign_diamond_check a d hlt h_ad hald ⟨c, b, hcb', h_ac, h_ab, h_cb, h_cd, h_bd⟩
      · rw [Sym2.eq_swap, extAssign_eq_B]
        exact extAssign_diamond_check d a hgt h_da hald' ⟨b, c, hbc', h_db, h_dc, h_bc, h_ba, h_ca⟩
      · rw [Sym2.eq_swap, extAssign_eq_B]
        exact extAssign_diamond_check d a hgt h_da hald' ⟨c, b, hcb', h_dc, h_db, h_cb, h_ca, h_ba⟩
    · obtain ⟨e⟩ := h
      rw [isRealizable_induce_of_iso_square e extAssign, squareCNF_eval_eq_true_iff]
      let a : Fin 8 := e.symm 0
      let b : Fin 8 := e.symm 1
      let c : Fin 8 := e.symm 2
      let d : Fin 8 := e.symm 3
      have hadj : ∀ x y : Fin 4, (SimpleGraph.cycleGraph 4).Adj x y ↔
          counterexample1.Adj (e.symm x : Fin 8) (e.symm y : Fin 8) :=
        fun x y ↦ (e.symm.map_adj_iff (v := x) (w := y)).symm
      have hac_mem : s(a, c) ∈ inducedCommonNeighborPairs counterexample1 S := by
        rw [mem_inducedCommonNeighborPairs_mk]
        exact ⟨(e.symm 0).2, (e.symm 2).2,
          fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h)),
          fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) ((hadj 0 2).mpr h),
          b, (e.symm 1).2, (hadj 0 1).mp (by decide), (hadj 2 1).mp (by decide)⟩
      have hbd_mem : s(b, d) ∈ inducedCommonNeighborPairs counterexample1 S := by
        rw [mem_inducedCommonNeighborPairs_mk]
        exact ⟨(e.symm 1).2, (e.symm 3).2,
          fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h)),
          fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3) ((hadj 1 3).mpr h),
          a, (e.symm 0).2, (hadj 1 0).mp (by decide), (hadj 3 0).mp (by decide)⟩
      have hac_ne : a ≠ c :=
        fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h))
      have hbd_ne : b ≠ d :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h))
      have h_ac : extAdjB a c = false :=
        decide_eq_false
          (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) ((hadj 0 2).mpr h))
      have h_ca : extAdjB c a = false :=
        decide_eq_false
          (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 2 0) ((hadj 2 0).mpr h))
      have h_bd : extAdjB b d = false :=
        decide_eq_false
          (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3) ((hadj 1 3).mpr h))
      have h_db : extAdjB d b = false :=
        decide_eq_false
          (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 3 1) ((hadj 3 1).mpr h))
      have h_ab : extAdjB a b = true := decide_eq_true ((hadj 0 1).mp (by decide))
      have h_ba : extAdjB b a = true := decide_eq_true ((hadj 1 0).mp (by decide))
      have h_bc : extAdjB b c = true := decide_eq_true ((hadj 1 2).mp (by decide))
      have h_cb : extAdjB c b = true := decide_eq_true ((hadj 2 1).mp (by decide))
      have h_cd : extAdjB c d = true := decide_eq_true ((hadj 2 3).mp (by decide))
      have h_dc : extAdjB d c = true := decide_eq_true ((hadj 3 2).mp (by decide))
      have h_da : extAdjB d a = true := decide_eq_true ((hadj 3 0).mp (by decide))
      have h_ad : extAdjB a d = true := decide_eq_true ((hadj 0 3).mp (by decide))
      have halac := extAllowedPair_of_peeling (hall a c hac_mem)
      have halca : extAllowedPair c a = true := by
        simpa only [extAllowedPair, min_comm, max_comm, eq_comm] using halac
      have halbd := extAllowedPair_of_peeling (hall b d hbd_mem)
      have haldb : extAllowedPair d b = true := by
        simpa only [extAllowedPair, min_comm, max_comm, eq_comm] using halbd
      rcases lt_or_gt_of_ne hac_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hbd_ne with h2 | h2
      · exact extAssign_square_check a c h1 h_ac halac b d h2 h_bd halbd h_ab h_bc h_cd h_da
      · rw [Sym2.eq_swap (a := b), extAssign_eq_B, extAssign_eq_B]
        exact extAssign_square_check a c h1 h_ac halac d b h2 h_db haldb h_ad h_dc h_cb h_ba
      · rw [Sym2.eq_swap (a := a), extAssign_eq_B, extAssign_eq_B]
        exact extAssign_square_check c a h1 h_ca halca b d h2 h_bd halbd h_cb h_ba h_ad h_dc
      · rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b), extAssign_eq_B, extAssign_eq_B]
        exact extAssign_square_check c a h1 h_ca halca d b h2 h_db haldb h_cd h_da h_ab h_bc

/-- There exists a consistent auxiliary coloring function for `counterexample1` under peeling
levels (`main.tex:273-276`). -/
theorem counterexample1_exists_consistent_peeling :
    ∃ caux : familyPairs counterexample1
        (importantSubgraphsExt counterexample1 extChordL extChordR
          (peelingLevel extChordL extChordR)) → Bool,
      IsConsistent counterexample1
        (importantSubgraphsExt counterexample1 extChordL extChordR
          (peelingLevel extChordL extChordR)) caux :=
  (exists_consistent_iff_exists_total _ _).mpr
    ⟨extAssign, counterexample1_extAssign_realizable_peeling⟩

/-- There exists a consistent auxiliary coloring function for `counterexample1` under the literal
recursive level sets of `main.tex:209-213` (`main.tex:273-276`). -/
theorem counterexample1_exists_consistent_literal :
    ∃ caux : familyPairs counterexample1
        (importantSubgraphsExt counterexample1 extChordL extChordR
          (inLiteralLevel extChordL extChordR)) → Bool,
      IsConsistent counterexample1
        (importantSubgraphsExt counterexample1 extChordL extChordR
          (inLiteralLevel extChordL extChordR)) caux := by
  rw [counterexample1_importantSubgraphsExt_eq]
  exact counterexample1_exists_consistent_peeling

/-- The 2-SAT CNF formula $\Phi(\mathcal{G})$ constructed from any finite list `𝒢` of important
subgraphs of `counterexample1` is satisfiable (`main.tex:246-276`). -/
theorem counterexample1_cnf_satisfiable (𝒢 : List (Set (Fin 8)))
    (h𝒢 : ∀ S ∈ 𝒢, S ∈ importantSubgraphsExt counterexample1 extChordL extChordR
      (inLiteralLevel extChordL extChordR)) :
    (smallFamilyCNF counterexample1 𝒢).Satisfiable := by
  have hsmall : ∀ S ∈ 𝒢, Nonempty (counterexample1.induce S ≃g pawGraph) ∨
      Nonempty (counterexample1.induce S ≃g diamondGraph) ∨
      Nonempty (counterexample1.induce S ≃g SimpleGraph.cycleGraph 4) := by
    intro S hS
    have hm := h𝒢 S hS
    rw [mem_importantSubgraphsExt_iff] at hm
    rcases hm with ⟨⟨k, hk, ⟨e⟩⟩, i, hi, hsub⟩ | ⟨hsm, _⟩
    · exact ((counterexample1_no_important_cycle_ge5 hk e).1 i hi hsub).elim
    · exact hsm
  refine ⟨extAssign, (smallFamilyCNF_eval_iff hsmall extAssign).mpr fun S hS ↦ ?_⟩
  have hm := h𝒢 S hS
  rw [counterexample1_importantSubgraphsExt_eq] at hm
  exact counterexample1_extAssign_realizable_peeling S hm

/-- **Headline Refutation of Unger's Claim (1) (Extended Abstract, Section 3, `main.tex:221-276`)**:
There exists a connected, $K_4$-free circle graph $G$ with a chord diagram $(l, r)$ that is not
3-colorable, yet admits a consistent auxiliary coloring function with respect to Unger's family of
important subgraphs under both the literal recursive level sets (`main.tex:209-213`) and the
unique peeling level partition. -/
theorem refutation_unger_claim1_extended_abstract :
    ∃ (G : SimpleGraph (Fin 8)) (l r : Fin 8 → Fin 16),
      IsCircleChordPlacement G l r ∧
      IsCircleChordGraph G ∧
      G.Connected ∧
      G.CliqueFree 4 ∧
      ¬ G.Colorable 3 ∧
      (∃ caux : familyPairs G (importantSubgraphsExt G l r (inLiteralLevel l r)) → Bool,
        IsConsistent G (importantSubgraphsExt G l r (inLiteralLevel l r)) caux) ∧
      (∃ caux : familyPairs G (importantSubgraphsExt G l r (peelingLevel l r)) → Bool,
        IsConsistent G (importantSubgraphsExt G l r (peelingLevel l r)) caux) :=
  ⟨counterexample1, extChordL, extChordR,
    counterexample1_isCircleChordPlacement,
    counterexample1_isCircleChordGraph,
    counterexample1_connected,
    counterexample1_cliqueFree_four,
    counterexample1_not_colorable_three,
    counterexample1_exists_consistent_literal,
    counterexample1_exists_consistent_peeling⟩

end Counterexample1Consistency

section Counterexample1FormalizationNotes

private def mkFin4InduceIso {n : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin 4)}
    (v₀ v₁ v₂ v₃ : Fin n)
    (hdist : v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃)
    (hadj : ∀ i j : Fin 4,
      let f : Fin 4 → Fin n | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
      G.Adj (f i) (f j) ↔ H.Adj i j) :
    G.induce ({v₀, v₁, v₂, v₃} : Set (Fin n)) ≃g H :=
  let S : Set (Fin n) := {v₀, v₁, v₂, v₃}
  let f : Fin 4 → Fin n | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  let hmem : ∀ i : Fin 4, f i ∈ S := fun i ↦ by fin_cases i <;> simp [S, f]
  let fn : Fin 4 → S := fun i ↦ ⟨f i, hmem i⟩
  let gn : S → Fin 4 := fun x ↦
    if x.1 = v₀ then 0 else if x.1 = v₁ then 1 else if x.1 = v₂ then 2 else 3
  have hleft : Function.LeftInverse fn gn := by
    rintro ⟨x, hx⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [gn, fn, f]
    · simp [gn, fn, f, hdist.1.symm]
    · simp [gn, fn, f, hdist.2.1.symm, hdist.2.2.2.1.symm]
    · simp [gn, fn, f, hdist.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.symm]
  have hright : Function.RightInverse fn gn := by
    intro i
    fin_cases i
    · simp [fn, f, gn]
    · simp [fn, f, gn, hdist.1.symm]
    · simp [fn, f, gn, hdist.2.1.symm, hdist.2.2.2.1.symm]
    · simp [fn, f, gn, hdist.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.symm]
  (RelIso.mk ⟨fn, gn, hright, hleft⟩ (fun {i j} ↦ hadj i j)).symm

/-- Formalization note witness (`main.tex:340`): `v₂` (`1`) and `v₅` (`4`) are adjacent in
`counterexample1`, so `{v₂, v₅}` does not belong to `commonNeighborPairs counterexample1` despite
appearing in Table 2. -/
theorem counterexample1_adj_v2_v5 :
    counterexample1.Adj 1 4 ∧ s((1 : Fin 8), 4) ∉ commonNeighborPairs counterexample1 := by
  refine ⟨by decide, fun h ↦ ?_⟩
  rw [mem_commonNeighborPairs_mk] at h
  exact h.2.1 (by decide)

/-- Formalization note witness (`main.tex:209-213, 471, 530`): under the literal recursive level
formula, `v₆` (`5`) and `v₇` (`6`) belong to both level 2 and level 3, so literal level 2 is not a
clique (and has size 5), whereas peeling level 2 `{v₂, v₄, v₅}` is a 3-clique. -/
theorem counterexample1_literalLevel_two_not_clique :
    (5 : Fin 8) ∈ inLiteralLevel extChordL extChordR 2 ∧
    (5 : Fin 8) ∈ inLiteralLevel extChordL extChordR 3 ∧
    ¬ counterexample1.IsClique (inLiteralLevel extChordL extChordR 2) ∧
    counterexample1.IsClique (peelingLevel extChordL extChordR 2) := by
  refine ⟨(counterexample1_literalLevel_iff 2 5).mpr (by decide),
    (counterexample1_literalLevel_iff 3 5).mpr (by decide), ?_, ?_⟩
  · intro hcl
    have h3 : (3 : Fin 8) ∈ inLiteralLevel extChordL extChordR 2 :=
      (counterexample1_literalLevel_iff 2 3).mpr (by decide)
    have h5 : (5 : Fin 8) ∈ inLiteralLevel extChordL extChordR 2 :=
      (counterexample1_literalLevel_iff 2 5).mpr (by decide)
    exact (by decide : ¬ counterexample1.Adj 3 5) (hcl h3 h5 (by decide))
  · intro u hu v hv hne
    rw [counterexample1_peelingLevel_iff] at hu hv
    have hcl : ∀ x y : Fin 8, (x = 1 ∨ x = 3 ∨ x = 4) → (y = 1 ∨ y = 3 ∨ y = 4) →
        x ≠ y → counterexample1.Adj x y := by decide
    rcases hu with ⟨h, _⟩ | ⟨_, hu⟩ | ⟨h, _⟩ <;> try lia
    rcases hv with ⟨h, _⟩ | ⟨_, hv⟩ | ⟨h, _⟩ <;> try lia
    exact hcl u v hu hv hne

/-- Formalization note witness (`main.tex:310-330, 467-506`): `{v₁, v₄, v₆, v₈}` (`{5, 7, 0, 3}`)
induces an important paw subgraph $G_{\tailtriangle}$ of `counterexample1` (omitted from Table 1(c)
and Appendix A), and `extAssign` still realizes it. -/
theorem counterexample1_paw_v1_v4_v6_v8_important :
    ({5, 7, 0, 3} : Set (Fin 8)) ∈
      importantSubgraphsExt counterexample1 extChordL extChordR
        (inLiteralLevel extChordL extChordR) := by
  rw [counterexample1_importantSubgraphsExt_eq, mem_importantSubgraphsExt_iff]
  right
  refine ⟨Or.inl ⟨mkFin4InduceIso 5 7 0 3 (by decide) (by decide)⟩, ?_⟩
  intro u v huv
  rw [mem_inducedCommonNeighborPairs_mk] at huv
  rcases huv with ⟨hu, hv, hne, hnadj, _⟩
  have hcheck : ∀ x y : Fin 8, (x = 5 ∨ x = 7 ∨ x = 0 ∨ x = 3) →
      (y = 5 ∨ y = 7 ∨ y = 0 ∨ y = 3) → x ≠ y → ¬ counterexample1.Adj x y →
      DirectlyEncases extChordL extChordR x y ∨ DirectlyEncases extChordL extChordR y x := by
    decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  exact Or.inr (hcheck u v hu hv hne hnadj)

/-- Formalization note witness (`main.tex:310-330, 467-506`): `{v₁, v₄, v₇, v₈}` (`{6, 7, 0, 3}`)
induces an important paw subgraph $G_{\tailtriangle}$ of `counterexample1` (omitted from Table 1(c)
and Appendix A), and `extAssign` still realizes it. -/
theorem counterexample1_paw_v1_v4_v7_v8_important :
    ({6, 7, 0, 3} : Set (Fin 8)) ∈
      importantSubgraphsExt counterexample1 extChordL extChordR
        (inLiteralLevel extChordL extChordR) := by
  rw [counterexample1_importantSubgraphsExt_eq, mem_importantSubgraphsExt_iff]
  right
  refine ⟨Or.inl ⟨mkFin4InduceIso 6 7 0 3 (by decide) (by decide)⟩, ?_⟩
  intro u v huv
  rw [mem_inducedCommonNeighborPairs_mk] at huv
  rcases huv with ⟨hu, hv, hne, hnadj, _⟩
  have hcheck : ∀ x y : Fin 8, (x = 6 ∨ x = 7 ∨ x = 0 ∨ x = 3) →
      (y = 6 ∨ y = 7 ∨ y = 0 ∨ y = 3) → x ≠ y → ¬ counterexample1.Adj x y →
      DirectlyEncases extChordL extChordR x y ∨ DirectlyEncases extChordL extChordR y x := by
    decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  exact Or.inr (hcheck u v hu hv hne hnadj)

/-- Confirming the remark in Section 5 (`main.tex:445-447`): when level restrictions are dropped
for 4-vertex important subgraphs, `counterexample1` admits no consistent auxiliary coloring
function (the diamonds `{0,1,3,4}` and `{1,5,6,7}` together with the paw `{0,1,3,7}` are
inconsistent). -/
theorem counterexample1_unrestricted_inconsistent :
    ¬ ∃ caux : familyPairs counterexample1
          {S | Nonempty (counterexample1.induce S ≃g pawGraph) ∨
               Nonempty (counterexample1.induce S ≃g diamondGraph)} → Bool,
        IsConsistent counterexample1
          {S | Nonempty (counterexample1.induce S ≃g pawGraph) ∨
               Nonempty (counterexample1.induce S ≃g diamondGraph)} caux := by
  rw [exists_consistent_iff_exists_total]
  rintro ⟨f, hf⟩
  let e1 : counterexample1.induce ({0, 3, 4, 1} : Set (Fin 8)) ≃g diamondGraph :=
    mkFin4InduceIso 0 3 4 1 (by decide) (by decide)
  let e2 : counterexample1.induce ({1, 5, 6, 7} : Set (Fin 8)) ≃g diamondGraph :=
    mkFin4InduceIso 1 5 6 7 (by decide) (by decide)
  let e3 : counterexample1.induce ({1, 3, 0, 7} : Set (Fin 8)) ≃g pawGraph :=
    mkFin4InduceIso 1 3 0 7 (by decide) (by decide)
  have hf01 : f s(0, 1) = true := by
    have h := hf _ (Or.inr ⟨e1⟩)
    rw [isRealizable_induce_of_iso_diamond e1 f, diamondCNF_eval_eq_true_iff] at h
    exact h
  have hf17 : f s(1, 7) = true := by
    have h := hf _ (Or.inr ⟨e2⟩)
    rw [isRealizable_induce_of_iso_diamond e2 f, diamondCNF_eval_eq_true_iff] at h
    exact h
  have hne : f s(1, 0) ≠ f s(1, 7) := by
    have h := hf _ (Or.inl ⟨e3⟩)
    rw [isRealizable_induce_of_iso_paw e3 f, pawCNF_eval_eq_true_iff] at h
    exact h
  rw [Sym2.eq_swap (a := 1) (b := 0), hf01, hf17] at hne
  exact hne rfl

end Counterexample1FormalizationNotes

end Papers.arxiv_2309_02258
