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

public import Papers.arxiv_2309_02258.CounterexampleExt

import Mathlib.Data.Finset.Sort

/-!
# Counterexample to Unger's Thesis Version of Important Subgraphs (Section 3, Appendix B)

This module formalizes the 10-vertex circle graph `counterexample2` ($v_1, \dots, v_{10}$ indexed
as `0..9`) from Section 3 (`main.tex:349-361`) and Appendix B (`main.tex:575-731`) of Bachmann,
Rutter, and Stumpf (`arXiv:2309.02258`), together with its 20-endpoint chord diagram
`(thesisChordL, thesisChordR)`.

## Main definitions

- `thesisChordL`, `thesisChordR`: the 20-endpoint chord diagram on `Fin 10 → Fin 20`.
- `counterexample2`: the 10-vertex, 21-edge circle graph represented by
  `(thesisChordL, thesisChordR)`.
- `thesisAssign`: the satisfying truth assignment (`main.tex:716-730`) on `Sym2 (Fin 10)`.

## Main results

- `counterexample2_isCircleChordPlacement`, `counterexample2_isCircleChordGraph`:
  `counterexample2` is a circle graph with explicit chord diagram `(thesisChordL, thesisChordR)`.
- `counterexample2_connected`, `counterexample2_cliqueFree_four`: `counterexample2` is connected
  and $K_4$-free.
- `counterexample2_not_colorable_three`: `counterexample2` is not 3-colorable
  (`main.tex:591-593`).
- `counterexample2_peelingLevel_iff`: exact computation of the five peeling levels
  (`{1,2,3}`, `{0,4}`, `{5,9}`, `{6,7}`, `{8}`, each of size at most 3, matching `main.tex:603`).
- `counterexample2_no_important_cycle_ge5`: no induced cycle of length `k ≥ 5` lies in two
  adjacent peeling levels.
- `counterexample2_exists_consistent_thesis`, `counterexample2_cnf_satisfiable`: `thesisAssign`
  is consistent for every thesis-version important subgraph and satisfies $\Phi(\mathcal{G})$.
- `refutation_unger_claim1_thesis`: headline refutation of Unger's thesis characterization
  (`main.tex:357-361, 580-582`).
- Witness theorems for `README.md` `## Formalization Notes`:
  `counterexample2_has_induced_c5` (`main.tex:639-640`) and
  `counterexample2_adj_v2_v7_v7_v8_v9_v10` (`main.tex:678-679, 721`).
-/

public section

namespace Papers.arxiv_2309_02258

open SimpleGraph
open Cslib.Logic.PL

section Counterexample2Graph

/-- Left endpoints of the 10 chords (`0..9` representing $v_1, \dots, v_{10}$) in the Appendix B
counterexample chord diagram (`main.tex:575-641`). -/
@[expose] def thesisChordL : Fin 10 → Fin 20
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 3
  | 4 => 4
  | 5 => 7
  | 6 => 11
  | 7 => 8
  | 8 => 10
  | 9 => 6

/-- Right endpoints of the 10 chords (`0..9` representing $v_1, \dots, v_{10}$) in the Appendix B
counterexample chord diagram (`main.tex:575-641`). -/
@[expose] def thesisChordR : Fin 10 → Fin 20
  | 0 => 9
  | 1 => 13
  | 2 => 5
  | 3 => 19
  | 4 => 18
  | 5 => 17
  | 6 => 16
  | 7 => 15
  | 8 => 14
  | 9 => 12

/-- The 10-vertex, 21-edge counterexample circle graph from Appendix B (`main.tex:575-731`), with
vertices `0..9` corresponding to $v_1, \dots, v_{10}$. -/
@[expose] def counterexample2 : SimpleGraph (Fin 10) where
  Adj u v := ChordsAlternate (thesisChordL u) (thesisChordR u) (thesisChordL v) (thesisChordR v)
  symm := ⟨fun _ _ h ↦ chordsAlternate_symm h⟩
  loopless := ⟨fun u h ↦ by
    rw [chordsAlternate_iff] at h
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

/-- Decidable adjacency for `counterexample2`. -/
instance instDecidableRelCounterexample2Adj : DecidableRel counterexample2.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (ChordsAlternate (thesisChordL u) (thesisChordR u)
      (thesisChordL v) (thesisChordR v)))

/-- `(thesisChordL, thesisChordR)` is a valid circle-chord placement of `counterexample2`. -/
theorem counterexample2_isCircleChordPlacement :
    IsCircleChordPlacement counterexample2 thesisChordL thesisChordR := by
  rw [isCircleChordPlacement_iff]
  refine ⟨by decide, ?_, fun _ _ _ ↦ Iff.rfl⟩
  rintro (u | u) (v | v) h <;> fin_cases u <;> fin_cases v <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
    first | rfl | exact absurd h (by decide)

/-- `counterexample2` is a circle graph (`main.tex:580-582`). -/
theorem counterexample2_isCircleChordGraph : IsCircleChordGraph counterexample2 :=
  isCircleChordGraph_of_placement_linearOrder counterexample2_isCircleChordPlacement

/-- `counterexample2` is connected. -/
theorem counterexample2_connected : counterexample2.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ w : Fin 10, counterexample2.Reachable 1 w := by
    intro w
    fin_cases w
    · exact (SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 2)).trans
        (SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 2 0))
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 2)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 3)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 4)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 5)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 6)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 7)
    · exact SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 8)
    · exact (SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 1 6)).trans
        (SimpleGraph.Adj.reachable (by decide : counterexample2.Adj 6 9))
  exact (hreach u).symm.trans (hreach v)

private def thesisAdjB (u v : Fin 10) : Bool :=
  decide (counterexample2.Adj u v)

private lemma counterexample2_no_ordered_k4 :
    ∀ a b c d : Fin 10, a < b → b < c → c < d →
      thesisAdjB a b = true → thesisAdjB a c = true → thesisAdjB a d = true →
      thesisAdjB b c = true → thesisAdjB b d = true → thesisAdjB c d = true → False := by
  decide

/-- `counterexample2` contains no induced $K_4$. -/
theorem counterexample2_cliqueFree_four : counterexample2.CliqueFree 4 := by
  intro s hs
  have hcard : s.card = 4 := hs.2
  let e : Fin 4 ≃o s := s.orderIsoOfFin hcard
  have hlt : ∀ i j : Fin 4, i < j → (e i : Fin 10) < (e j : Fin 10) := fun i j hij ↦
    e.strictMono hij
  have hadj : ∀ i j : Fin 4, i ≠ j → thesisAdjB (e i) (e j) = true := fun i j hij ↦
    decide_eq_true (hs.1 (e i).2 (e j).2 (fun heq ↦ hij (e.injective (Subtype.ext heq))))
  exact counterexample2_no_ordered_k4 (e 0) (e 1) (e 2) (e 3)
    (hlt 0 1 (by decide)) (hlt 1 2 (by decide)) (hlt 2 3 (by decide))
    (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 0 3 (by decide))
    (hadj 1 2 (by decide)) (hadj 1 3 (by decide)) (hadj 2 3 (by decide))

/-- `counterexample2` is not 3-colorable: `{v₁, v₂, v₃, v₄}` forces `col v₁ = col v₂` and
`{v₁, v₇, v₈, v₁₀}` forces `col v₁ = col v₇`, contradicting `v₂ ~ v₇` (`main.tex:591-593`). -/
theorem counterexample2_not_colorable_three : ¬ counterexample2.Colorable 3 := by
  rintro ⟨col⟩
  have h01 : col 0 = col 1 := eq_color_of_diamond col (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h06 : col 0 = col 6 := eq_color_of_diamond col (c := 7) (d := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact col.valid (by decide : counterexample2.Adj 1 6) (h01.symm.trans h06)

end Counterexample2Graph

section Counterexample2Levels

/-- Exact characterization of the five peeling levels of `counterexample2`:
level 1 = `{1, 2, 3}`, level 2 = `{0, 4}`, level 3 = `{5, 9}`, level 4 = `{6, 7}`,
level 5 = `{8}`, and higher levels are empty (`main.tex:603-616`). -/
theorem counterexample2_peelingLevel_iff (k : ℕ) (v : Fin 10) :
    v ∈ peelingLevel thesisChordL thesisChordR k ↔
      (k = 1 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
      (k = 2 ∧ (v = 0 ∨ v = 4)) ∨
      (k = 3 ∧ (v = 5 ∨ v = 9)) ∨
      (k = 4 ∧ (v = 6 ∨ v = 7)) ∨
      (k = 5 ∧ v = 8) := by
  have hp1 : ∀ x : Fin 10, x ∈ peeledUpTo thesisChordL thesisChordR 1 ↔
      x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x
    rw [mem_peeledUpTo_succ, peeledUpTo_zero]
    simp only [Set.mem_empty_iff_false, false_or, imp_false]
    fin_cases x <;> decide
  have hp2 : ∀ x : Fin 10, x ∈ peeledUpTo thesisChordL thesisChordR 2 ↔
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    intro x
    rw [mem_peeledUpTo_succ]
    simp only [hp1]
    fin_cases x <;> decide
  have hp3 : ∀ x : Fin 10, x ∈ peeledUpTo thesisChordL thesisChordR 3 ↔
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9 := by
    intro x
    rw [mem_peeledUpTo_succ]
    simp only [hp2]
    fin_cases x <;> decide
  have hp4 : ∀ x : Fin 10, x ∈ peeledUpTo thesisChordL thesisChordR 4 ↔
      x ≠ 8 := by
    intro x
    rw [mem_peeledUpTo_succ]
    simp only [hp3]
    fin_cases x <;> decide
  have hp5 : ∀ x : Fin 10, x ∈ peeledUpTo thesisChordL thesisChordR 5 := by
    intro x
    rw [mem_peeledUpTo_succ]
    simp only [hp4]
    fin_cases x <;> decide
  have hp_ge5 : ∀ m ≥ 5, ∀ x : Fin 10, x ∈ peeledUpTo thesisChordL thesisChordR m :=
    fun m hm x ↦ peeledUpTo_mono thesisChordL thesisChordR hm (hp5 x)
  match k with
  | 0 => simp
  | 1 =>
    rw [mem_peelingLevel_succ, peeledUpTo_zero, hp1]
    simp
  | 2 =>
    rw [mem_peelingLevel_succ, hp2, hp1]
    fin_cases v <;> decide
  | 3 =>
    rw [mem_peelingLevel_succ, hp3, hp2]
    fin_cases v <;> decide
  | 4 =>
    rw [mem_peelingLevel_succ, hp4, hp3]
    fin_cases v <;> decide
  | 5 =>
    rw [mem_peelingLevel_succ, hp4]
    have hv5 := hp5 v
    simp only [hv5, true_and]
    fin_cases v <;> decide
  | k + 6 =>
    rw [mem_peelingLevel_succ]
    have hprev := hp_ge5 (k + 5) (by lia) v
    simp [hprev]

/-- Under `peelingLevel`, `counterexample2` contains no induced cycle of length `k ≥ 5` lying in
two adjacent levels (`main.tex:636-640`). -/
theorem counterexample2_no_important_cycle_ge5 {S : Set (Fin 10)} {k : ℕ} (hk : 5 ≤ k)
    (e : counterexample2.induce S ≃g SimpleGraph.cycleGraph k) :
    ∀ i ≥ 1, ¬ S ⊆ peelingLevel thesisChordL thesisChordR i ∪
        peelingLevel thesisChordL thesisChordR (i + 1) := by
  classical
  have hcard : S.toFinset.card = k := by
    have h1 := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at h1
    simpa only [Set.toFinset_card] using h1
  intro i hi hsub
  have hsub_fin : ∀ T : Finset (Fin 10),
      (peelingLevel thesisChordL thesisChordR i ∪
        peelingLevel thesisChordL thesisChordR (i + 1) ⊆ (T : Set (Fin 10))) →
      S.toFinset ⊆ T := fun T hT x hx ↦ hT (hsub (Set.mem_toFinset.mp hx))
  match i with
  | 0 => lia
  | 1 =>
    have hT : S.toFinset ⊆ {0, 1, 2, 3, 4} := by
      refine hsub_fin {0, 1, 2, 3, 4} fun x hx ↦ ?_
      simp only [Set.mem_union, counterexample2_peelingLevel_iff, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      fin_cases x <;> simp_all
    have heq : S.toFinset = {0, 1, 2, 3, 4} := by
      apply Finset.eq_of_subset_of_card_le hT
      have hc : ({0, 1, 2, 3, 4} : Finset (Fin 10)).card = 5 := by decide
      lia
    have h0 : (0 : Fin 10) ∈ S :=
      Set.mem_toFinset.mp (heq ▸ (by decide : (0 : Fin 10) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10))))
    have h2 : (2 : Fin 10) ∈ S :=
      Set.mem_toFinset.mp (heq ▸ (by decide : (2 : Fin 10) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10))))
    have h3 : (3 : Fin 10) ∈ S :=
      Set.mem_toFinset.mp (heq ▸ (by decide : (3 : Fin 10) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10))))
    exact cycleGraph_no_triangle hk (e ⟨0, h0⟩) (e ⟨2, h2⟩) (e ⟨3, h3⟩)
      (e.map_adj_iff.mpr (by decide : counterexample2.Adj 0 2))
      (e.map_adj_iff.mpr (by decide : counterexample2.Adj 2 3))
      (e.map_adj_iff.mpr (by decide : counterexample2.Adj 3 0))
  | 2 =>
    have hT : S.toFinset ⊆ {0, 4, 5, 9} := by
      refine hsub_fin {0, 4, 5, 9} fun x hx ↦ ?_
      simp only [Set.mem_union, counterexample2_peelingLevel_iff, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      fin_cases x <;> simp_all
    have hle := Finset.card_le_card hT
    have hc : ({0, 4, 5, 9} : Finset (Fin 10)).card = 4 := by decide
    lia
  | 3 =>
    have hT : S.toFinset ⊆ {5, 6, 7, 9} := by
      refine hsub_fin {5, 6, 7, 9} fun x hx ↦ ?_
      simp only [Set.mem_union, counterexample2_peelingLevel_iff, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      fin_cases x <;> simp_all
    have hle := Finset.card_le_card hT
    have hc : ({5, 6, 7, 9} : Finset (Fin 10)).card = 4 := by decide
    lia
  | 4 =>
    have hT : S.toFinset ⊆ {6, 7, 8} := by
      refine hsub_fin {6, 7, 8} fun x hx ↦ ?_
      simp only [Set.mem_union, counterexample2_peelingLevel_iff, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      fin_cases x <;> simp_all
    have hle := Finset.card_le_card hT
    have hc : ({6, 7, 8} : Finset (Fin 10)).card = 3 := by decide
    lia
  | i + 5 =>
    have hT : S.toFinset ⊆ {8} := by
      refine hsub_fin {8} fun x hx ↦ ?_
      simp only [Set.mem_union, counterexample2_peelingLevel_iff, Finset.coe_singleton,
        Set.mem_singleton_iff] at hx ⊢
      rcases hx with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) |
          (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
        first | exact h | lia
    have hle := Finset.card_le_card hT
    have hc : ({8} : Finset (Fin 10)).card = 1 := by decide
    lia

end Counterexample2Levels

section Counterexample2Consistency

/-- Satisfying truth assignment (`main.tex:716-730`, with typographical index fixes) for
`counterexample2`: true on `{v₁,v₂}`, `{v₄,v₅}`, `{v₁,v₇}`, `{v₂,v₁₀}`, `{v₆,v₈}`, `{v₈,v₉}`,
`{v₃,v₁₀}`, and `{v₅,v₆}`, and false elsewhere. -/
def thesisAssign : Sym2 (Fin 10) → Bool :=
  Sym2.lift ⟨fun u v ↦
    let a := min u v
    let b := max u v
    decide ((a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 0 ∧ b = 6) ∨ (a = 1 ∧ b = 9) ∨
      (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 8) ∨ (a = 2 ∧ b = 9) ∨ (a = 4 ∧ b = 5)),
    fun u v ↦ by simp only [min_comm u v, max_comm u v]⟩

private def thesisAssignB (u v : Fin 10) : Bool :=
  let a := min u v
  let b := max u v
  decide ((a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 0 ∧ b = 6) ∨ (a = 1 ∧ b = 9) ∨
    (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 8) ∨ (a = 2 ∧ b = 9) ∨ (a = 4 ∧ b = 5))

private lemma thesisAssign_eq_B (u v : Fin 10) : thesisAssign s(u, v) = thesisAssignB u v := rfl

private def thesisLevelVal : Fin 10 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 4
  | 8 => 5
  | 9 => 3

private lemma thesis_mem_peelingLevel_eq {i : ℕ} {x : Fin 10}
    (hx : x ∈ peelingLevel thesisChordL thesisChordR i) : thesisLevelVal x = i := by
  rw [counterexample2_peelingLevel_iff] at hx
  rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    fin_cases x <;> simp_all [thesisLevelVal]

private def thesisInTwoAdjLevels (a c d : Fin 10) : Bool :=
  let la := thesisLevelVal a
  let lc := thesisLevelVal c
  let ld := thesisLevelVal d
  let lo := min la (min lc ld)
  let hi := max la (max lc ld)
  decide (hi ≤ lo + 1)

private lemma thesisInTwoAdjLevels_of_mem {i : ℕ} {a c d : Fin 10}
    (ha : a ∈ peelingLevel thesisChordL thesisChordR i ∪
      peelingLevel thesisChordL thesisChordR (i + 1))
    (hc : c ∈ peelingLevel thesisChordL thesisChordR i ∪
      peelingLevel thesisChordL thesisChordR (i + 1))
    (hd : d ∈ peelingLevel thesisChordL thesisChordR i ∪
      peelingLevel thesisChordL thesisChordR (i + 1)) :
    thesisInTwoAdjLevels a c d = true := by
  have hbd : ∀ x : Fin 10, x ∈ peelingLevel thesisChordL thesisChordR i ∪
      peelingLevel thesisChordL thesisChordR (i + 1) →
      i ≤ thesisLevelVal x ∧ thesisLevelVal x ≤ i + 1 := by
    intro x hx
    rcases hx with h1 | h2
    · rw [thesis_mem_peelingLevel_eq h1]; lia
    · rw [thesis_mem_peelingLevel_eq h2]; lia
  have h1 := hbd a ha
  have h2 := hbd c hc
  have h3 := hbd d hd
  simp only [thesisInTwoAdjLevels, decide_eq_true_eq]
  lia

private lemma thesisAssign_paw_check :
    ∀ a c d : Fin 10, c < d →
      thesisAdjB a c = false → thesisAdjB a d = false → thesisAdjB c d = true →
      thesisInTwoAdjLevels a c d = true →
      (∃ b : Fin 10, thesisAdjB a b = true ∧ thesisAdjB b c = true ∧ thesisAdjB b d = true) →
      thesisAssignB a c ≠ thesisAssignB a d := by
  decide

private lemma thesisAssign_diamond_check :
    ∀ a d : Fin 10, a < d →
      thesisAdjB a d = false →
      (∃ b c : Fin 10, b < c ∧ thesisAdjB a b = true ∧ thesisAdjB a c = true ∧
        thesisAdjB b c = true ∧ thesisAdjB b d = true ∧ thesisAdjB c d = true) →
      thesisAssignB a d = true := by
  decide

private lemma thesisAssign_square_check :
    ∀ a c : Fin 10, a < c → thesisAdjB a c = false →
      ∀ b d : Fin 10, b < d → thesisAdjB b d = false →
      thesisAdjB a b = true → thesisAdjB b c = true →
      thesisAdjB c d = true → thesisAdjB d a = true →
      thesisAssignB a c = true ∨ thesisAssignB b d = true := by
  decide

/-- `thesisAssign` is realizable on every thesis-version important subgraph of `counterexample2`
under `peelingLevel` (`main.tex:594-644`). -/
theorem counterexample2_thesisAssign_realizable :
    ∀ S ∈ importantSubgraphsThesis counterexample2 thesisChordL thesisChordR
        (peelingLevel thesisChordL thesisChordR),
      IsRealizable (counterexample2.induce S)
        (commonNeighborPairs (counterexample2.induce S))
        (fun p ↦ thesisAssign (p.1.map Subtype.val)) := by
  intro S hS
  rw [mem_importantSubgraphsThesis_iff] at hS
  rcases hS with ⟨⟨k, hk, ⟨e⟩⟩, i, hi, hsub⟩ | ⟨hp, i, _, hpaw⟩ | ⟨hd, _⟩ | hs
  · exact (counterexample2_no_important_cycle_ge5 hk e i hi hsub).elim
  · obtain ⟨e⟩ := hp
    rw [isRealizable_induce_of_iso_paw e thesisAssign, pawCNF_eval_eq_true_iff]
    let a : Fin 10 := e.symm 0
    let b : Fin 10 := e.symm 1
    let c : Fin 10 := e.symm 2
    let d : Fin 10 := e.symm 3
    have hadj : ∀ x y : Fin 4, pawGraph.Adj x y ↔
        counterexample2.Adj (e.symm x : Fin 10) (e.symm y : Fin 10) :=
      fun x y ↦ (e.symm.map_adj_iff (v := x) (w := y)).symm
    have hac_mem : s(a, c) ∈ inducedCommonNeighborPairs counterexample2 S := by
      rw [mem_inducedCommonNeighborPairs_mk]
      exact ⟨(e.symm 0).2, (e.symm 2).2,
        fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h)),
        fun h ↦ (by decide : ¬ pawGraph.Adj 0 2) ((hadj 0 2).mpr h),
        b, (e.symm 1).2, (hadj 0 1).mp (by decide), (hadj 2 1).mp (by decide)⟩
    have had_mem : s(a, d) ∈ inducedCommonNeighborPairs counterexample2 S := by
      rw [mem_inducedCommonNeighborPairs_mk]
      exact ⟨(e.symm 0).2, (e.symm 3).2,
        fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h)),
        fun h ↦ (by decide : ¬ pawGraph.Adj 0 3) ((hadj 0 3).mpr h),
        b, (e.symm 1).2, (hadj 0 1).mp (by decide), (hadj 3 1).mp (by decide)⟩
    have hcd_ne : c ≠ d := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h))
    have hab : thesisAdjB a b = true := decide_eq_true ((hadj 0 1).mp (by decide))
    have hac : thesisAdjB a c = false :=
      decide_eq_false (fun h ↦ (by decide : ¬ pawGraph.Adj 0 2) ((hadj 0 2).mpr h))
    have had : thesisAdjB a d = false :=
      decide_eq_false (fun h ↦ (by decide : ¬ pawGraph.Adj 0 3) ((hadj 0 3).mpr h))
    have hbc : thesisAdjB b c = true := decide_eq_true ((hadj 1 2).mp (by decide))
    have hbd : thesisAdjB b d = true := decide_eq_true ((hadj 1 3).mp (by decide))
    have hcd : thesisAdjB c d = true := decide_eq_true ((hadj 2 3).mp (by decide))
    have hdc : thesisAdjB d c = true := decide_eq_true ((hadj 3 2).mp (by decide))
    have hlv := thesisInTwoAdjLevels_of_mem (hpaw a c hac_mem).1 (hpaw a c hac_mem).2
      (hpaw a d had_mem).2
    have hlv' := thesisInTwoAdjLevels_of_mem (hpaw a c hac_mem).1 (hpaw a d had_mem).2
      (hpaw a c hac_mem).2
    simp only [thesisAssign_eq_B]
    rcases lt_or_gt_of_ne hcd_ne with hlt | hgt
    · exact thesisAssign_paw_check a c d hlt hac had hcd hlv ⟨b, hab, hbc, hbd⟩
    · exact (thesisAssign_paw_check a d c hgt had hac hdc hlv' ⟨b, hab, hbd, hbc⟩).symm
  · obtain ⟨e⟩ := hd
    rw [isRealizable_induce_of_iso_diamond e thesisAssign, diamondCNF_eval_eq_true_iff]
    let a : Fin 10 := e.symm 0
    let b : Fin 10 := e.symm 1
    let c : Fin 10 := e.symm 2
    let d : Fin 10 := e.symm 3
    have hadj : ∀ x y : Fin 4, diamondGraph.Adj x y ↔
        counterexample2.Adj (e.symm x : Fin 10) (e.symm y : Fin 10) :=
      fun x y ↦ (e.symm.map_adj_iff (v := x) (w := y)).symm
    have had_ne : a ≠ d := fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h))
    have hbc_ne : b ≠ c := fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h))
    have h_ad : thesisAdjB a d = false :=
      decide_eq_false (fun h ↦ (by decide : ¬ diamondGraph.Adj 0 3) ((hadj 0 3).mpr h))
    have h_da : thesisAdjB d a = false :=
      decide_eq_false (fun h ↦ (by decide : ¬ diamondGraph.Adj 3 0) ((hadj 3 0).mpr h))
    have h_ab : thesisAdjB a b = true := decide_eq_true ((hadj 0 1).mp (by decide))
    have h_ac : thesisAdjB a c = true := decide_eq_true ((hadj 0 2).mp (by decide))
    have h_bc : thesisAdjB b c = true := decide_eq_true ((hadj 1 2).mp (by decide))
    have h_cb : thesisAdjB c b = true := decide_eq_true ((hadj 2 1).mp (by decide))
    have h_bd : thesisAdjB b d = true := decide_eq_true ((hadj 1 3).mp (by decide))
    have h_cd : thesisAdjB c d = true := decide_eq_true ((hadj 2 3).mp (by decide))
    have h_db : thesisAdjB d b = true := decide_eq_true ((hadj 3 1).mp (by decide))
    have h_dc : thesisAdjB d c = true := decide_eq_true ((hadj 3 2).mp (by decide))
    have h_ba : thesisAdjB b a = true := decide_eq_true ((hadj 1 0).mp (by decide))
    have h_ca : thesisAdjB c a = true := decide_eq_true ((hadj 2 0).mp (by decide))
    rcases lt_or_gt_of_ne had_ne with hlt | hgt <;> rcases lt_or_gt_of_ne hbc_ne with hbc' | hcb'
    · exact thesisAssign_diamond_check a d hlt h_ad ⟨b, c, hbc', h_ab, h_ac, h_bc, h_bd, h_cd⟩
    · exact thesisAssign_diamond_check a d hlt h_ad ⟨c, b, hcb', h_ac, h_ab, h_cb, h_cd, h_bd⟩
    · rw [Sym2.eq_swap, thesisAssign_eq_B]
      exact thesisAssign_diamond_check d a hgt h_da ⟨b, c, hbc', h_db, h_dc, h_bc, h_ba, h_ca⟩
    · rw [Sym2.eq_swap, thesisAssign_eq_B]
      exact thesisAssign_diamond_check d a hgt h_da ⟨c, b, hcb', h_dc, h_db, h_cb, h_ca, h_ba⟩
  · obtain ⟨e⟩ := hs
    rw [isRealizable_induce_of_iso_square e thesisAssign, squareCNF_eval_eq_true_iff]
    let a : Fin 10 := e.symm 0
    let b : Fin 10 := e.symm 1
    let c : Fin 10 := e.symm 2
    let d : Fin 10 := e.symm 3
    have hadj : ∀ x y : Fin 4, (SimpleGraph.cycleGraph 4).Adj x y ↔
        counterexample2.Adj (e.symm x : Fin 10) (e.symm y : Fin 10) :=
      fun x y ↦ (e.symm.map_adj_iff (v := x) (w := y)).symm
    have hac_ne : a ≠ c := fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (e.symm.injective (Subtype.ext h))
    have hbd_ne : b ≠ d := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (e.symm.injective (Subtype.ext h))
    have h_ac : thesisAdjB a c = false :=
      decide_eq_false
        (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2) ((hadj 0 2).mpr h))
    have h_ca : thesisAdjB c a = false :=
      decide_eq_false
        (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 2 0) ((hadj 2 0).mpr h))
    have h_bd : thesisAdjB b d = false :=
      decide_eq_false
        (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3) ((hadj 1 3).mpr h))
    have h_db : thesisAdjB d b = false :=
      decide_eq_false
        (fun h ↦ (by decide : ¬ (SimpleGraph.cycleGraph 4).Adj 3 1) ((hadj 3 1).mpr h))
    have h_ab : thesisAdjB a b = true := decide_eq_true ((hadj 0 1).mp (by decide))
    have h_ba : thesisAdjB b a = true := decide_eq_true ((hadj 1 0).mp (by decide))
    have h_bc : thesisAdjB b c = true := decide_eq_true ((hadj 1 2).mp (by decide))
    have h_cb : thesisAdjB c b = true := decide_eq_true ((hadj 2 1).mp (by decide))
    have h_cd : thesisAdjB c d = true := decide_eq_true ((hadj 2 3).mp (by decide))
    have h_dc : thesisAdjB d c = true := decide_eq_true ((hadj 3 2).mp (by decide))
    have h_da : thesisAdjB d a = true := decide_eq_true ((hadj 3 0).mp (by decide))
    have h_ad : thesisAdjB a d = true := decide_eq_true ((hadj 0 3).mp (by decide))
    rcases lt_or_gt_of_ne hac_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hbd_ne with h2 | h2
    · exact thesisAssign_square_check a c h1 h_ac b d h2 h_bd h_ab h_bc h_cd h_da
    · rw [Sym2.eq_swap (a := b), thesisAssign_eq_B, thesisAssign_eq_B]
      exact thesisAssign_square_check a c h1 h_ac d b h2 h_db h_ad h_dc h_cb h_ba
    · rw [Sym2.eq_swap (a := a), thesisAssign_eq_B, thesisAssign_eq_B]
      exact thesisAssign_square_check c a h1 h_ca b d h2 h_bd h_cb h_ba h_ad h_dc
    · rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b), thesisAssign_eq_B, thesisAssign_eq_B]
      exact thesisAssign_square_check c a h1 h_ca d b h2 h_db h_cd h_da h_ab h_bc

/-- There exists a consistent auxiliary coloring function for `counterexample2` with respect to
Unger's PhD-thesis definition of important subgraphs (`main.tex:594-595`). -/
theorem counterexample2_exists_consistent_thesis :
    ∃ caux : familyPairs counterexample2
        (importantSubgraphsThesis counterexample2 thesisChordL thesisChordR
          (peelingLevel thesisChordL thesisChordR)) → Bool,
      IsConsistent counterexample2
        (importantSubgraphsThesis counterexample2 thesisChordL thesisChordR
          (peelingLevel thesisChordL thesisChordR)) caux :=
  (exists_consistent_iff_exists_total _ _).mpr
    ⟨thesisAssign, counterexample2_thesisAssign_realizable⟩

/-- The 2-SAT CNF formula $\Phi(\mathcal{G})$ constructed from any finite list `𝒢` of
thesis-version important subgraphs of `counterexample2` is satisfiable (`main.tex:580-582`). -/
theorem counterexample2_cnf_satisfiable (𝒢 : List (Set (Fin 10)))
    (h𝒢 : ∀ S ∈ 𝒢, S ∈ importantSubgraphsThesis counterexample2 thesisChordL thesisChordR
      (peelingLevel thesisChordL thesisChordR)) :
    (smallFamilyCNF counterexample2 𝒢).Satisfiable := by
  have hsmall : ∀ S ∈ 𝒢, Nonempty (counterexample2.induce S ≃g pawGraph) ∨
      Nonempty (counterexample2.induce S ≃g diamondGraph) ∨
      Nonempty (counterexample2.induce S ≃g SimpleGraph.cycleGraph 4) := by
    intro S hS
    have hm := h𝒢 S hS
    rw [mem_importantSubgraphsThesis_iff] at hm
    rcases hm with ⟨⟨k, hk, ⟨e⟩⟩, i, hi, hsub⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h
    · exact (counterexample2_no_important_cycle_ge5 hk e i hi hsub).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact ⟨thesisAssign, (smallFamilyCNF_eval_iff hsmall thesisAssign).mpr fun S hS ↦
    counterexample2_thesisAssign_realizable S (h𝒢 S hS)⟩

/-- **Headline Refutation of Unger's Claim (1) (PhD Thesis Version, Section 3 & Appendix B,
`main.tex:349-361, 575-731`)**:
There exists a connected, $K_4$-free circle graph $G$ with a chord diagram $(l, r)$ that is not
3-colorable, yet admits a consistent auxiliary coloring function with respect to Unger's thesis
family of important subgraphs (under the unique peeling level partition). -/
theorem refutation_unger_claim1_thesis :
    ∃ (G : SimpleGraph (Fin 10)) (l r : Fin 10 → Fin 20),
      IsCircleChordPlacement G l r ∧
      IsCircleChordGraph G ∧
      G.Connected ∧
      G.CliqueFree 4 ∧
      ¬ G.Colorable 3 ∧
      ∃ caux : familyPairs G (importantSubgraphsThesis G l r (peelingLevel l r)) → Bool,
        IsConsistent G (importantSubgraphsThesis G l r (peelingLevel l r)) caux :=
  ⟨counterexample2, thesisChordL, thesisChordR,
    counterexample2_isCircleChordPlacement,
    counterexample2_isCircleChordGraph,
    counterexample2_connected,
    counterexample2_cliqueFree_four,
    counterexample2_not_colorable_three,
    counterexample2_exists_consistent_thesis⟩

end Counterexample2Consistency

section Counterexample2FormalizationNotes

/-- Formalization note witness (`main.tex:639-640`): `counterexample2` does contain an induced
5-cycle `{v₁, v₃, v₂, v₇, v₁₀}` (`{0, 2, 1, 6, 9}`), although no induced cycle of length `≥ 5`
lies within two adjacent peeling levels (`counterexample2_no_important_cycle_ge5`). -/
theorem counterexample2_has_induced_c5 :
    Nonempty (counterexample2.induce ({0, 2, 1, 6, 9} : Set (Fin 10)) ≃g
      SimpleGraph.cycleGraph 5) := by
  let S : Set (Fin 10) := {0, 2, 1, 6, 9}
  let fn : Fin 5 → S
    | 0 => ⟨0, by simp [S]⟩
    | 1 => ⟨2, by simp [S]⟩
    | 2 => ⟨1, by simp [S]⟩
    | 3 => ⟨6, by simp [S]⟩
    | 4 => ⟨9, by simp [S]⟩
  let gn : S → Fin 5 := fun x ↦
    if x.1 = 0 then 0 else if x.1 = 2 then 1 else if x.1 = 1 then 2 else if x.1 = 6 then 3 else 4
  have hleft : Function.LeftInverse fn gn := by
    rintro ⟨x, hx⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hright : Function.RightInverse fn gn := by
    intro i; fin_cases i <;> rfl
  have hadj : ∀ i j : Fin 5,
      (counterexample2.induce S).Adj (fn i) (fn j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    decide
  exact ⟨(RelIso.mk ⟨fn, gn, hright, hleft⟩ (fun {i j} ↦ hadj i j)).symm⟩

/-- Formalization note witness (`main.tex:678-679, 721`): in `counterexample2`, `{v₂, v₇}`,
`{v₇, v₈}`, and `{v₉, v₁₀}` are edges (not non-adjacent pairs), clarifying typographical entries
in Table 3(b) row 2 and Table 4. -/
theorem counterexample2_adj_v2_v7_v7_v8_v9_v10 :
    counterexample2.Adj 1 6 ∧ counterexample2.Adj 6 7 ∧ counterexample2.Adj 8 9 := by
  decide

end Counterexample2FormalizationNotes

end Papers.arxiv_2309_02258
