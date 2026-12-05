module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05216.SevenVerticesCheck

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Permis Existence on `|V| ≤ 7` Non-`$C_7$` Graphs and Theorem 4

This module completes the `7`-vertex exhaustive verification for Theorem 4(1): every finite
simple graph on at most `7` vertices not isomorphic
to the heptagon `SimpleGraph.cycleGraph 7` admits a permis (`hasPermis_of_card_le_seven`), yielding
the exact characterization `hasPermis_iff_not_iso_cycleGraph_seven_of_card_le_seven`.

It also assembles the full four-item Theorem 4 (`theorem_good_graphs`) of Maximilien Gadouleau
and David C. Kutner, *"Words fixing the
kernel network and maximum independent sets in graphs"* (`arXiv:2307.05216v1`), together with the
remaining Section 4.1 comparability-graph remarks (`isComparabilityGraph_top`, `IsPermutationGraph`,
`IsPermutationGraph.isComparabilityGraph`) and the Section 4.2 induced-heptagon witness
(`exists_induced_cycleGraph_seven_hasPermis`).

## Main declarations

- `Papers.arxiv_2307_05216.hasPermis_fin_seven`
- `Papers.arxiv_2307_05216.hasPermis_of_card_le_seven`
- `Papers.arxiv_2307_05216.hasPermis_iff_not_iso_cycleGraph_seven_of_card_le_seven`
- `Papers.arxiv_2307_05216.theorem_good_graphs`
- `Papers.arxiv_2307_05216.isComparabilityGraph_top`
- `Papers.arxiv_2307_05216.IsPermutationGraph`
- `Papers.arxiv_2307_05216.IsPermutationGraph.isComparabilityGraph`
- `Papers.arxiv_2307_05216.hasPermis_of_isPermutationGraph`
- `Papers.arxiv_2307_05216.exists_induced_cycleGraph_seven_hasPermis`

## Source correspondence

- Section 4.1 (`short_version.tex:448`): `isComparabilityGraph_top`, `IsPermutationGraph`,
  `IsPermutationGraph.isComparabilityGraph`, `hasPermis_of_isPermutationGraph`.
- Section 4.1, Theorem 4 (`\label{theorem:good_graphs}`, lines 458–473) and item 1:
  `hasPermis_fin_seven`, `hasPermis_of_card_le_seven`,
  `hasPermis_iff_not_iso_cycleGraph_seven_of_card_le_seven`, `theorem_good_graphs`.
- Section 4.2 (`short_version.tex:703–704`): `exists_induced_cycleGraph_seven_hasPermis`.

## Formalization Notes

None (see `SmallGraphStruct.lean` for the Section 4.1 interval-graph comparability counterexample).
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

/-! ### 1. Exhaustive `n = 7, d₀ = 2` Check and `Fin 7` Permis Proof (`d₀ = 2`) -/

section SevenDegTwo

private def checkN7D2 (e12 : Bool) : Bool :=
  forallLt 4 fun c6 ↦
  forallLt (c6 + 1) fun c5 ↦
  forallLt (c5 + 1) fun c4 ↦
  forallLt (c4 + 1) fun c3 ↦
  slet (b2_1 c3) fun e13 ↦ slet (b2_0 c3) fun e23 ↦
  slet (b2_1 c4) fun e14 ↦ slet (b2_0 c4) fun e24 ↦
  slet (b2_1 c5) fun e15 ↦ slet (b2_0 c5) fun e25 ↦
  slet (b2_1 c6) fun e16 ↦ slet (b2_0 c6) fun e26 ↦
  !(atLeast1_5 e12 e13 e14 e15 e16) ||
  !(atLeast1_5 e12 e23 e24 e25 e26) ||
  forallB fun e34 ↦ forallB fun e35 ↦ forallB fun e36 ↦
  forallB fun e45 ↦ forallB fun e46 ↦ forallB fun e56 ↦
    !(minDeg2_7_d2 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56) ||
    !(hasDeg3_7_d2 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56) ||
    !(isConn7 true true false false false false e12 e13 e14 e15 e16 e23 e24 e25 e26
        e34 e35 e36 e45 e46 e56) ||
    !(isConn7 false false true true true true (!e12) (!e13) (!e14) (!e15) (!e16)
        (!e23) (!e24) (!e25) (!e26) (!e34) (!e35) (!e36) (!e45) (!e46) (!e56)) ||
    hasTwin7Adj true true false false false false e12 e13 e14 e15 e16 e23 e24 e25 e26
        e34 e35 e36 e45 e46 e56 ||
    hasSimpDom7Adj true true false false false false e12 e13 e14 e15 e16 e23 e24 e25 e26
        e34 e35 e36 e45 e46 e56 ||
    checkP7 e12 true e13 e16 e14 e15 true e23 e26 e24 e25 false false false false
      e36 e34 e35 e46 e56 e45 ||
    checkP7 e12 true e13 e14 e15 e16 true e23 e24 e25 e26 false false false false
      e34 e35 e36 e45 e46 e56 ||
    checkP7 e12 true e14 e16 e13 e15 true e24 e26 e23 e25 false false false false
      e46 e34 e45 e36 e56 e35 ||
    checkP7 false false false false true true e46 e34 e45 e14 e24 e36 e56 e16 e26
      e35 e13 e23 e15 e25 e12 ||
    checkP7 true false false true false false e14 e15 e12 e13 e16 e45 e24 e34 e46
      e25 e35 e56 e23 e26 e36

private theorem thm_n7d2_false : checkN7D2 false = true := rfl
private theorem thm_n7d2_true : checkN7D2 true = true := rfl

private lemma hasPermis_fin_seven_d2 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (h01 : decide (G.Adj 0 1) = true) (h02 : decide (G.Adj 0 2) = true)
    (h03 : decide (G.Adj 0 3) = false) (h04 : decide (G.Adj 0 4) = false)
    (h05 : decide (G.Adj 0 5) = false) (h06 : decide (G.Adj 0 6) = false)
    (h34c : (if decide (G.Adj 1 3) then 2 else 0) + (if decide (G.Adj 2 3) then 1 else 0) ≤
      (if decide (G.Adj 1 4) then 2 else 0) + (if decide (G.Adj 2 4) then 1 else 0))
    (h45c : (if decide (G.Adj 1 4) then 2 else 0) + (if decide (G.Adj 2 4) then 1 else 0) ≤
      (if decide (G.Adj 1 5) then 2 else 0) + (if decide (G.Adj 2 5) then 1 else 0))
    (h56c : (if decide (G.Adj 1 5) then 2 else 0) + (if decide (G.Adj 2 5) then 1 else 0) ≤
      (if decide (G.Adj 1 6) then 2 else 0) + (if decide (G.Adj 2 6) then 1 else 0))
    (hdeg2 : ∀ v : Fin 7, 2 ≤ G.degree v) (hdeg3 : ∃ v : Fin 7, 3 ≤ G.degree v)
    (hconn : G.Connected) (hcconn : Gᶜ.Connected)
    (htwin : ∀ u v : Fin 7, u ≠ v → ¬ ∀ w : Fin 7, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hsimp : ¬ G.IsDominatingSet {v : Fin 7 | G.IsSimplicial v}) :
    HasPermis G := by
  let c3 := (if decide (G.Adj 1 3) then 2 else 0) + (if decide (G.Adj 2 3) then 1 else 0)
  let c4 := (if decide (G.Adj 1 4) then 2 else 0) + (if decide (G.Adj 2 4) then 1 else 0)
  let c5 := (if decide (G.Adj 1 5) then 2 else 0) + (if decide (G.Adj 2 5) then 1 else 0)
  let c6 := (if decide (G.Adj 1 6) then 2 else 0) + (if decide (G.Adj 2 6) then 1 else 0)
  obtain ⟨hc3_lt, hc3_1, hc3_2⟩ := code2_spec (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  obtain ⟨hc4_lt, hc4_1, hc4_2⟩ := code2_spec (decide (G.Adj 1 4)) (decide (G.Adj 2 4))
  obtain ⟨hc5_lt, hc5_1, hc5_2⟩ := code2_spec (decide (G.Adj 1 5)) (decide (G.Adj 2 5))
  obtain ⟨hc6_lt, hc6_1, hc6_2⟩ := code2_spec (decide (G.Adj 1 6)) (decide (G.Adj 2 6))
  have hc : checkN7D2 (decide (G.Adj 1 2)) = true := by
    cases decide (G.Adj 1 2)
    · exact thm_n7d2_false
    · exact thm_n7d2_true
  simp only [checkN7D2, forallLt_eq_true, slet_eq] at hc
  have hspec := hc c6 hc6_lt c5 (Nat.lt_succ_of_le h56c) c4 (Nat.lt_succ_of_le h45c)
    c3 (Nat.lt_succ_of_le h34c)
  change _ at hspec
  rw [show b2_1 c3 = decide (G.Adj 1 3) from hc3_1,
      show b2_0 c3 = decide (G.Adj 2 3) from hc3_2,
      show b2_1 c4 = decide (G.Adj 1 4) from hc4_1,
      show b2_0 c4 = decide (G.Adj 2 4) from hc4_2,
      show b2_1 c5 = decide (G.Adj 1 5) from hc5_1,
      show b2_0 c5 = decide (G.Adj 2 5) from hc5_2,
      show b2_1 c6 = decide (G.Adj 1 6) from hc6_1,
      show b2_0 c6 = decide (G.Adj 2 6) from hc6_2] at hspec
  have hm := minDeg2_7_d2_of_forall G hdeg2 h01 h02 h03 h04 h05 h06
  have hm_conj :
      (atLeast1_5 (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
          (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) &&
        atLeast1_5 (decide (G.Adj 1 2)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
          (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) &&
        atLeast2_5 (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) (decide (G.Adj 3 4))
          (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) &&
        atLeast2_5 (decide (G.Adj 1 4)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
          (decide (G.Adj 4 5)) (decide (G.Adj 4 6)) &&
        atLeast2_5 (decide (G.Adj 1 5)) (decide (G.Adj 2 5)) (decide (G.Adj 3 5))
          (decide (G.Adj 4 5)) (decide (G.Adj 5 6)) &&
        atLeast2_5 (decide (G.Adj 1 6)) (decide (G.Adj 2 6)) (decide (G.Adj 3 6))
          (decide (G.Adj 4 6)) (decide (G.Adj 5 6))) = true := hm
  simp only [Bool.and_eq_true] at hm_conj
  have ha1 := hm_conj.1.1.1.1.1
  have ha2 := hm_conj.1.1.1.1.2
  rw [ha1, ha2] at hspec
  simp only [Bool.not_true, Bool.false_or, forallB_eq_true] at hspec
  replace hspec := hspec (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6))
    (decide (G.Adj 4 5)) (decide (G.Adj 4 6)) (decide (G.Adj 5 6))
  have hd3 := hasDeg3_7_d2_of_exists G hdeg3 h01 h02 h03 h04 h05 h06
  have hg := isConn7_of_connected G hconn
  have hgc := isConn7_compl_of_connected G hcconn
  have htw := hasTwin7Adj_eq_false G htwin
  have hsm := hasSimpDom7Adj_eq_false G hsimp
  rw [h01, h02, h03, h04, h05, h06] at hg hgc htw hsm
  simp only [Bool.not_true, Bool.not_false] at hgc
  rw [hm, hd3, hg, hgc, htw, hsm] at hspec
  simp only [Bool.not_true, Bool.false_or] at hspec
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  simp only [Bool.or_eq_true] at hspec
  rcases hspec with (((h | h) | h) | h) | h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![1, 2, 0, 3, 6, 4, 5] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![1, 2, 0, 3, 4, 5, 6] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![1, 2, 0, 4, 6, 3, 5] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![0, 4, 6, 3, 5, 1, 2] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![0, 1, 4, 5, 2, 3, 6] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h

end SevenDegTwo

/-! ### 2. Exhaustive `n = 7, d₀ = 3` Check and `Fin 7` Permis Proof (`d₀ = 3`) -/

section SevenDegThree

private def checkN7D3 (e12 e13 e23 : Bool) : Bool :=
  forallLt 8 fun c6 ↦
  forallLt (c6 + 1) fun c5 ↦
  forallLt (c5 + 1) fun c4 ↦
  slet (b3_2 c4) fun e14 ↦ slet (b3_1 c4) fun e24 ↦ slet (b3_0 c4) fun e34 ↦
  slet (b3_2 c5) fun e15 ↦ slet (b3_1 c5) fun e25 ↦ slet (b3_0 c5) fun e35 ↦
  slet (b3_2 c6) fun e16 ↦ slet (b3_1 c6) fun e26 ↦ slet (b3_0 c6) fun e36 ↦
  !(atLeast2_5 e12 e13 e14 e15 e16) ||
  !(atLeast2_5 e12 e23 e24 e25 e26) ||
  !(atLeast2_5 e13 e23 e34 e35 e36) ||
  forallB fun e45 ↦ forallB fun e46 ↦ forallB fun e56 ↦
    !(minDeg3_7_d3 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56) ||
    !(isConn7 true true true false false false e12 e13 e14 e15 e16 e23 e24 e25 e26
        e34 e35 e36 e45 e46 e56) ||
    !(isConn7 false false false true true true (!e12) (!e13) (!e14) (!e15) (!e16)
        (!e23) (!e24) (!e25) (!e26) (!e34) (!e35) (!e36) (!e45) (!e46) (!e56)) ||
    hasTwin7Adj true true true false false false e12 e13 e14 e15 e16 e23 e24 e25 e26
        e34 e35 e36 e45 e46 e56 ||
    hasSimpDom7Adj true true true false false false e12 e13 e14 e15 e16 e23 e24 e25 e26
        e34 e35 e36 e45 e46 e56 ||
    checkP7 e13 e23 true e34 e36 e35 e12 true e14 e16 e15 true e24 e26 e25
      false false false e46 e45 e56 ||
    checkP7 e13 e12 true e15 e14 e16 e23 true e35 e34 e36 true e25 e24 e26
      false false false e45 e56 e46 ||
    checkP7 e24 e23 e12 true e26 e25 e34 e14 false e46 e45 e13 true e36 e35
      true e16 e15 false false e56 ||
    checkP7 e12 e13 true e16 e15 e14 e23 true e26 e25 e24 true e36 e35 e34
      false false false e56 e46 e45

private theorem thm_n7d3_000 : checkN7D3 false false false = true := rfl
private theorem thm_n7d3_001 : checkN7D3 false false true = true := rfl
private theorem thm_n7d3_010 : checkN7D3 false true false = true := rfl
private theorem thm_n7d3_011 : checkN7D3 false true true = true := rfl
private theorem thm_n7d3_100 : checkN7D3 true false false = true := rfl
private theorem thm_n7d3_101 : checkN7D3 true false true = true := rfl
private theorem thm_n7d3_110 : checkN7D3 true true false = true := rfl
private theorem thm_n7d3_111 : checkN7D3 true true true = true := rfl

private lemma hasPermis_fin_seven_d3 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (h01 : decide (G.Adj 0 1) = true) (h02 : decide (G.Adj 0 2) = true)
    (h03 : decide (G.Adj 0 3) = true) (h04 : decide (G.Adj 0 4) = false)
    (h05 : decide (G.Adj 0 5) = false) (h06 : decide (G.Adj 0 6) = false)
    (h45c : (if decide (G.Adj 1 4) then 4 else 0) + (if decide (G.Adj 2 4) then 2 else 0) +
        (if decide (G.Adj 3 4) then 1 else 0) ≤
      (if decide (G.Adj 1 5) then 4 else 0) + (if decide (G.Adj 2 5) then 2 else 0) +
        (if decide (G.Adj 3 5) then 1 else 0))
    (h56c : (if decide (G.Adj 1 5) then 4 else 0) + (if decide (G.Adj 2 5) then 2 else 0) +
        (if decide (G.Adj 3 5) then 1 else 0) ≤
      (if decide (G.Adj 1 6) then 4 else 0) + (if decide (G.Adj 2 6) then 2 else 0) +
        (if decide (G.Adj 3 6) then 1 else 0))
    (hdeg3 : ∀ v : Fin 7, 3 ≤ G.degree v)
    (hconn : G.Connected) (hcconn : Gᶜ.Connected)
    (htwin : ∀ u v : Fin 7, u ≠ v → ¬ ∀ w : Fin 7, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hsimp : ¬ G.IsDominatingSet {v : Fin 7 | G.IsSimplicial v}) :
    HasPermis G := by
  let c4 := (if decide (G.Adj 1 4) then 4 else 0) + (if decide (G.Adj 2 4) then 2 else 0) +
    (if decide (G.Adj 3 4) then 1 else 0)
  let c5 := (if decide (G.Adj 1 5) then 4 else 0) + (if decide (G.Adj 2 5) then 2 else 0) +
    (if decide (G.Adj 3 5) then 1 else 0)
  let c6 := (if decide (G.Adj 1 6) then 4 else 0) + (if decide (G.Adj 2 6) then 2 else 0) +
    (if decide (G.Adj 3 6) then 1 else 0)
  obtain ⟨hc4_lt, hc4_1, hc4_2, hc4_3⟩ :=
    code3_spec (decide (G.Adj 1 4)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
  obtain ⟨hc5_lt, hc5_1, hc5_2, hc5_3⟩ :=
    code3_spec (decide (G.Adj 1 5)) (decide (G.Adj 2 5)) (decide (G.Adj 3 5))
  obtain ⟨hc6_lt, hc6_1, hc6_2, hc6_3⟩ :=
    code3_spec (decide (G.Adj 1 6)) (decide (G.Adj 2 6)) (decide (G.Adj 3 6))
  have hc : checkN7D3 (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) = true := by
    cases decide (G.Adj 1 2) <;> cases decide (G.Adj 1 3) <;> cases decide (G.Adj 2 3)
    · exact thm_n7d3_000
    · exact thm_n7d3_001
    · exact thm_n7d3_010
    · exact thm_n7d3_011
    · exact thm_n7d3_100
    · exact thm_n7d3_101
    · exact thm_n7d3_110
    · exact thm_n7d3_111
  simp only [checkN7D3, forallLt_eq_true, slet_eq] at hc
  have hspec := hc c6 hc6_lt c5 (Nat.lt_succ_of_le h56c) c4 (Nat.lt_succ_of_le h45c)
  change _ at hspec
  rw [show b3_2 c4 = decide (G.Adj 1 4) from hc4_1,
      show b3_1 c4 = decide (G.Adj 2 4) from hc4_2,
      show b3_0 c4 = decide (G.Adj 3 4) from hc4_3,
      show b3_2 c5 = decide (G.Adj 1 5) from hc5_1,
      show b3_1 c5 = decide (G.Adj 2 5) from hc5_2,
      show b3_0 c5 = decide (G.Adj 3 5) from hc5_3,
      show b3_2 c6 = decide (G.Adj 1 6) from hc6_1,
      show b3_1 c6 = decide (G.Adj 2 6) from hc6_2,
      show b3_0 c6 = decide (G.Adj 3 6) from hc6_3] at hspec
  have hm := minDeg3_7_d3_of_forall G hdeg3 h01 h02 h03 h04 h05 h06
  have hm_conj :
      (atLeast2_5 (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
          (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) &&
        atLeast2_5 (decide (G.Adj 1 2)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
          (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) &&
        atLeast2_5 (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) (decide (G.Adj 3 4))
          (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) &&
        atLeast3_5 (decide (G.Adj 1 4)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
          (decide (G.Adj 4 5)) (decide (G.Adj 4 6)) &&
        atLeast3_5 (decide (G.Adj 1 5)) (decide (G.Adj 2 5)) (decide (G.Adj 3 5))
          (decide (G.Adj 4 5)) (decide (G.Adj 5 6)) &&
        atLeast3_5 (decide (G.Adj 1 6)) (decide (G.Adj 2 6)) (decide (G.Adj 3 6))
          (decide (G.Adj 4 6)) (decide (G.Adj 5 6))) = true := hm
  simp only [Bool.and_eq_true] at hm_conj
  have ha1 := hm_conj.1.1.1.1.1
  have ha2 := hm_conj.1.1.1.1.2
  have ha3 := hm_conj.1.1.1.2
  rw [ha1, ha2, ha3] at hspec
  simp only [Bool.not_true, Bool.false_or, forallB_eq_true] at hspec
  replace hspec := hspec (decide (G.Adj 4 5)) (decide (G.Adj 4 6)) (decide (G.Adj 5 6))
  have hg := isConn7_of_connected G hconn
  have hgc := isConn7_compl_of_connected G hcconn
  have htw := hasTwin7Adj_eq_false G htwin
  have hsm := hasSimpDom7Adj_eq_false G hsimp
  rw [h01, h02, h03, h04, h05, h06] at hg hgc htw hsm
  simp only [Bool.not_true, Bool.not_false] at hgc
  rw [hm, hg, hgc, htw, hsm] at hspec
  simp only [Bool.not_true, Bool.false_or] at hspec
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, h60, h61,
      h62, h63, h64, h65⟩ :=
    adj_symm_fin7 G
  simp only [Bool.or_eq_true] at hspec
  rcases hspec with ((h | h) | h) | h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![3, 1, 2, 0, 4, 6, 5] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![1, 3, 2, 0, 5, 4, 6] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![2, 4, 3, 1, 0, 6, 5] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h
  · let p : Fin 7 ≃ Fin 7 := Equiv.ofBijective ![1, 2, 3, 0, 6, 5, 4] (by decide)
    refine hasPermis_of_perm7 p (isPermis_of_checkP7 ?_)
    simpa [p, h01, h02, h03, h04, h05, h06, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
      h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65] using h

end SevenDegThree

/-! ### 3. Theorem 4(1) (`|V| ≤ 7`, Non-`$C_7$`), Theorem 4, and Section 4.1/4.2 Corollaries -/

section TheoremFour

private lemma exists_hereditary_permis_five (k : ℕ) (hk3 : 3 ≤ k) (hk5 : k < 5)
    (H : SimpleGraph (Fin 5)) :
    ∃ w : List (Fin 5), IsPermis H w ∧
      IsPermis (H.induce {i : Fin 5 | i.1 < k})
        (restrictWord {i : Fin 5 | i.1 < k} w) := by
  rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
  · exact exists_hereditary_permis_five_three H
  · exact exists_hereditary_permis_five_four H

/-- Every simple graph on `Fin 7` not isomorphic to `SimpleGraph.cycleGraph 7` has a permis. -/
theorem hasPermis_fin_seven (G : SimpleGraph (Fin 7))
    (hnotC7 : IsEmpty (G ≃g SimpleGraph.cycleGraph 7)) :
    HasPermis G := by
  classical
  have ih : ∀ m < 7, ∀ H : SimpleGraph (Fin m), HasPermis H := fun m hm H ↦
    hasPermis_of_card_le_six (by simp [Nat.card_eq_fintype_card]; omega) H
  by_cases hconn : G.Connected
  · by_cases hcconn : Gᶜ.Connected
    · by_cases htwin : ∃ u v : Fin 7, u ≠ v ∧
          ∀ w : Fin 7, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)
      · obtain ⟨u, v, huv, htw⟩ := htwin
        exact hasPermis_of_exists_twin huv htw
          (forall_hasPermis_of_eq (by simp [Fintype.card_fin]) (ih 6 (by decide)))
      · by_cases hsimp : G.IsDominatingSet {v : Fin 7 | G.IsSimplicial v}
        · exact hasPermis_of_isDominatingSet_isSimplicial hsimp
        · by_cases hdeg4 : ∀ v : Fin 7, 4 ≤ G.degree v
          · have hcdeg : ∀ v : Fin 7, Gᶜ.degree v ≤ 2 := fun v ↦ by
              have hsum := G.degree_compl v
              have := hdeg4 v
              simp only [Fintype.card_fin] at hsum
              omega
            have hcc : Gᶜᶜ = G := compl_compl G
            rcases iso_pathGraph_or_cycleGraph_of_connected_degree_le_two
                (by decide : 3 ≤ Fintype.card (Fin 7)) hcconn hcdeg with hpath | hcyc
            · obtain ⟨e⟩ := hpath
              rw [← hcc]
              exact (Iso.hasPermis_iff (Iso.complGraph e)).mpr hasPermis_pathGraph_compl_seven
            · obtain ⟨e⟩ := hcyc
              rw [← hcc]
              exact (Iso.hasPermis_iff (Iso.complGraph e)).mpr hasPermis_cycleGraph_compl_seven
          · by_cases hdeg0 : ∃ v : Fin 7, G.degree v = 0
            · obtain ⟨v₀, hv₀_zero⟩ := hdeg0
              obtain ⟨v₁, hv₁⟩ :=
                Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 7)) v₀
              refine hasPermis_of_exists_disjoint_cut_ind (S := {v₀}) ⟨v₀, rfl⟩ ⟨v₁, hv₁⟩
                (fun u hu v _ hadj ↦ ?_) (by simpa [Fintype.card_fin] using ih)
              rw [show u = v₀ from hu] at hadj
              have hpos : 0 < G.degree v₀ :=
                Finset.card_pos.mpr ⟨v, (mem_neighborFinset G v₀ v).mpr hadj⟩
              omega
            · by_cases hdeg1 : ∃ v : Fin 7, G.degree v = 1
              · obtain ⟨u₀, hu₀⟩ := hdeg1
                exact hasPermis_of_exists_degree_one_hered hu₀
                  (forall_hasPermis_of_eq (by simp [Fintype.card_fin]) (ih 5 (by decide)))
                  (fun k hk3 hk_lt ↦ by
                    simp only [Fintype.card_fin] at hk_lt
                    exact exists_hereditary_permis_of_eq (by simp [Fintype.card_fin])
                      (exists_hereditary_permis_five k hk3 hk_lt))
              · push Not at hdeg4 hdeg0 hdeg1
                have hdeg2 : ∀ v : Fin 7, 2 ≤ G.degree v := fun v ↦ by
                  have h0 := hdeg0 v
                  have h1 := hdeg1 v
                  omega
                by_cases hdeg3 : ∀ v : Fin 7, 3 ≤ G.degree v
                · obtain ⟨v₀, hv₀⟩ := hdeg4
                  have hv₀_eq : G.degree v₀ = 3 := by
                    have := hdeg3 v₀
                    omega
                  obtain ⟨e, he0, he_adj⟩ :=
                    exists_neighborFrontEquiv G v₀ hv₀_eq (by decide)
                  let H₀ : SimpleGraph (Fin 7) := G.comap e
                  let key : Fin 7 → ℕ := fun k ↦
                    (if decide (H₀.Adj 1 k) then 4 else 0) +
                    (if decide (H₀.Adj 2 k) then 2 else 0) +
                    (if decide (H₀.Adj 3 k) then 1 else 0)
                  obtain ⟨q, hq_fix, hq_tail, hq_mono⟩ := exists_tailSortEquiv 3 (by decide) key
                  let e' : Fin 7 ≃ Fin 7 := q.trans e
                  let H : SimpleGraph (Fin 7) := G.comap e'
                  let iso : H ≃g G := ⟨e', fun {_ _} ↦ Iff.rfl⟩
                  refine (Iso.hasPermis_iff iso).mp ?_
                  have h0j : ∀ j : Fin 7, H.Adj 0 j ↔ (1 ≤ j.1 ∧ j.1 ≤ 3) := fun j ↦ by
                    have hq0 : q 0 = 0 := hq_fix 0 (by decide)
                    have hstep : H.Adj 0 j ↔ H₀.Adj 0 (q j) := by
                      change G.Adj (e (q 0)) (e (q j)) ↔ G.Adj (e 0) (e (q j))
                      rw [hq0]
                    rw [hstep, show H₀.Adj 0 (q j) ↔ G.Adj v₀ (e (q j)) by
                        simp [H₀, show e 0 = v₀ from he0],
                      he_adj (q j)]
                    by_cases hj : j.1 ≤ 3
                    · rw [hq_fix j hj]
                    · have hgt : 4 ≤ (q j).1 := hq_tail j (by omega)
                      exact iff_of_false (by omega) (by omega)
                  have hkey_eq : ∀ k : Fin 7, 4 ≤ k.1 →
                      ((if decide (H.Adj 1 k) then 4 else 0) +
                        (if decide (H.Adj 2 k) then 2 else 0) +
                        (if decide (H.Adj 3 k) then 1 else 0)) = key (q k) := fun k _ ↦ by
                    have hq1 : q 1 = 1 := hq_fix 1 (by decide)
                    have hq2 : q 2 = 2 := hq_fix 2 (by decide)
                    have hq3 : q 3 = 3 := hq_fix 3 (by decide)
                    have a1 : H.Adj 1 k ↔ H₀.Adj 1 (q k) := by
                      change G.Adj (e (q 1)) (e (q k)) ↔ G.Adj (e 1) (e (q k))
                      rw [hq1]
                    have a2 : H.Adj 2 k ↔ H₀.Adj 2 (q k) := by
                      change G.Adj (e (q 2)) (e (q k)) ↔ G.Adj (e 2) (e (q k))
                      rw [hq2]
                    have a3 : H.Adj 3 k ↔ H₀.Adj 3 (q k) := by
                      change G.Adj (e (q 3)) (e (q k)) ↔ G.Adj (e 3) (e (q k))
                      rw [hq3]
                    simp only [key, a1, a2, a3]
                  have himg : iso '' {v : Fin 7 | H.IsSimplicial v} =
                      {v : Fin 7 | G.IsSimplicial v} := by
                    ext w
                    constructor
                    · rintro ⟨x, hx, rfl⟩
                      exact (iso.isSimplicial_iff x).mpr hx
                    · intro hw
                      refine ⟨iso.symm w, (iso.isSimplicial_iff (iso.symm w)).mp
                        (by rw [iso.apply_symm_apply]; exact hw), iso.apply_symm_apply w⟩
                  exact hasPermis_fin_seven_d3 H
                    (decide_eq_true ((h0j 1).mpr (by decide)))
                    (decide_eq_true ((h0j 2).mpr (by decide)))
                    (decide_eq_true ((h0j 3).mpr (by decide)))
                    (decide_eq_false (by simp [h0j 4]))
                    (decide_eq_false (by simp [h0j 5]))
                    (decide_eq_false (by simp [h0j 6]))
                    (by rw [hkey_eq 4 (by decide), hkey_eq 5 (by decide)]
                        exact hq_mono 4 5 (by decide) (by decide))
                    (by rw [hkey_eq 5 (by decide), hkey_eq 6 (by decide)]
                        exact hq_mono 5 6 (by decide) (by decide))
                    (fun v ↦ by rw [← iso.degree_eq v]; exact hdeg3 (iso v))
                    (iso.connected_iff.mpr hconn)
                    ((Iso.complGraph iso).connected_iff.mpr hcconn)
                    (fun u v huv htw ↦ htwin ⟨iso u, iso v, iso.injective.ne huv,
                      fun w hwu hwv ↦ by
                        have h1 := htw (iso.symm w)
                          (fun h ↦ hwu (by rw [← iso.apply_symm_apply w, h]))
                          (fun h ↦ hwv (by rw [← iso.apply_symm_apply w, h]))
                        change G.Adj (e' u) (e' (iso.symm w)) ↔
                          G.Adj (e' v) (e' (iso.symm w)) at h1
                        rwa [show e' (iso.symm w) = w from iso.apply_symm_apply w] at h1⟩)
                    (fun hdom ↦ hsimp (himg ▸ (iso.isDominatingSet_image_iff _).mpr hdom))
                · by_cases hle2 : ∀ v : Fin 7, G.degree v ≤ 2
                  · have hreg2 : ∀ v : Fin 7, G.degree v = 2 := fun v ↦
                      le_antisymm (hle2 v) (hdeg2 v)
                    obtain ⟨e⟩ := iso_cycleGraph_of_connected_degree_eq_two
                      (by decide : 3 ≤ Fintype.card (Fin 7)) hconn hreg2
                    exact hnotC7.elim e
                  · push Not at hdeg3 hle2
                    obtain ⟨v₀, hv₀⟩ := hdeg3
                    have hv₀_eq : G.degree v₀ = 2 := by
                      have := hdeg2 v₀
                      omega
                    obtain ⟨e, he0, he_adj⟩ :=
                      exists_neighborFrontEquiv G v₀ hv₀_eq (by decide)
                    let H₀ : SimpleGraph (Fin 7) := G.comap e
                    let key : Fin 7 → ℕ := fun k ↦
                      (if decide (H₀.Adj 1 k) then 2 else 0) +
                      (if decide (H₀.Adj 2 k) then 1 else 0)
                    obtain ⟨q, hq_fix, hq_tail, hq_mono⟩ := exists_tailSortEquiv 2 (by decide) key
                    let e' : Fin 7 ≃ Fin 7 := q.trans e
                    let H : SimpleGraph (Fin 7) := G.comap e'
                    let iso : H ≃g G := ⟨e', fun {_ _} ↦ Iff.rfl⟩
                    refine (Iso.hasPermis_iff iso).mp ?_
                    have h0j : ∀ j : Fin 7, H.Adj 0 j ↔ (1 ≤ j.1 ∧ j.1 ≤ 2) := fun j ↦ by
                      have hq0 : q 0 = 0 := hq_fix 0 (by decide)
                      have hstep : H.Adj 0 j ↔ H₀.Adj 0 (q j) := by
                        change G.Adj (e (q 0)) (e (q j)) ↔ G.Adj (e 0) (e (q j))
                        rw [hq0]
                      rw [hstep, show H₀.Adj 0 (q j) ↔ G.Adj v₀ (e (q j)) by
                          simp [H₀, show e 0 = v₀ from he0],
                        he_adj (q j)]
                      by_cases hj : j.1 ≤ 2
                      · rw [hq_fix j hj]
                      · have hgt : 3 ≤ (q j).1 := hq_tail j (by omega)
                        exact iff_of_false (by omega) (by omega)
                    have hkey_eq : ∀ k : Fin 7, 3 ≤ k.1 →
                        ((if decide (H.Adj 1 k) then 2 else 0) +
                          (if decide (H.Adj 2 k) then 1 else 0)) = key (q k) := fun k _ ↦ by
                      have hq1 : q 1 = 1 := hq_fix 1 (by decide)
                      have hq2 : q 2 = 2 := hq_fix 2 (by decide)
                      have a1 : H.Adj 1 k ↔ H₀.Adj 1 (q k) := by
                        change G.Adj (e (q 1)) (e (q k)) ↔ G.Adj (e 1) (e (q k))
                        rw [hq1]
                      have a2 : H.Adj 2 k ↔ H₀.Adj 2 (q k) := by
                        change G.Adj (e (q 2)) (e (q k)) ↔ G.Adj (e 2) (e (q k))
                        rw [hq2]
                      simp only [key, a1, a2]
                    have himg : iso '' {v : Fin 7 | H.IsSimplicial v} =
                        {v : Fin 7 | G.IsSimplicial v} := by
                      ext w
                      constructor
                      · rintro ⟨x, hx, rfl⟩
                        exact (iso.isSimplicial_iff x).mpr hx
                      · intro hw
                        refine ⟨iso.symm w, (iso.isSimplicial_iff (iso.symm w)).mp
                          (by rw [iso.apply_symm_apply]; exact hw), iso.apply_symm_apply w⟩
                    obtain ⟨v₁, hv₁⟩ := hle2
                    exact hasPermis_fin_seven_d2 H
                      (decide_eq_true ((h0j 1).mpr (by decide)))
                      (decide_eq_true ((h0j 2).mpr (by decide)))
                      (decide_eq_false (by simp [h0j 3]))
                      (decide_eq_false (by simp [h0j 4]))
                      (decide_eq_false (by simp [h0j 5]))
                      (decide_eq_false (by simp [h0j 6]))
                      (by rw [hkey_eq 3 (by decide), hkey_eq 4 (by decide)]
                          exact hq_mono 3 4 (by decide) (by decide))
                      (by rw [hkey_eq 4 (by decide), hkey_eq 5 (by decide)]
                          exact hq_mono 4 5 (by decide) (by decide))
                      (by rw [hkey_eq 5 (by decide), hkey_eq 6 (by decide)]
                          exact hq_mono 5 6 (by decide) (by decide))
                      (fun v ↦ by rw [← iso.degree_eq v]; exact hdeg2 (iso v))
                      ⟨iso.symm v₁, by
                        have hdeq : H.degree (iso.symm v₁) = G.degree v₁ := by
                          rw [← iso.degree_eq (iso.symm v₁), iso.apply_symm_apply]
                        omega⟩
                      (iso.connected_iff.mpr hconn)
                      ((Iso.complGraph iso).connected_iff.mpr hcconn)
                      (fun u v huv htw ↦ htwin ⟨iso u, iso v, iso.injective.ne huv,
                        fun w hwu hwv ↦ by
                          have h1 := htw (iso.symm w)
                            (fun h ↦ hwu (by rw [← iso.apply_symm_apply w, h]))
                            (fun h ↦ hwv (by rw [← iso.apply_symm_apply w, h]))
                          change G.Adj (e' u) (e' (iso.symm w)) ↔
                            G.Adj (e' v) (e' (iso.symm w)) at h1
                          rwa [show e' (iso.symm w) = w from iso.apply_symm_apply w] at h1⟩)
                      (fun hdom ↦ hsimp (himg ▸ (iso.isDominatingSet_image_iff _).mpr hdom))
    · exact hasPermis_of_not_connected_compl (by decide) hcconn
        (by simpa [Fintype.card_fin] using ih)
  · exact hasPermis_of_not_connected (by decide) hconn (by simpa [Fintype.card_fin] using ih)

/-- **Theorem 4(1)**: every finite graph on at most `7` vertices
that is not isomorphic to `SimpleGraph.cycleGraph 7` has a permis. -/
theorem hasPermis_of_card_le_seven {V : Type*} [Finite V] (hcard : Nat.card V ≤ 7)
    (G : SimpleGraph V) (hnotC7 : IsEmpty (G ≃g SimpleGraph.cycleGraph 7)) :
    HasPermis G := by
  classical
  cases nonempty_fintype V
  have hfc : Fintype.card V ≤ 7 := by simpa [Nat.card_eq_fintype_card] using hcard
  by_cases h6 : Fintype.card V ≤ 6
  · exact hasPermis_of_card_le_six (by simpa [Nat.card_eq_fintype_card] using h6) G
  · have h7 : Fintype.card V = 7 := by omega
    let e : V ≃ Fin 7 := Fintype.equivFinOfCardEq h7
    let H : SimpleGraph (Fin 7) := G.comap e.symm
    let iso : G ≃g H := ⟨e, fun {_ _} ↦ by simp [H]⟩
    have hnotH : IsEmpty (H ≃g SimpleGraph.cycleGraph 7) :=
      ⟨fun e' ↦ hnotC7.false (iso.trans e')⟩
    exact (Iso.hasPermis_iff iso).mpr (hasPermis_fin_seven H hnotH)

/-- Exact classification on at most `7` vertices (combining Theorem 4(1) and Proposition 5): `G`
has a permis if and only if `G` is not isomorphic to `SimpleGraph.cycleGraph 7`. -/
theorem hasPermis_iff_not_iso_cycleGraph_seven_of_card_le_seven {V : Type*} [Finite V]
    (hcard : Nat.card V ≤ 7) (G : SimpleGraph V) :
    HasPermis G ↔ IsEmpty (G ≃g SimpleGraph.cycleGraph 7) :=
  ⟨fun h ↦ ⟨fun e ↦ not_hasPermis_cycleGraph_seven ((Iso.hasPermis_iff e).mp h)⟩,
   fun h ↦ hasPermis_of_card_le_seven hcard G h⟩

universe u

/-- **Theorem 4**: a finite graph `G` has a permis whenever it
satisfies any of the four conditions:
1. `|V| ≤ 7` and `G` is not isomorphic to `C_7`;
2. `G` is a comparability graph;
3. the set of simplicial vertices of `G` is a dominating set;
4. `G ≃g H.subst F` is a graph composition of graphs `H` and `F i` that each have a permis. -/
theorem theorem_good_graphs {V : Type u} [Finite V] {G : SimpleGraph V}
    (hgood :
      (Nat.card V ≤ 7 ∧ IsEmpty (G ≃g SimpleGraph.cycleGraph 7)) ∨
      G.IsComparabilityGraph ∨
      G.IsDominatingSet {v : V | G.IsSimplicial v} ∨
      ∃ (I : Type u) (U : I → Type u) (_ : ∀ i, Nonempty (U i))
        (H : SimpleGraph I) (F : ∀ i, SimpleGraph (U i)),
        Nonempty (G ≃g H.subst F) ∧ HasPermis H ∧ ∀ i, HasPermis (F i)) :
    HasPermis G := by
  rcases hgood with ⟨hcard, hnotC7⟩ | hcomp | hsimp | ⟨I, U, _, H, F, ⟨e⟩, hH, hF⟩
  · exact hasPermis_of_card_le_seven hcard G hnotC7
  · exact hasPermis_of_isComparabilityGraph hcomp
  · exact hasPermis_of_isDominatingSet_isSimplicial hsimp
  · exact (Iso.hasPermis_iff e).mpr (hasPermis_subst hH hF)

/-- Every complete graph `⊤ : SimpleGraph V` is a comparability graph (`short_version.tex:448`). -/
theorem isComparabilityGraph_top (V : Type*) :
    (⊤ : SimpleGraph V).IsComparabilityGraph := by
  classical
  let inst : LinearOrder V := linearOrderOfSTO WellOrderingRel
  refine isComparabilityGraph_iff_exists_partialOrder.mpr ⟨inst.toPartialOrder, ?_⟩
  ext u v
  rw [top_adj, Order.comparabilityGraph_adj]
  exact @lt_or_lt_iff_ne V inst u v

/-- A graph `G` is a **permutation graph** if its adjacency coincides with inversions between two
linear orders `L₁` and `L₂` on `V`. -/
@[expose] def IsPermutationGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (L₁ L₂ : LinearOrder V),
    ∀ u v : V, G.Adj u v ↔ (L₁.lt u v ∧ L₂.lt v u) ∨ (L₁.lt v u ∧ L₂.lt u v)

lemma isPermutationGraph_def {V : Type*} (G : SimpleGraph V) :
    IsPermutationGraph G =
      (∃ (L₁ L₂ : LinearOrder V),
        ∀ u v : V, G.Adj u v ↔ (L₁.lt u v ∧ L₂.lt v u) ∨ (L₁.lt v u ∧ L₂.lt u v)) := rfl

@[simp, grind =]
lemma isPermutationGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsPermutationGraph G ↔
      ∃ (L₁ L₂ : LinearOrder V),
        ∀ u v : V, G.Adj u v ↔ (L₁.lt u v ∧ L₂.lt v u) ∨ (L₁.lt v u ∧ L₂.lt u v) := Iff.rfl

/-- Every permutation graph is a comparability graph (`short_version.tex:448`). -/
theorem IsPermutationGraph.isComparabilityGraph {V : Type*} {G : SimpleGraph V}
    (hperm : IsPermutationGraph G) :
    G.IsComparabilityGraph := by
  obtain ⟨L₁, L₂, hadj⟩ := hperm
  let inst : PartialOrder V :=
    { le := fun u v ↦ u = v ∨ (L₁.lt u v ∧ L₂.lt v u)
      lt := fun u v ↦ L₁.lt u v ∧ L₂.lt v u
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | ⟨h1ab, h2ba⟩
        · exact hbc
        · rcases hbc with rfl | ⟨h1bc, h2cb⟩
          · exact Or.inr ⟨h1ab, h2ba⟩
          · exact Or.inr ⟨@lt_trans V L₁.toPreorder a b c h1ab h1bc,
              @lt_trans V L₂.toPreorder c b a h2cb h2ba⟩
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with rfl | ⟨h1ab, _⟩
        · rfl
        · rcases hba with rfl | ⟨h1ba, _⟩
          · rfl
          · exact False.elim (@lt_asymm V L₁.toPreorder a b h1ab h1ba)
      lt_iff_le_not_ge := fun a b ↦ by
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rintro (rfl | ⟨h1', _⟩)
          · exact @lt_irrefl V L₁.toPreorder _ h1
          · exact @lt_asymm V L₁.toPreorder a b h1 h1'
        · exact h1.resolve_left (fun h ↦ h2 (Or.inl h.symm)) }
  refine isComparabilityGraph_iff_exists_partialOrder.mpr ⟨inst, ?_⟩
  ext u v
  rw [Order.comparabilityGraph_adj]
  exact (hadj u v).symm

/-- Every finite permutation graph has a permis. -/
theorem hasPermis_of_isPermutationGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hperm : IsPermutationGraph G) :
    HasPermis G :=
  hasPermis_of_isComparabilityGraph hperm.isComparabilityGraph

/-- Explicit Section 4.2 witness (`short_version.tex:703–704`): there exists a finite graph
(namely `(SimpleGraph.cycleGraph 7).corona (⊥ : SimpleGraph Unit)`) that contains an induced
heptagon `SimpleGraph.cycleGraph 7` and still admits a permis. -/
theorem exists_induced_cycleGraph_seven_hasPermis :
    ∃ (W : Type) (_ : Finite W) (G : SimpleGraph W),
      Nonempty (SimpleGraph.cycleGraph 7 ↪g G) ∧ HasPermis G :=
  ⟨Fin 7 ⊕ Fin 7 × Unit, inferInstance,
    (SimpleGraph.cycleGraph 7).corona (⊥ : SimpleGraph Unit),
    ⟨SimpleGraph.Embedding.coronaInl (SimpleGraph.cycleGraph 7) (⊥ : SimpleGraph Unit)⟩,
    hasPermis_cycleGraph_seven_corona_unit⟩

end TheoremFour

end Papers.arxiv_2307_05216
