module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.PM0110Completeness
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Soundness and Unconditional NP-Hardness of `(0,1,1,0)-PM`

This module proves the soundness direction of `threeSatToPM0110 : CNF ℕ → PM0110Instance` via
direct short alternating-path swaps (`not_isPopular_of_altPathW_2`, `not_isPopular_of_altPathU_3`,
`not_isPopular_of_altPathW_3`, `not_isPopular_of_altPathU_4`, `no_unmatched_pair`,
`no_blocking_unmatched_u`, `no_blocking_unmatched_w`), completing the polynomial-time many-one
reduction `ThreeSAT ≤_p PM0110` and establishing the unconditional NP-hardness of `PM0110`
(Faenza–Kavitha–Powers–Zhang 2019, cited at `main.tex:561`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2310_12269.pmBuildPM0110_sat_of_mem`: any popular matching of `pmBuildPM0110`
  avoiding $(x, y)$ and covering $t$ induces a satisfying variable assignment for `triples`.
* `Papers.arxiv_2310_12269.threeSatToPM0110_mem_iff`: exact yes-instance equivalence between
  `ThreeSAT` and `PM0110`.
* `Papers.arxiv_2310_12269.polyTimeReducible_ThreeSAT_PM0110`: polynomial-time many-one
  reduction `ThreeSAT ≤_p PM0110`.
* `Papers.arxiv_2310_12269.pm0110_npHard`: unconditional `NPHard encPM0110 PM0110`.
-/

open Finset Cslib.Complexity Cslib.Logic.PL

namespace Papers.arxiv_2310_12269

public section

/-! ### Fast neighborhood classification and shorthand helpers -/

private lemma prefSign_nat_lt' {a b : ℕ} (h : a < b) :
    PrefInstance.prefSign (a : ℝ) (b : ℝ) = -1 :=
  PrefInstance.prefSign_of_lt (Nat.cast_lt.2 h)

private lemma prefSign_nat_gt' {a b : ℕ} (h : b < a) :
    PrefInstance.prefSign (a : ℝ) (b : ℝ) = 1 :=
  PrefInstance.prefSign_of_gt (Nat.cast_lt.2 h)

private def pmClauseUIdx (k : ℕ) : ℕ :=
  match k with
  | 0 | 1 | 2 => 0 | 3 | 4 | 14 => 1 | 5 | 6 => 2
  | 7 | 8 | 9 => 3 | 10 | 11 | 15 => 4 | 12 | 13 => 5
  | 17 => 6 | 18 | 19 | 20 => 7 | 21 => 8 | 22 | 23 | 24 => 9
  | 16 | 25 => 10 | 26 | 27 | 28 => 11 | _ => 99

private def pmClauseWIdx (k : ℕ) : ℕ :=
  match k with
  | 4 | 6 => 0 | 2 | 3 => 1 | 1 | 5 | 7 => 2
  | 11 | 13 => 3 | 9 | 10 => 4 | 8 | 12 | 16 => 5
  | 17 | 18 | 20 => 6 | 14 | 19 => 7 | 21 | 22 | 24 => 8
  | 15 | 23 => 9 | 25 | 26 | 28 => 10 | 27 => 11 | _ => 99

private lemma pmClauseEdge_u_info {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (c k : ℕ) (hc : c < C) (hk : k < 29) :
    let u := (pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by omega))).1
    ((k = 20 ∨ k = 24 ∨ k = 28) ∧ 4 ≤ u ∧ u < 4 + 2 * V) ∨
    (u = 4 + 2 * V + 12 * c + pmClauseUIdx k ∧ pmClauseUIdx k < 12) := by
  have hc' : c < triples.length := by rw [hWF.len]; exact hc
  have ⟨hv0, hv1, hv2⟩ := hWF.bounds c hc'
  dsimp only
  rw [pmEdgeTuple_clause hWF c k hc hk]
  interval_cases k
  all_goals try (right; simp [pmClauseUIdx]; done)
  · cases hpol : (triples[c]'hc').1.2
    · right; simp [hpol, pmClauseUIdx]
    · left
      simp only [pmClauseGadgetEdges_getElem_20, pmLitEdge_of_true hpol]
      exact ⟨by simp, by omega, by omega⟩
  · cases hpol : (triples[c]'hc').2.1.2
    · right; simp [hpol, pmClauseUIdx]
    · left
      simp only [pmClauseGadgetEdges_getElem_24, pmLitEdge_of_true hpol]
      exact ⟨by simp, by omega, by omega⟩
  · cases hpol : (triples[c]'hc').2.2.2
    · right; simp [hpol, pmClauseUIdx]
    · left
      simp only [pmClauseGadgetEdges_getElem_28, pmLitEdge_of_true hpol]
      exact ⟨by simp, by omega, by omega⟩

private lemma pmClauseEdge_w_info {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (c k : ℕ) (hc : c < C) (hk : k < 29) :
    let w := (pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by omega))).2.1
    (k = 0 ∧ w = 1) ∨
    ((k = 20 ∨ k = 24 ∨ k = 28) ∧ 3 ≤ w ∧ w < 3 + 3 * V) ∨
    (w = 3 + 3 * V + 12 * c + pmClauseWIdx k ∧ pmClauseWIdx k < 12) := by
  have hc' : c < triples.length := by rw [hWF.len]; exact hc
  have ⟨hv0, hv1, hv2⟩ := hWF.bounds c hc'
  dsimp only
  rw [pmEdgeTuple_clause hWF c k hc hk]
  interval_cases k
  · left; simp
  all_goals try (right; right; simp [pmClauseWIdx]; done)
  · cases hpol : (triples[c]'hc').1.2
    · right; left
      simp only [pmClauseGadgetEdges_getElem_20, pmLitEdge_of_false hpol]
      exact ⟨by simp, by omega, by omega⟩
    · right; right; simp [hpol, pmClauseWIdx]
  · cases hpol : (triples[c]'hc').2.1.2
    · right; left
      simp only [pmClauseGadgetEdges_getElem_24, pmLitEdge_of_false hpol]
      exact ⟨by simp, by omega, by omega⟩
    · right; right; simp [hpol, pmClauseWIdx]
  · cases hpol : (triples[c]'hc').2.2.2
    · right; left
      simp only [pmClauseGadgetEdges_getElem_28, pmLitEdge_of_false hpol]
      exact ⟨by simp, by omega, by omega⟩
    · right; right; simp [hpol, pmClauseWIdx]

private lemma pmEdge_u_eq_0 {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (e : (pmBuildInst V C triples).Edge)
    (hu : (pmEdgeTuple e).1 = 0) : e = pmMkEdge hWF 0 (by clear hu e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨i, hi, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hu
    interval_cases k <;> simp at hu
    rfl
  · rw [pmEdgeTuple_var hWF i k hi hk] at hu
    interval_cases k <;> simp at hu
  · rcases pmClauseEdge_u_info hWF c k hc hk with ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma pmEdge_u_eq_2 {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (e : (pmBuildInst V C triples).Edge)
    (hu : (pmEdgeTuple e).1 = 2) : e = pmMkEdge hWF 2 (by clear hu e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨i, hi, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hu
    interval_cases k <;> simp at hu
    rfl
  · rw [pmEdgeTuple_var hWF i k hi hk] at hu
    interval_cases k <;> simp at hu
    all_goals omega
  · rcases pmClauseEdge_u_info hWF c k hc hk with ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma pmEdge_w_eq_0 {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (e : (pmBuildInst V C triples).Edge)
    (hw : (pmEdgeTuple e).2.1 = 0) :
    e = pmMkEdge hWF 0 (by clear hw e; omega) ∨
    e = pmMkEdge hWF 1 (by clear hw e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨i, hi, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hw
    interval_cases k <;> simp at hw
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [pmEdgeTuple_var hWF i k hi hk] at hw
    interval_cases k <;> simp at hw
  · rcases pmClauseEdge_w_info hWF c k hc hk with ⟨_, h1⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma pmEdge_w_eq_r {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {i : ℕ} (hi : i < V)
    (e : (pmBuildInst V C triples).Edge) (hw : (pmEdgeTuple e).2.1 = 3 + 3 * i + 2) :
    e = pmMkEdge hWF (5 + 6 * i + 3) (by clear hw e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hw
    interval_cases k <;> simp at hw
  · rw [pmEdgeTuple_var hWF j k hj hk] at hw
    interval_cases k <;> simp at hw
    all_goals try omega
    have : j = i := by omega
    subst this; rfl
  · have hc' : c < triples.length := by rw [hWF.len]; exact hc
    rcases pmClauseEdge_w_info hWF c k hc hk with ⟨_, h1⟩ | ⟨hkL, _, _⟩ | ⟨h1, _⟩
    · omega
    · rw [pmEdgeTuple_clause hWF c k hc hk] at hw
      rcases hkL with rfl | rfl | rfl
      · cases hpol : (triples[c]'hc').1.2 <;>
          (simp [hpol] at hw; omega)
      · cases hpol : (triples[c]'hc').2.1.2 <;>
          (simp [hpol] at hw; omega)
      · cases hpol : (triples[c]'hc').2.2.2 <;>
          (simp [hpol] at hw; omega)
    · omega

private lemma pmEdge_u_eq_ap {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {i : ℕ} (hi : i < V)
    (e : (pmBuildInst V C triples).Edge) (hu : (pmEdgeTuple e).1 = 4 + 2 * i + 1) :
    e = pmMkEdge hWF (5 + 6 * i + 4) (by clear hu e; omega) ∨
    e = pmMkEdge hWF (5 + 6 * i + 5) (by clear hu e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hu
    interval_cases k <;> (simp at hu; first | done | omega)
  · rw [pmEdgeTuple_var hWF j k hj hk] at hu
    interval_cases k <;> simp at hu
    all_goals try omega
    · have : j = i := by omega
      subst this; exact Or.inl rfl
    · have : j = i := by omega
      subst this; exact Or.inr rfl
  · have hc' : c < triples.length := by rw [hWF.len]; exact hc
    rcases pmClauseEdge_u_info hWF c k hc hk with ⟨hkL, _, _⟩ | ⟨h1, _⟩
    · rw [pmEdgeTuple_clause hWF c k hc hk] at hu
      rcases hkL with rfl | rfl | rfl
      · cases hpol : (triples[c]'hc').1.2 <;>
          (simp [hpol] at hu; omega)
      · cases hpol : (triples[c]'hc').2.1.2 <;>
          (simp [hpol] at hu; omega)
      · cases hpol : (triples[c]'hc').2.2.2 <;>
          (simp [hpol] at hu; omega)
    · omega

private lemma pmEdge_w_eq_bp {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {i : ℕ} (hi : i < V)
    (e : (pmBuildInst V C triples).Edge) (hw : (pmEdgeTuple e).2.1 = 3 + 3 * i + 1) :
    e = pmMkEdge hWF (5 + 6 * i + 2) (by clear hw e; omega) ∨
    e = pmMkEdge hWF (5 + 6 * i + 4) (by clear hw e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hw
    interval_cases k <;> simp at hw
    omega
  · rw [pmEdgeTuple_var hWF j k hj hk] at hw
    interval_cases k <;> simp at hw
    all_goals try omega
    · have : j = i := by omega
      subst this; exact Or.inl rfl
    · have : j = i := by omega
      subst this; exact Or.inr rfl
  · have hc' : c < triples.length := by rw [hWF.len]; exact hc
    rcases pmClauseEdge_w_info hWF c k hc hk with ⟨_, h1⟩ | ⟨hkL, _, _⟩ | ⟨h1, _⟩
    · omega
    · rw [pmEdgeTuple_clause hWF c k hc hk] at hw
      rcases hkL with rfl | rfl | rfl
      · cases hpol : (triples[c]'hc').1.2 <;>
          (simp [hpol] at hw; omega)
      · cases hpol : (triples[c]'hc').2.1.2 <;>
          (simp [hpol] at hw; omega)
      · cases hpol : (triples[c]'hc').2.2.2 <;>
          (simp [hpol] at hw; omega)
    · omega

private lemma pmEdge_u_eq_a {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {i : ℕ} (hi : i < V)
    (e : (pmBuildInst V C triples).Edge) (hu : (pmEdgeTuple e).1 = 4 + 2 * i)
    (hNoLit : ∀ c (hc : c < C) (r : ℕ) (hr : r < 3),
      e ≠ pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)) :
    e = pmMkEdge hWF (5 + 6 * i + 1) (by clear hu hNoLit e; omega) ∨
    e = pmMkEdge hWF (5 + 6 * i + 2) (by clear hu hNoLit e; omega) ∨
    e = pmMkEdge hWF (5 + 6 * i + 3) (by clear hu hNoLit e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hu
    interval_cases k <;> (simp at hu; first | done | omega)
  · rw [pmEdgeTuple_var hWF j k hj hk] at hu
    interval_cases k <;> simp at hu
    all_goals try omega
    · have : j = i := by omega
      subst this; exact Or.inl rfl
    · have : j = i := by omega
      subst this; exact Or.inr (Or.inl rfl)
    · have : j = i := by omega
      subst this; exact Or.inr (Or.inr rfl)
  · rcases pmClauseEdge_u_info hWF c k hc hk with ⟨hkL, _, _⟩ | ⟨h1, _⟩
    · rcases hkL with rfl | rfl | rfl
      · exact absurd rfl (hNoLit c hc 0 (by omega))
      · exact absurd rfl (hNoLit c hc 1 (by omega))
      · exact absurd rfl (hNoLit c hc 2 (by omega))
    · omega

private lemma pmEdge_w_eq_b {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {i : ℕ} (hi : i < V)
    (e : (pmBuildInst V C triples).Edge) (hw : (pmEdgeTuple e).2.1 = 3 + 3 * i)
    (hNoLit : ∀ c (hc : c < C) (r : ℕ) (hr : r < 3),
      e ≠ pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)) :
    e = pmMkEdge hWF (5 + 6 * i + 0) (by clear hw hNoLit e; omega) ∨
    e = pmMkEdge hWF (5 + 6 * i + 1) (by clear hw hNoLit e; omega) ∨
    e = pmMkEdge hWF (5 + 6 * i + 5) (by clear hw hNoLit e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hw
    interval_cases k <;> simp at hw
    all_goals omega
  · rw [pmEdgeTuple_var hWF j k hj hk] at hw
    interval_cases k <;> simp at hw
    all_goals try omega
    · have : j = i := by omega
      subst this; exact Or.inl rfl
    · have : j = i := by omega
      subst this; exact Or.inr (Or.inl rfl)
    · have : j = i := by omega
      subst this; exact Or.inr (Or.inr rfl)
  · rcases pmClauseEdge_w_info hWF c k hc hk with ⟨_, h1⟩ | ⟨hkL, _, _⟩ | ⟨h1, _⟩
    · omega
    · rcases hkL with rfl | rfl | rfl
      · exact absurd rfl (hNoLit c hc 0 (by omega))
      · exact absurd rfl (hNoLit c hc 1 (by omega))
      · exact absurd rfl (hNoLit c hc 2 (by omega))
    · omega

private lemma pmEdge_u_clause {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {c rem : ℕ} (hc : c < C) (hrem : rem < 12)
    (e : (pmBuildInst V C triples).Edge) (hu : (pmEdgeTuple e).1 = 4 + 2 * V + 12 * c + rem) :
    ∃ (k : ℕ) (hk : k < 29), pmClauseUIdx k = rem ∧
      e = pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by clear hu e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨c', hc', k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hu
    interval_cases k <;> (simp at hu; omega)
  · rw [pmEdgeTuple_var hWF j k hj hk] at hu
    interval_cases k <;> (simp at hu; omega)
  · rcases pmClauseEdge_u_info hWF c' k hc' hk with ⟨_, _, h1⟩ | ⟨h1, h2⟩
    · omega
    · have hcc : c' = c := by omega
      subst hcc; exact ⟨k, hk, by omega, rfl⟩

private lemma pmEdge_w_clause {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {c rem : ℕ} (hc : c < C) (hrem : rem < 12)
    (e : (pmBuildInst V C triples).Edge) (hw : (pmEdgeTuple e).2.1 = 3 + 3 * V + 12 * c + rem) :
    ∃ (k : ℕ) (hk : k < 29), pmClauseWIdx k = rem ∧
      e = pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by clear hw e; omega) := by
  rcases pmEdge_decomp hWF e with ⟨k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ | ⟨c', hc', k, hk, rfl⟩
  · rw [pmEdgeTuple_anchor hWF k hk] at hw
    interval_cases k <;> (simp at hw; omega)
  · rw [pmEdgeTuple_var hWF j k hj hk] at hw
    interval_cases k <;> (simp at hw; omega)
  · rcases pmClauseEdge_w_info hWF c' k hc' hk with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · have hcc : c' = c := by omega
      subst hcc; exact ⟨k, hk, by omega, rfl⟩

private theorem pmClauseUIdx_cases :
    ∀ k : Fin 29,
      (pmClauseUIdx k.1 = 0 → k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) ∧
      (pmClauseUIdx k.1 = 1 → k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 14) ∧
      (pmClauseUIdx k.1 = 2 → k.1 = 5 ∨ k.1 = 6) ∧
      (pmClauseUIdx k.1 = 3 → k.1 = 7 ∨ k.1 = 8 ∨ k.1 = 9) ∧
      (pmClauseUIdx k.1 = 4 → k.1 = 10 ∨ k.1 = 11 ∨ k.1 = 15) ∧
      (pmClauseUIdx k.1 = 5 → k.1 = 12 ∨ k.1 = 13) ∧
      (pmClauseUIdx k.1 = 6 → k.1 = 17) ∧
      (pmClauseUIdx k.1 = 7 → k.1 = 18 ∨ k.1 = 19 ∨ k.1 = 20) ∧
      (pmClauseUIdx k.1 = 8 → k.1 = 21) ∧
      (pmClauseUIdx k.1 = 9 → k.1 = 22 ∨ k.1 = 23 ∨ k.1 = 24) ∧
      (pmClauseUIdx k.1 = 10 → k.1 = 16 ∨ k.1 = 25) ∧
      (pmClauseUIdx k.1 = 11 → k.1 = 26 ∨ k.1 = 27 ∨ k.1 = 28) := by decide

private theorem pmClauseWIdx_cases :
    ∀ k : Fin 29,
      (pmClauseWIdx k.1 = 0 → k.1 = 4 ∨ k.1 = 6) ∧
      (pmClauseWIdx k.1 = 1 → k.1 = 2 ∨ k.1 = 3) ∧
      (pmClauseWIdx k.1 = 2 → k.1 = 1 ∨ k.1 = 5 ∨ k.1 = 7) ∧
      (pmClauseWIdx k.1 = 3 → k.1 = 11 ∨ k.1 = 13) ∧
      (pmClauseWIdx k.1 = 4 → k.1 = 9 ∨ k.1 = 10) ∧
      (pmClauseWIdx k.1 = 5 → k.1 = 8 ∨ k.1 = 12 ∨ k.1 = 16) ∧
      (pmClauseWIdx k.1 = 6 → k.1 = 17 ∨ k.1 = 18 ∨ k.1 = 20) ∧
      (pmClauseWIdx k.1 = 7 → k.1 = 14 ∨ k.1 = 19) ∧
      (pmClauseWIdx k.1 = 8 → k.1 = 21 ∨ k.1 = 22 ∨ k.1 = 24) ∧
      (pmClauseWIdx k.1 = 9 → k.1 = 15 ∨ k.1 = 23) ∧
      (pmClauseWIdx k.1 = 10 → k.1 = 25 ∨ k.1 = 26 ∨ k.1 = 28) ∧
      (pmClauseWIdx k.1 = 11 → k.1 = 27) := by decide

private lemma pmClauseUIdx_lit (r k : ℕ) (hr : r < 3) (hk : k < 29)
    (h : pmClauseUIdx k = 7 + 2 * r) :
    k = 17 + 4 * r + 1 ∨ k = 17 + 4 * r + 2 ∨ k = 17 + 4 * r + 3 := by
  have hcU := pmClauseUIdx_cases ⟨k, hk⟩
  interval_cases r
  · exact hcU.2.2.2.2.2.2.2.1 h
  · exact hcU.2.2.2.2.2.2.2.2.2.1 h
  · exact hcU.2.2.2.2.2.2.2.2.2.2.2 h

private lemma pmClauseWIdx_lit (r k : ℕ) (hr : r < 3) (hk : k < 29)
    (h : pmClauseWIdx k = 6 + 2 * r) :
    k = 17 + 4 * r ∨ k = 17 + 4 * r + 1 ∨ k = 17 + 4 * r + 3 := by
  have hcW := pmClauseWIdx_cases ⟨k, hk⟩
  interval_cases r
  · exact hcW.2.2.2.2.2.2.1 h
  · exact hcW.2.2.2.2.2.2.2.2.1 h
  · exact hcW.2.2.2.2.2.2.2.2.2.2.1 h

private def pmSlotLit (tr : ClauseTriple) (r : ℕ) : ℕ × Bool :=
  match r with
  | 0 => tr.1
  | 1 => tr.2.1
  | _ => tr.2.2

private lemma pmEdgeTuple_slot {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (c r : ℕ) (hc : c < C) (hr : r < 3) :
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r)) (by omega)) =
      (4 + 2 * V + 12 * c + (6 + 2 * r), 3 + 3 * V + 12 * c + (6 + 2 * r), 2, 1) ∧
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) (by omega)) =
      (4 + 2 * V + 12 * c + (7 + 2 * r), 3 + 3 * V + 12 * c + (6 + 2 * r), 3, 3) ∧
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 2)) (by omega)) =
      (4 + 2 * V + 12 * c + (7 + 2 * r), 3 + 3 * V + 12 * c + (7 + 2 * r), 1, 2) ∧
    pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)) =
      pmLitEdge V C c r (pmSlotLit (triples[c]'(by rw [hWF.len]; exact hc)) r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pmEdgeTuple_clause hWF c (17 + 4 * r) hc (by omega)]
    interval_cases r <;> simp
  · rw [pmEdgeTuple_clause hWF c (17 + 4 * r + 1) hc (by omega)]
    interval_cases r <;> simp
  · rw [pmEdgeTuple_clause hWF c (17 + 4 * r + 2) hc (by omega)]
    interval_cases r <;> simp
  · rw [pmEdgeTuple_clause hWF c (17 + 4 * r + 3) hc (by omega)]
    interval_cases r <;> simp [pmSlotLit]

private lemma pm_neU {V C : ℕ} {triples : List ClauseTriple}
    {M : Finset (pmBuildInst V C triples).Edge}
    (hM : (pmBuildInst V C triples).toPrefInstance.graph.IsMatching M)
    {e₁ e₂ : (pmBuildInst V C triples).Edge} (h1 : e₁ ∈ M) (h2 : e₂ ∈ M)
    (hne : e₁.1.1 ≠ e₂.1.1) (hu : (pmEdgeTuple e₁).1 = (pmEdgeTuple e₂).1) : False :=
  hne (congrArg (fun a : (pmBuildInst V C triples).Edge => a.1.1)
    (hM.uEnd_inj _ h1 _ h2 (Fin.ext hu)))

private lemma pm_neW {V C : ℕ} {triples : List ClauseTriple}
    {M : Finset (pmBuildInst V C triples).Edge}
    (hM : (pmBuildInst V C triples).toPrefInstance.graph.IsMatching M)
    {e₁ e₂ : (pmBuildInst V C triples).Edge} (h1 : e₁ ∈ M) (h2 : e₂ ∈ M)
    (hne : e₁.1.1 ≠ e₂.1.1) (hw : (pmEdgeTuple e₁).2.1 = (pmEdgeTuple e₂).2.1) : False :=
  hne (congrArg (fun a : (pmBuildInst V C triples).Edge => a.1.1)
    (hM.wEnd_inj _ h1 _ h2 (Fin.ext hw)))

private lemma pm_blkU {V C : ℕ} {triples : List ClauseTriple}
    {M : Finset (pmBuildInst V C triples).Edge}
    (hPop : (pmBuildInst V C triples).toPrefInstance.IsPopular M)
    {e f : (pmBuildInst V C triples).Edge} (he : e ∈ M)
    {u : Fin (pmBuildInst V C triples).nU}
    (hunm : ¬(pmBuildInst V C triples).toPrefInstance.graph.MatchedU M u)
    (hfu : (pmEdgeTuple f).1 = u.1)
    (hw : (pmEdgeTuple e).2.1 = (pmEdgeTuple f).2.1)
    (hp : (pmEdgeTuple e).2.2.2 < (pmEdgeTuple f).2.2.2) : False :=
  PrefInstance.no_blocking_unmatched_u
    (pmBuildInst V C triples).strictAcceptable_toPrefInstance hPop he
    (by rwa [show (pmBuildInst V C triples).toPrefInstance.graph.uEnd f = u from Fin.ext hfu])
    (Fin.ext hw) (Nat.cast_lt.2 hp)

private lemma pm_blkW {V C : ℕ} {triples : List ClauseTriple}
    {M : Finset (pmBuildInst V C triples).Edge}
    (hPop : (pmBuildInst V C triples).toPrefInstance.IsPopular M)
    {e f : (pmBuildInst V C triples).Edge} (he : e ∈ M)
    {w : Fin (pmBuildInst V C triples).nW}
    (hunm : ¬(pmBuildInst V C triples).toPrefInstance.graph.MatchedW M w)
    (hfw : (pmEdgeTuple f).2.1 = w.1)
    (hu : (pmEdgeTuple e).1 = (pmEdgeTuple f).1)
    (hp : (pmEdgeTuple e).2.2.1 < (pmEdgeTuple f).2.2.1) : False :=
  PrefInstance.no_blocking_unmatched_w
    (pmBuildInst V C triples).strictAcceptable_toPrefInstance hPop he
    (by rwa [show (pmBuildInst V C triples).toPrefInstance.graph.wEnd f = w from Fin.ext hfw])
    (Fin.ext hu) (Nat.cast_lt.2 hp)

private lemma pm_unmPair {V C : ℕ} {triples : List ClauseTriple}
    {M : Finset (pmBuildInst V C triples).Edge}
    (hPop : (pmBuildInst V C triples).toPrefInstance.IsPopular M)
    (f : (pmBuildInst V C triples).Edge)
    {u : Fin (pmBuildInst V C triples).nU} {w : Fin (pmBuildInst V C triples).nW}
    (hu : ¬(pmBuildInst V C triples).toPrefInstance.graph.MatchedU M u)
    (hw : ¬(pmBuildInst V C triples).toPrefInstance.graph.MatchedW M w)
    (hfu : (pmEdgeTuple f).1 = u.1) (hfw : (pmEdgeTuple f).2.1 = w.1) : False :=
  PrefInstance.no_unmatched_pair
    (pmBuildInst V C triples).strictAcceptable_toPrefInstance hPop f
    (by rwa [show (pmBuildInst V C triples).toPrefInstance.graph.uEnd f = u from Fin.ext hfu])
    (by rwa [show (pmBuildInst V C triples).toPrefInstance.graph.wEnd f = w from Fin.ext hfw])

/-! ### Modular soundness steps -/

/-- Step 1: No literal cross-edge (`17 + 4*r + 3`) can belong to `M`. -/
private lemma pmSound_noLit {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {M : Finset (pmBuildInst V C triples).Edge}
    (hPop : (pmBuildInst V C triples).toPrefInstance.IsPopular M)
    (hx_unm : ¬(pmBuildInst V C triples).toPrefInstance.graph.MatchedU M
      ⟨0, by change 0 < 4 + 2 * V + 12 * C; omega⟩)
    (hea1 : pmMkEdge hWF 1 (by omega) ∈ M)
    (c : ℕ) (hc : c < C) (r : ℕ) (hr : r < 3) :
    pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega) ∉ M := by
  intro hLitM
  let PI := (pmBuildInst V C triples).toPrefInstance
  have hSA := (pmBuildInst V C triples).strictAcceptable_toPrefInstance
  have hM := hPop.isMatching
  have hc' : c < triples.length := by rw [hWF.len]; exact hc
  let lit := pmSlotLit (triples[c]'hc') r
  have hlv : lit.1 < V := by
    have ⟨h0, h1, h2⟩ := hWF.bounds c hc'
    dsimp only [lit]
    interval_cases r
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨hT0, hT1, hT2, hT3⟩ := pmEdgeTuple_slot hWF c r hc hr
  cases hpol : lit.2
  · have hT3' : pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)) =
        (4 + 2 * V + 12 * c + (7 + 2 * r), 3 + 3 * lit.1, 2, 3 * C + 2 - (3 * c + r)) := by
      simpa [lit, hpol, Nat.add_assoc] using hT3
    have hwDr_m : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + (6 + 2 * r), by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop hLitM hunm
        (f := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) (by omega))
        (by rw [hT1]) (by rw [hT3', hT1]) (by rw [hT3', hT1]; dsimp only; omega)
    have hpDrwDr : pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r)) (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hwDr_m
      obtain ⟨e, heM, hw⟩ := hwDr_m
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases pmClauseWIdx_lit r k hr hk hidx with rfl | rfl | rfl
      · exact heM
      · exact False.elim (pm_neU hM hLitM heM (by simp [pmMkEdge_val]) (by rw [hT3', hT1]))
      · have hv := congrArg Fin.val hw
        rw [pmEdge_wEnd_val, hT3'] at hv; dsimp only at hv; omega
    have hA0 := pmEdgeTuple_anchor hWF 0 (by omega)
    have hA1 := pmEdgeTuple_anchor hWF 1 (by omega)
    have hV0 := pmEdgeTuple_var hWF lit.1 0 hlv (by omega)
    refine PrefInstance.not_isPopular_of_altPathU_3 hSA hPop
      (u₀ := ⟨0, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₁ := ⟨1, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₂ := ⟨4 + 2 * V + 12 * c + (7 + 2 * r), by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₃ := ⟨4 + 2 * V + 12 * c + (6 + 2 * r), by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (w₀ := ⟨0, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₁ := ⟨3 + 3 * lit.1, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₂ := ⟨3 + 3 * V + 12 * c + (6 + 2 * r), by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (e₀ := pmMkEdge hWF 1 (by omega))
      (e₁ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega))
      (e₂ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r)) (by omega))
      (f₀ := pmMkEdge hWF 0 (by omega))
      (f₁ := pmMkEdge hWF (5 + 6 * lit.1 + 0) (by omega))
      (f₂ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) (by omega))
      (by simp [List.nodup_cons, Fin.ext_iff]; omega)
      (by simp [List.nodup_cons, Fin.ext_iff]; omega)
      hx_unm hea1 hLitM hpDrwDr
      (Fin.ext (by rw [pmEdge_uEnd_val, hA1]; rfl))
      (Fin.ext (by rw [pmEdge_wEnd_val, hA1]; rfl))
      (Fin.ext (by rw [pmEdge_uEnd_val, hT3']))
      (Fin.ext (by rw [pmEdge_wEnd_val, hT3']))
      (Fin.ext (by rw [pmEdge_uEnd_val, hT0]))
      (Fin.ext (by rw [pmEdge_wEnd_val, hT0]))
      (Fin.ext (by rw [pmEdge_uEnd_val, hA0]; rfl))
      (Fin.ext (by rw [pmEdge_wEnd_val, hA0]; rfl))
      (Fin.ext (by rw [pmEdge_uEnd_val, hV0]; rfl))
      (Fin.ext (by rw [pmEdge_wEnd_val, hV0]; rfl))
      (Fin.ext (by rw [pmEdge_uEnd_val, hT1]))
      (Fin.ext (by rw [pmEdge_wEnd_val, hT1])) ?_
    rw [pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
      pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW,
      hA1, hA0, hV0, hT3', hT0, hT1]
    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
    rw [prefSign_nat_gt' (by omega), prefSign_nat_lt' (by omega),
      prefSign_nat_gt' (by omega), prefSign_nat_lt' (by omega), prefSign_nat_lt' (by omega)]
    norm_num
  · have hT3' : pmEdgeTuple (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)) =
        (4 + 2 * lit.1, 3 + 3 * V + 12 * c + (6 + 2 * r), 3 * C + 2 - (3 * c + r), 2) := by
      simpa [lit, hpol, Nat.add_assoc] using hT3
    have hV3 := pmEdgeTuple_var hWF lit.1 3 hlv (by omega)
    have hrv_unm : ¬PI.graph.MatchedW M
        ⟨3 + 3 * lit.1 + 2, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      rw [BipartiteGraph.matchedW_iff]
      rintro ⟨e, heM, hw⟩
      have he3 := pmEdge_w_eq_r hWF hlv e (congrArg Fin.val hw); subst he3
      exact pm_neU hM hLitM heM (by simp [pmMkEdge_val]; omega) (by rw [hT3', hV3]; rfl)
    have huDr_m : PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + (7 + 2 * r), by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkU hPop hLitM hunm
        (f := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) (by omega))
        (by rw [hT1]) (by rw [hT3', hT1]) (by rw [hT3', hT1]; dsimp only; omega)
    have huDrqDr : pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 2)) (by omega) ∈ M := by
      rw [BipartiteGraph.matchedU_iff] at huDr_m
      obtain ⟨e, heM, hu⟩ := huDr_m
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      rcases pmClauseUIdx_lit r k hr hk hidx with rfl | rfl | rfl
      · exact False.elim (pm_neW hM hLitM heM (by simp [pmMkEdge_val]) (by rw [hT3', hT1]))
      · exact heM
      · have hv := congrArg Fin.val hu
        rw [pmEdge_uEnd_val, hT3'] at hv; dsimp only at hv; omega
    refine PrefInstance.not_isPopular_of_altPathW_2 hSA hPop
      (w₀ := ⟨3 + 3 * lit.1 + 2, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₁ := ⟨3 + 3 * V + 12 * c + (6 + 2 * r), by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₂ := ⟨3 + 3 * V + 12 * c + (7 + 2 * r), by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (u₀ := ⟨4 + 2 * lit.1, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₁ := ⟨4 + 2 * V + 12 * c + (7 + 2 * r), by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (e₀ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega))
      (e₁ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 2)) (by omega))
      (f₀ := pmMkEdge hWF (5 + 6 * lit.1 + 3) (by omega))
      (f₁ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 1)) (by omega))
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      hrv_unm hLitM huDrqDr
      (Fin.ext (by rw [pmEdge_uEnd_val, hT3']))
      (Fin.ext (by rw [pmEdge_wEnd_val, hT3']))
      (Fin.ext (by rw [pmEdge_uEnd_val, hT2]))
      (Fin.ext (by rw [pmEdge_wEnd_val, hT2]))
      (Fin.ext (by rw [pmEdge_uEnd_val, hV3]; rfl))
      (Fin.ext (by rw [pmEdge_wEnd_val, hV3]; rfl))
      (Fin.ext (by rw [pmEdge_uEnd_val, hT1]))
      (Fin.ext (by rw [pmEdge_wEnd_val, hT1])) ?_
    rw [pmEdge_valW, pmEdge_valW, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
      hV3, hT3', hT2, hT1]
    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
    rw [prefSign_nat_lt' (by omega), prefSign_nat_gt' (by omega), prefSign_nat_lt' (by omega)]
    norm_num

/-- Step 2: Every variable gadget `i < V` is in state `T_i` or `F_i`. -/
private lemma pmSound_varState {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {M : Finset (pmBuildInst V C triples).Edge}
    (hPop : (pmBuildInst V C triples).toPrefInstance.IsPopular M)
    (hea1 : pmMkEdge hWF 1 (by omega) ∈ M)
    (hNotLitM : ∀ e ∈ M, ∀ c (hc : c < C) (r : ℕ) (hr : r < 3),
      e ≠ pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega))
    (i : ℕ) (hi : i < V) :
    (pmMkEdge hWF (5 + 6 * i + 1) (by omega) ∈ M ∧
      pmMkEdge hWF (5 + 6 * i + 4) (by omega) ∈ M) ∨
    (pmMkEdge hWF (5 + 6 * i + 2) (by omega) ∈ M ∧
      pmMkEdge hWF (5 + 6 * i + 5) (by omega) ∈ M) := by
  let PI := (pmBuildInst V C triples).toPrefInstance
  have hM := hPop.isMatching
  have hV := fun (k : ℕ) (hk : k < 6) => pmEdgeTuple_var hWF i k hi hk
  have hev0_not : pmMkEdge hWF (5 + 6 * i + 0) (by omega) ∉ M := fun h0 =>
    pm_neU hM hea1 h0 (by simp [pmMkEdge_val]; omega)
      (by rw [pmEdgeTuple_anchor hWF 1 (by omega), hV 0 (by omega)]; rfl)
  have ha_m : PI.graph.MatchedU M ⟨4 + 2 * i, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
    by_contra hunm
    have hr_unm : ¬PI.graph.MatchedW M
        ⟨3 + 3 * i + 2, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      rw [BipartiteGraph.matchedW_iff]
      rintro ⟨e, heM, hw⟩
      have he3 := pmEdge_w_eq_r hWF hi e (congrArg Fin.val hw); subst he3
      exact hunm (BipartiteGraph.matchedU_iff.2 ⟨_, heM,
        Fin.ext (by rw [pmEdge_uEnd_val, hV 3 (by omega)]; rfl)⟩)
    exact pm_unmPair hPop (pmMkEdge hWF (5 + 6 * i + 3) (by omega)) hunm hr_unm
      (by rw [hV 3 (by omega)]; rfl) (by rw [hV 3 (by omega)]; rfl)
  have hap_m : PI.graph.MatchedU M ⟨4 + 2 * i + 1, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
    by_contra hunm
    have hb_m : PI.graph.MatchedW M ⟨3 + 3 * i, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hbu
      exact pm_unmPair hPop (pmMkEdge hWF (5 + 6 * i + 5) (by omega)) hunm hbu
        (by rw [hV 5 (by omega)]; rfl) (by rw [hV 5 (by omega)]; rfl)
    have hbp_m : PI.graph.MatchedW M
        ⟨3 + 3 * i + 1, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hbpu
      exact pm_unmPair hPop (pmMkEdge hWF (5 + 6 * i + 4) (by omega)) hunm hbpu
        (by rw [hV 4 (by omega)]; rfl) (by rw [hV 4 (by omega)]; rfl)
    rw [BipartiteGraph.matchedW_iff] at hb_m hbp_m
    obtain ⟨eb, hebM, hwb⟩ := hb_m; obtain ⟨ebp, hebpM, hwbp⟩ := hbp_m
    have heb1 : eb = pmMkEdge hWF (5 + 6 * i + 1) (by omega) := by
      rcases pmEdge_w_eq_b hWF hi eb (congrArg Fin.val hwb) (hNotLitM eb hebM) with rfl | rfl | rfl
      · exact absurd hebM hev0_not
      · rfl
      · exact absurd (BipartiteGraph.matchedU_iff.2 ⟨_, hebM,
          Fin.ext (by rw [pmEdge_uEnd_val, hV 5 (by omega)]; rfl)⟩) hunm
    have hebp2 : ebp = pmMkEdge hWF (5 + 6 * i + 2) (by omega) := by
      rcases pmEdge_w_eq_bp hWF hi ebp (congrArg Fin.val hwbp) with rfl | rfl
      · rfl
      · exact absurd (BipartiteGraph.matchedU_iff.2 ⟨_, hebpM,
          Fin.ext (by rw [pmEdge_uEnd_val, hV 4 (by omega)]; rfl)⟩) hunm
    rw [heb1] at hebM; rw [hebp2] at hebpM
    exact pm_neU hM hebM hebpM (by simp [pmMkEdge_val])
      (by rw [hV 1 (by omega), hV 2 (by omega)]; rfl)
  rw [BipartiteGraph.matchedU_iff] at hap_m
  obtain ⟨eap, heapM, huap⟩ := hap_m
  rcases pmEdge_u_eq_ap hWF hi eap (congrArg Fin.val huap) with rfl | rfl
  · left; refine ⟨?_, heapM⟩
    rw [BipartiteGraph.matchedU_iff] at ha_m
    obtain ⟨ea', hea'M, hua'⟩ := ha_m
    rcases pmEdge_u_eq_a hWF hi ea' (congrArg Fin.val hua') (hNotLitM ea' hea'M) with
      rfl | rfl | rfl
    · exact hea'M
    · exact False.elim (pm_neW hM heapM hea'M (by simp [pmMkEdge_val])
        (by rw [hV 4 (by omega), hV 2 (by omega)]; rfl))
    · exfalso
      have hb_unm : ¬PI.graph.MatchedW M
          ⟨3 + 3 * i, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
        rw [BipartiteGraph.matchedW_iff]
        rintro ⟨eb, hebM, hwb⟩
        rcases pmEdge_w_eq_b hWF hi eb (congrArg Fin.val hwb) (hNotLitM eb hebM) with
          rfl | rfl | rfl
        · exact hev0_not hebM
        · exact pm_neU hM hea'M hebM (by simp [pmMkEdge_val])
            (by rw [hV 3 (by omega), hV 1 (by omega)]; rfl)
        · exact pm_neU hM heapM hebM (by simp [pmMkEdge_val])
            (by rw [hV 4 (by omega), hV 5 (by omega)]; rfl)
      exact pm_blkW hPop hea'M hb_unm (f := pmMkEdge hWF (5 + 6 * i + 1) (by omega))
        (by rw [hV 1 (by omega)]; rfl) (by rw [hV 3 (by omega), hV 1 (by omega)]; rfl)
        (by rw [hV 3 (by omega), hV 1 (by omega)]; simp)
  · right; refine ⟨?_, heapM⟩
    have hbp_m : PI.graph.MatchedW M
        ⟨3 + 3 * i + 1, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop heapM hunm (f := pmMkEdge hWF (5 + 6 * i + 4) (by omega))
        (by rw [hV 4 (by omega)]; rfl) (by rw [hV 5 (by omega), hV 4 (by omega)]; rfl)
        (by rw [hV 5 (by omega), hV 4 (by omega)]; simp)
    rw [BipartiteGraph.matchedW_iff] at hbp_m
    obtain ⟨ebp, hebpM, hwbp⟩ := hbp_m
    rcases pmEdge_w_eq_bp hWF hi ebp (congrArg Fin.val hwbp) with rfl | rfl
    · exact hebpM
    · exact False.elim (pm_neU hM heapM hebpM (by simp [pmMkEdge_val])
        (by rw [hV 5 (by omega), hV 4 (by omega)]; rfl))

/-- Steps 3–4: For every clause `c < C`, no internal cross-edge belongs to `M` and at least one
detector `D_{c,r}` (`r < 3`) is ON (`17 + 4*r ∈ M ∧ 17 + 4*r + 2 ∈ M`). -/
private lemma pmSound_clauseDetON {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) {M : Finset (pmBuildInst V C triples).Edge}
    (hPop : (pmBuildInst V C triples).toPrefInstance.IsPopular M)
    (hea2 : pmMkEdge hWF 2 (by omega) ∈ M)
    (hNoLit : ∀ c (hc : c < C) (r : ℕ) (hr : r < 3),
      pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega) ∉ M)
    (c : ℕ) (hc : c < C) :
    ∃ (r : ℕ) (hr : r < 3),
      pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r)) (by omega) ∈ M ∧
      pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 2)) (by omega) ∈ M := by
  let PI := (pmBuildInst V C triples).toPrefInstance
  have hSA := (pmBuildInst V C triples).strictAcceptable_toPrefInstance
  have hM := hPop.isMatching
  let ec (k : ℕ) (hk : k < 29) := pmMkEdge hWF (5 + 6 * V + 29 * c + k) (by omega)
  have hCT := fun (k : ℕ) (hk : k < 29) => pmEdgeTuple_clause hWF c k hc hk
  have hCU : ∀ (k : ℕ) (hk : k < 29) (u : ℕ) (hu : u < (pmBuildInst V C triples).nU),
      (pmEdgeTuple (ec k hk)).1 = u → PI.graph.uEnd (ec k hk) = ⟨u, hu⟩ :=
    fun _ _ _ _ h => Fin.ext h
  have hCW : ∀ (k : ℕ) (hk : k < 29) (w : ℕ) (hw : w < (pmBuildInst V C triples).nW),
      (pmEdgeTuple (ec k hk)).2.1 = w → PI.graph.wEnd (ec k hk) = ⟨w, hw⟩ :=
    fun _ _ _ _ h => Fin.ext h
  have h0_not : ec 0 (by omega) ∉ M := fun h0 =>
    pm_neW hM hea2 h0 (by simp [ec, pmMkEdge_val]; omega)
      (by rw [pmEdgeTuple_anchor hWF 2 (by omega), hCT 0 (by omega)]
          simp)
  -- 3a: `ec 14 ∉ M`.
  have h14_not : ec 14 (by omega) ∉ M := by
    intro h14
    have huD0 : PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 7, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkU hPop h14 hunm (f := ec 19 (by omega))
        (by rw [hCT 19 (by omega)]; simp)
        (by rw [hCT 14 (by omega), hCT 19 (by omega)]; simp)
        (by rw [hCT 14 (by omega), hCT 19 (by omega)]; simp)
    have h18 : ec 18 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedU_iff] at huD0
      obtain ⟨e, heM, hu⟩ := huD0
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.1 hidx with rfl | rfl | rfl
      · exact heM
      · exact False.elim (pm_neW hM h14 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 14 (by omega), hCT 19 (by omega)]; simp))
      · exact absurd heM (hNoLit c hc 0 (by omega))
    have hpD0 : ¬PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 6, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      rw [BipartiteGraph.matchedU_iff]; rintro ⟨e, heM, hu⟩
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      have rfl17 := (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.1 hidx; subst rfl17
      exact pm_neW hM h18 heM (by simp [ec, pmMkEdge_val])
        (by rw [hCT 18 (by omega), hCT 17 (by omega)]; simp)
    have hw10 : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 1, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop h14 hunm (f := ec 3 (by omega))
        (by rw [hCT 3 (by omega)]; simp)
        (by rw [hCT 14 (by omega), hCT 3 (by omega)]; simp)
        (by rw [hCT 14 (by omega), hCT 3 (by omega)]; simp)
    have h2 : ec 2 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hw10; obtain ⟨e, heM, hw⟩ := hw10
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.1 hidx with rfl | rfl
      · exact heM
      · exact False.elim (pm_neU hM h14 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 14 (by omega), hCT 3 (by omega)]; simp))
    refine PrefInstance.not_isPopular_of_altPathU_3 hSA hPop
      (u₀ := ⟨4 + 2 * V + 12 * c + 6, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₁ := ⟨4 + 2 * V + 12 * c + 7, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₂ := ⟨4 + 2 * V + 12 * c + 1, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₃ := ⟨4 + 2 * V + 12 * c, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (w₀ := ⟨3 + 3 * V + 12 * c + 6, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₁ := ⟨3 + 3 * V + 12 * c + 7, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₂ := ⟨3 + 3 * V + 12 * c + 1, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (e₀ := ec 18 (by omega)) (e₁ := ec 14 (by omega)) (e₂ := ec 2 (by omega))
      (f₀ := ec 17 (by omega)) (f₁ := ec 19 (by omega)) (f₂ := ec 3 (by omega))
      (by simp [List.nodup_cons, Fin.ext_iff])
      (by simp [List.nodup_cons, Fin.ext_iff])
      hpD0 h18 h14 h2
      (hCU 18 (by omega) _ _ (by rw [hCT 18 (by omega)]; simp))
      (hCW 18 (by omega) _ _ (by rw [hCT 18 (by omega)]; simp))
      (hCU 14 (by omega) _ _ (by rw [hCT 14 (by omega)]; simp))
      (hCW 14 (by omega) _ _ (by rw [hCT 14 (by omega)]; simp))
      (hCU 2 (by omega) _ _ (by rw [hCT 2 (by omega)]; simp))
      (hCW 2 (by omega) _ _ (by rw [hCT 2 (by omega)]; simp))
      (hCU 17 (by omega) _ _ (by rw [hCT 17 (by omega)]; simp))
      (hCW 17 (by omega) _ _ (by rw [hCT 17 (by omega)]; simp))
      (hCU 19 (by omega) _ _ (by rw [hCT 19 (by omega)]; simp))
      (hCW 19 (by omega) _ _ (by rw [hCT 19 (by omega)]; simp))
      (hCU 3 (by omega) _ _ (by rw [hCT 3 (by omega)]; simp))
      (hCW 3 (by omega) _ _ (by rw [hCT 3 (by omega)]; simp)) ?_
    rw [pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
      pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW,
      hCT 18 (by omega), hCT 14 (by omega), hCT 2 (by omega),
      hCT 17 (by omega), hCT 19 (by omega), hCT 3 (by omega)]
    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
    repeat first | rw [prefSign_nat_gt' (by omega)] | rw [prefSign_nat_lt' (by omega)]
    norm_num
  -- 3b: `ec 15 ∉ M`.
  have h15_not : ec 15 (by omega) ∉ M := by
    intro h15
    have huD1 : PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 9, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkU hPop h15 hunm (f := ec 23 (by omega))
        (by rw [hCT 23 (by omega)]; simp)
        (by rw [hCT 15 (by omega), hCT 23 (by omega)]; simp)
        (by rw [hCT 15 (by omega), hCT 23 (by omega)]; simp)
    have h22 : ec 22 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedU_iff] at huD1; obtain ⟨e, heM, hu⟩ := huD1
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.2.1 hidx with rfl | rfl | rfl
      · exact heM
      · exact False.elim (pm_neW hM h15 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 15 (by omega), hCT 23 (by omega)]; simp))
      · exact absurd heM (hNoLit c hc 1 (by omega))
    have hpD1 : ¬PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 8, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      rw [BipartiteGraph.matchedU_iff]; rintro ⟨e, heM, hu⟩
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      have rfl21 := (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.1 hidx; subst rfl21
      exact pm_neW hM h22 heM (by simp [ec, pmMkEdge_val])
        (by rw [hCT 22 (by omega), hCT 21 (by omega)]; simp)
    have hw20 : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 4, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop h15 hunm (f := ec 10 (by omega))
        (by rw [hCT 10 (by omega)]; simp)
        (by rw [hCT 15 (by omega), hCT 10 (by omega)]; simp)
        (by rw [hCT 15 (by omega), hCT 10 (by omega)]; simp)
    have h9 : ec 9 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hw20; obtain ⟨e, heM, hw⟩ := hw20
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.1 hidx with rfl | rfl
      · exact heM
      · exact False.elim (pm_neU hM h15 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 15 (by omega), hCT 10 (by omega)]; simp))
    refine PrefInstance.not_isPopular_of_altPathU_3 hSA hPop
      (u₀ := ⟨4 + 2 * V + 12 * c + 8, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₁ := ⟨4 + 2 * V + 12 * c + 9, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₂ := ⟨4 + 2 * V + 12 * c + 4, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₃ := ⟨4 + 2 * V + 12 * c + 3, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (w₀ := ⟨3 + 3 * V + 12 * c + 8, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₁ := ⟨3 + 3 * V + 12 * c + 9, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₂ := ⟨3 + 3 * V + 12 * c + 4, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (e₀ := ec 22 (by omega)) (e₁ := ec 15 (by omega)) (e₂ := ec 9 (by omega))
      (f₀ := ec 21 (by omega)) (f₁ := ec 23 (by omega)) (f₂ := ec 10 (by omega))
      (by simp [List.nodup_cons, Fin.ext_iff])
      (by simp [List.nodup_cons, Fin.ext_iff])
      hpD1 h22 h15 h9
      (hCU 22 (by omega) _ _ (by rw [hCT 22 (by omega)]; simp))
      (hCW 22 (by omega) _ _ (by rw [hCT 22 (by omega)]; simp))
      (hCU 15 (by omega) _ _ (by rw [hCT 15 (by omega)]; simp))
      (hCW 15 (by omega) _ _ (by rw [hCT 15 (by omega)]; simp))
      (hCU 9 (by omega) _ _ (by rw [hCT 9 (by omega)]; simp))
      (hCW 9 (by omega) _ _ (by rw [hCT 9 (by omega)]; simp))
      (hCU 21 (by omega) _ _ (by rw [hCT 21 (by omega)]; simp))
      (hCW 21 (by omega) _ _ (by rw [hCT 21 (by omega)]; simp))
      (hCU 23 (by omega) _ _ (by rw [hCT 23 (by omega)]; simp))
      (hCW 23 (by omega) _ _ (by rw [hCT 23 (by omega)]; simp))
      (hCU 10 (by omega) _ _ (by rw [hCT 10 (by omega)]; simp))
      (hCW 10 (by omega) _ _ (by rw [hCT 10 (by omega)]; simp)) ?_
    rw [pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
      pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW,
      hCT 22 (by omega), hCT 15 (by omega), hCT 9 (by omega),
      hCT 21 (by omega), hCT 23 (by omega), hCT 10 (by omega)]
    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
    repeat first | rw [prefSign_nat_gt' (by omega)] | rw [prefSign_nat_lt' (by omega)]
    norm_num
  -- 3c: `ec 16 ∉ M`.
  have h16_not : ec 16 (by omega) ∉ M := by
    intro h16
    have hwD2 : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 10, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop h16 hunm (f := ec 25 (by omega))
        (by rw [hCT 25 (by omega)]; simp)
        (by rw [hCT 16 (by omega), hCT 25 (by omega)]; simp)
        (by rw [hCT 16 (by omega), hCT 25 (by omega)]; simp)
    have h26 : ec 26 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hwD2; obtain ⟨e, heM, hw⟩ := hwD2
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.2.2.1 hidx with rfl | rfl | rfl
      · exact False.elim (pm_neU hM h16 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 16 (by omega), hCT 25 (by omega)]; simp))
      · exact heM
      · exact absurd heM (hNoLit c hc 2 (by omega))
    have hqD2 : ¬PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 11, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      rw [BipartiteGraph.matchedW_iff]; rintro ⟨e, heM, hw⟩
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      have rfl27 := (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.2.2.2 hidx; subst rfl27
      exact pm_neU hM h26 heM (by simp [ec, pmMkEdge_val])
        (by rw [hCT 26 (by omega), hCT 27 (by omega)]; simp)
    have hu21 : PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 5, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkU hPop h16 hunm (f := ec 12 (by omega))
        (by rw [hCT 12 (by omega)]; simp)
        (by rw [hCT 16 (by omega), hCT 12 (by omega)]; simp)
        (by rw [hCT 16 (by omega), hCT 12 (by omega)]; simp)
    have h13 : ec 13 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedU_iff] at hu21; obtain ⟨e, heM, hu⟩ := hu21
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.2.1 hidx with rfl | rfl
      · exact False.elim (pm_neW hM h16 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 16 (by omega), hCT 12 (by omega)]; simp))
      · exact heM
    refine PrefInstance.not_isPopular_of_altPathW_3 hSA hPop
      (w₀ := ⟨3 + 3 * V + 12 * c + 11, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₁ := ⟨3 + 3 * V + 12 * c + 10, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₂ := ⟨3 + 3 * V + 12 * c + 5, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₃ := ⟨3 + 3 * V + 12 * c + 3, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (u₀ := ⟨4 + 2 * V + 12 * c + 11, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₁ := ⟨4 + 2 * V + 12 * c + 10, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₂ := ⟨4 + 2 * V + 12 * c + 5, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (e₀ := ec 26 (by omega)) (e₁ := ec 16 (by omega)) (e₂ := ec 13 (by omega))
      (f₀ := ec 27 (by omega)) (f₁ := ec 25 (by omega)) (f₂ := ec 12 (by omega))
      (by simp [List.nodup_cons, Fin.ext_iff])
      (by simp [List.nodup_cons, Fin.ext_iff])
      hqD2 h26 h16 h13
      (hCU 26 (by omega) _ _ (by rw [hCT 26 (by omega)]; simp))
      (hCW 26 (by omega) _ _ (by rw [hCT 26 (by omega)]; simp))
      (hCU 16 (by omega) _ _ (by rw [hCT 16 (by omega)]; simp))
      (hCW 16 (by omega) _ _ (by rw [hCT 16 (by omega)]; simp))
      (hCU 13 (by omega) _ _ (by rw [hCT 13 (by omega)]; simp))
      (hCW 13 (by omega) _ _ (by rw [hCT 13 (by omega)]; simp))
      (hCU 27 (by omega) _ _ (by rw [hCT 27 (by omega)]; simp))
      (hCW 27 (by omega) _ _ (by rw [hCT 27 (by omega)]; simp))
      (hCU 25 (by omega) _ _ (by rw [hCT 25 (by omega)]; simp))
      (hCW 25 (by omega) _ _ (by rw [hCT 25 (by omega)]; simp))
      (hCU 12 (by omega) _ _ (by rw [hCT 12 (by omega)]; simp))
      (hCW 12 (by omega) _ _ (by rw [hCT 12 (by omega)]; simp)) ?_
    rw [pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW,
      pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
      hCT 26 (by omega), hCT 16 (by omega), hCT 13 (by omega),
      hCT 27 (by omega), hCT 25 (by omega), hCT 12 (by omega)]
    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
    repeat first | rw [prefSign_nat_gt' (by omega)] | rw [prefSign_nat_lt' (by omega)]
    norm_num
  -- 3d: `ec 7 ∉ M`.
  have h7_not : ec 7 (by omega) ∉ M := by
    intro h7
    have hu11 : PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 2, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkU hPop h7 hunm (f := ec 5 (by omega))
        (by rw [hCT 5 (by omega)]; simp)
        (by rw [hCT 7 (by omega), hCT 5 (by omega)]; simp)
        (by rw [hCT 7 (by omega), hCT 5 (by omega)]; simp)
    have h6 : ec 6 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedU_iff] at hu11; obtain ⟨e, heM, hu⟩ := hu11
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.2.1 hidx with rfl | rfl
      · exact False.elim (pm_neW hM h7 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 7 (by omega), hCT 5 (by omega)]; simp))
      · exact heM
    have hw21 : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 5, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop h7 hunm (f := ec 8 (by omega))
        (by rw [hCT 8 (by omega)]; simp)
        (by rw [hCT 7 (by omega), hCT 8 (by omega)]; simp)
        (by rw [hCT 7 (by omega), hCT 8 (by omega)]; simp)
    have h12 : ec 12 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hw21; obtain ⟨e, heM, hw⟩ := hw21
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.2.1 hidx with rfl | rfl | rfl
      · exact False.elim (pm_neU hM h7 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 7 (by omega), hCT 8 (by omega)]; simp))
      · exact heM
      · exact absurd heM h16_not
    have hw20 : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 4, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop h7 hunm (f := ec 9 (by omega))
        (by rw [hCT 9 (by omega)]; simp)
        (by rw [hCT 7 (by omega), hCT 9 (by omega)]; simp)
        (by rw [hCT 7 (by omega), hCT 9 (by omega)]; simp)
    have h10 : ec 10 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hw20; obtain ⟨e, heM, hw⟩ := hw20
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.1 hidx with rfl | rfl
      · exact False.elim (pm_neU hM h7 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 7 (by omega), hCT 9 (by omega)]; simp))
      · exact heM
    have hq2 : ¬PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 3, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      rw [BipartiteGraph.matchedW_iff]; rintro ⟨e, heM, hw⟩
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.1 hidx with rfl | rfl
      · exact pm_neU hM h10 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 10 (by omega), hCT 11 (by omega)]; simp)
      · exact pm_neU hM h12 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 12 (by omega), hCT 13 (by omega)]; simp)
    refine PrefInstance.not_isPopular_of_altPathW_3 hSA hPop
      (w₀ := ⟨3 + 3 * V + 12 * c + 3, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₁ := ⟨3 + 3 * V + 12 * c + 5, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₂ := ⟨3 + 3 * V + 12 * c + 2, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (w₃ := ⟨3 + 3 * V + 12 * c, by change _ < 3 + 3 * V + 12 * C; omega⟩)
      (u₀ := ⟨4 + 2 * V + 12 * c + 5, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₁ := ⟨4 + 2 * V + 12 * c + 3, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (u₂ := ⟨4 + 2 * V + 12 * c + 2, by change _ < 4 + 2 * V + 12 * C; omega⟩)
      (e₀ := ec 12 (by omega)) (e₁ := ec 7 (by omega)) (e₂ := ec 6 (by omega))
      (f₀ := ec 13 (by omega)) (f₁ := ec 8 (by omega)) (f₂ := ec 5 (by omega))
      (by simp [List.nodup_cons, Fin.ext_iff])
      (by simp [List.nodup_cons, Fin.ext_iff])
      hq2 h12 h7 h6
      (hCU 12 (by omega) _ _ (by rw [hCT 12 (by omega)]; simp))
      (hCW 12 (by omega) _ _ (by rw [hCT 12 (by omega)]; simp))
      (hCU 7 (by omega) _ _ (by rw [hCT 7 (by omega)]; simp))
      (hCW 7 (by omega) _ _ (by rw [hCT 7 (by omega)]; simp))
      (hCU 6 (by omega) _ _ (by rw [hCT 6 (by omega)]; simp))
      (hCW 6 (by omega) _ _ (by rw [hCT 6 (by omega)]; simp))
      (hCU 13 (by omega) _ _ (by rw [hCT 13 (by omega)]; simp))
      (hCW 13 (by omega) _ _ (by rw [hCT 13 (by omega)]; simp))
      (hCU 8 (by omega) _ _ (by rw [hCT 8 (by omega)]; simp))
      (hCW 8 (by omega) _ _ (by rw [hCT 8 (by omega)]; simp))
      (hCU 5 (by omega) _ _ (by rw [hCT 5 (by omega)]; simp))
      (hCW 5 (by omega) _ _ (by rw [hCT 5 (by omega)]; simp)) ?_
    rw [pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW,
      pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
      hCT 12 (by omega), hCT 7 (by omega), hCT 6 (by omega),
      hCT 13 (by omega), hCT 8 (by omega), hCT 5 (by omega)]
    dsimp [-Nat.cast_ofNat, -Nat.add_zero]
    repeat first | rw [prefSign_nat_gt' (by omega)] | rw [prefSign_nat_lt' (by omega)]
    norm_num
  -- Step 4: Activation chain (`p1` → `D0` or `p2` → `D1` / `D2`).
  have hp1_m : PI.graph.MatchedU M
      ⟨4 + 2 * V + 12 * c, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
    by_contra hunm
    exact pm_blkU hPop hea2 hunm (f := ec 0 (by omega))
      (by rw [hCT 0 (by omega)]; simp)
      (by rw [pmEdgeTuple_anchor hWF 2 (by omega), hCT 0 (by omega)]
          simp)
      (by rw [pmEdgeTuple_anchor hWF 2 (by omega), hCT 0 (by omega)]
          simp; omega)
  rw [BipartiteGraph.matchedU_iff] at hp1_m
  obtain ⟨ep1, hep1M, hup1⟩ := hp1_m
  obtain ⟨k1, hk1, hidx1, rfl⟩ := pmEdge_u_clause hWF hc (rem := 0) (by omega) ep1
    (by have h : (pmEdgeTuple ep1).1 = 4 + 2 * V + 12 * c := congrArg Fin.val hup1; omega)
  rcases (pmClauseUIdx_cases ⟨k1, hk1⟩).1 hidx1 with rfl | rfl | rfl
  · exact absurd hep1M h0_not
  · have hp2_m : PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 3, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkU hPop hep1M hunm (f := ec 7 (by omega))
        (by rw [hCT 7 (by omega)]; simp)
        (by rw [hCT 1 (by omega), hCT 7 (by omega)]; simp)
        (by rw [hCT 1 (by omega), hCT 7 (by omega)]; simp)
    rw [BipartiteGraph.matchedU_iff] at hp2_m
    obtain ⟨ep2, hep2M, hup2⟩ := hp2_m
    obtain ⟨k2, hk2, hidx2, rfl⟩ := pmEdge_u_clause hWF hc (by omega) ep2 (congrArg Fin.val hup2)
    rcases (pmClauseUIdx_cases ⟨k2, hk2⟩).2.2.2.1 hidx2 with rfl | rfl | rfl
    · exact absurd hep2M h7_not
    · -- `ec 8 ∈ M` → `D2` ON (`25, 27 ∈ M`).
      have hpD2 : PI.graph.MatchedU M
          ⟨4 + 2 * V + 12 * c + 10, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
        by_contra hunm
        exact pm_blkU hPop hep2M hunm (f := ec 16 (by omega))
          (by rw [hCT 16 (by omega)]; simp)
          (by rw [hCT 8 (by omega), hCT 16 (by omega)]; simp)
          (by rw [hCT 8 (by omega), hCT 16 (by omega)]; simp)
      have h25 : ec 25 (by omega) ∈ M := by
        rw [BipartiteGraph.matchedU_iff] at hpD2; obtain ⟨e, heM, hu⟩ := hpD2
        obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
        rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.2.2.1 hidx with rfl | rfl
        · exact absurd heM h16_not
        · exact heM
      have huD2 : PI.graph.MatchedU M
          ⟨4 + 2 * V + 12 * c + 11, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
        by_contra hunm
        exact pm_blkU hPop h25 hunm (f := ec 26 (by omega))
          (by rw [hCT 26 (by omega)]; simp)
          (by rw [hCT 25 (by omega), hCT 26 (by omega)]; simp)
          (by rw [hCT 25 (by omega), hCT 26 (by omega)]; simp)
      have h27 : ec 27 (by omega) ∈ M := by
        rw [BipartiteGraph.matchedU_iff] at huD2; obtain ⟨e, heM, hu⟩ := huD2
        obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
        rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.2.2.2 hidx with rfl | rfl | rfl
        · exact False.elim (pm_neW hM h25 heM (by simp [ec, pmMkEdge_val])
            (by rw [hCT 25 (by omega), hCT 26 (by omega)]; simp))
        · exact heM
        · exact absurd heM (hNoLit c hc 2 (by omega))
      exact ⟨2, by omega, h25, h27⟩
    · -- `ec 9 ∈ M` → `D1` ON (`21, 23 ∈ M`).
      have hu20 : PI.graph.MatchedU M
          ⟨4 + 2 * V + 12 * c + 4, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
        by_contra hunm
        by_cases hq2 : PI.graph.MatchedW M
            ⟨3 + 3 * V + 12 * c + 3, by change _ < 3 + 3 * V + 12 * C; omega⟩
        · rw [BipartiteGraph.matchedW_iff] at hq2; obtain ⟨e, heM, hw⟩ := hq2
          obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
          rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.1 hidx with rfl | rfl
          · exact hunm (BipartiteGraph.matchedU_iff.2 ⟨_, heM,
              hCU 11 (by omega) _ _ (by rw [hCT 11 (by omega)]; simp)⟩)
          · exact pm_blkU hPop heM hunm (f := ec 11 (by omega))
              (by rw [hCT 11 (by omega)]; simp)
              (by rw [hCT 13 (by omega), hCT 11 (by omega)]; simp)
              (by rw [hCT 13 (by omega), hCT 11 (by omega)]; simp)
        · exact pm_unmPair hPop (ec 11 (by omega)) hunm hq2
            (by rw [hCT 11 (by omega)]; simp)
            (by rw [hCT 11 (by omega)]; simp)
      have h11 : ec 11 (by omega) ∈ M := by
        rw [BipartiteGraph.matchedU_iff] at hu20; obtain ⟨e, heM, hu⟩ := hu20
        obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
        rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.2.2.2.1 hidx with rfl | rfl | rfl
        · exact False.elim (pm_neW hM hep2M heM (by simp [pmMkEdge_val])
            (by rw [hCT 9 (by omega), hCT 10 (by omega)]; simp))
        · exact heM
        · exact absurd heM h15_not
      have hqD1 : PI.graph.MatchedW M
          ⟨3 + 3 * V + 12 * c + 9, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
        by_contra hunm
        exact pm_blkW hPop h11 hunm (f := ec 15 (by omega))
          (by rw [hCT 15 (by omega)]; simp)
          (by rw [hCT 11 (by omega), hCT 15 (by omega)]; simp)
          (by rw [hCT 11 (by omega), hCT 15 (by omega)]; simp)
      have h23 : ec 23 (by omega) ∈ M := by
        rw [BipartiteGraph.matchedW_iff] at hqD1; obtain ⟨e, heM, hw⟩ := hqD1
        obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
        rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.2.1 hidx with rfl | rfl
        · exact absurd heM h15_not
        · exact heM
      have hwD1 : PI.graph.MatchedW M
          ⟨3 + 3 * V + 12 * c + 8, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
        by_contra hunm
        exact pm_blkW hPop h23 hunm (f := ec 22 (by omega))
          (by rw [hCT 22 (by omega)]; simp)
          (by rw [hCT 23 (by omega), hCT 22 (by omega)]; simp)
          (by rw [hCT 23 (by omega), hCT 22 (by omega)]; simp)
      have h21 : ec 21 (by omega) ∈ M := by
        rw [BipartiteGraph.matchedW_iff] at hwD1; obtain ⟨e, heM, hw⟩ := hwD1
        obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
        rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.2.1 hidx with rfl | rfl | rfl
        · exact heM
        · exact False.elim (pm_neU hM h23 heM (by simp [ec, pmMkEdge_val])
            (by rw [hCT 23 (by omega), hCT 22 (by omega)]; simp))
        · exact absurd heM (hNoLit c hc 1 (by omega))
      exact ⟨1, by omega, h21, h23⟩
  · -- `ec 2 ∈ M` → `D0` ON (`17, 19 ∈ M`).
    have hu10 : PI.graph.MatchedU M
        ⟨4 + 2 * V + 12 * c + 1, by change _ < 4 + 2 * V + 12 * C; omega⟩ := by
      by_contra hunm
      by_cases hq1 : PI.graph.MatchedW M
          ⟨3 + 3 * V + 12 * c, by change _ < 3 + 3 * V + 12 * C; omega⟩
      · rw [BipartiteGraph.matchedW_iff] at hq1; obtain ⟨e, heM, hw⟩ := hq1
        obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (rem := 0) (by omega) e
          (by have h : (pmEdgeTuple e).2.1 = 3 + 3 * V + 12 * c := congrArg Fin.val hw; omega)
        rcases (pmClauseWIdx_cases ⟨k, hk⟩).1 hidx with rfl | rfl
        · exact hunm (BipartiteGraph.matchedU_iff.2 ⟨_, heM,
            hCU 4 (by omega) _ _ (by rw [hCT 4 (by omega)]; simp)⟩)
        · exact pm_blkU hPop heM hunm (f := ec 4 (by omega))
            (by rw [hCT 4 (by omega)]; simp)
            (by rw [hCT 6 (by omega), hCT 4 (by omega)]; simp)
            (by rw [hCT 6 (by omega), hCT 4 (by omega)]; simp)
      · exact pm_unmPair hPop (ec 4 (by omega)) hunm hq1
          (by rw [hCT 4 (by omega)]; simp)
          (by rw [hCT 4 (by omega)]; simp)
    have h4 : ec 4 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedU_iff] at hu10; obtain ⟨e, heM, hu⟩ := hu10
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_u_clause hWF hc (by omega) e (congrArg Fin.val hu)
      rcases (pmClauseUIdx_cases ⟨k, hk⟩).2.1 hidx with rfl | rfl | rfl
      · exact False.elim (pm_neW hM hep1M heM (by simp [pmMkEdge_val])
          (by rw [hCT 2 (by omega), hCT 3 (by omega)]; simp))
      · exact heM
      · exact absurd heM h14_not
    have hqD0 : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 7, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop h4 hunm (f := ec 14 (by omega))
        (by rw [hCT 14 (by omega)]; simp)
        (by rw [hCT 4 (by omega), hCT 14 (by omega)]; simp)
        (by rw [hCT 4 (by omega), hCT 14 (by omega)]; simp)
    have h19 : ec 19 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hqD0; obtain ⟨e, heM, hw⟩ := hqD0
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.2.1 hidx with rfl | rfl
      · exact absurd heM h14_not
      · exact heM
    have hwD0 : PI.graph.MatchedW M
        ⟨3 + 3 * V + 12 * c + 6, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
      by_contra hunm
      exact pm_blkW hPop h19 hunm (f := ec 18 (by omega))
        (by rw [hCT 18 (by omega)]; simp)
        (by rw [hCT 19 (by omega), hCT 18 (by omega)]; simp)
        (by rw [hCT 19 (by omega), hCT 18 (by omega)]; simp)
    have h17 : ec 17 (by omega) ∈ M := by
      rw [BipartiteGraph.matchedW_iff] at hwD0; obtain ⟨e, heM, hw⟩ := hwD0
      obtain ⟨k, hk, hidx, rfl⟩ := pmEdge_w_clause hWF hc (by omega) e (congrArg Fin.val hw)
      rcases (pmClauseWIdx_cases ⟨k, hk⟩).2.2.2.2.2.2.1 hidx with rfl | rfl | rfl
      · exact heM
      · exact False.elim (pm_neU hM h19 heM (by simp [ec, pmMkEdge_val])
          (by rw [hCT 19 (by omega), hCT 18 (by omega)]; simp))
      · exact absurd heM (hNoLit c hc 0 (by omega))
    exact ⟨0, by omega, h17, h19⟩

/-! ### Soundness theorem and unconditional NP-hardness -/

/-- **Soundness of `pmBuildPM0110`**: any popular matching of `pmBuildPM0110 V C triples`
avoiding `(0, 0)` and covering `t = 2` yields a variable valuation `val : ℕ → Bool`
satisfying every clause triple in `triples`. -/
theorem pmBuildPM0110_sat_of_mem {V C : ℕ} {triples : List ClauseTriple}
    (hWF : TriplesWF V C triples) (hMem : pmBuildPM0110 V C triples ∈ PM0110) :
    ∃ val : ℕ → Bool, ∀ c (hc : c < triples.length),
      val (triples[c]).1.1 = (triples[c]).1.2 ∨
      val (triples[c]).2.1.1 = (triples[c]).2.1.2 ∨
      val (triples[c]).2.2.1 = (triples[c]).2.2.2 := by
  classical
  rw [mem_pm0110_iff] at hMem
  simp only [pmBuildPM0110_inst, pmBuildPM0110_x, pmBuildPM0110_y, pmBuildPM0110_t] at hMem
  rcases hMem with ⟨_, M, hPop, hNoXY, hCovT⟩
  let PI := (pmBuildInst V C triples).toPrefInstance
  have hSA := (pmBuildInst V C triples).strictAcceptable_toPrefInstance
  have hM := hPop.isMatching
  -- Step 0: Anchor edges.
  have hA0 := pmEdgeTuple_anchor hWF 0 (by omega)
  have hA1 := pmEdgeTuple_anchor hWF 1 (by omega)
  have hea0_not : pmMkEdge hWF 0 (by omega) ∉ M := by
    intro h0; apply hNoXY _ h0
    exact ⟨Fin.ext (by rw [pmEdge_uEnd_val, hA0]; rfl),
      Fin.ext (by rw [pmEdge_wEnd_val, hA0]; rfl)⟩
  have hx_unm : ¬PI.graph.MatchedU M ⟨0, by change 0 < 4 + 2 * V + 12 * C; omega⟩ := by
    rw [BipartiteGraph.matchedU_iff]; rintro ⟨e, heM, hu⟩
    exact hea0_not ((pmEdge_u_eq_0 hWF e (congrArg Fin.val hu)) ▸ heM)
  have hea1 : pmMkEdge hWF 1 (by omega) ∈ M := by
    by_cases hy : PI.graph.MatchedW M ⟨0, by change 0 < 3 + 3 * V + 12 * C; omega⟩
    · rw [BipartiteGraph.matchedW_iff] at hy; obtain ⟨e, heM, hw⟩ := hy
      rcases pmEdge_w_eq_0 hWF e (congrArg Fin.val hw) with rfl | rfl
      · exact absurd heM hea0_not
      · exact heM
    · exact False.elim (pm_unmPair hPop (pmMkEdge hWF 0 (by omega)) hx_unm hy
        (by rw [hA0]; rfl) (by rw [hA0]; rfl))
  have hea2 : pmMkEdge hWF 2 (by omega) ∈ M := by
    rw [BipartiteGraph.matchedU_iff] at hCovT; obtain ⟨e, heM, hu⟩ := hCovT
    exact (pmEdge_u_eq_2 hWF e (congrArg Fin.val hu)) ▸ heM
  -- Steps 1–2: No literal edges in `M`; every variable in state `T_i` or `F_i`.
  have hNoLit := pmSound_noLit hWF hPop hx_unm hea1
  have hNotLitM : ∀ e ∈ M, ∀ c (hc : c < C) (r : ℕ) (hr : r < 3),
      e ≠ pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega) :=
    fun e heM c hc r hr heq => hNoLit c hc r hr (heq ▸ heM)
  have hVarState := pmSound_varState hWF hPop hea1 hNotLitM
  let val : ℕ → Bool := fun i =>
    if hi : i < V then decide (pmMkEdge hWF (5 + 6 * i + 1) (by omega) ∈ M) else false
  refine ⟨val, fun c hc' => ?_⟩
  have hc : c < C := by rw [← hWF.len]; exact hc'
  -- Steps 3–4: At least one detector `D_{c,r}` is ON.
  obtain ⟨r, hr, hpDrM, huDrM⟩ := pmSound_clauseDetON hWF hPop hea2 hNoLit c hc
  -- Step 5: An ON detector enforces its literal.
  let lit := pmSlotLit (triples[c]'hc') r
  have hlv : lit.1 < V := by
    have ⟨h0, h1, h2⟩ := hWF.bounds c hc'
    dsimp only [lit]
    interval_cases r
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨hT0, _, hT2, hT3⟩ := pmEdgeTuple_slot hWF c r hc hr
  have hV0 := pmEdgeTuple_var hWF lit.1 0 hlv (by omega)
  have hV1 := pmEdgeTuple_var hWF lit.1 1 hlv (by omega)
  have hV2 := pmEdgeTuple_var hWF lit.1 2 hlv (by omega)
  have hV3 := pmEdgeTuple_var hWF lit.1 3 hlv (by omega)
  have hV4 := pmEdgeTuple_var hWF lit.1 4 hlv (by omega)
  have hV5 := pmEdgeTuple_var hWF lit.1 5 hlv (by omega)
  have hLitSat : val lit.1 = lit.2 := by
    cases hpol : lit.2
    · have hT3' : pmEdgeTuple
          (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)) =
          (4 + 2 * V + 12 * c + (7 + 2 * r), 3 + 3 * lit.1, 2, 3 * C + 2 - (3 * c + r)) := by
        simpa [lit, hpol, Nat.add_assoc] using hT3
      have hnotT : pmMkEdge hWF (5 + 6 * lit.1 + 1) (by omega) ∉ M := by
        intro h1M
        have hrv_unm : ¬PI.graph.MatchedW M
            ⟨3 + 3 * lit.1 + 2, by change _ < 3 + 3 * V + 12 * C; omega⟩ := by
          rw [BipartiteGraph.matchedW_iff]; rintro ⟨e, heM, hw⟩
          have he3 := pmEdge_w_eq_r hWF hlv e (congrArg Fin.val hw); subst he3
          exact pm_neU hM h1M heM (by simp [pmMkEdge_val]) (by rw [hV1, hV3]; rfl)
        refine PrefInstance.not_isPopular_of_altPathW_2 hSA hPop
          (w₀ := ⟨3 + 3 * lit.1 + 2, by change _ < 3 + 3 * V + 12 * C; omega⟩)
          (w₁ := ⟨3 + 3 * lit.1, by change _ < 3 + 3 * V + 12 * C; omega⟩)
          (w₂ := ⟨3 + 3 * V + 12 * c + (7 + 2 * r), by change _ < 3 + 3 * V + 12 * C; omega⟩)
          (u₀ := ⟨4 + 2 * lit.1, by change _ < 4 + 2 * V + 12 * C; omega⟩)
          (u₁ := ⟨4 + 2 * V + 12 * c + (7 + 2 * r), by change _ < 4 + 2 * V + 12 * C; omega⟩)
          (e₀ := pmMkEdge hWF (5 + 6 * lit.1 + 1) (by omega))
          (e₁ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 2)) (by omega))
          (f₀ := pmMkEdge hWF (5 + 6 * lit.1 + 3) (by omega))
          (f₁ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega))
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
          hrv_unm h1M huDrM
          (Fin.ext (by rw [pmEdge_uEnd_val, hV1]; rfl))
          (Fin.ext (by rw [pmEdge_wEnd_val, hV1]; rfl))
          (Fin.ext (by rw [pmEdge_uEnd_val, hT2]))
          (Fin.ext (by rw [pmEdge_wEnd_val, hT2]))
          (Fin.ext (by rw [pmEdge_uEnd_val, hV3]; rfl))
          (Fin.ext (by rw [pmEdge_wEnd_val, hV3]; rfl))
          (Fin.ext (by rw [pmEdge_uEnd_val, hT3']))
          (Fin.ext (by rw [pmEdge_wEnd_val, hT3'])) ?_
        rw [pmEdge_valW, pmEdge_valW, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
          hV1, hV3, hT2, hT3']
        dsimp [-Nat.cast_ofNat, -Nat.add_zero]
        rw [prefSign_nat_lt' (by omega), prefSign_nat_gt' (by omega),
          prefSign_nat_lt' (by omega)]
        norm_num
      simp [val, hlv, hnotT]
    · have hT3' : pmEdgeTuple
          (pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega)) =
          (4 + 2 * lit.1, 3 + 3 * V + 12 * c + (6 + 2 * r), 3 * C + 2 - (3 * c + r), 2) := by
        simpa [lit, hpol, Nat.add_assoc] using hT3
      have hT : pmMkEdge hWF (5 + 6 * lit.1 + 1) (by omega) ∈ M := by
        rcases hVarState lit.1 hlv with ⟨h1M, _⟩ | ⟨h2M, h5M⟩
        · exact h1M
        · exfalso
          refine PrefInstance.not_isPopular_of_altPathU_4 hSA hPop
            (u₀ := ⟨0, by change _ < 4 + 2 * V + 12 * C; omega⟩)
            (u₁ := ⟨1, by change _ < 4 + 2 * V + 12 * C; omega⟩)
            (u₂ := ⟨4 + 2 * lit.1 + 1, by change _ < 4 + 2 * V + 12 * C; omega⟩)
            (u₃ := ⟨4 + 2 * lit.1, by change _ < 4 + 2 * V + 12 * C; omega⟩)
            (u₄ := ⟨4 + 2 * V + 12 * c + (6 + 2 * r), by change _ < 4 + 2 * V + 12 * C; omega⟩)
            (w₀ := ⟨0, by change _ < 3 + 3 * V + 12 * C; omega⟩)
            (w₁ := ⟨3 + 3 * lit.1, by change _ < 3 + 3 * V + 12 * C; omega⟩)
            (w₂ := ⟨3 + 3 * lit.1 + 1, by change _ < 3 + 3 * V + 12 * C; omega⟩)
            (w₃ := ⟨3 + 3 * V + 12 * c + (6 + 2 * r), by change _ < 3 + 3 * V + 12 * C; omega⟩)
            (e₀ := pmMkEdge hWF 1 (by omega))
            (e₁ := pmMkEdge hWF (5 + 6 * lit.1 + 5) (by omega))
            (e₂ := pmMkEdge hWF (5 + 6 * lit.1 + 2) (by omega))
            (e₃ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r)) (by omega))
            (f₀ := pmMkEdge hWF 0 (by omega))
            (f₁ := pmMkEdge hWF (5 + 6 * lit.1 + 0) (by omega))
            (f₂ := pmMkEdge hWF (5 + 6 * lit.1 + 4) (by omega))
            (f₃ := pmMkEdge hWF (5 + 6 * V + 29 * c + (17 + 4 * r + 3)) (by omega))
            (by simp [List.nodup_cons, Fin.ext_iff]; omega)
            (by simp [List.nodup_cons, Fin.ext_iff]; omega)
            hx_unm hea1 h5M h2M hpDrM
            (Fin.ext (by rw [pmEdge_uEnd_val, hA1]; rfl))
            (Fin.ext (by rw [pmEdge_wEnd_val, hA1]; rfl))
            (Fin.ext (by rw [pmEdge_uEnd_val, hV5]; rfl))
            (Fin.ext (by rw [pmEdge_wEnd_val, hV5]; rfl))
            (Fin.ext (by rw [pmEdge_uEnd_val, hV2]; rfl))
            (Fin.ext (by rw [pmEdge_wEnd_val, hV2]; rfl))
            (Fin.ext (by rw [pmEdge_uEnd_val, hT0]))
            (Fin.ext (by rw [pmEdge_wEnd_val, hT0]))
            (Fin.ext (by rw [pmEdge_uEnd_val, hA0]; rfl))
            (Fin.ext (by rw [pmEdge_wEnd_val, hA0]; rfl))
            (Fin.ext (by rw [pmEdge_uEnd_val, hV0]; rfl))
            (Fin.ext (by rw [pmEdge_wEnd_val, hV0]; rfl))
            (Fin.ext (by rw [pmEdge_uEnd_val, hV4]; rfl))
            (Fin.ext (by rw [pmEdge_wEnd_val, hV4]; rfl))
            (Fin.ext (by rw [pmEdge_uEnd_val, hT3']))
            (Fin.ext (by rw [pmEdge_wEnd_val, hT3'])) ?_
          rw [pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU, pmEdge_valU,
            pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW, pmEdge_valW,
            pmEdge_valW, pmEdge_valW, hA1, hA0, hV5, hV2, hV0, hV4, hT0, hT3']
          dsimp [-Nat.cast_ofNat, -Nat.add_zero]
          repeat first | rw [prefSign_nat_gt' (by omega)] | rw [prefSign_nat_lt' (by omega)]
          norm_num
      simp [val, hlv, hT]
  dsimp only [lit] at hLitSat
  interval_cases r
  · exact Or.inl hLitSat
  · exact Or.inr (Or.inl hLitSat)
  · exact Or.inr (Or.inr hLitSat)

/-- **Soundness of `threeSatToPM0110`**: `threeSatToPM0110 φ ∈ PM0110 → φ ∈ ThreeSAT`. -/
theorem mem_ThreeSAT_of_threeSatToPM0110_mem {φ : CNF ℕ}
    (hMem : threeSatToPM0110 φ ∈ PM0110) : φ ∈ ThreeSAT := by
  by_cases hvalid : validThreeCNF φ = true
  · rw [threeSatToPM0110_of_valid hvalid] at hMem
    have hWF := triplesWF_of_valid hvalid
    obtain ⟨val, hSat⟩ := pmBuildPM0110_sat_of_mem hWF hMem
    refine ⟨fun c hc => ((validThreeCNF_eq_true_iff φ).1 hvalid c hc).2, ?_⟩
    refine ⟨fun v => val (φ.vars.idxOf v), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro cl hcl
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hcl
    have ⟨hpos, hle⟩ := (validThreeCNF_eq_true_iff φ).1 hvalid φ[c] hcl
    rw [clause_eval_iff_padClause3 hcl hpos hle]
    have hidx : ∀ l ∈ φ[c],
        val (φ.vars.idxOf (φ.vars.getD (φ.vars.idxOf l.1) 0)) = val (φ.vars.idxOf l.1) := by
      intro l hl
      have hm : l.1 ∈ φ.vars := CNF.mem_vars.2 ⟨φ[c], hcl, l.2, by rwa [Prod.mk.eta]⟩
      have hlt : φ.vars.idxOf l.1 < φ.vars.length := List.idxOf_lt_length_of_mem hm
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
    have hc' : c < (clauseTriples φ).length := by rw [clauseTriples_length]; exact hc
    have hSatc := hSat c hc'
    rw [clauseTriples_getElem] at hSatc
    have hget3 : ∀ i, (∃ l ∈ φ[c], i = φ.vars.idxOf l.1) →
        val (φ.vars.idxOf (φ.vars.getD i 0)) = val i := by
      rintro i ⟨l, hl, rfl⟩; exact hidx l hl
    have hpadMem : ∀ t ∈ [(padClause3 φ.vars φ[c]).1, (padClause3 φ.vars φ[c]).2.1,
        (padClause3 φ.vars φ[c]).2.2], ∃ l ∈ φ[c], t.1 = φ.vars.idxOf l.1 :=
      padClause3_mem_idxOf hpos hle
    dsimp only
    rcases hSatc with h | h | h
    · left; rw [hget3 _ (hpadMem _ (by simp))]; exact h
    · right; left; rw [hget3 _ (hpadMem _ (by simp))]; exact h
    · right; right; rw [hget3 _ (hpadMem _ (by simp))]; exact h
  · rw [threeSatToPM0110_of_not_valid (by simpa using hvalid)] at hMem
    exact absurd hMem noPM0110Instance_notMem

/-- Exact yes-instance equivalence for `threeSatToPM0110`. -/
theorem threeSatToPM0110_mem_iff (φ : CNF ℕ) :
    threeSatToPM0110 φ ∈ PM0110 ↔ φ ∈ ThreeSAT :=
  ⟨mem_ThreeSAT_of_threeSatToPM0110_mem, threeSatToPM0110_mem_of_mem_ThreeSAT⟩

/-- Polynomial-time many-one reduction `ThreeSAT ≤_p PM0110`. -/
theorem polyTimeReducible_ThreeSAT_PM0110 :
    PolyTimeReducible encCNF encPM0110 ThreeSAT PM0110 :=
  ⟨threeSatToPM0110, computableInPolyTime_threeSatToPM0110, fun φ =>
    (threeSatToPM0110_mem_iff φ).symm⟩

/-- **Faenza et al. (2019), `(0,1,1,0)-PM` NP-hardness (unconditional)** (`main.tex:561`):
deciding whether a strict bipartite preference instance (with leaf $x$, degree-2 $y$, and
mutually top-ranked $(y, z)$) admits a popular matching excluding $(x, y)$ and covering $t$ is
NP-hard under standard Lean axioms. -/
theorem pm0110_npHard : NPHard encPM0110 PM0110 :=
  ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_PM0110

end

end Papers.arxiv_2310_12269
