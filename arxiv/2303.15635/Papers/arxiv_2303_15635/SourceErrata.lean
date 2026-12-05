module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dheer Noal Desai, "Spectral Turán problems
   for intersecting even cycles", arXiv:2303.15635, https://arxiv.org/abs/2303.15635, DOI:
   https://doi.org/10.1016/j.laa.2023.11.018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonnegMatrixBounds
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2303_15635.LiteratureBounds

import PaperLib.Combinatorics.ExtremalGraphTheory.DenseHighGirth
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Statement Notes and Counterexamples (`arXiv:2303.15635`)

This module formalizes genuine-carrier counterexamples and universal refutations for literal
statement discrepancies in Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*
(`main.tex`), paired with the positive repaired theorems in
`Papers.arxiv_2303_15635.LiteratureBounds`, under standard Lean axioms.

## Main declarations

- **Alon–Krivelevich–Sudakov side-size hypothesis (`r ≤ #A`)**:
  `alonturan_counterexample_octahedron`,
  `alonturan_counterexample_without_le_card_left`,
  `not_alonturan_without_le_card_left`.
- **Conlon–Janzer–Lee degree threshold (`2 ≤ r`)**:
  `conlonJanzerLee_counterexample_at_one`,
  `not_isLittleO_extremalNumber_without_two_le`.
- **Conlon–Lee literal equality vs. upper bound (finite and asymptotic `∀ N₀`)**:
  `cycleGraphSixIsoIntersectingEvenCycleThree`,
  `extremalNumber_cycleGraph_six_two`,
  `extremalNumber_cycleGraph_six_four`,
  `not_exists_const_delta_extremalNumber_eq_cycleGraph_six`,
  `not_exists_const_delta_extremalNumber_eq_intersectingEvenCycle_three`,
  `le_extremalNumber_cycleGraph_six`,
  `not_exists_eventually_extremalNumber_eq_cycleGraph_six`,
  `not_exists_eventually_extremalNumber_eq_intersectingEvenCycle_three`.
- **Spectral lower bound at `κ = 1` and boundary order-`n ≥ 2` guard note**:
  `not_bounds_on_lambda_first_ineq_at_one`,
  `fnkGraphTwoOneIsoTopFinTwo`,
  `adjSpectralRadius_fnkGraph_two_one`,
  `isSpexExtremal_fnkGraph_two_one_c4`,
  `degree_sq_sum_counterexample_fin_one`,
  `not_degree_sq_sum_lt_without_two_le_card`.
- **Cycle–path and connected-subgraph counterexamples**:
  `free_intersectingEvenCyclePath_zero_three_snkGraph_two`,
  `not_iso_snkGraph_two_fnkGraph_one`,
  `adjSpectralRadius_snkGraph_two`,
  `adjSpectralRadius_fnkGraph_one_le`,
  `disproof_theorem_iec_path_4_vert_without_pj_bound`,
  `intersectingEvenCyclePath_zero_two_two_isContained_fnkGraph_two`,
  `not_free_intersectingEvenCyclePath_zero_two_two_fnkGraph_two`,
  `not_isSpexExtremal_fnkGraph_two_iec_path_zero_two_two`,
  `iecPath_zero_two_two_isContained_iec_four_four`,
  `connected_iecPath_zero_two_two`,
  `isBipartiteWith_iecPath_zero_two_two`,
  `free_iecPath_zero_two_two_snkPlusGraph_two`,
  `adjSpectralRadius_snkGraph_two_lt_snkPlusGraph_two`,
  `not_isSpexExtremal_snkGraph_two_iecPath_zero_two_two`,
  `disproof_remark_three_and_small_subgraph`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{alonturan}` (`lines 77–83`): `alonturan_counterexample_octahedron` (`H = K_{1,5}`,
  `G = (M_6)ᶜ = K_{2,2,2}` on `n = r = 6` vertices) and `not_alonturan_without_le_card_left`.
- `\label{bounds on turan number for max degree r no C4}` (`lines 96–101`):
  `conlonJanzerLee_counterexample_at_one` and `not_isLittleO_extremalNumber_without_two_le`.
- `\label{bounds on turan number for 1-subdivisions}` (`lines 341–346`) and
  `\label{extremal not containing C4}` (`lines 349–355`):
  `not_exists_const_delta_extremalNumber_eq_cycleGraph_six`,
  `not_exists_const_delta_extremalNumber_eq_intersectingEvenCycle_three`,
  `not_exists_eventually_extremalNumber_eq_cycleGraph_six`, and
  `not_exists_eventually_extremalNumber_eq_intersectingEvenCycle_three`.
- `\label{bounds on lambda}` (`lines 359–361`) and `\label{theorem degree squares}`
  (`lines 304–309`): `not_bounds_on_lambda_first_ineq_at_one`, `isSpexExtremal_fnkGraph_two_one_c4`,
  and boundary guard note `degree_sq_sum_counterexample_fin_one`.
- `\label{theorem intersecting even cycles and paths 4 vert}` (`lines 161–165`),
  `\label{remark one on intersecting cycles and paths}` (`lines 147–150`),
  `\label{remark three on intersecting cycles and paths}` (`lines 172–177`), and
  `\label{theorem small subgraph of intersecting even cycle}` (`lines 181–184`):
  `disproof_theorem_iec_path_4_vert_without_pj_bound`,
  `not_isSpexExtremal_fnkGraph_two_iec_path_zero_two_two`, and
  `disproof_remark_three_and_small_subgraph`.

## Formalization Notes

All compiled statement discrepancies verified in this module are summarized in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_15635

open Asymptotics Filter Finset SimpleGraph
open scoped Matrix Topology

/-! ### 1. Alon–Krivelevich–Sudakov Counterexamples Without `r ≤ #A` -/

section AlonTuranErrata

/-- Equal-order connected 6-vertex counterexample to the literal Alon–Krivelevich–Sudakov statement
without `r ≤ #A`: `H = K_{1,5}` on `Fin 1 ⊕ Fin 5` (`#A = 1`, `#B = 5`, `#V(H) = 6`, right degrees
`1 ≤ 6`) and the 4-regular octahedron graph `G = (maxMatchingGraph 6)ᶜ` on `Fin 6` (`#V(G) = 6`,
`#E(G) = 12`, `choose 6 6 = 1`) are both connected and non-empty, satisfy
`d ^ 6 / 6 ^ 5 - choose 6 6 * (5 / 6) ^ 6 = 8951 / 46656 > 0 = #A - 1` at `r = 6`, yet
`¬ (H ⊑ G)` because every vertex of `G` has degree `4 < 5`. -/
theorem alonturan_counterexample_octahedron :
    let H : SimpleGraph (Fin 1 ⊕ Fin 5) := completeBipartiteGraph (Fin 1) (Fin 5)
    let _ : DecidableRel H.Adj := Classical.decRel _
    let A : Finset (Fin 1 ⊕ Fin 5) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let B : Finset (Fin 1 ⊕ Fin 5) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let G : SimpleGraph (Fin 6) := (maxMatchingGraph 6)ᶜ
    H.Connected ∧ H ≠ ⊥ ∧ G.Connected ∧ G ≠ ⊥ ∧
      H.IsBipartiteWith (A : Set _) (B : Set _) ∧
      (A : Set (Fin 1 ⊕ Fin 5)) ∪ (B : Set _) = Set.univ ∧ #A = 1 ∧ #B = 5 ∧
      Fintype.card (Fin 1 ⊕ Fin 5) = 6 ∧ Fintype.card (Fin 6) = 6 ∧
      #G.edgeFinset = 12 ∧ (∀ v : Fin 6, G.degree v = 4) ∧
      (∀ y ∈ B, H.degree y ≤ 6) ∧ 1 ≤ (Fintype.card (Fin 6)).choose 6 ∧
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 6) : ℝ)) ^ 6 /
          (Fintype.card (Fin 6) : ℝ) ^ (6 - 1) -
        ((Fintype.card (Fin 6)).choose 6 : ℝ) *
          (((#A + #B - 1 : ℕ) : ℝ) / (Fintype.card (Fin 6) : ℝ)) ^ 6 > (#A : ℝ) - 1 ∧
      ¬ (H ⊑ G) := by
  intro H _ A B G
  have hBip : H.IsBipartiteWith (A : Set (Fin 1 ⊕ Fin 5)) (B : Set (Fin 1 ⊕ Fin 5)) := by
    refine ⟨Finset.disjoint_coe.mpr ?_, fun u v huv ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        A, B] at hxA hxB
      rcases hxA with ⟨a, rfl⟩
      rcases hxB with ⟨b, hb⟩
      cases hb
    · rcases u with a | b <;> rcases v with a' | b'
      · simp [H] at huv
      · left; exact ⟨by fin_cases a; simp [A], by simp [B]⟩
      · right; exact ⟨by simp [B], by fin_cases a'; simp [A]⟩
      · simp [H] at huv
  have hcov : (A : Set (Fin 1 ⊕ Fin 5)) ∪ (B : Set (Fin 1 ⊕ Fin 5)) = Set.univ := by
    ext x
    rcases x with a | b
    · fin_cases a; simp [A]
    · simp [B]
  have hconnH : H.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    rcases u with a | b <;> rcases v with a' | b'
    · exact (Adj.reachable (by simp [H] : H.Adj (.inl a) (.inr 0))).trans
        (Adj.reachable (by simp [H] : H.Adj (.inr 0) (.inl a')))
    · exact Adj.reachable (by simp [H])
    · exact Adj.reachable (by simp [H])
    · exact (Adj.reachable (by simp [H] : H.Adj (.inr b) (.inl 0))).trans
        (Adj.reachable (by simp [H] : H.Adj (.inl 0) (.inr b')))
  have hneH : H ≠ ⊥ := fun hbot ↦ by
    have hadj : H.Adj (.inl 0) (.inr 0) := by simp [H]
    rw [hbot] at hadj
    exact hadj
  have hreachG : ∀ u : Fin 6, G.Reachable u 0 := fun u ↦ by
    fin_cases u
    · exact Reachable.refl 0
    · exact (Adj.reachable (by decide : G.Adj 1 2)).trans (Adj.reachable (by decide : G.Adj 2 0))
    · exact Adj.reachable (by decide : G.Adj 2 0)
    · exact Adj.reachable (by decide : G.Adj 3 0)
    · exact Adj.reachable (by decide : G.Adj 4 0)
    · exact Adj.reachable (by decide : G.Adj 5 0)
  have hconnG : G.Connected := ⟨fun u v ↦ (hreachG u).trans (hreachG v).symm⟩
  have hneG : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj 0 2 := by decide
    rw [hbot] at hadj
    exact hadj
  have hA : #A = 1 := by simp [A]
  have hB : #B = 5 := by simp [B]
  have hdegG : ∀ v : Fin 6, G.degree v = 4 := fun v ↦ by
    fin_cases v <;> decide
  have hEG : #G.edgeFinset = 12 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdegG, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hdegH : ∀ y ∈ B, H.degree y ≤ 6 := fun y hy ↦
    (isBipartiteWith_degree_le' hBip hy).trans (by omega)
  have hchoose : (Fintype.card (Fin 6)).choose 6 = 1 := by decide
  refine ⟨hconnH, hneH, hconnG, hneG, hBip, hcov, hA, hB, by simp, Fintype.card_fin 6,
    hEG, hdegG, hdegH, by omega, ?_, ?_⟩
  · rw [hchoose, Fintype.card_fin, hA, hB, hEG]
    norm_num
  · rintro ⟨f⟩
    let S : Finset (Fin 6) := (Finset.univ : Finset (Fin 5)).map
      ⟨fun j ↦ f (.inr j), fun j₁ j₂ h ↦ Sum.inr_injective (f.injective h)⟩
    have hsub : S ⊆ G.neighborFinset (f (.inl 0)) := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact (mem_neighborFinset G (f (.inl 0)) (f (.inr j))).mpr
        (f.toHom.map_adj (by simp [H] : H.Adj (.inl 0) (.inr j)))
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hdegG (f (.inl 0))] at hle
    simp only [S, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
    omega

/-- Small-order counterexample to the literal Alon–Krivelevich–Sudakov statement without `r ≤ #A`
on `H = K_{1,2}`, `r = 3`, and `G = K_2`. -/
theorem alonturan_counterexample_without_le_card_left :
    let H : SimpleGraph (Fin 1 ⊕ Fin 2) := completeBipartiteGraph (Fin 1) (Fin 2)
    let _ : DecidableRel H.Adj := Classical.decRel _
    let A : Finset (Fin 1 ⊕ Fin 2) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let B : Finset (Fin 1 ⊕ Fin 2) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let G : SimpleGraph (Fin 2) := ⊤
    H.Connected ∧ H ≠ ⊥ ∧ H.IsBipartiteWith (A : Set _) (B : Set _) ∧
      (A : Set (Fin 1 ⊕ Fin 2)) ∪ (B : Set _) = Set.univ ∧ 1 ≤ #A ∧ 1 ≤ #B ∧
      (∀ y ∈ B, H.degree y ≤ 3) ∧ 1 ≤ Fintype.card (Fin 2) ∧
      (2 * (#G.edgeFinset : ℝ) / (Fintype.card (Fin 2) : ℝ)) ^ 3 /
          (Fintype.card (Fin 2) : ℝ) ^ (3 - 1) -
        ((Fintype.card (Fin 2)).choose 3 : ℝ) *
          (((#A + #B - 1 : ℕ) : ℝ) / (Fintype.card (Fin 2) : ℝ)) ^ 3 > (#A : ℝ) - 1 ∧
      ¬ (H ⊑ G) := by
  intro H _ A B G
  have hBip : H.IsBipartiteWith (A : Set (Fin 1 ⊕ Fin 2)) (B : Set (Fin 1 ⊕ Fin 2)) := by
    refine ⟨Finset.disjoint_coe.mpr ?_, fun u v huv ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        A, B] at hxA hxB
      rcases hxA with ⟨a, rfl⟩
      rcases hxB with ⟨b, hb⟩
      cases hb
    · rcases u with a | b <;> rcases v with a' | b'
      · simp [H] at huv
      · left; exact ⟨by fin_cases a; simp [A], by simp [B]⟩
      · right; exact ⟨by simp [B], by fin_cases a'; simp [A]⟩
      · simp [H] at huv
  have hcov : (A : Set (Fin 1 ⊕ Fin 2)) ∪ (B : Set (Fin 1 ⊕ Fin 2)) = Set.univ := by
    ext x
    rcases x with a | b
    · fin_cases a; simp [A]
    · simp [B]
  have hconn : H.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    rcases u with a | b <;> rcases v with a' | b'
    · exact (Adj.reachable (by simp [H] : H.Adj (.inl a) (.inr 0))).trans
        (Adj.reachable (by simp [H] : H.Adj (.inr 0) (.inl a')))
    · exact Adj.reachable (by simp [H])
    · exact Adj.reachable (by simp [H])
    · exact (Adj.reachable (by simp [H] : H.Adj (.inr b) (.inl 0))).trans
        (Adj.reachable (by simp [H] : H.Adj (.inl 0) (.inr b')))
  have hne : H ≠ ⊥ := fun hbot ↦ by
    have hadj : H.Adj (.inl 0) (.inr 0) := by simp [H]
    rw [hbot] at hadj
    exact hadj
  have hA : #A = 1 := by simp [A]
  have hB : #B = 2 := by simp [B]
  have hdeg : ∀ y ∈ B, H.degree y ≤ 3 := fun y hy ↦
    (isBipartiteWith_degree_le' hBip hy).trans (by omega)
  have hE : #G.edgeFinset = 1 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨hconn, hne, hBip, hcov, by omega, by omega, hdeg, by simp, ?_, ?_⟩
  · rw [Fintype.card_fin, hA, hB, hE]
    norm_num
  · rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp at hcard

/-- Universal refutation of the literal Alon–Krivelevich–Sudakov statement without `r ≤ #A`,
even when both `H` and `G` are connected and non-empty, `r ≤ Fintype.card V`, and
`Fintype.card W ≤ Fintype.card V`. -/
theorem not_alonturan_without_le_card_left :
    ¬ (∀ (W V : Type) [Fintype W] [Fintype V]
        (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
        (A B : Finset W) (r : ℕ),
        H.Connected → H ≠ ⊥ → G.Connected → G ≠ ⊥ →
        H.IsBipartiteWith (A : Set W) (B : Set W) →
        (A : Set W) ∪ (B : Set W) = Set.univ → 1 ≤ #A → 1 ≤ #B →
        1 ≤ r → r ≤ Fintype.card V → Fintype.card W ≤ Fintype.card V →
        (∀ y ∈ B, H.degree y ≤ r) → 1 ≤ Fintype.card V →
        (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ r /
            (Fintype.card V : ℝ) ^ (r - 1) -
          ((Fintype.card V).choose r : ℝ) *
            (((#A + #B - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ)) ^ r > (#A : ℝ) - 1 →
        H ⊑ G) := by
  classical
  intro hall
  obtain ⟨hconnH, hneH, hconnG, hneG, hBip, hcov, hA, hB, hcardW, hcardV, _, _, hdegH, _,
    hineq, hnot⟩ := alonturan_counterexample_octahedron
  exact hnot (hall (Fin 1 ⊕ Fin 5) (Fin 6) (completeBipartiteGraph (Fin 1) (Fin 5))
    (maxMatchingGraph 6)ᶜ
    (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
    (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
    6 hconnH hneH hconnG hneG hBip hcov (by omega) (by omega) (by omega) (by omega) (by omega)
    hdegH (by omega) hineq)

end AlonTuranErrata

/-! ### 2. Conlon–Janzer–Lee Counterexample at `r = 1` -/

section ConlonJanzerLeeErrata

/-- Counterexample witness at `r = 1`: `pathGraph 3` is connected, nontrivial, `C_4`-free, and
bipartite on `(A, B) = ({1}, {0, 2})` with degree `≤ 1` on `B`, yet
`ex(n, P_3) = ⌊n / 2⌋ ≠ o(n ^ (2 - 1 / 1))`. -/
theorem conlonJanzerLee_counterexample_at_one :
    let A : Finset (Fin 3) := {1}
    let B : Finset (Fin 3) := {0, 2}
    (pathGraph 3).Connected ∧ pathGraph 3 ≠ ⊥ ∧
      (pathGraph 3).IsBipartiteWith (A : Set (Fin 3)) (B : Set (Fin 3)) ∧
      (A : Set (Fin 3)) ∪ (B : Set (Fin 3)) = Set.univ ∧
      (∀ y ∈ B, (pathGraph 3).degree y ≤ 1) ∧
      (cycleGraph 4).Free (pathGraph 3) ∧
      ¬ ((fun n : ℕ ↦ (extremalNumber n (pathGraph 3) : ℝ)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (1 : ℝ))) := by
  intro A B
  obtain ⟨hbip, huniv, hdeg, hfree⟩ :=
    pathGraph_three_bipartite_maxDegree_one_free_cycleGraph_four
  have hcov : (A : Set (Fin 3)) ∪ (B : Set (Fin 3)) = Set.univ := by
    exact_mod_cast congrArg (fun s : Finset (Fin 3) ↦ (s : Set (Fin 3))) huniv
  have hne : pathGraph 3 ≠ ⊥ := fun hbot ↦ by
    have hadj : (pathGraph 3).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  exact ⟨connected_pathGraph_add_one 2, hne, hbip, hcov, hdeg, hfree,
    not_isLittleO_extremalNumber_pathGraph_three⟩

/-- Universal refutation of the literal Conlon–Janzer–Lee `o(n ^ (2 - 1 / r))` claim without
`2 ≤ r`. -/
theorem not_isLittleO_extremalNumber_without_two_le :
    ¬ (∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (A B : Finset W) (r : ℕ),
        H.Connected → H ≠ ⊥ → H.IsBipartiteWith (A : Set W) (B : Set W) →
        (A : Set W) ∪ (B : Set W) = Set.univ → 1 ≤ r →
        (∀ y ∈ B, H.degree y ≤ r) → (cycleGraph 4).Free H →
        (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =o[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (r : ℝ))) := by
  intro hall
  obtain ⟨hconn, hne, hbip, hcov, hdeg, hfree, hnot⟩ := conlonJanzerLee_counterexample_at_one
  exact hnot (by
    simpa only [Nat.cast_one, div_one] using
      hall (Fin 3) (pathGraph 3) {1} {0, 2} 1 hconn hne hbip hcov le_rfl hdeg hfree)

end ConlonJanzerLeeErrata

/-! ### 3. Conlon–Lee Literal Equality Counterexamples (Finite and Asymptotic `∀ N₀`) -/

section ConlonLeeEqualityErrata

/-- Explicit graph isomorphism `cycleGraph 6 ≃g intersectingEvenCycle ![3]`. -/
def cycleGraphSixIsoIntersectingEvenCycleThree :
    cycleGraph 6 ≃g intersectingEvenCycle ![3] where
  toFun
    | ⟨0, _⟩ => none
    | ⟨k + 1, hk⟩ => some ⟨0, ⟨k, by simp; omega⟩⟩
  invFun
    | none => 0
    | some ⟨_, j⟩ => ⟨j.1 + 1, by have := j.2; simp at this; omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with _ | ⟨i, j⟩
    · rfl
    · fin_cases i
      fin_cases j <;> rfl
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> decide

private lemma extremalNumber_top_free_of_lt {W : Type*} [Fintype W] {H : SimpleGraph W}
    {n : ℕ} (hn : n < Fintype.card W) : extremalNumber n H = n.choose 2 := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ _
    simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
  · have hfree : H.Free (⊤ : SimpleGraph (Fin n)) := by
      rintro ⟨f⟩
      have hle := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin] at hle
      omega
    have hcard : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact hcard ▸ (by simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree)

/-- Exact value `ex(2, C_6) = 1`. -/
theorem extremalNumber_cycleGraph_six_two : extremalNumber 2 (cycleGraph 6) = 1 := by
  simpa using extremalNumber_top_free_of_lt (H := cycleGraph 6) (n := 2) (by decide)

/-- Exact value `ex(4, C_6) = 6`. -/
theorem extremalNumber_cycleGraph_six_four : extremalNumber 4 (cycleGraph 6) = 6 := by
  rw [extremalNumber_top_free_of_lt (H := cycleGraph 6) (n := 4) (by decide)]
  decide

/-- High-girth probabilistic lower bound `(1 / 9) * n ^ (6 / 5) ≤ ex(n, C_6)` for `2 ≤ n`. -/
theorem le_extremalNumber_cycleGraph_six {n : ℕ} (hn : 2 ≤ n) :
    (1 / 9 : ℝ) * (n : ℝ) ^ ((6 : ℝ) / 5) ≤ (extremalNumber n (cycleGraph 6) : ℝ) := by
  obtain ⟨G, inst, heg, hedges⟩ :=
    exists_egirth_gt_and_card_edgeFinset_ge (ℓ := 6) (N := n) (by decide) hn
  let _ : DecidableRel G.Adj := inst
  have h7 : ((7 : ℕ) : ℕ∞) ≤ G.egirth := by
    cases hx : G.egirth with
    | top => exact le_top
    | coe m =>
      rw [hx] at heg
      have hm : 6 < m := by exact_mod_cast heg
      exact_mod_cast (by omega : 7 ≤ m)
  have hfree : (cycleGraph 6).Free G :=
    le_egirth_iff_forall_free_cycleGraph.mp h7 6 (by decide) (by decide)
  have hle_nat : #G.edgeFinset ≤ extremalNumber n (cycleGraph 6) := by
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
  have hexp : (1 : ℝ) + 1 / (((6 : ℕ) : ℝ) - 1) = (6 : ℝ) / 5 := by norm_num
  rw [hexp] at hedges
  exact hedges.trans (Nat.cast_le.mpr hle_nat)

private lemma exists_nat_ge_and_lt_rpow {γ : ℝ} (hγ : 0 < γ) (M : ℕ) (B : ℝ) :
    ∃ n : ℕ, M ≤ n ∧ B < (n : ℝ) ^ γ := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  exact ((eventually_ge_atTop M).and (hlim.eventually_gt_atTop B)).exists

/-- Asymptotic (`∀ N₀ : ℕ`) disproof of literal equality `ex(n, C_6) = C * n ^ (3 / 2 - δ)`:
there do not exist `N₀ : ℕ`, `C > 0`, and `δ > 0` such that
`ex(n, C_6) = C * n ^ (3 / 2 - δ)` for all `n ≥ N₀`. -/
theorem not_exists_eventually_extremalNumber_eq_cycleGraph_six :
    ¬ ∃ (N₀ : ℕ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ n ≥ N₀, (extremalNumber n (cycleGraph 6) : ℝ) =
        C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  rintro ⟨N₀, C, δ, hC, hδ, hEq⟩
  let α : ℝ := (3 : ℝ) / 2 - δ
  have hα_lt : α < (3 : ℝ) / 2 := by dsimp [α]; linarith
  have hα_ge : (6 : ℝ) / 5 ≤ α := by
    by_contra! hlt
    obtain ⟨n, hnM, hnB⟩ := exists_nat_ge_and_lt_rpow (by linarith : 0 < (6 : ℝ) / 5 - α)
      (max N₀ 2) (9 * C)
    have hnN₀ : N₀ ≤ n := (le_max_left N₀ 2).trans hnM
    have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hnM
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow := le_extremalNumber_cycleGraph_six hn2
    rw [hEq n hnN₀] at hlow
    have hsub : (n : ℝ) ^ ((6 : ℝ) / 5 - α) * (n : ℝ) ^ α = (n : ℝ) ^ ((6 : ℝ) / 5) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
    have hmul : (n : ℝ) ^ ((6 : ℝ) / 5 - α) * (n : ℝ) ^ α ≤ (9 * C) * (n : ℝ) ^ α := by
      rw [hsub]
      linarith
    have hle : (n : ℝ) ^ ((6 : ℝ) / 5 - α) ≤ 9 * C :=
      le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn_pos α)
    linarith
  have hα1 : 1 < α := by linarith
  have hα2 : α < 2 := by linarith
  have hcoeff_pos : 0 < C * α * (α - 1) := by
    have h1 : 0 < α := by linarith
    have h2 : 0 < α - 1 := by linarith
    positivity
  obtain ⟨n, hnM, hnB⟩ := exists_nat_ge_and_lt_rpow (by linarith : 0 < 2 - α)
    (max N₀ 1) (2 * (C * α * (α - 1)))
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hnM
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hnM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let f : ℝ → ℝ := fun x ↦ C * x ^ α
  let f' : ℝ → ℝ := fun x ↦ C * (α * x ^ (α - 1))
  let f'' : ℝ → ℝ := fun x ↦ C * (α * ((α - 1) * x ^ (α - 2)))
  have hdf : ∀ {x : ℝ}, 0 < x → HasDerivAt f (f' x) x := fun {x} hx ↦
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).const_mul C
  have hdf' : ∀ {x : ℝ}, 0 < x → HasDerivAt f' (f'' x) x := fun {x} hx ↦ by
    have h1 := ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul α).const_mul C
    have hsub2 : α - 1 - 1 = α - 2 := by ring
    rw [hsub2] at h1
    exact h1
  have hcont1 : ContinuousOn f (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := fun x hx ↦
    (hdf (lt_of_lt_of_le hn_pos hx.1)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn f (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) := fun x hx ↦
    (hdf (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : (n : ℝ) < (n : ℝ) + 1)
    hcont1 (fun x hx ↦ hdf (lt_trans hn_pos hx.1))
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f'
    (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
    hcont2 (fun x hx ↦ hdf (by linarith [hx.1]))
  have hξ_lt : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
  have hξ₁_pos : 0 < ξ₁ := lt_trans hn_pos hξ₁.1
  have hcont' : ContinuousOn f' (Set.Icc ξ₁ ξ₂) := fun x hx ↦
    (hdf' (lt_of_lt_of_le hξ₁_pos hx.1)).continuousAt.continuousWithinAt
  obtain ⟨η, hη, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hξ_lt hcont'
    (fun x hx ↦ hdf' (lt_trans hξ₁_pos hx.1))
  let d2 : ℤ := (extremalNumber (n + 2) (cycleGraph 6) : ℤ) -
    2 * (extremalNumber (n + 1) (cycleGraph 6) : ℤ) +
    (extremalNumber n (cycleGraph 6) : ℤ)
  have hd2_eq : (d2 : ℝ) = (ξ₂ - ξ₁) * (C * α * (α - 1) * η ^ (α - 2)) := by
    have hcast : (d2 : ℝ) =
        (f ((n : ℝ) + 2) - f ((n : ℝ) + 1)) - (f ((n : ℝ) + 1) - f (n : ℝ)) := by
      push_cast [d2]
      rw [hEq (n + 2) (by omega), hEq (n + 1) (by omega), hEq n hnN₀]
      simp only [f, α, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hs1 : f ((n : ℝ) + 1) - f (n : ℝ) = f' ξ₁ := by
      have hdiv : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
      rw [hdiv, div_one] at hslope₁
      exact hslope₁.symm
    have hs2 : f ((n : ℝ) + 2) - f ((n : ℝ) + 1) = f' ξ₂ := by
      have hdiv : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
      rw [hdiv, div_one] at hslope₂
      exact hslope₂.symm
    have hs' : f' ξ₂ - f' ξ₁ = (ξ₂ - ξ₁) * f'' η := by
      have hne : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr hξ_lt.ne'
      exact ((eq_div_iff hne).mp hslope').symm.trans (mul_comm _ _)
    rw [hcast, hs1, hs2, hs']
    dsimp [f'']
    ring
  have hη_gt_n : (n : ℝ) < η := lt_trans hξ₁.1 hη.1
  have hη_pos : 0 < η := lt_trans hn_pos hη_gt_n
  have hd2_pos : (0 : ℝ) < (d2 : ℝ) := by
    rw [hd2_eq]
    have hsub_pos : 0 < ξ₂ - ξ₁ := sub_pos.mpr hξ_lt
    have hrpow_pos : 0 < η ^ (α - 2) := Real.rpow_pos_of_pos hη_pos (α - 2)
    positivity
  have hrpow_le : η ^ (α - 2) ≤ (n : ℝ) ^ (α - 2) := by
    have hneg : α - 2 = -(2 - α) := by ring
    rw [hneg, Real.rpow_neg hη_pos.le, Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos (2 - α))
      (Real.rpow_le_rpow hn_pos.le hη_gt_n.le (by linarith))
  have hd2_lt_one : (d2 : ℝ) < 1 := by
    have hsub_lt : ξ₂ - ξ₁ < 2 := by linarith [hξ₁.1, hξ₂.2]
    have hstep1 : (d2 : ℝ) < 2 * (C * α * (α - 1)) * (n : ℝ) ^ (α - 2) := by
      rw [hd2_eq]
      calc (ξ₂ - ξ₁) * (C * α * (α - 1) * η ^ (α - 2))
          < 2 * (C * α * (α - 1) * η ^ (α - 2)) :=
            mul_lt_mul_of_pos_right hsub_lt (mul_pos hcoeff_pos (Real.rpow_pos_of_pos hη_pos _))
        _ ≤ 2 * (C * α * (α - 1) * (n : ℝ) ^ (α - 2)) := by
            gcongr
        _ = 2 * (C * α * (α - 1)) * (n : ℝ) ^ (α - 2) := by ring
    have hstep2 : 2 * (C * α * (α - 1)) * (n : ℝ) ^ (α - 2) < 1 := by
      have hneg : α - 2 = -(2 - α) := by ring
      rw [hneg, Real.rpow_neg hn_pos.le]
      exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hn_pos (2 - α))).mpr (by linarith)
    exact lt_trans hstep1 hstep2
  have hd2_int_pos : 0 < d2 := Int.cast_pos.mp hd2_pos
  have hd2_int_lt : d2 < 1 := by exact_mod_cast hd2_lt_one
  omega

/-- Asymptotic (`∀ N₀ : ℕ`) disproof of literal equality for `intersectingEvenCycle ![3]`:
`intersectingEvenCycle ![3]` is `C_4`-free, yet there do not exist `N₀ : ℕ`, `C > 0`, and `δ > 0`
with `ex(n, C_6) = C * n ^ (3 / 2 - δ)` for all `n ≥ N₀`. -/
theorem not_exists_eventually_extremalNumber_eq_intersectingEvenCycle_three :
    (cycleGraph 4).Free (intersectingEvenCycle ![3]) ∧
      ¬ ∃ (N₀ : ℕ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ n ≥ N₀, (extremalNumber n (intersectingEvenCycle ![3]) : ℝ) =
          C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  refine ⟨free_cycleGraph_four_intersectingEvenCycle fun i ↦ by fin_cases i; decide, ?_⟩
  rintro ⟨N₀, C, δ, hC, hδ, hEq⟩
  refine not_exists_eventually_extremalNumber_eq_cycleGraph_six ⟨N₀, C, δ, hC, hδ, fun n hn ↦ ?_⟩
  rw [extremalNumber_congr_right cycleGraphSixIsoIntersectingEvenCycleThree]
  exact hEq n hn

/-- Finite-order disproof of literal equality `ex(n, C_6) = C * n ^ (3 / 2 - δ)` for `2 ≤ n`,
together with verification of the bipartite right-degree-two `C_4`-free hypotheses on `C_6`. -/
theorem not_exists_const_delta_extremalNumber_eq_cycleGraph_six :
    (∃ A B : Finset (Fin 6),
      (cycleGraph 6).IsBipartiteWith (A : Set (Fin 6)) (B : Set (Fin 6)) ∧
        (A : Set (Fin 6)) ∪ (B : Set (Fin 6)) = Set.univ ∧
        (∀ y ∈ B, (cycleGraph 6).degree y ≤ 2) ∧ (cycleGraph 4).Free (cycleGraph 6)) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 2 ≤ n →
        (extremalNumber n (cycleGraph 6) : ℝ) = C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, B, hbip, huniv, _, hdeg, hfree, _⟩ :=
      isBipartiteWith_cycleGraph_six_maxDegree_two_free_cycleGraph_four
    exact ⟨A, B, hbip, huniv, hdeg, hfree⟩
  · rintro ⟨C, hC, δ, hδ, hbound⟩
    exact not_exists_eventually_extremalNumber_eq_cycleGraph_six ⟨2, C, δ, hC, hδ, hbound⟩

/-- Finite-order disproof of literal equality for `intersectingEvenCycle ![3]` over `2 ≤ n`. -/
theorem not_exists_const_delta_extremalNumber_eq_intersectingEvenCycle_three :
    (cycleGraph 4).Free (intersectingEvenCycle ![3]) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 2 ≤ n →
        (extremalNumber n (intersectingEvenCycle ![3]) : ℝ) =
          C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  refine ⟨not_exists_eventually_extremalNumber_eq_intersectingEvenCycle_three.1, ?_⟩
  rintro ⟨C, hC, δ, hδ, hbound⟩
  exact not_exists_eventually_extremalNumber_eq_intersectingEvenCycle_three.2
    ⟨2, C, δ, hC, hδ, hbound⟩

end ConlonLeeEqualityErrata

/-! ### 4. Spectral Lower Bound at `κ = 1` and Boundary Order-`n ≥ 2` Guard Note -/

section SpectralAndDegreeSquareNotes

/-- At `κ = 1`, for every `n : ℕ` with `1 ≤ n`,
`((κ - 1) + √((κ - 1)^2 + 4 * κ * (n - κ))) / 2 = √(n - 1) < √n`, refuting the literal inequality
`√(κ * n) ≤ ((κ - 1) + √((κ - 1)^2 + 4 * κ * (n - κ))) / 2`. -/
theorem not_bounds_on_lambda_first_ineq_at_one {n : ℕ} (hn : 1 ≤ n) :
    (((1 : ℝ) - 1 + Real.sqrt (((1 : ℝ) - 1) ^ 2 + 4 * (1 : ℝ) * ((n : ℝ) - 1))) / 2 <
      Real.sqrt ((1 : ℝ) * (n : ℝ))) ∧
      ¬ (Real.sqrt ((1 : ℝ) * (n : ℝ)) ≤
        ((1 : ℝ) - 1 + Real.sqrt (((1 : ℝ) - 1) ^ 2 + 4 * (1 : ℝ) * ((n : ℝ) - 1))) / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hrhs_eq :
      ((1 : ℝ) - 1 + Real.sqrt (((1 : ℝ) - 1) ^ 2 + 4 * (1 : ℝ) * ((n : ℝ) - 1))) / 2 =
        Real.sqrt ((n : ℝ) - 1) := by
    have h4 : Real.sqrt (4 * ((n : ℝ) - 1)) = 2 * Real.sqrt ((n : ℝ) - 1) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h0 : ((1 : ℝ) - 1) ^ 2 + 4 * (1 : ℝ) * ((n : ℝ) - 1) = 4 * ((n : ℝ) - 1) := by ring
    rw [h0, h4]
    ring
  have hlt : Real.sqrt ((n : ℝ) - 1) < Real.sqrt ((1 : ℝ) * (n : ℝ)) := by
    rw [one_mul]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [hrhs_eq]
  exact ⟨hlt, not_le_of_gt hlt⟩

/-- Explicit isomorphism `fnkGraph 2 1 ≃g (⊤ : SimpleGraph (Fin 2))`. -/
def fnkGraphTwoOneIsoTopFinTwo :
    fnkGraph 2 1 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun
    | .inl _ => 0
    | .inr _ => 1
  invFun
    | ⟨0, _⟩ => .inl 0
    | ⟨1, _⟩ => .inr 0
  left_inv
    | .inl ⟨0, _⟩ => rfl
    | .inr ⟨0, _⟩ => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> decide

/-- Exact spectral radius `(fnkGraph 2 1).adjSpectralRadius = 1`. -/
theorem adjSpectralRadius_fnkGraph_two_one : (fnkGraph 2 1).adjSpectralRadius = 1 :=
  fnkGraphTwoOneIsoTopFinTwo.adjSpectralRadius_eq.trans adjSpectralRadius_top_fin_two

/-- At `κ = 1, n = 2`, `fnkGraph 2 1` is `C_4`-free and spectrally `C_4`-extremal on `2` vertices
(`spexRadius 2 C_4 = 1`), yet `(fnkGraph 2 1).adjSpectralRadius = 1 < √(1 * 2)`. -/
theorem isSpexExtremal_fnkGraph_two_one_c4 :
    (intersectingEvenCycle ![2]).Free (fnkGraph 2 1) ∧
      (fnkGraph 2 1).IsSpexExtremal (intersectingEvenCycle ![2]) ∧
      (fnkGraph 2 1).adjSpectralRadius < Real.sqrt ((1 : ℝ) * (2 : ℝ)) ∧
      spexRadius 2 (intersectingEvenCycle ![2]) = 1 := by
  have hfree : (intersectingEvenCycle ![2]).Free (fnkGraph 2 1) := by
    rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    have hk : ∀ i : Fin 1, 2 ≤ (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; decide
    have h4 : Fintype.card (Option (Σ i : Fin 1, Fin (2 * (![2] : Fin 1 → ℕ) i - 1))) = 4 := by
      rw [card_intersectingEvenCycle hk, kappaVal_def, Fin.sum_univ_one]
      simp
    have h2 : Fintype.card (Fin 1 ⊕ Fin (2 - 1)) = 2 := by simp
    rw [h4, h2] at hcard
    omega
  have hspex : (fnkGraph 2 1).IsSpexExtremal (intersectingEvenCycle ![2]) := by
    refine ⟨hfree, fun G' _ _ ↦ ?_⟩
    rw [adjSpectralRadius_fnkGraph_two_one]
    have htop : (⊤ : SimpleGraph (Fin 1 ⊕ Fin (2 - 1))).adjSpectralRadius = 1 := by
      rw [adjSpectralRadius_top]
      norm_num
    exact (adjSpectralRadius_mono (le_top : G' ≤ ⊤)).trans_eq htop
  have hlt : (fnkGraph 2 1).adjSpectralRadius < Real.sqrt ((1 : ℝ) * (2 : ℝ)) := by
    rw [adjSpectralRadius_fnkGraph_two_one, one_mul, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hrad : spexRadius 2 (intersectingEvenCycle ![2]) = 1 := by
    have h := (isSpexExtremal_iff_adjSpectralRadius_eq_spexRadius
      (fnkGraph 2 1) (intersectingEvenCycle ![2])).mp hspex
    have hcard : Fintype.card (Fin 1 ⊕ Fin (2 - 1)) = 2 := by simp
    rw [hcard, adjSpectralRadius_fnkGraph_two_one] at h
    exact h.2.symm
  exact ⟨hfree, hspex, hlt, hrad⟩

/-- Boundary order-`n ≥ 2` guard note for the strict degree-square inequality: on `V = Fin 1` with
`G = ⊥`, `G` is `C_4`-free and both sides of the degree-square bound vanish, showing that strict
inequality `<` requires `2 ≤ Fintype.card V`. -/
theorem degree_sq_sum_counterexample_fin_one :
    let k : Fin 1 → ℕ := ![2]
    let G : SimpleGraph (Fin 1) := ⊥
    (∀ i, 2 ≤ k i) ∧ (intersectingEvenCycle k).Free G ∧ (cycleGraph 4).Free G ∧
      ∑ u : Fin 1, (G.degree u) ^ 2 = 0 ∧
      (4 * kappaVal k + 1) * (Fintype.card (Fin 1) - 1) * Fintype.card (Fin 1) = 0 ∧
      ¬ (∑ u : Fin 1, (G.degree u) ^ 2 <
        (4 * kappaVal k + 1) * (Fintype.card (Fin 1) - 1) * Fintype.card (Fin 1)) := by
  intro k G
  have hk : ∀ i : Fin 1, 2 ≤ k i := fun i ↦ by fin_cases i; decide
  have hfree1 : (intersectingEvenCycle k).Free G := free_bot fun hbot ↦ by
    have hadj : (intersectingEvenCycle k).Adj none (some ⟨0, ⟨0, by simp [k]⟩⟩) := by decide
    rw [hbot] at hadj
    exact hadj
  have hfree2 : (cycleGraph 4).Free G := free_bot fun hbot ↦ by
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  have hsum : ∑ u : Fin 1, (G.degree u) ^ 2 = 0 := by simp [G]
  have hrhs : (4 * kappaVal k + 1) * (Fintype.card (Fin 1) - 1) * Fintype.card (Fin 1) = 0 := by
    simp
  refine ⟨hk, hfree1, hfree2, hsum, hrhs, ?_⟩
  rw [hsum, hrhs]
  exact Nat.lt_irrefl 0

/-- Boundary guard note: strict `<` in the degree-square bound does not hold without
`2 ≤ Fintype.card V`. -/
theorem not_degree_sq_sum_lt_without_two_le_card :
    ¬ (∀ (t : ℕ) (_ht : 1 ≤ t) (k : Fin t → ℕ) (_hk : ∀ i, 2 ≤ k i)
        (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (intersectingEvenCycle k).Free G →
        ∑ u : V, (G.degree u) ^ 2 <
          (4 * kappaVal k + t) * (Fintype.card V - 1) * Fintype.card V) := by
  intro hall
  obtain ⟨hk, hfree, _, _, _, hnot⟩ := degree_sq_sum_counterexample_fin_one
  exact hnot (hall 1 le_rfl ![2] hk (Fin 1) ⊥ hfree)

end SpectralAndDegreeSquareNotes

/-! ### 5. Cycle–Path and Connected-Subgraph Counterexamples -/

section CyclePathAndSmallSubgraphErrata

/-- Without the quantifier `∀ j, p j = 2` on the path parameters, at `t₁ = 0, t₂ = 1, p = ![3]`
(`H = P_6`), `snkGraph n 2` is `H`-free for every `n : ℕ`. -/
theorem free_intersectingEvenCyclePath_zero_three_snkGraph_two (n : ℕ) :
    (intersectingEvenCyclePath Fin.elim0 ![3]).Free (snkGraph n 2) := by
  rintro ⟨f⟩
  let V := Option (Σ i : Fin 0 ⊕ Fin 1, Fin (2 * Sum.elim Fin.elim0 ![3] i - 1))
  let v₀ : V := none
  let v₁ : V := some ⟨.inr 0, ⟨0, by simp⟩⟩
  let v₂ : V := some ⟨.inr 0, ⟨1, by simp⟩⟩
  let v₃ : V := some ⟨.inr 0, ⟨2, by simp⟩⟩
  let v₄ : V := some ⟨.inr 0, ⟨3, by simp⟩⟩
  let v₅ : V := some ⟨.inr 0, ⟨4, by simp⟩⟩
  have hpick : ∀ {x y : V}, (snkGraph n 2).Adj (f x) (f y) →
      ∃ z, (z = x ∨ z = y) ∧ ∃ a : Fin 2, f z = .inl a := by
    intro x y hxy
    rcases hx : f x with a | b
    · exact ⟨x, Or.inl rfl, a, hx⟩
    · rcases hy : f y with a' | b'
      · exact ⟨y, Or.inr rfl, a', hy⟩
      · simp [hx, hy] at hxy
  obtain ⟨z₀, hz₀, a₀, ha₀⟩ := hpick (f.toHom.map_adj (by decide :
    (intersectingEvenCyclePath Fin.elim0 ![3]).Adj v₀ v₁))
  obtain ⟨z₁, hz₁, a₁, ha₁⟩ := hpick (f.toHom.map_adj (by decide :
    (intersectingEvenCyclePath Fin.elim0 ![3]).Adj v₂ v₃))
  obtain ⟨z₂, hz₂, a₂, ha₂⟩ := hpick (f.toHom.map_adj (by decide :
    (intersectingEvenCyclePath Fin.elim0 ![3]).Adj v₄ v₅))
  have hz01 : z₀ ≠ z₁ := by
    rintro rfl; rcases hz₀ with h | h <;> rcases hz₁ with h' | h' <;>
      exact absurd (h.symm.trans h') (by decide)
  have hz02 : z₀ ≠ z₂ := by
    rintro rfl; rcases hz₀ with h | h <;> rcases hz₂ with h' | h' <;>
      exact absurd (h.symm.trans h') (by decide)
  have hz12 : z₁ ≠ z₂ := by
    rintro rfl; rcases hz₁ with h | h <;> rcases hz₂ with h' | h' <;>
      exact absurd (h.symm.trans h') (by decide)
  have ha01 : a₀ ≠ a₁ := fun h ↦ hz01 (f.injective (ha₀.trans (h ▸ ha₁.symm)))
  have ha02 : a₀ ≠ a₂ := fun h ↦ hz02 (f.injective (ha₀.trans (h ▸ ha₂.symm)))
  have ha12 : a₁ ≠ a₂ := fun h ↦ hz12 (f.injective (ha₁.trans (h ▸ ha₂.symm)))
  omega

/-- `snkGraph n 2` and `fnkGraph n 1` are non-isomorphic for all `4 ≤ n`. -/
theorem not_iso_snkGraph_two_fnkGraph_one {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (snkGraph n 2 ≃g fnkGraph n 1) := by
  rintro ⟨e⟩
  have hcard := e.card_edgeFinset_eq
  rw [card_edgeFinset_snkGraph, card_edgeFinset_fnkGraph] at hcard
  have hc2 : Nat.choose 2 2 = 1 := by decide
  have hc1 : Nat.choose 1 2 = 0 := by decide
  rw [hc2, hc1] at hcard
  omega

/-- Exact spectral radius `(snkGraph n 2).adjSpectralRadius = (1 + √(8n - 15)) / 2` for `2 ≤ n`.
-/
theorem adjSpectralRadius_snkGraph_two {n : ℕ} (hn : 2 ≤ n) :
    (snkGraph n 2).adjSpectralRadius = (1 + Real.sqrt (8 * (n : ℝ) - 15)) / 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hrad_ge : 1 ≤ 8 * (n : ℝ) - 15 := by linarith
  have hsqrt_ge : 1 ≤ Real.sqrt (8 * (n : ℝ) - 15) := Real.one_le_sqrt.mpr hrad_ge
  let r : ℝ := (1 + Real.sqrt (8 * (n : ℝ) - 15)) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_sq : r ^ 2 = r + 2 * ((n : ℝ) - 2) := by
    have hsq : Real.sqrt (8 * (n : ℝ) - 15) ^ 2 = 8 * (n : ℝ) - 15 :=
      Real.sq_sqrt (by linarith)
    dsimp [r]; nlinarith
  let u : Fin 2 ⊕ Fin (n - 2) → ℝ := Sum.elim (fun _ ↦ r) (fun _ ↦ 2)
  have hu_nn : ∀ v, 0 ≤ u v := fun v ↦ by cases v <;> simp [u, hr_pos.le]
  have hu_ne : u ≠ 0 := fun h0 ↦ by have := congrFun h0 (.inl 0); simp [u] at this; linarith
  have heig : (snkGraph n 2).adjMatrix ℝ *ᵥ u = r • u := by
    ext v; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    cases v with
    | inl a =>
      have hnb : (snkGraph n 2).neighborFinset (.inl a) =
          ((Finset.univ.filter (· ≠ a)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
            ((Finset.univ : Finset (Fin (n - 2))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        ext x; cases x <;> simp [mem_neighborFinset, eq_comm]
      rw [hnb, Finset.sum_union (Finset.disjoint_left.mpr (by simp))]
      have hfilt : (Finset.univ.filter (· ≠ a) : Finset (Fin 2)).card = 1 := by
        fin_cases a <;> decide
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_const,
        hfilt, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, u, Sum.elim_inl,
        Sum.elim_inr]
      rw [Nat.cast_sub hn]
      push_cast
      nlinarith
    | inr b =>
      have hnb : (snkGraph n 2).neighborFinset (.inr b) =
          (Finset.univ : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x; cases x <;> simp [mem_neighborFinset]
      rw [hnb]; simp [u, Finset.sum_const, Finset.card_univ, mul_comm]
  exact ((connected_snkGraph (by omega : 1 ≤ 2)).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hu_nn hu_ne heig).symm

/-- Upper bound `(fnkGraph n 1).adjSpectralRadius ≤ (1 + √(4n - 3)) / 2` for `2 ≤ n`. -/
theorem adjSpectralRadius_fnkGraph_one_le {n : ℕ} (hn : 2 ≤ n) :
    (fnkGraph n 1).adjSpectralRadius ≤ (1 + Real.sqrt (4 * (n : ℝ) - 3)) / 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hsqrt_gt : 1 < Real.sqrt (4 * (n : ℝ) - 3) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  let μ : ℝ := (1 + Real.sqrt (4 * (n : ℝ) - 3)) / 2
  have hμ_gt : 1 < μ := by dsimp [μ]; linarith
  have hμ_sq : μ * (μ - 1) = (n : ℝ) - 1 := by
    have hsq : Real.sqrt (4 * (n : ℝ) - 3) ^ 2 = 4 * (n : ℝ) - 3 :=
      Real.sq_sqrt (by linarith)
    dsimp [μ]; nlinarith
  let w : Fin 1 ⊕ Fin (n - 1) → ℝ := Sum.elim (fun _ ↦ μ - 1) (fun _ ↦ 1)
  have hw_pos : ∀ v, 0 < w v := fun v ↦ by cases v <;> simp [w]; linarith
  have hAw : ∀ v, ((fnkGraph n 1).adjMatrix ℝ *ᵥ w) v ≤ μ * w v := fun v ↦ by
    rw [adjMatrix_mulVec_apply]
    cases v with
    | inl a =>
      have hnb : (fnkGraph n 1).neighborFinset (.inl a) =
          (Finset.univ : Finset (Fin (n - 1))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x with
        | inl a' => simp [mem_neighborFinset, Fin.eq_zero a, Fin.eq_zero a']
        | inr b => simp [mem_neighborFinset]
      rw [hnb, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, w, Sum.elim_inr, Sum.elim_inl, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hμ_sq]
    | inr b =>
      have hnb : (fnkGraph n 1).neighborFinset (.inr b) =
          insert (.inl 0) (((maxMatchingGraph (n - 1)).neighborFinset b).map
            ⟨Sum.inr, Sum.inr_injective⟩) := by
        ext x; cases x with
        | inl a => simp [mem_neighborFinset, Fin.eq_zero a]
        | inr b' => simp [mem_neighborFinset]
      rw [hnb, Finset.sum_insert (by simp), Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
      have hdeg : ((maxMatchingGraph (n - 1)).degree b : ℝ) ≤ 1 := by
        exact_mod_cast degree_maxMatchingGraph_le_one (n - 1) b
      linarith
  obtain ⟨x, hx_nn, hx1, hx_eig⟩ :=
    (fnkGraph n 1).exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0] at hx1; simp at hx1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
  have hxw_pos : 0 < x ⬝ᵥ w := Finset.sum_pos'
    (fun v _ ↦ mul_nonneg (hx_nn v) (hw_pos v).le)
    ⟨v₀, Finset.mem_univ v₀, mul_pos ((hx_nn v₀).lt_of_ne' hv₀) (hw_pos v₀)⟩
  have hdot_le : (fnkGraph n 1).adjSpectralRadius * (x ⬝ᵥ w) ≤ μ * (x ⬝ᵥ w) := calc
    (fnkGraph n 1).adjSpectralRadius * (x ⬝ᵥ w)
        = ((fnkGraph n 1).adjSpectralRadius • x) ⬝ᵥ w := by rw [smul_dotProduct, smul_eq_mul]
    _ = ((fnkGraph n 1).adjMatrix ℝ *ᵥ x) ⬝ᵥ w := by rw [hx_eig]
    _ = x ⬝ᵥ ((fnkGraph n 1).adjMatrix ℝ *ᵥ w) := by
        rw [← (fnkGraph n 1).isSymm_adjMatrix.dotProduct_mulVec_comm, dotProduct_comm]
    _ ≤ x ⬝ᵥ (μ • w) := Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hAw v) (hx_nn v)
    _ = μ * (x ⬝ᵥ w) := by rw [dotProduct_smul, smul_eq_mul]
  exact le_of_mul_le_mul_right hdot_le hxw_pos

/-- Without bounding the path parameters `p j = 2`, for every `n ≥ 10`, `G = snkGraph n 2`
satisfies `¬ Nonempty (G ≃g fnkGraph n 1)`,
`(fnkGraph n 1).adjSpectralRadius ≤ G.adjSpectralRadius`, and
`(intersectingEvenCyclePath Fin.elim0 ![3]).Free G`. -/
theorem disproof_theorem_iec_path_4_vert_without_pj_bound {n : ℕ} (hn : 10 ≤ n) :
    ¬ Nonempty (snkGraph n 2 ≃g fnkGraph n 1) ∧
      (fnkGraph n 1).adjSpectralRadius ≤ (snkGraph n 2).adjSpectralRadius ∧
      (intersectingEvenCyclePath Fin.elim0 ![3]).Free (snkGraph n 2) := by
  have hn2 : 2 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  refine ⟨not_iso_snkGraph_two_fnkGraph_one hn4, ?_,
    free_intersectingEvenCyclePath_zero_three_snkGraph_two n⟩
  refine (adjSpectralRadius_fnkGraph_one_le hn2).trans ?_
  rw [adjSpectralRadius_snkGraph_two hn2]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn4
  have hsq : Real.sqrt (4 * (n : ℝ) - 3) ≤ Real.sqrt (8 * (n : ℝ) - 15) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- At `t₁ = 0, t₂ = 2, k = Fin.elim0, p = ![2, 2]` (`H = P_7`), `H ⊑ fnkGraph n 2` for every
`7 ≤ n`. -/
theorem intersectingEvenCyclePath_zero_two_two_isContained_fnkGraph_two {n : ℕ} (hn : 7 ≤ n) :
    intersectingEvenCyclePath Fin.elim0 ![2, 2] ⊑ fnkGraph n 2 := by
  let f : Option (Σ i : Fin 0 ⊕ Fin 2, Fin (2 * Sum.elim Fin.elim0 ![2, 2] i - 1)) →
      Fin 2 ⊕ Fin (n - 2) := fun u ↦
    match u with
    | none => .inr ⟨2, by omega⟩
    | some ⟨.inl i, _⟩ => Fin.elim0 i
    | some ⟨.inr i, j⟩ =>
      if i.1 = 0 then
        if j.1 = 0 then .inl 0 else if j.1 = 1 then .inr ⟨0, by omega⟩ else .inr ⟨1, by omega⟩
      else
        if j.1 = 0 then .inr ⟨3, by omega⟩ else if j.1 = 1 then .inl 1 else .inr ⟨4, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases a with _ | ⟨i₁ | i₁, j₁⟩
    · rcases b with _ | ⟨i₂ | i₂, j₂⟩
      · rfl
      · exact Fin.elim0 i₂
      · fin_cases i₂ <;> fin_cases j₂ <;> simp [f] at hab
    · exact Fin.elim0 i₁
    · rcases b with _ | ⟨i₂ | i₂, j₂⟩
      · fin_cases i₁ <;> fin_cases j₁ <;> simp [f] at hab
      · exact Fin.elim0 i₂
      · fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [f] at hab ⊢
  refine ⟨⟨f, fun {u v} huv ↦ ?_⟩, hf_inj⟩
  rcases u with _ | ⟨i₁ | i₁, j₁⟩
  · rcases v with _ | ⟨i₂ | i₂, j₂⟩
    · exact absurd huv not_intersectingEvenCyclePath_adj_none_none
    · exact Fin.elim0 i₂
    · have huv' := intersectingEvenCyclePath_adj_none_some_inr.mp huv
      fin_cases i₂ <;> fin_cases j₂ <;> simp [f] at huv' ⊢
  · exact Fin.elim0 i₁
  · rcases v with _ | ⟨i₂ | i₂, j₂⟩
    · have huv' := intersectingEvenCyclePath_adj_some_inr_none.mp huv
      fin_cases i₁ <;> fin_cases j₁ <;> simp [f] at huv' ⊢
    · exact Fin.elim0 i₂
    · have huv' := intersectingEvenCyclePath_adj_some_some.mp huv
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp [f] at huv' ⊢

/-- For `7 ≤ n`, `fnkGraph n 2` is not `(intersectingEvenCyclePath Fin.elim0 ![2, 2])`-free. -/
theorem not_free_intersectingEvenCyclePath_zero_two_two_fnkGraph_two {n : ℕ} (hn : 7 ≤ n) :
    ¬ (intersectingEvenCyclePath Fin.elim0 ![2, 2]).Free (fnkGraph n 2) :=
  fun hfree ↦ hfree (intersectingEvenCyclePath_zero_two_two_isContained_fnkGraph_two hn)

/-- When `t₁ = 0`, for every `7 ≤ n`, `fnkGraph n 2` is not spectrally extremal for
`intersectingEvenCyclePath Fin.elim0 ![2, 2]`. -/
theorem not_isSpexExtremal_fnkGraph_two_iec_path_zero_two_two {n : ℕ} (hn : 7 ≤ n) :
    ¬ (fnkGraph n 2).IsSpexExtremal (intersectingEvenCyclePath Fin.elim0 ![2, 2]) :=
  fun hspex ↦ not_free_intersectingEvenCyclePath_zero_two_two_fnkGraph_two hn hspex.free

/-- `intersectingEvenCyclePath Fin.elim0 ![2, 2]` embeds into `intersectingEvenCycle ![2, 2]`. -/
theorem iecPath_zero_two_two_isContained_iec_four_four :
    intersectingEvenCyclePath Fin.elim0 ![2, 2] ⊑ intersectingEvenCycle ![2, 2] := by
  have h := intersectingEvenCyclePath_isContained_intersectingEvenCycle Fin.elim0 ![2, 2]
  have heq : Sum.elim Fin.elim0 ![2, 2] ∘ finSumFinEquiv.symm = ![2, 2] := by
    funext i; fin_cases i <;> rfl
  rwa [heq] at h

/-- `intersectingEvenCyclePath Fin.elim0 ![2, 2]` (`P_7`) is connected. -/
theorem connected_iecPath_zero_two_two :
    (intersectingEvenCyclePath Fin.elim0 ![2, 2]).Connected := by
  let H := intersectingEvenCyclePath Fin.elim0 ![2, 2]
  have hreach : ∀ u, H.Reachable u none := fun u ↦ by
    rcases u with _ | ⟨i | i, j⟩
    · exact Reachable.refl none
    · exact Fin.elim0 i
    · fin_cases i <;> fin_cases j
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : H.Adj (some ⟨.inr 0, ⟨1, by decide⟩⟩)
          (some ⟨.inr 0, ⟨0, by decide⟩⟩))).trans (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : H.Adj (some ⟨.inr 0, ⟨2, by decide⟩⟩)
          (some ⟨.inr 0, ⟨1, by decide⟩⟩))).trans
          ((Adj.reachable (by decide : H.Adj (some ⟨.inr 0, ⟨1, by decide⟩⟩)
            (some ⟨.inr 0, ⟨0, by decide⟩⟩))).trans (Adj.reachable (by decide)))
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : H.Adj (some ⟨.inr 1, ⟨1, by decide⟩⟩)
          (some ⟨.inr 1, ⟨0, by decide⟩⟩))).trans (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : H.Adj (some ⟨.inr 1, ⟨2, by decide⟩⟩)
          (some ⟨.inr 1, ⟨1, by decide⟩⟩))).trans
          ((Adj.reachable (by decide : H.Adj (some ⟨.inr 1, ⟨1, by decide⟩⟩)
            (some ⟨.inr 1, ⟨0, by decide⟩⟩))).trans (Adj.reachable (by decide)))
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

/-- `intersectingEvenCyclePath Fin.elim0 ![2, 2]` (`P_7`) has a unique covering bipartition up to
swapping sides, whose smaller color class has size `3 = kappaVal ![2, 2] + 1` (and larger `4`). -/
theorem isBipartiteWith_iecPath_zero_two_two :
    let H := intersectingEvenCyclePath Fin.elim0 ![2, 2]
    let V := Option (Σ i : Fin 0 ⊕ Fin 2, Fin (2 * Sum.elim Fin.elim0 ![2, 2] i - 1))
    let A : Finset V := {none, some ⟨.inr 0, ⟨1, by decide⟩⟩, some ⟨.inr 1, ⟨1, by decide⟩⟩}
    let B : Finset V := {some ⟨.inr 0, ⟨0, by decide⟩⟩, some ⟨.inr 0, ⟨2, by decide⟩⟩,
      some ⟨.inr 1, ⟨0, by decide⟩⟩, some ⟨.inr 1, ⟨2, by decide⟩⟩}
    H.IsBipartiteWith (A : Set V) (B : Set V) ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
      #A = kappaVal ![2, 2] + 1 ∧ #B = 4 ∧
      ∀ X Y : Finset V, H.IsBipartiteWith (X : Set V) (Y : Set V) →
        (X : Set V) ∪ (Y : Set V) = Set.univ → min #X #Y = kappaVal ![2, 2] + 1 := by
  intro H V A B
  have hBip : H.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr (by decide), fun u v huv ↦ ?_⟩
    rcases u with _ | ⟨i₁ | i₁, j₁⟩
    · rcases v with _ | ⟨i₂ | i₂, j₂⟩
      · exact absurd huv not_intersectingEvenCyclePath_adj_none_none
      · exact Fin.elim0 i₂
      · have huv' := intersectingEvenCyclePath_adj_none_some_inr.mp huv
        fin_cases i₂ <;> fin_cases j₂ <;> simp [A, B] at huv' ⊢
    · exact Fin.elim0 i₁
    · rcases v with _ | ⟨i₂ | i₂, j₂⟩
      · have huv' := intersectingEvenCyclePath_adj_some_inr_none.mp huv
        fin_cases i₁ <;> fin_cases j₁ <;> simp [A, B] at huv' ⊢
      · exact Fin.elim0 i₂
      · have huv' := intersectingEvenCyclePath_adj_some_some.mp huv
        fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
          simp [A, B] at huv' ⊢
  have hcov : (A : Set V) ∪ (B : Set V) = Set.univ := by
    ext x; rcases x with _ | ⟨i | i, j⟩
    · simp [A]
    · exact Fin.elim0 i
    · fin_cases i <;> fin_cases j <;> simp [A, B]
  have hκ : kappaVal ![2, 2] = 2 := by rw [kappaVal_def, Fin.sum_univ_two]; simp
  have hAcard : #A = 3 := by decide
  have hBcard : #B = 4 := by decide
  refine ⟨hBip, hcov, by omega, hBcard, fun X Y hXY hXYcov ↦ ?_⟩
  have hAB_iff : ∀ {X₀ Y₀ : Finset V}, H.IsBipartiteWith (X₀ : Set V) (Y₀ : Set V) →
      none ∈ X₀ → A ⊆ X₀ ∧ B ⊆ Y₀ := fun {X₀ Y₀} hXY₀ hnone ↦ by
    have h00 : some ⟨.inr 0, ⟨0, by decide⟩⟩ ∈ Y₀ :=
      hXY₀.mem_of_mem_adj hnone (by decide : H.Adj none (some ⟨.inr 0, ⟨0, by decide⟩⟩))
    have h10 : some ⟨.inr 1, ⟨0, by decide⟩⟩ ∈ Y₀ :=
      hXY₀.mem_of_mem_adj hnone (by decide : H.Adj none (some ⟨.inr 1, ⟨0, by decide⟩⟩))
    have h01 : some ⟨.inr 0, ⟨1, by decide⟩⟩ ∈ X₀ := hXY₀.mem_of_mem_adj' h00
      (by decide : H.Adj (some ⟨.inr 0, ⟨1, by decide⟩⟩) (some ⟨.inr 0, ⟨0, by decide⟩⟩))
    have h11 : some ⟨.inr 1, ⟨1, by decide⟩⟩ ∈ X₀ := hXY₀.mem_of_mem_adj' h10
      (by decide : H.Adj (some ⟨.inr 1, ⟨1, by decide⟩⟩) (some ⟨.inr 1, ⟨0, by decide⟩⟩))
    have h02 : some ⟨.inr 0, ⟨2, by decide⟩⟩ ∈ Y₀ := hXY₀.mem_of_mem_adj h01
      (by decide : H.Adj (some ⟨.inr 0, ⟨1, by decide⟩⟩) (some ⟨.inr 0, ⟨2, by decide⟩⟩))
    have h12 : some ⟨.inr 1, ⟨2, by decide⟩⟩ ∈ Y₀ := hXY₀.mem_of_mem_adj h11
      (by decide : H.Adj (some ⟨.inr 1, ⟨1, by decide⟩⟩) (some ⟨.inr 1, ⟨2, by decide⟩⟩))
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hsum : #X + #Y = 7 := by
    have hu : X ∪ Y = Finset.univ := by
      ext w; have := hXYcov.symm ▸ Set.mem_univ w; simpa using this
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hXY.disjoint), hu,
      Finset.card_univ]
    decide
  have hnone_mem : (none : V) ∈ (X : Set V) ∪ (Y : Set V) := hXYcov.symm ▸ Set.mem_univ none
  rcases (by simpa using hnone_mem : none ∈ X ∨ none ∈ Y) with hnX | hnY
  · obtain ⟨hAX, hBY⟩ := hAB_iff hXY hnX
    have := hAcard ▸ Finset.card_le_card hAX; have := hBcard ▸ Finset.card_le_card hBY; omega
  · obtain ⟨hAY, hBX⟩ := hAB_iff hXY.symm hnY
    have := hAcard ▸ Finset.card_le_card hAY; have := hBcard ▸ Finset.card_le_card hBX; omega

/-- `snkPlusGraph n 2` is `(intersectingEvenCyclePath Fin.elim0 ![2, 2])`-free for every `n : ℕ`,
showing that `H ⊑ F_{n,t}` for a connected bipartite subgraph `H ⊑ C_{4,…,4}` does not imply
`H ⊑ S_{n,t}^+`. -/
theorem free_iecPath_zero_two_two_snkPlusGraph_two (n : ℕ) :
    (intersectingEvenCyclePath Fin.elim0 ![2, 2]).Free (snkPlusGraph n 2) := by
  classical
  let H := intersectingEvenCyclePath Fin.elim0 ![2, 2]
  rintro ⟨φ⟩
  let S_L : Finset _ := Finset.univ.filter fun x ↦ (φ x).isLeft
  have hSL_le : #S_L ≤ 2 := by
    let g : _ → Fin 2 := fun x ↦ match φ x with | .inl a => a | .inr _ => 0
    have hg_inj : Set.InjOn g (S_L : Set _) := fun x hx y hy hxy ↦ by
      rcases hfx : φ x with ax | bx
      · rcases hfy : φ y with ay | by'
        · exact φ.injective (hfx.trans ((by simpa [g, hfx, hfy] using hxy : ax = ay) ▸ hfy.symm))
        · exfalso; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2; simp [hfy] at this
      · exfalso; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2; simp [hfx] at this
    calc #S_L ≤ #(Finset.univ : Finset (Fin 2)) :=
          Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hg_inj
      _ = 2 := by simp
  let E_L := H.edgeFinset.filter fun e ↦ ∃ x ∈ S_L, x ∈ e
  let E_R := H.edgeFinset \ E_L
  have hsplit : #E_R + #E_L = #H.edgeFinset :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hH_edges : #H.edgeFinset = 6 := by decide
  have hH_deg : ∀ x, H.degree x ≤ 2 := fun x ↦ by
    rcases x with _ | ⟨i | i, j⟩
    · decide
    · exact Fin.elim0 i
    · fin_cases i <;> fin_cases j <;> decide
  have hEL_le : #E_L ≤ 4 := by
    have hsub : E_L ⊆ S_L.biUnion fun x ↦ H.incidenceFinset x := fun e he ↦ by
      obtain ⟨heE, x, hxS, hxe⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨x, hxS, H.mem_incidenceFinset.mpr
        ⟨H.mem_edgeFinset.mp heE, hxe⟩⟩
    calc #E_L ≤ #(S_L.biUnion fun x ↦ H.incidenceFinset x) := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ S_L, #(H.incidenceFinset x) := Finset.card_biUnion_le
      _ = ∑ x ∈ S_L, H.degree x :=
          Finset.sum_congr rfl fun x _ ↦ H.card_incidenceFinset_eq_degree x
      _ ≤ ∑ _x ∈ S_L, 2 := Finset.sum_le_sum fun x _ ↦ hH_deg x
      _ = 2 * #S_L := by simp [mul_comm]
      _ ≤ 4 := by omega
  have hER_le : #E_R ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    obtain ⟨he₁E, h1R⟩ := Finset.mem_sdiff.mp he₁
    obtain ⟨he₂E, h2R⟩ := Finset.mem_sdiff.mp he₂
    have hmap : ∀ {e}, e ∈ H.edgeFinset → e ∉ E_L → ∃ (_ : 2 ≤ n - 2),
        e.map φ = s((.inr ⟨0, by omega⟩ : Fin 2 ⊕ Fin (n - 2)), .inr ⟨1, by omega⟩) := by
      intro e heE hnR
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := H.mem_edgeFinset.mp heE
        have hadj : (snkPlusGraph n 2).Adj (φ u) (φ v) := φ.toHom.map_adj huv
        have huR : ¬ (φ u).isLeft := fun hL ↦ hnR (Finset.mem_filter.mpr ⟨heE, u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩, Sym2.mem_iff.mpr (Or.inl rfl)⟩)
        have hvR : ¬ (φ v).isLeft := fun hL ↦ hnR (Finset.mem_filter.mpr ⟨heE, v,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩, Sym2.mem_iff.mpr (Or.inr rfl)⟩)
        rcases hfu : φ u with a | bu; · simp [hfu] at huR
        rcases hfv : φ v with a | bv; · simp [hfv] at hvR
        rw [hfu, hfv, snkPlusGraph_adj_inr_inr] at hadj
        rcases hadj with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · refine ⟨by omega, ?_⟩
          change s(φ u, φ v) = _
          simp [Fin.ext_iff, hfu, hfv, h0, h1]
        · refine ⟨by omega, ?_⟩
          change s(φ u, φ v) = _
          simp [Fin.ext_iff, hfu, hfv, h0, h1]
    obtain ⟨_, hm₁⟩ := hmap he₁E h1R
    obtain ⟨_, hm₂⟩ := hmap he₂E h2R
    exact Sym2.map.injective φ.injective (hm₁.trans hm₂.symm)
  omega

/-- For all `4 ≤ n`, `(snkGraph n 2).adjSpectralRadius < (snkPlusGraph n 2).adjSpectralRadius`. -/
theorem adjSpectralRadius_snkGraph_two_lt_snkPlusGraph_two {n : ℕ} (hn : 4 ≤ n) :
    (snkGraph n 2).adjSpectralRadius < (snkPlusGraph n 2).adjSpectralRadius := by
  have hlt : snkGraph n 2 < snkPlusGraph n 2 := by
    refine lt_of_le_of_ne (snkGraph_le_snkPlusGraph n 2) fun heq ↦ ?_
    have hadj : (snkPlusGraph n 2).Adj (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩) := by
      rw [snkPlusGraph_adj_inr_inr]
      exact Or.inl ⟨rfl, rfl⟩
    rw [← heq] at hadj
    exact not_snkGraph_adj_inr_inr hadj
  exact (connected_snkGraph (by omega : 1 ≤ 2)).adjSpectralRadius_lt_of_lt_left hlt

/-- For every `4 ≤ n`, `snkGraph n 2` is not spectrally extremal for
`intersectingEvenCyclePath Fin.elim0 ![2, 2]`. -/
theorem not_isSpexExtremal_snkGraph_two_iecPath_zero_two_two {n : ℕ} (hn : 4 ≤ n) :
    ¬ (snkGraph n 2).IsSpexExtremal (intersectingEvenCyclePath Fin.elim0 ![2, 2]) := by
  intro hspex
  have hle := hspex.adjSpectralRadius_le (free_iecPath_zero_two_two_snkPlusGraph_two n)
  exact (adjSpectralRadius_snkGraph_two_lt_snkPlusGraph_two hn).not_ge hle

/-- Combined counterexample for `H = intersectingEvenCyclePath Fin.elim0 ![2, 2]` (`P_7`): `H` is
a connected subgraph of `C_{4,4}` whose smallest color class has size `3 = kappaVal ![2, 2] + 1`,
and for every `7 ≤ n`, `H ⊑ fnkGraph n 2`, yet `H.Free (snkPlusGraph n 2)` and
`¬ (snkGraph n 2).IsSpexExtremal H`. -/
theorem disproof_remark_three_and_small_subgraph {n : ℕ} (hn : 7 ≤ n) :
    let H := intersectingEvenCyclePath Fin.elim0 ![2, 2]
    let V := Option (Σ i : Fin 0 ⊕ Fin 2, Fin (2 * Sum.elim Fin.elim0 ![2, 2] i - 1))
    H ⊑ intersectingEvenCycle ![2, 2] ∧ H.Connected ∧
      (∀ X Y : Finset V, H.IsBipartiteWith (X : Set V) (Y : Set V) →
        (X : Set V) ∪ (Y : Set V) = Set.univ → min #X #Y = kappaVal ![2, 2] + 1) ∧
      H ⊑ fnkGraph n 2 ∧ H.Free (snkPlusGraph n 2) ∧
      (snkGraph n 2).adjSpectralRadius < (snkPlusGraph n 2).adjSpectralRadius ∧
      ¬ (snkGraph n 2).IsSpexExtremal H :=
  ⟨iecPath_zero_two_two_isContained_iec_four_four,
    connected_iecPath_zero_two_two,
    isBipartiteWith_iecPath_zero_two_two.2.2.2.2,
    intersectingEvenCyclePath_zero_two_two_isContained_fnkGraph_two hn,
    free_iecPath_zero_two_two_snkPlusGraph_two n,
    adjSpectralRadius_snkGraph_two_lt_snkPlusGraph_two (by omega),
    not_isSpexExtremal_snkGraph_two_iecPath_zero_two_two (by omega)⟩

end CyclePathAndSmallSubgraphErrata

end Papers.arxiv_2303_15635
