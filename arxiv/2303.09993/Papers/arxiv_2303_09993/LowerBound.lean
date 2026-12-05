module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Julien Portier, "Bounds for the
   competition-independence game on trees", arXiv:2303.09993, https://arxiv.org/abs/2303.09993,
   DOI: https://doi.org/10.1016/j.disc.2023.113827. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09993.LocalMoves
public import Papers.arxiv_2303_09993.PlayTrace
public import Papers.arxiv_2303_09993.UpperBound
public import PaperLib.Combinatorics.Domination.GoddardHenning
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forest and Tree Lower Bounds for Competition-Independence (`arXiv:2303.09993`)

Completes the lower-bound analysis and concluding extremal constant bounds of Jan Petr and Julien
Portier, *Bounds for the Competition-Independence game on trees* (`arXiv:2303.09993`,
*Discrete Mathematics* 2024), under standard Lean axioms.

## Main declarations (in `namespace Papers.«arxiv-2303.09993»`)

- **Case coverage and one-round greedy bounds**: `appendix_cases_cover`,
  `exists_sweller_move_add_moveScore_le_two_mul_swellerBeta`,
  `roundMoveScore_le_two_mul_swellerBeta_of_isGreedySwellerMove`,
  `CompIndepPlay.roundScore_le_two_mul_swellerBeta`,
  `CompIndepPlay.roundLinearScore_le_two_mul_swellerBeta`,
  `CompIndepPlay.swellerScore_succ_diminisherRounds_le_swellerBeta_of_odd`,
  `CompIndepPlay.swellerLinearScore_succ_diminisherRounds_le_swellerBeta_of_odd`.
- **Isolated-reply sharpness and counterexamples**: `case_xiii_counterexample_pathGraph_four`,
  `case_xiii_sharp_counterexample_forest`.
- **Forest and tree lower bounds**: `CompIndepPlay.numMoves_ge_of_isGreedySwellerPlay`,
  `compIndepSweller_ge_of_isAcyclic`, `compIndepSweller_ge_of_isTree`.
- **Optimal asymptotic constants and conditional Diminisher bound**:
  `optimalTreeSwellerConstant`, `five_thirteenths_le_optimalTreeSwellerConstant`,
  `optimalTreeSwellerConstant_le_five_twelfths`, `optimalTreeSwellerConstant_mem_Icc`,
  `optimalTreeSwellerConstant_eq_sInf_univ`, `optimalForestSwellerConstant`,
  `five_thirteenths_le_optimalForestSwellerConstant`,
  `optimalForestSwellerConstant_le_optimalTreeSwellerConstant`,
  `optimalForestSwellerConstant_mem_Icc`, `compIndep_bounds_of_isTree_of_goddardHenning`,
  `petrPortierTree_three_joint_bounds`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.09993`):
- Section 1, Theorem 1.3 (`\label{linearLB}`, lines 102–104);
- Section 3, Theorem 3.1 (`\label{linearLBForest}`, lines 132–134), Lemma 3.3
  (`\label{StrategyS}`, lines 190–202), and Section 3.3 play-length derivation (lines 287–311);
- Section 4, Question 4.1 (`\label{QuestionOptimalConstant}`, lines 317–323) and Conjecture 4.2
  (lines 327–329);
- Appendix A (`\label{appendix}`, lines 340–431) and Figure 2 (`cases.pdf`, `\label{cases}`).
-/

public section

namespace Papers.arxiv_2303_09993

open SimpleGraph

/-! ### 1. Parameter Partition and One-Round Score Bounds -/

section RoundBounds
variable {V : Type*}

/-- Exhaustive twelve-region partition of all integer parameter pairs `(l, p)` with `1 ≤ l`. -/
theorem appendix_cases_cover {l p : ℕ} (hl : 1 ≤ l) :
    (l + 1 ≤ p ∧ 4 ≤ l) ∨
      (p = l ∧ 5 ≤ l) ∨
      (p + 1 = l ∧ 3 ≤ l) ∨
      (p + 2 ≤ l ∧ 4 ≤ l) ∨
      ((5 : ℤ) * (l : ℤ) - 3 * (p : ℤ) ≤ 4 ∧ 1 ≤ l) ∨
      (l = 2 ∧ p = 0) ∨
      (l = 3 ∧ p = 0) ∨
      (l = 3 ∧ p = 1) ∨
      (l = 2 ∧ p = 1) ∨
      (l = 1 ∧ p = 0) ∨
      (l = 4 ∧ p = 4) ∨
      (l = 3 ∧ p = 3) := by
  omega

private lemma moveScore_le_of_bounds {H : SimpleGraph V} {u : V} {v₀ e₀ : ℕ} {k₀ : ℤ}
    (hv : removedVertices H u = v₀) (he : e₀ ≤ removedEdges H u)
    (hk : k₀ ≤ isolatedIncrement H u) :
    moveScore H u ≤ -(5 : ℝ) / 8 * (k₀ : ℝ) + (v₀ : ℝ) - (3 : ℝ) / 8 * (e₀ : ℝ) := by
  have heR : (e₀ : ℝ) ≤ (removedEdges H u : ℝ) := by exact_mod_cast he
  have hkR : (k₀ : ℝ) ≤ (isolatedIncrement H u : ℝ) := by exact_mod_cast hk
  rw [moveScore_def, hv, swellerAlpha_def, swellerBeta_def]
  linarith

private lemma moveScore_le_of_two_le [Finite V] {H : SimpleGraph V} {u : V} {v₀ e₀ : ℕ}
    (hv : removedVertices H u = v₀) (hv2 : 2 ≤ v₀) (he : e₀ ≤ removedEdges H u) :
    moveScore H u ≤ (v₀ : ℝ) - (3 : ℝ) / 8 * (e₀ : ℝ) := by
  have hk := zero_le_isolatedIncrement_of_two_le_removedVertices (hv ▸ hv2)
  simpa using moveScore_le_of_bounds hv he hk

private lemma key_lemma_nonneg_score_le [Finite V] {G : SimpleGraph V} {wHat : V} {q l : ℕ}
    (h : (removedVertices G wHat = q + 2 ∧ q + l ≤ removedEdges G wHat) ∨
      (removedVertices G wHat = q + 3 ∧ q + l + 2 ≤ removedEdges G wHat)) :
    moveScore G wHat ≤ ((q + 3 : ℕ) : ℝ) - (3 : ℝ) / 8 * ((q + l + 2 : ℕ) : ℝ) := by
  rcases h with ⟨hv, he⟩ | ⟨hv, he⟩
  · have hle := moveScore_le_of_two_le hv (by omega) he
    push_cast at hle ⊢
    linarith
  · exact moveScore_le_of_two_le hv (by omega) he

/-- For every Sweller move `wS` on a finite acyclic graph `G` and every Diminisher reply `wD` in
`G - N_G[wS]`, some candidate move `wHat` in `G` satisfies
`moveScore G wHat + moveScore (G.deleteClosedNeighborhood wS) wD ≤ 2 * swellerBeta`. -/
theorem exists_sweller_move_add_moveScore_le_two_mul_swellerBeta [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) (wS : V) (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    ∃ wHat : V,
      moveScore G wHat + moveScore (G.deleteClosedNeighborhood wS) wD ≤ 2 * swellerBeta := by
  let G₁ := G.deleteClosedNeighborhood wS
  let l := (G₁.neighborSet wD).ncard
  let p := removedEdges G₁ wD - l
  have hv : removedVertices G₁ wD = 1 + l := removedVertices_eq_one_add_ncard_neighborSet G₁ wD
  have hl_le : l ≤ removedEdges G₁ wD := ncard_neighborSet_le_removedEdges G₁ wD
  have he : removedEdges G₁ wD = l + p := by omega
  rcases Nat.eq_zero_or_pos l with hl0 | hl1
  · have hv1 : removedVertices G₁ wD = 1 := by omega
    have hisoD : G₁.IsIsolated wD := (removedVertices_eq_one_iff_isIsolated G₁ wD).mp hv1
    have hmD : moveScore G₁ wD = swellerBeta := moveScore_of_isIsolated hisoD
    obtain ⟨wHat, hwHat⟩ := exists_sweller_move_special_case_six hAcyc wS wD hv hl0
    refine ⟨wHat, ?_⟩
    rcases hwHat with ⟨hvS, heS⟩ | ⟨hvS, hkS⟩
    · have hmS := moveScore_le_of_two_le hvS (by omega) heS
      rw [hmD, swellerBeta_def]
      push_cast at hmS
      linarith
    · have hmS := moveScore_le_of_bounds hvS (Nat.zero_le _) hkS.ge
      rw [hmD, swellerBeta_def]
      push_cast at hmS
      linarith
  · have hmD : moveScore G₁ wD ≤ ((1 + l : ℕ) : ℝ) - (3 : ℝ) / 8 * ((l + p : ℕ) : ℝ) :=
      moveScore_le_of_two_le hv (by omega) he.ge
    rw [two_mul_swellerBeta]
    rcases appendix_cases_cover (p := p) hl1 with
      ⟨hlp, hl4⟩ | ⟨hpl, hl5⟩ | ⟨hpl, hl3⟩ | ⟨hpl, hl4⟩ | ⟨hlin, _⟩ |
      ⟨hl2, hp0⟩ | ⟨hl3, hp0⟩ | ⟨hl3, hp1⟩ | ⟨hl2, hp1⟩ | ⟨hl_one, hp0⟩ | ⟨hl4, hp4⟩ | ⟨hl3, hp3⟩
    · obtain ⟨wHat, q, hq, hbranches⟩ := exists_sweller_move_key_lemma hAcyc wS wD hv he hl1
      have hmS := key_lemma_nonneg_score_le
        (hbranches.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩))
      have hql : (q : ℝ) * (l : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right l hq).trans (Nat.div_mul_le_self p l)
      have hlpR : (l : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlp
      have hl4R : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl4
      refine ⟨wHat, ?_⟩
      push_cast at hmS hmD
      nlinarith
    · obtain ⟨wHat, q, hq, hbranches⟩ := exists_sweller_move_key_lemma hAcyc wS wD hv he hl1
      have hmS := key_lemma_nonneg_score_le
        (hbranches.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩))
      have hq1 : (q : ℝ) ≤ 1 := by
        rw [hpl, Nat.div_self hl1] at hq
        exact_mod_cast hq
      have hplR : (p : ℝ) = (l : ℝ) := by exact_mod_cast hpl
      have hl5R : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl5
      refine ⟨wHat, ?_⟩
      push_cast at hmS hmD
      linarith
    · obtain ⟨wHat, q, hq, hbranches⟩ := exists_sweller_move_key_lemma hAcyc wS wD hv he hl1
      have hmS := key_lemma_nonneg_score_le
        (hbranches.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩))
      have hq0 : q = 0 := by
        rw [Nat.div_eq_of_lt (by omega : p < l)] at hq
        omega
      have hplR : (p : ℝ) + 1 = (l : ℝ) := by exact_mod_cast hpl
      have hl3R : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
      refine ⟨wHat, ?_⟩
      subst hq0
      push_cast at hmS hmD
      linarith
    · obtain ⟨wHat, q, hq, hbranches⟩ := exists_sweller_move_key_lemma hAcyc wS wD hv he hl1
      have hq0 : q = 0 := by
        rw [Nat.div_eq_of_lt (by omega : p < l)] at hq
        omega
      subst hq0
      have hplR : (p : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hpl
      have hl4R : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl4
      refine ⟨wHat, ?_⟩
      rcases hbranches with ⟨hvS, heS, hkS⟩ | ⟨hvS, heS, hkS⟩
      · have hmS := moveScore_le_of_bounds hvS heS hkS
        push_cast at hmS hmD
        linarith
      · have hmS := moveScore_le_of_bounds hvS heS hkS
        push_cast at hmS hmD
        linarith
    · obtain ⟨wHat, hcopy⟩ := exists_sweller_move_copy_move hAcyc wS wD hv he
      have hlinR : 5 * (l : ℝ) - 3 * (p : ℝ) ≤ 4 := by exact_mod_cast hlin
      refine ⟨wHat, ?_⟩
      rcases hcopy with ⟨hvS, heS⟩ | ⟨hvS, heS⟩
      · have hmS := moveScore_le_of_two_le hvS (by omega) heS
        push_cast at hmS hmD
        linarith
      · have hmS := moveScore_le_of_two_le hvS (by omega) heS
        push_cast at hmS hmD
        linarith
    · obtain ⟨wHat, hsp⟩ := exists_sweller_move_special_case_one hAcyc wS wD hv he hl2 hp0
      refine ⟨wHat, ?_⟩
      rw [hl2, hp0] at hmD
      rcases hsp with ⟨hvS, heS, hkS⟩ | ⟨hvS, heS, hkS⟩
      · have hmS := moveScore_le_of_bounds hvS heS hkS
        push_cast at hmS hmD; linarith
      · have hmS := moveScore_le_of_bounds hvS heS hkS
        push_cast at hmS hmD; linarith
    · obtain ⟨wHat, hvS, heS, hkS⟩ :=
        exists_sweller_move_special_case_two hAcyc wS wD hv he hl3 hp0
      refine ⟨wHat, ?_⟩
      rw [hl3, hp0] at hmD
      have hmS := moveScore_le_of_bounds hvS heS hkS
      push_cast at hmS hmD; linarith
    · obtain ⟨wHat, hsp⟩ := exists_sweller_move_special_case_three hAcyc wS wD hv he hl3 hp1
      refine ⟨wHat, ?_⟩
      rw [hl3, hp1] at hmD
      rcases hsp with ⟨hvS, heS, hkS⟩ | ⟨hvS, heS, hkS⟩
      · have hmS := moveScore_le_of_bounds hvS heS hkS
        push_cast at hmS hmD; linarith
      · have hmS := moveScore_le_of_bounds hvS heS hkS
        push_cast at hmS hmD; linarith
    · obtain ⟨wHat, hvS, heS⟩ :=
        exists_sweller_move_special_case_four hAcyc wS wD hv he (Or.inl ⟨hl2, hp1⟩)
      refine ⟨wHat, ?_⟩
      rw [hl2, hp1] at hmD
      have hmS := moveScore_le_of_two_le hvS (by omega) heS
      push_cast at hmS hmD; linarith
    · obtain ⟨wHat, hvS, heS⟩ :=
        exists_sweller_move_special_case_five hAcyc wS wD hv he hl_one hp0
      refine ⟨wHat, ?_⟩
      rw [hl_one, hp0] at hmD
      have hmS := moveScore_le_of_two_le hvS (by omega) heS
      push_cast at hmS hmD; linarith
    · obtain ⟨wHat, hvS, heS⟩ :=
        exists_sweller_move_special_case_four hAcyc wS wD hv he
          (Or.inr ⟨by omega, by omega, by omega⟩)
      refine ⟨wHat, ?_⟩
      rw [hl4, hp4] at hmD
      have hmS := moveScore_le_of_two_le hvS (by omega) heS
      push_cast at hmS hmD; linarith
    · obtain ⟨wHat, hvS, heS⟩ :=
        exists_sweller_move_special_case_four hAcyc wS wD hv he
          (Or.inr ⟨by omega, by omega, by omega⟩)
      refine ⟨wHat, ?_⟩
      rw [hl3, hp3] at hmD
      have hmS := moveScore_le_of_two_le hvS (by omega) heS
      push_cast at hmS hmD; linarith

/-- When Sweller chooses a greedy move `wS` on a finite acyclic graph `G`, every Diminisher reply
`wD` yields combined round score `roundMoveScore G wS wD ≤ 2 * swellerBeta`. -/
theorem roundMoveScore_le_two_mul_swellerBeta_of_isGreedySwellerMove [Finite V]
    {G : SimpleGraph V} (hAcyc : G.IsAcyclic) {wS : V} (hwS : IsGreedySwellerMove G wS)
    (wD : {v : V // v ∉ G.closedNeighborSet wS}) :
    roundMoveScore G wS wD ≤ 2 * swellerBeta := by
  obtain ⟨wHat, hbound⟩ := exists_sweller_move_add_moveScore_le_two_mul_swellerBeta hAcyc wS wD
  have hmin := hwS.moveScore_le wHat
  rw [roundMoveScore_eq_add]
  linarith

/-- Along any greedy Sweller play `P` on a finite forest `F`, every complete two-player round
`1 ≤ i ≤ P.diminisherRounds` satisfies `P.roundScore i ≤ 2 * swellerBeta`. -/
theorem CompIndepPlay.roundScore_le_two_mul_swellerBeta [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {P : CompIndepPlay F} (hP : P.IsGreedySwellerPlay) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.diminisherRounds) :
    P.roundScore i ≤ 2 * swellerBeta := by
  rw [P.roundScore_eq_roundMoveScore hi₁ hi₂]
  exact roundMoveScore_le_two_mul_swellerBeta_of_isGreedySwellerMove
    (P.isAcyclic_forestAfterDiminisher hF (i - 1))
    (hP.isGreedySwellerMove_swellerMove hi₁ (hi₂.trans P.diminisherRounds_le_swellerRounds))
    (P.diminisherMove hi₁ hi₂)

/-- Linear-combination form of the two-player round bound along a greedy Sweller play on a finite
forest: `(1 - β) k_i + v_i - α e_i ≤ 2 β` for `1 ≤ i ≤ P.diminisherRounds`. -/
theorem CompIndepPlay.roundLinearScore_le_two_mul_swellerBeta [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {P : CompIndepPlay F} (hP : P.IsGreedySwellerPlay) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ P.diminisherRounds) :
    (1 - swellerBeta) * (P.roundK i : ℝ) + (P.roundV i : ℝ) - swellerAlpha * (P.roundE i : ℝ) ≤
      2 * swellerBeta := by
  rw [← P.roundScore_eq_linear i]
  exact P.roundScore_le_two_mul_swellerBeta hF hP hi₁ hi₂

/-- When a greedy Sweller play `P` on a finite forest `F` lasts an odd number of moves, the final
Sweller move at round `P.diminisherRounds + 1` has score at most `swellerBeta`. -/
theorem CompIndepPlay.swellerScore_succ_diminisherRounds_le_swellerBeta_of_odd [Finite V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {P : CompIndepPlay F} (hP : P.IsGreedySwellerPlay)
    (hodd : Odd P.numMoves) :
    P.swellerScore (P.diminisherRounds + 1) ≤ swellerBeta := by
  rw [P.swellerScore_succ_diminisherRounds_of_odd hodd]
  exact moveScore_le_swellerBeta_of_isGreedySwellerMove
    (P.isAcyclic_forestAfterDiminisher hF P.diminisherRounds)
    (hP.isGreedySwellerMove_final_of_odd hodd)

/-- Linear-combination form of the final odd-round Sweller bound on a finite forest:
`(1 - β) k_{r+1}^S + v_{r+1}^S - α e_{r+1}^S ≤ β`. -/
theorem CompIndepPlay.swellerLinearScore_succ_diminisherRounds_le_swellerBeta_of_odd [Finite V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) {P : CompIndepPlay F} (hP : P.IsGreedySwellerPlay)
    (hodd : Odd P.numMoves) :
    (1 - swellerBeta) * (P.swellerK (P.diminisherRounds + 1) : ℝ) +
        (P.swellerV (P.diminisherRounds + 1) : ℝ) -
        swellerAlpha * (P.swellerE (P.diminisherRounds + 1) : ℝ) ≤
      swellerBeta := by
  rw [← P.swellerScore_eq_linear (P.diminisherRounds + 1)]
  exact P.swellerScore_succ_diminisherRounds_le_swellerBeta_of_odd hF hP hodd
end RoundBounds

/-! ### 2. Isolated-Reply Sharpness Witnesses -/

section IsolatedReplyCounterexamples

private def pathGraphFourRevIso : pathGraph 4 ≃g pathGraph 4 where
  toEquiv := Fin.revPerm
  map_rel_iff' := by intro x y; fin_cases x <;> fin_cases y <;> decide

private lemma ncard_edgeSet_pathGraph_four : (pathGraph 4).edgeSet.ncard = 3 := by
  have h : (pathGraph 4).edgeSet.ncard + 1 = 4 := by
    simpa using
      (isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mp (isTree_pathGraph_add_one 3)).2
  omega

private lemma isolatedCount_pathGraph_four : isolatedCount (pathGraph 4) = 0 := by
  rw [isolatedCount_def]
  have hemp : {x : Fin 4 | (pathGraph 4).IsIsolated x} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    fin_cases x
    · exact fun h ↦ h 1 (by decide)
    · exact fun h ↦ h 0 (by decide)
    · exact fun h ↦ h 3 (by decide)
    · exact fun h ↦ h 2 (by decide)
  rw [hemp, Set.ncard_empty]

private lemma moveScore_pathGraph_four_one : moveScore (pathGraph 4) 1 = 5 / 4 := by
  have hclosed : (pathGraph 4).closedNeighborSet 1 = ({0, 1, 2} : Finset (Fin 4)) := by
    ext x; rw [mem_closedNeighborSet, Finset.mem_coe]; fin_cases x <;> decide
  have hv : removedVertices (pathGraph 4) 1 = 3 := by
    rw [removedVertices_def, hclosed, Set.ncard_coe_finset]; decide
  have hsub : Subsingleton {v : Fin 4 // v ∉ (pathGraph 4).closedNeighborSet 1} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      dsimp only; rw [hclosed] at ha hb; fin_cases a <;> fin_cases b <;> revert ha hb <;> decide⟩
  have hedge_rem : ((pathGraph 4).deleteClosedNeighborhood 1).edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
    exact fun hadj ↦ ((pathGraph 4).deleteClosedNeighborhood 1).ne_of_adj hadj (hsub.elim a b)
  have he : removedEdges (pathGraph 4) 1 = 3 := by
    rw [removedEdges_def, ncard_edgeSet_pathGraph_four, hedge_rem, Set.ncard_empty]
  have hwD_mem : (3 : Fin 4) ∉ (pathGraph 4).closedNeighborSet 1 := by
    rw [mem_closedNeighborSet]; decide
  have hiso_set : {x : {v : Fin 4 // v ∉ (pathGraph 4).closedNeighborSet 1} |
      ((pathGraph 4).deleteClosedNeighborhood 1).IsIsolated x} = {⟨3, hwD_mem⟩} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ hsub.elim x ⟨3, hwD_mem⟩, fun _ y hadj ↦
      ((pathGraph 4).deleteClosedNeighborhood 1).ne_of_adj hadj (hsub.elim x y)⟩
  have hk : isolatedIncrement (pathGraph 4) 1 = 1 := by
    rw [isolatedIncrement_def, isolatedCount_pathGraph_four, isolatedCount_def, hiso_set,
      Set.ncard_singleton]
    norm_num
  rw [moveScore_def, hv, he, hk, swellerAlpha_def, swellerBeta_def]; norm_num

private lemma five_quarters_le_moveScore_pathGraph_four_zero :
    (5 : ℝ) / 4 ≤ moveScore (pathGraph 4) 0 := by
  have hclosed : (pathGraph 4).closedNeighborSet 0 = ({0, 1} : Finset (Fin 4)) := by
    ext x; rw [mem_closedNeighborSet, Finset.mem_coe]; fin_cases x <;> decide
  have hv : removedVertices (pathGraph 4) 0 = 2 := by
    rw [removedVertices_def, hclosed, Set.ncard_coe_finset]; decide
  let z₂ : {v : Fin 4 // v ∉ (pathGraph 4).closedNeighborSet 0} :=
    ⟨2, by rw [mem_closedNeighborSet]; decide⟩
  let z₃ : {v : Fin 4 // v ∉ (pathGraph 4).closedNeighborSet 0} :=
    ⟨3, by rw [mem_closedNeighborSet]; decide⟩
  have hadj23 : ((pathGraph 4).deleteClosedNeighborhood 0).Adj z₂ z₃ := by
    rw [deleteClosedNeighborhood_adj]; decide
  have hiso_emp : {x : {v : Fin 4 // v ∉ (pathGraph 4).closedNeighborSet 0} |
      ((pathGraph 4).deleteClosedNeighborhood 0).IsIsolated x} = ∅ := by
    ext ⟨a, ha⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have ha_fin := ha; rw [hclosed] at ha_fin
    fin_cases a
    · exact absurd ha_fin (by decide)
    · exact absurd ha_fin (by decide)
    · exact fun h ↦ h z₃ hadj23
    · exact fun h ↦ h z₂ hadj23.symm
  have hk : isolatedIncrement (pathGraph 4) 0 = 0 := by
    rw [isolatedIncrement_def, isolatedCount_pathGraph_four, isolatedCount_def, hiso_emp,
      Set.ncard_empty]
    norm_num
  have hpos_edge : 1 ≤ ((pathGraph 4).deleteClosedNeighborhood 0).edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(z₂, z₃), hadj23⟩
  have he_le : (removedEdges (pathGraph 4) 0 : ℝ) ≤ 2 := by
    rw [removedEdges_def, ncard_edgeSet_pathGraph_four]
    exact_mod_cast
      (show 3 - ((pathGraph 4).deleteClosedNeighborhood 0).edgeSet.ncard ≤ 2 by omega)
  rw [moveScore_def, hv, hk, swellerAlpha_def, swellerBeta_def]; push_cast; linarith

/-- Connected tree witness (`pathGraph 4`) where Sweller plays a greedy move (`1`), Diminisher's
reply (`3`) is isolated (`l = 0, p = 0`), and the round score equals `23 / 8 > 21 / 8`. -/
theorem case_xiii_counterexample_pathGraph_four :
    (pathGraph 4).IsTree ∧ IsGreedySwellerMove (pathGraph 4) 1 ∧
      ∃ wD : {v : Fin 4 // v ∉ (pathGraph 4).closedNeighborSet 1},
        removedVertices ((pathGraph 4).deleteClosedNeighborhood 1) wD = 1 + 0 ∧
        removedEdges ((pathGraph 4).deleteClosedNeighborhood 1) wD = 0 + 0 ∧
        roundMoveScore (pathGraph 4) 1 wD = 23 / 8 ∧
        ¬ (roundMoveScore (pathGraph 4) 1 wD ≤ 21 / 8) := by
  refine ⟨isTree_pathGraph_add_one 3, (isGreedySwellerMove_iff _ _).mpr fun u ↦ ?_, ?_⟩
  · rw [moveScore_pathGraph_four_one]
    fin_cases u
    · exact five_quarters_le_moveScore_pathGraph_four_zero
    · exact moveScore_pathGraph_four_one.symm.le
    · have hrev := moveScore_congr pathGraphFourRevIso 1
      have h2 : pathGraphFourRevIso 1 = 2 := by decide
      rw [h2, moveScore_pathGraph_four_one] at hrev; exact hrev.le
    · have hrev := moveScore_congr pathGraphFourRevIso 0
      have h3 : pathGraphFourRevIso 0 = 3 := by decide
      rw [h3] at hrev; exact five_quarters_le_moveScore_pathGraph_four_zero.trans_eq hrev
  · let wD : {v : Fin 4 // v ∉ (pathGraph 4).closedNeighborSet 1} :=
      ⟨3, by rw [mem_closedNeighborSet]; decide⟩
    have hisoD : ((pathGraph 4).deleteClosedNeighborhood 1).IsIsolated wD := by
      rintro ⟨y, hy⟩ hadj
      rw [deleteClosedNeighborhood_adj] at hadj; rw [mem_closedNeighborSet] at hy
      change (pathGraph 4).Adj 3 y at hadj
      fin_cases y <;> first | exact absurd hadj (by decide) | exact hy (by decide)
    have hscore : roundMoveScore (pathGraph 4) 1 wD = 23 / 8 := by
      rw [roundMoveScore_eq_add, moveScore_pathGraph_four_one, moveScore_of_isIsolated hisoD,
        swellerBeta_def]; norm_num
    exact ⟨wD, (removedVertices_eq_one_iff_isIsolated _ wD).mpr hisoD,
      removedEdges_eq_zero_of_isIsolated hisoD, hscore, by rw [hscore]; norm_num⟩

/-- Acyclic three-vertex forest witness (`fromEdgeSet {s(0, 1)}` on `Fin 3`) attaining equality
`roundMoveScore F 0 wD = 2 * swellerBeta = 13 / 4 > 21 / 8` when Diminisher's reply is isolated
(`l = 0, p = 0`). -/
theorem case_xiii_sharp_counterexample_forest :
    (fromEdgeSet {s((0 : Fin 3), 1)}).IsAcyclic ∧
      IsGreedySwellerMove (fromEdgeSet {s((0 : Fin 3), 1)}) 0 ∧
      ∃ wD : {v : Fin 3 // v ∉ (fromEdgeSet {s((0 : Fin 3), 1)}).closedNeighborSet 0},
        removedVertices ((fromEdgeSet {s((0 : Fin 3), 1)}).deleteClosedNeighborhood 0) wD =
          1 + 0 ∧
        removedEdges ((fromEdgeSet {s((0 : Fin 3), 1)}).deleteClosedNeighborhood 0) wD = 0 + 0 ∧
        roundMoveScore (fromEdgeSet {s((0 : Fin 3), 1)}) 0 wD = 2 * swellerBeta ∧
        ¬ (roundMoveScore (fromEdgeSet {s((0 : Fin 3), 1)}) 0 wD ≤ 21 / 8) := by
  let F : SimpleGraph (Fin 3) := fromEdgeSet {s((0 : Fin 3), 1)}
  have hle : F ≤ pathGraph 3 := by
    intro a b hab; rw [fromEdgeSet_adj] at hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hAcyc : F.IsAcyclic := (isTree_pathGraph_add_one 2).isAcyclic.anti hle
  have hisoF : {x : Fin 3 | F.IsIsolated x} = {2} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x
    · exact ⟨fun h ↦ False.elim (h 1 (by simp [F, fromEdgeSet_adj])), fun h ↦ nomatch h⟩
    · exact ⟨fun h ↦ False.elim (h 0 (by simp [F, fromEdgeSet_adj])), fun h ↦ nomatch h⟩
    · exact ⟨fun _ ↦ rfl, fun _ y ↦ by fin_cases y <;> simp [F, fromEdgeSet_adj]⟩
  have hisoCountF : isolatedCount F = 1 := by
    rw [isolatedCount_def, hisoF, Set.ncard_singleton]
  have hedgeF : F.edgeSet.ncard = 1 := by
    have heq : F.edgeSet = {s((0 : Fin 3), 1)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, fromEdgeSet_adj, Set.mem_singleton_iff]
      fin_cases a <;> fin_cases b <;> decide
    rw [heq, Set.ncard_singleton]
  have hclosed0 : F.closedNeighborSet 0 = ({0, 1} : Finset (Fin 3)) := by
    ext x; rw [mem_closedNeighborSet, Finset.mem_coe]; fin_cases x <;> simp [F, fromEdgeSet_adj]
  have hnbr0 : (F.neighborSet 0).ncard = 1 := by
    have heq : F.neighborSet 0 = {1} := by ext x; fin_cases x <;> simp [F, fromEdgeSet_adj]
    rw [heq, Set.ncard_singleton]
  have hm0 : moveScore F 0 = swellerBeta := by
    refine le_antisymm (moveScore_le_swellerBeta_of_ncard_neighborSet_eq_one hnbr0) ?_
    have hv0 : removedVertices F 0 = 2 := by
      rw [removedVertices_eq_one_add_ncard_neighborSet, hnbr0]
    have he0_le : (removedEdges F 0 : ℝ) ≤ 1 := by
      have h := removedEdges_add_ncard_edgeSet_deleteClosedNeighborhood F 0
      rw [hedgeF] at h; exact_mod_cast (show removedEdges F 0 ≤ 1 by omega)
    have hwD0_mem : (2 : Fin 3) ∉ F.closedNeighborSet 0 := by rw [hclosed0]; decide
    have hsub0 : Subsingleton {v : Fin 3 // v ∉ F.closedNeighborSet 0} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
        dsimp only; rw [hclosed0] at ha hb
        fin_cases a <;> fin_cases b <;> revert ha hb <;> decide⟩
    have hiso0_set : {x : {v : Fin 3 // v ∉ F.closedNeighborSet 0} |
        (F.deleteClosedNeighborhood 0).IsIsolated x} = {⟨2, hwD0_mem⟩} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ hsub0.elim x ⟨2, hwD0_mem⟩, fun _ y hadj ↦
        (F.deleteClosedNeighborhood 0).ne_of_adj hadj (hsub0.elim x y)⟩
    have hk0 : isolatedIncrement F 0 = 0 := by
      rw [isolatedIncrement_def, hisoCountF, isolatedCount_def, hiso0_set, Set.ncard_singleton]
      norm_num
    rw [moveScore_def, hv0, hk0, swellerAlpha_def, swellerBeta_def]; push_cast; linarith
  let swapIso : F ≃g F :=
    { toEquiv := Equiv.swap (0 : Fin 3) 1
      map_rel_iff' := by
        intro a b; rw [fromEdgeSet_adj, fromEdgeSet_adj]; fin_cases a <;> fin_cases b <;> decide }
  refine ⟨hAcyc, (isGreedySwellerMove_iff _ _).mpr fun u ↦ ?_, ?_⟩
  · rw [hm0]
    fin_cases u
    · exact hm0.symm.le
    · have hswap := moveScore_congr swapIso 0
      have h01 : swapIso 0 = 1 := by decide
      rw [h01, hm0] at hswap; exact hswap.le
    · have hiso2 : F.IsIsolated 2 := fun y ↦ by fin_cases y <;> simp [F, fromEdgeSet_adj]
      exact (moveScore_of_isIsolated hiso2).symm.le
  · let wD : {v : Fin 3 // v ∉ F.closedNeighborSet 0} := ⟨2, by rw [hclosed0]; decide⟩
    have hisoD : (F.deleteClosedNeighborhood 0).IsIsolated wD := by
      rintro ⟨y, _⟩ hadj; rw [deleteClosedNeighborhood_adj] at hadj
      change F.Adj 2 y at hadj; fin_cases y <;> simp [F, fromEdgeSet_adj] at hadj
    have hscore : roundMoveScore F 0 wD = 2 * swellerBeta := by
      rw [roundMoveScore_eq_add, hm0, moveScore_of_isIsolated hisoD]; ring
    exact ⟨wD, (removedVertices_eq_one_iff_isIsolated _ wD).mpr hisoD,
      removedEdges_eq_zero_of_isIsolated hisoD, hscore,
      by rw [hscore, swellerBeta_def]; norm_num⟩
end IsolatedReplyCounterexamples

/-! ### 3. Play-Length Bound and Forest/Tree Lower Bounds -/

section ForestAndTreeLowerBounds
variable {V : Type*}

/-- Every greedy Sweller play trace `P` on a finite forest `F` with `C` connected components lasts
at least `(5 * |V(F)| + 3 * C) / 13` moves. -/
theorem CompIndepPlay.numMoves_ge_of_isGreedySwellerPlay [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {P : CompIndepPlay F} (hP : P.IsGreedySwellerPlay) :
    (5 * (Nat.card V : ℝ) + 3 * (Nat.card F.ConnectedComponent : ℝ)) / 13 ≤ (P.numMoves : ℝ) := by
  have hsum_rounds : ∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundScore i ≤
      ∑ _i ∈ Finset.Icc 1 P.diminisherRounds, (2 * swellerBeta) :=
    Finset.sum_le_sum fun i hi ↦
      P.roundScore_le_two_mul_swellerBeta hF hP (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hodd_bound :
      (if Odd P.numMoves then P.swellerScore (P.diminisherRounds + 1) else 0) ≤
        if Odd P.numMoves then swellerBeta else 0 := by
    split_ifs with hodd
    · exact P.swellerScore_succ_diminisherRounds_le_swellerBeta_of_odd hF hP hodd
    · exact le_rfl
  have hN_mul : (∑ _i ∈ Finset.Icc 1 P.diminisherRounds, (2 * swellerBeta)) +
      (if Odd P.numMoves then swellerBeta else 0) = (P.numMoves : ℝ) * swellerBeta := by
    conv_rhs => rw [P.numMoves_eq_sum_diminisherRounds]
    simp only [Finset.sum_const, smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    split_ifs <;> ring
  have htotal_le : (∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundScore i) +
      (if Odd P.numMoves then P.swellerScore (P.diminisherRounds + 1) else 0) ≤
      (P.numMoves : ℝ) * swellerBeta := by
    linarith
  rw [P.sum_roundScore_eq_linear, ← P.sum_removedVertices_eq_nat_card.2,
    ← (P.sum_removedEdges_eq_sub_connectedComponent hF).2] at htotal_le
  have hk_le : (((∑ i ∈ Finset.Icc 1 P.diminisherRounds, P.roundK i) +
      if Odd P.numMoves then P.swellerK (P.diminisherRounds + 1) else 0 : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast P.sum_isolatedIncrement_le_zero.2
  have hC_le : Nat.card F.ConnectedComponent ≤ Nat.card V := by
    have h := hF.ncard_edgeSet_add_card_connectedComponent
    omega
  rw [Nat.cast_sub hC_le, swellerAlpha_def, swellerBeta_def] at htotal_le
  linarith

/-- Sweller-start competition-independence lower bound on finite forests: every finite acyclic
graph `F` with `C` connected components satisfies `(5 * |V(F)| + 3 * C) / 13 ≤ I_s(F)`. -/
theorem compIndepSweller_ge_of_isAcyclic [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    (5 * (Nat.card V : ℝ) + 3 * (Nat.card F.ConnectedComponent : ℝ)) / 13 ≤
      (F.compIndepSweller : ℝ) := by
  obtain ⟨P, hP, hle⟩ := exists_isGreedySwellerPlay_le_compIndepSweller F
  exact (P.numMoves_ge_of_isGreedySwellerPlay hF hP).trans (by exact_mod_cast hle)

/-- Sweller-start competition-independence lower bound on finite trees: every finite tree `T`
satisfies `(5 * |V(T)| + 3) / 13 ≤ I_s(T)`. -/
theorem compIndepSweller_ge_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    (5 * (Nat.card V : ℝ) + 3) / 13 ≤ (T.compIndepSweller : ℝ) := by
  have hC : Nat.card T.ConnectedComponent = 1 :=
    card_connectedComponent_eq_one_iff.mpr hT.connected
  simpa [hC] using compIndepSweller_ge_of_isAcyclic hT.isAcyclic
end ForestAndTreeLowerBounds

/-! ### 4. Optimal Asymptotic Constants, Conditional Diminisher Bound, and Joint Non-Vacuity -/

section OptimalConstantsAndConjectures
universe u

/-- Optimal asymptotic lower-bound constant `c = inf { I_s(T) / |V(T)| : T is a finite tree }`. -/
noncomputable def optimalTreeSwellerConstant : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
    T.IsTree ∧ r = (T.compIndepSweller : ℝ) / (n : ℝ)}

lemma optimalTreeSwellerConstant_def :
    optimalTreeSwellerConstant =
      sInf {r : ℝ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
        T.IsTree ∧ r = (T.compIndepSweller : ℝ) / (n : ℝ)} := by
  exact Eq.symm rfl

private lemma tree_ratio_set_nonempty :
    {r : ℝ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree ∧ r = (T.compIndepSweller : ℝ) / (n : ℝ)}.Nonempty :=
  ⟨((pathGraph 1).compIndepSweller : ℝ) / ((1 : ℕ) : ℝ), 1, pathGraph 1,
    isTree_pathGraph_add_one 0, rfl⟩

private lemma five_thirteenths_le_tree_ratio {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree ∧ r = (T.compIndepSweller : ℝ) / (n : ℝ)}) :
    (5 : ℝ) / 13 ≤ r := by
  obtain ⟨n, T, hT, rfl⟩ := hr
  have hn_pos_nat : 0 < n := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hlb := compIndepSweller_ge_of_isTree hT
  rw [Nat.card_fin] at hlb
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

/-- Lower bound `5 / 13 ≤ optimalTreeSwellerConstant` on the optimal tree Sweller constant. -/
theorem five_thirteenths_le_optimalTreeSwellerConstant :
    (5 : ℝ) / 13 ≤ optimalTreeSwellerConstant := by
  rw [optimalTreeSwellerConstant_def]
  exact le_csInf tree_ratio_set_nonempty fun _ hr ↦ five_thirteenths_le_tree_ratio hr

/-- Upper bound `optimalTreeSwellerConstant ≤ 5 / 12` on the optimal tree Sweller constant. -/
theorem optimalTreeSwellerConstant_le_five_twelfths :
    optimalTreeSwellerConstant ≤ (5 : ℝ) / 12 := by
  rw [optimalTreeSwellerConstant_def]
  by_contra! hlt
  set s := sInf {r : ℝ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
    T.IsTree ∧ r = (T.compIndepSweller : ℝ) / (n : ℝ)}
  let ε : ℝ := (s - (5 : ℝ) / 12) / 2
  have hε_eq : ε = (s - (5 : ℝ) / 12) / 2 := rfl
  have hε : 0 < ε := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (26 / (12 * ε))
  have hM_mul : (26 : ℝ) < (M : ℝ) * (12 * ε) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < 12 * ε)).mp hM
  obtain ⟨n, T, hMn, hT, hub⟩ := exists_arbitrarily_large_isTree_compIndepSweller_le M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Fin.pos_iff_nonempty.mpr hT.connected.nonempty)
  have hMnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
  have hn_mul : (M : ℝ) * (12 * ε) ≤ (n : ℝ) * (12 * ε) :=
    mul_le_mul_of_nonneg_right hMnR (by positivity)
  have hcsInf : s ≤ (T.compIndepSweller : ℝ) / (n : ℝ) :=
    csInf_le ⟨(5 : ℝ) / 13, fun _ hr ↦ five_thirteenths_le_tree_ratio hr⟩ ⟨n, T, hT, rfl⟩
  have hdiv : (T.compIndepSweller : ℝ) / (n : ℝ) ≤ (5 : ℝ) / 12 + ε :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  linarith

/-- Interval enclosure `optimalTreeSwellerConstant ∈ [5 / 13, 5 / 12]`. -/
theorem optimalTreeSwellerConstant_mem_Icc :
    optimalTreeSwellerConstant ∈ Set.Icc ((5 : ℝ) / 13) ((5 : ℝ) / 12) :=
  ⟨five_thirteenths_le_optimalTreeSwellerConstant, optimalTreeSwellerConstant_le_five_twelfths⟩

/-- Universe-polymorphic characterization of `optimalTreeSwellerConstant` over all finite trees in
`Type u`. -/
theorem optimalTreeSwellerConstant_eq_sInf_univ :
    optimalTreeSwellerConstant =
      sInf {r : ℝ | ∃ (W : Type u) (_ : Fintype W) (T : SimpleGraph W),
        T.IsTree ∧ r = (T.compIndepSweller : ℝ) / (Fintype.card W : ℝ)} := by
  rw [optimalTreeSwellerConstant_def]
  congr 1
  ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨n, T, hT, hr⟩ ↦ ?_, fun ⟨W, _, T, hT, hr⟩ ↦ ?_⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.comap e.symm
    let iso : T ≃g T' := ⟨e, by simp [T']⟩
    refine ⟨ULift.{u} (Fin n), inferInstance, T', iso.isTree_iff.mp hT, ?_⟩
    simpa [← iso.compIndepSweller_eq] using hr
  · let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    let T' : SimpleGraph (Fin (Fintype.card W)) := T.comap e.symm
    let iso : T ≃g T' := ⟨e, by simp [T']⟩
    exact ⟨Fintype.card W, T', iso.isTree_iff.mp hT, iso.compIndepSweller_eq ▸ hr⟩

/-- Forest counterpart `inf { I_s(F) / |V(F)| : F is a nonempty finite forest }` of the optimal
Sweller constant. -/
noncomputable def optimalForestSwellerConstant : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    1 ≤ n ∧ F.IsAcyclic ∧ r = (F.compIndepSweller : ℝ) / (n : ℝ)}

lemma optimalForestSwellerConstant_def :
    optimalForestSwellerConstant =
      sInf {r : ℝ | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
        1 ≤ n ∧ F.IsAcyclic ∧ r = (F.compIndepSweller : ℝ) / (n : ℝ)} := by
  exact Eq.symm rfl

private lemma five_thirteenths_le_forest_ratio {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      1 ≤ n ∧ F.IsAcyclic ∧ r = (F.compIndepSweller : ℝ) / (n : ℝ)}) :
    (5 : ℝ) / 13 ≤ r := by
  obtain ⟨n, F, hn1, hF, rfl⟩ := hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hC_nonneg : (0 : ℝ) ≤ (Nat.card F.ConnectedComponent : ℝ) := Nat.cast_nonneg _
  have hlb := compIndepSweller_ge_of_isAcyclic hF
  rw [Nat.card_fin] at hlb
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

private lemma tree_ratio_subset_forest_ratio :
    {r : ℝ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree ∧ r = (T.compIndepSweller : ℝ) / (n : ℝ)} ⊆
    {r : ℝ | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      1 ≤ n ∧ F.IsAcyclic ∧ r = (F.compIndepSweller : ℝ) / (n : ℝ)} := by
  rintro r ⟨n, T, hT, rfl⟩
  have hn_pos : 0 < n := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  exact ⟨n, T, by omega, hT.isAcyclic, rfl⟩

/-- Lower bound `5 / 13 ≤ optimalForestSwellerConstant` on the optimal forest Sweller constant. -/
theorem five_thirteenths_le_optimalForestSwellerConstant :
    (5 : ℝ) / 13 ≤ optimalForestSwellerConstant := by
  rw [optimalForestSwellerConstant_def]
  exact le_csInf (tree_ratio_set_nonempty.mono tree_ratio_subset_forest_ratio)
    fun _ hr ↦ five_thirteenths_le_forest_ratio hr

/-- Since every finite tree is a nonempty finite forest, `optimalForestSwellerConstant` is at most
`optimalTreeSwellerConstant`. -/
theorem optimalForestSwellerConstant_le_optimalTreeSwellerConstant :
    optimalForestSwellerConstant ≤ optimalTreeSwellerConstant := by
  rw [optimalForestSwellerConstant_def, optimalTreeSwellerConstant_def]
  exact csInf_le_csInf ⟨(5 : ℝ) / 13, fun _ hr ↦ five_thirteenths_le_forest_ratio hr⟩
    tree_ratio_set_nonempty tree_ratio_subset_forest_ratio

/-- Interval enclosure `optimalForestSwellerConstant ∈ [5 / 13, 5 / 12]`. -/
theorem optimalForestSwellerConstant_mem_Icc :
    optimalForestSwellerConstant ∈ Set.Icc ((5 : ℝ) / 13) ((5 : ℝ) / 12) :=
  ⟨five_thirteenths_le_optimalForestSwellerConstant,
    optimalForestSwellerConstant_le_optimalTreeSwellerConstant.trans
      optimalTreeSwellerConstant_le_five_twelfths⟩

/-- Conditional synthesis on finite trees of order at least `2`: assuming
`GoddardHenningCompIndepConjecture`, every tree `T` on `|V(T)| ≥ 2` vertices simultaneously
satisfies `(5 * |V(T)| + 3) / 13 ≤ I_s(T)` and `I_d(T) ≤ (3 / 4) * |V(T)|`. -/
theorem compIndep_bounds_of_isTree_of_goddardHenning {V : Type*} [Finite V]
    (hGH : GoddardHenningCompIndepConjecture) {T : SimpleGraph V} (hT : T.IsTree)
    (h2 : 2 ≤ Nat.card V) :
    (5 * (Nat.card V : ℝ) + 3) / 13 ≤ (T.compIndepSweller : ℝ) ∧
      (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Nat.card V : ℝ) :=
  ⟨compIndepSweller_ge_of_isTree hT, hGH.compIndepDiminisher_le hT h2⟩

/-- Intended-domain joint witness on `petrPortierTree 3`: a concrete tree of order `20` and
maximum degree at least `4` simultaneously satisfying `(5n + 3) / 13 ≤ I_s(T_3)` and
`I_s(T_3) ≤ (5n + 26) / 12`. -/
theorem petrPortierTree_three_joint_bounds :
    (petrPortierTree 3).IsTree ∧
      Nat.card (PetrPortierVertex 3) = 20 ∧
      4 ≤ ((petrPortierTree 3).neighborSet (false, none)).ncard ∧
      (5 * (Nat.card (PetrPortierVertex 3) : ℝ) + 3) / 13 ≤
        ((petrPortierTree 3).compIndepSweller : ℝ) ∧
      ((petrPortierTree 3).compIndepSweller : ℝ) ≤
        (5 * (Nat.card (PetrPortierVertex 3) : ℝ) + 26) / 12 := by
  have hdeg : 4 ≤ ((petrPortierTree 3).neighborSet (false, none)).ncard := by
    let S : Finset (PetrPortierVertex 3) :=
      {(true, none), (false, some (0, 0)), (false, some (1, 0)), (false, some (2, 0))}
    have hcard : S.card = 4 := by decide
    have hsub : (S : Set (PetrPortierVertex 3)) ⊆
        (petrPortierTree 3).neighborSet (false, none) := by
      intro x hx; rw [Finset.mem_coe] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · simp
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · simp
          · rw [Finset.mem_singleton.mp hx]; simp
    exact hcard ▸
      (Set.ncard_coe_finset S).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
  refine ⟨isTree_petrPortierTree 3, nat_card_petrPortierVertex 3, hdeg,
    compIndepSweller_ge_of_isTree (isTree_petrPortierTree 3),
    (compIndepSweller_petrPortierTree_le 3).trans_eq (by ring)⟩
end OptimalConstantsAndConjectures

end Papers.arxiv_2303_09993
