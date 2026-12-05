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

public import Papers.arxiv_2310_12269.Algorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tightness Examples for the Approximation Ratios (Section 5)

Formalization of Examples 1, 2, and 3 (`main.tex:445-474`) of Gergely Csáji and Frederik Glitzner,
"Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable Matchings"
(`arXiv:2310.12269`), demonstrating tightness of the $\frac{2}{3}$, $\frac{3}{4}$, and
$\frac{4}{5}$ approximation guarantees of Theorem 3 even under ordinary weak preferences with
one-sided ties.

This module also includes compiling counterexamples for the two minor source discrepancies in
Examples 1 and 3 (documented in `README.md` under `## Formalization Notes`):
* In Example 1 (`main.tex:450`), the literal preference orientation $e_i \succ f_i$ at degree-2
  vertices gives $\Delta(F, E) = -6 < 0$, so $F$ is not popular; reversing the degree-2
  preferences to $f_i \succ e_i$ yields the intended unique popular matching $F$ with
  $|F| = \frac{2}{3}|E|$.
* In Example 3 (`main.tex:473`), the stated witness copy $M'(f_3) = x(f_3)$ is blocked by
  $y(e_4)$ in the duplicated instance $I'$; replacing $x(f_3)$ by $y(f_3)$ gives a genuinely
  stable matching $M' = \{b(f_1), c(f_2), y(f_3), y(f_4)\}$ projecting to $F$ with
  $|F| = \frac{4}{5}|E|$.

## Main results

* `Papers.arxiv_2310_12269.example1_literal_counterexample`: refutes the literal $e_i \succ f_i$
  orientation in Example 1 (`main.tex:450`).
* `Papers.arxiv_2310_12269.example1_tight_two_thirds`: proves the repaired Example 1 with
  unique popular / weakly-popular matching $F$ and $3|F| = 2|E|$.
* `Papers.arxiv_2310_12269.example2_tight_three_fourths`: proves Example 2 (`main.tex:453-464`)
  with one-sided ties, weakly-popular $E$, and stable duplicated witness $M'$ projecting to $F$
  with $4|F| = 3|E|$.
* `Papers.arxiv_2310_12269.example3_literal_witness_not_stable`: shows $M'(f_3) = x(f_3)$ in
  Example 3 (`main.tex:473`) is blocked by $y(e_4)$.
* `Papers.arxiv_2310_12269.example3_tight_four_fifths`: proves Example 3 (`main.tex:466-474`)
  with one-sided ties, weakly stable $E$, and repaired stable witness $M'$ projecting to $F$ with
  $5|F| = 4|E|$.
-/

open Finset

namespace Papers.arxiv_2310_12269

public section

private lemma isMatching_of_decide {U W E : Type*}
    (G : BipartiteGraph U W E) (M : Finset E)
    (hu : ∀ e₁ ∈ M, ∀ e₂ ∈ M, G.uEnd e₁ = G.uEnd e₂ → e₁ = e₂)
    (hw : ∀ e₁ ∈ M, ∀ e₂ ∈ M, G.wEnd e₁ = G.wEnd e₂ → e₁ = e₂) :
    G.IsMatching M :=
  ⟨hu, hw⟩

private lemma dupUKey_lt_of_score_lt {U W E : Type*} {I : GammaInstance U W E} {tieU : E → ℕ}
    {d₁ d₂ : DupEdge E} (ht : uTier d₁.copy = uTier d₂.copy)
    (hs : uScore I d₁ < uScore I d₂) :
    dupUKey I tieU d₁ < dupUKey I tieU d₂ :=
  dupUKey_lt_of_tier_eq_score_lt I tieU ht hs

/-! ### Example 1 (`main.tex:447-451`): Tightness of the $2/3$ bound -/

/-- Underlying 5-edge path graph $w_0 - e_0 - u_0 - f_0 - w_1 - e_1 - u_1 - f_1 - w_2 - e_2 - u_2$
of Example 1 (`main.tex:448`). Edges `0, 1, 2` are $e_1, e_2, e_3$; edges `3, 4` are $f_1, f_2$. -/
def example1Graph : BipartiteGraph (Fin 3) (Fin 3) (Fin 5) where
  uEnd
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1
  wEnd
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2

/-- Literal preference instance of Example 1 (`main.tex:450`) where every degree-2 agent strictly
prefers its $E$-edge ($e_i$, value 2) to its $F$-edge ($f_i$, value 1). -/
def example1LiteralInstance : PrefInstance (Fin 3) (Fin 3) (Fin 5) where
  graph := example1Graph
  valU
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 2
    | ⟨3, _⟩ | ⟨4, _⟩ => 1
  valW
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 2
    | ⟨3, _⟩ | ⟨4, _⟩ => 1
  emptyU _ := -1
  emptyW _ := -1
  valU_nonneg e := by fin_cases e <;> norm_num
  valW_nonneg e := by fin_cases e <;> norm_num
  emptyU_nonpos _ := by norm_num
  emptyW_nonpos _ := by norm_num

/-- Counterexample to the literal preference orientation in Example 1 (`main.tex:450`): when
degree-2 agents prefer $e_i \succ f_i$, every agent strictly prefers $E$ to $F$, giving
$\Delta(F, E) = -6 < 0$, so $F$ is neither popular nor weakly-popular. -/
theorem example1_literal_counterexample :
    let E : Finset (Fin 5) := {0, 1, 2}
    let F : Finset (Fin 5) := {3, 4}
    example1Graph.IsMatching E ∧ example1Graph.IsMatching F ∧
      example1LiteralInstance.deltaVote F E = -6 ∧
      ¬ example1LiteralInstance.IsPopular F ∧
      ¬ example1LiteralInstance.IsWeaklyPopular F := by
  let E : Finset (Fin 5) := {0, 1, 2}
  let F : Finset (Fin 5) := {3, 4}
  have hE : example1Graph.IsMatching E := isMatching_of_decide _ _ (by decide) (by decide)
  have hF : example1Graph.IsMatching F := isMatching_of_decide _ _ (by decide) (by decide)
  have hpU_E : ∀ i : Fin 3, example1Graph.partnerU E i = some ⟨i.val, by omega⟩ := by
    intro i; apply (example1Graph.partnerU_eq_some_iff hE).2
    fin_cases i <;> exact ⟨by simp [E], rfl⟩
  have hpW_E : ∀ i : Fin 3, example1Graph.partnerW E i = some ⟨i.val, by omega⟩ := by
    intro i; apply (example1Graph.partnerW_eq_some_iff hE).2
    fin_cases i <;> exact ⟨by simp [E], rfl⟩
  have hpU_F0 : example1Graph.partnerU F 0 = some 3 :=
    (example1Graph.partnerU_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hpU_F1 : example1Graph.partnerU F 1 = some 4 :=
    (example1Graph.partnerU_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hpU_F2 : example1Graph.partnerU F 2 = none := by
    rw [example1Graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
    rintro ⟨e, heF, heu⟩
    simp only [F, mem_insert, mem_singleton] at heF
    rcases heF with rfl | rfl <;> simp only [example1Graph] at heu <;> exact absurd heu (by decide)
  have hpW_F0 : example1Graph.partnerW F 0 = none := by
    rw [example1Graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
    rintro ⟨e, heF, hew⟩
    simp only [F, mem_insert, mem_singleton] at heF
    rcases heF with rfl | rfl <;> simp only [example1Graph] at hew <;> exact absurd hew (by decide)
  have hpW_F1 : example1Graph.partnerW F 1 = some 3 :=
    (example1Graph.partnerW_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hpW_F2 : example1Graph.partnerW F 2 = some 4 :=
    (example1Graph.partnerW_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hStrict : example1LiteralInstance.StrictAcceptable :=
    ⟨fun e => by fin_cases e <;> simp [example1LiteralInstance] <;> norm_num,
     fun e => by fin_cases e <;> simp [example1LiteralInstance] <;> norm_num⟩
  have hU : ∀ u : Fin 3, example1LiteralInstance.voteU F E u = -1 := by
    intro u; fin_cases u
    · exact example1LiteralInstance.voteU_eq_neg_one
        (by change example1LiteralInstance.valOptU 0 (example1Graph.partnerU F 0) <
              example1LiteralInstance.valOptU 0 (example1Graph.partnerU E 0)
            rw [hpU_F0, hpU_E 0, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            simp [example1LiteralInstance])
    · exact example1LiteralInstance.voteU_eq_neg_one
        (by change example1LiteralInstance.valOptU 1 (example1Graph.partnerU F 1) <
              example1LiteralInstance.valOptU 1 (example1Graph.partnerU E 1)
            rw [hpU_F1, hpU_E 1, PrefInstance.valOptU_some, PrefInstance.valOptU_some]
            simp [example1LiteralInstance])
    · exact example1LiteralInstance.voteU_eq_neg_one
        (by change example1LiteralInstance.valOptU 2 (example1Graph.partnerU F 2) <
              example1LiteralInstance.valOptU 2 (example1Graph.partnerU E 2)
            rw [hpU_F2, hpU_E 2, PrefInstance.valOptU_none, PrefInstance.valOptU_some]
            simp [example1LiteralInstance]; norm_num)
  have hW : ∀ w : Fin 3, example1LiteralInstance.voteW F E w = -1 := by
    intro w; fin_cases w
    · exact example1LiteralInstance.voteW_eq_neg_one
        (by change example1LiteralInstance.valOptW 0 (example1Graph.partnerW F 0) <
              example1LiteralInstance.valOptW 0 (example1Graph.partnerW E 0)
            rw [hpW_F0, hpW_E 0, PrefInstance.valOptW_none, PrefInstance.valOptW_some]
            simp [example1LiteralInstance]; norm_num)
    · exact example1LiteralInstance.voteW_eq_neg_one
        (by change example1LiteralInstance.valOptW 1 (example1Graph.partnerW F 1) <
              example1LiteralInstance.valOptW 1 (example1Graph.partnerW E 1)
            rw [hpW_F1, hpW_E 1, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
            simp [example1LiteralInstance])
    · exact example1LiteralInstance.voteW_eq_neg_one
        (by change example1LiteralInstance.valOptW 2 (example1Graph.partnerW F 2) <
              example1LiteralInstance.valOptW 2 (example1Graph.partnerW E 2)
            rw [hpW_F2, hpW_E 2, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
            simp [example1LiteralInstance])
  have hDelta : example1LiteralInstance.deltaVote F E = -6 := by
    rw [example1LiteralInstance.deltaVote_eq_sum_add]
    simp [hU, hW]
  have hNotPop : ¬ example1LiteralInstance.IsPopular F := by
    intro hPop; have := hPop.delta_nonneg E hE; linarith
  have hNotWPop : ¬ example1LiteralInstance.IsWeaklyPopular F := by
    intro hWPop
    have hD := hWPop.delta_nonneg E hE
    rw [example1LiteralInstance.deltaVoteWeak_eq_deltaVote_of_strict
      (fun e₁ e₂ hne hu => by
        fin_cases e₁ <;> fin_cases e₂ <;> simp [example1LiteralInstance, example1Graph] at hu <;>
          first | exact absurd rfl hne | simp [example1LiteralInstance])
      (fun e₁ e₂ hne hw => by
        fin_cases e₁ <;> fin_cases e₂ <;> simp [example1LiteralInstance, example1Graph] at hw <;>
          first | exact absurd rfl hne | simp [example1LiteralInstance])
      hStrict hF hE] at hD
    linarith
  exact ⟨hE, hF, hDelta, hNotPop, hNotWPop⟩

/-- Repaired strict-preference instance for Example 1 (`main.tex:447-451`): every degree-2 agent
strictly prefers its $F$-edge (value 2) to its $E$-edge (value 1). -/
def example1Instance : PrefInstance (Fin 3) (Fin 3) (Fin 5) where
  graph := example1Graph
  valU
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 1
    | ⟨3, _⟩ | ⟨4, _⟩ => 2
  valW
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 1
    | ⟨3, _⟩ | ⟨4, _⟩ => 2
  emptyU _ := -1
  emptyW _ := -1
  valU_nonneg e := by fin_cases e <;> norm_num
  valW_nonneg e := by fin_cases e <;> norm_num
  emptyU_nonpos _ := by norm_num
  emptyW_nonpos _ := by norm_num

/-- **Example 1 (repaired)** (`main.tex:447-451`): In `example1Instance`, all preferences are
strict, $F = \{f_1, f_2\}$ is the unique popular (and unique weakly-popular) matching, $E$ is a
matching, and $3 |F| = 2 |E|$. -/
theorem example1_tight_two_thirds :
    let E : Finset (Fin 5) := {0, 1, 2}
    let F : Finset (Fin 5) := {3, 4}
    example1Graph.IsMatching E ∧
      example1Instance.IsPopular F ∧
      example1Instance.IsWeaklyPopular F ∧
      (∀ M : Finset (Fin 5), example1Instance.IsPopular M → M = F) ∧
      (∀ M : Finset (Fin 5), example1Instance.IsWeaklyPopular M → M = F) ∧
      3 * F.card = 2 * E.card := by
  let E : Finset (Fin 5) := {0, 1, 2}
  let F : Finset (Fin 5) := {3, 4}
  have hE : example1Graph.IsMatching E := isMatching_of_decide _ _ (by decide) (by decide)
  have hF : example1Graph.IsMatching F := isMatching_of_decide _ _ (by decide) (by decide)
  have hStrictU : ∀ e₁ e₂ : Fin 5, e₁ ≠ e₂ → example1Graph.uEnd e₁ = example1Graph.uEnd e₂ →
      example1Instance.valU e₁ ≠ example1Instance.valU e₂ := by
    intro e₁ e₂ hne hu
    fin_cases e₁ <;> fin_cases e₂ <;> simp [example1Graph] at hu <;>
      first | exact absurd rfl hne | (simp [example1Instance])
  have hStrictW : ∀ e₁ e₂ : Fin 5, e₁ ≠ e₂ → example1Graph.wEnd e₁ = example1Graph.wEnd e₂ →
      example1Instance.valW e₁ ≠ example1Instance.valW e₂ := by
    intro e₁ e₂ hne hw
    fin_cases e₁ <;> fin_cases e₂ <;> simp [example1Graph] at hw <;>
      first | exact absurd rfl hne | (simp [example1Instance])
  have hStrictAcc : example1Instance.StrictAcceptable :=
    ⟨fun e => by fin_cases e <;> simp [example1Instance] <;> norm_num,
     fun e => by fin_cases e <;> simp [example1Instance] <;> norm_num⟩
  have hpU_F0 : example1Graph.partnerU F 0 = some 3 :=
    (example1Graph.partnerU_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hpU_F1 : example1Graph.partnerU F 1 = some 4 :=
    (example1Graph.partnerU_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hpW_F1 : example1Graph.partnerW F 1 = some 3 :=
    (example1Graph.partnerW_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hpW_F2 : example1Graph.partnerW F 2 = some 4 :=
    (example1Graph.partnerW_eq_some_iff hF).2 ⟨by simp [F], rfl⟩
  have hFStab : example1Instance.IsWeaklyStable F := by
    refine ⟨hF, fun e ⟨heNotF, hu, hw⟩ => ?_⟩
    fin_cases e
    · change example1Instance.valOptU 0 (example1Graph.partnerU F 0) <
        example1Instance.valU 0 at hu
      rw [hpU_F0, PrefInstance.valOptU_some] at hu
      simp [example1Instance] at hu
    · change example1Instance.valOptU 1 (example1Graph.partnerU F 1) <
        example1Instance.valU 1 at hu
      rw [hpU_F1, PrefInstance.valOptU_some] at hu
      simp [example1Instance] at hu
    · change example1Instance.valOptW 2 (example1Graph.partnerW F 2) <
        example1Instance.valW 2 at hw
      rw [hpW_F2, PrefInstance.valOptW_some] at hw
      simp [example1Instance] at hw
    · exact heNotF (by simp [F])
    · exact heNotF (by simp [F])
  have hFWPop : example1Instance.IsWeaklyPopular F := hFStab.isWeaklyPopular
  have hFPop : example1Instance.IsPopular F := by
    refine ⟨hF, fun N hN => ?_⟩
    rw [← example1Instance.deltaVoteWeak_eq_deltaVote_of_strict hStrictU hStrictW hStrictAcc hF hN]
    exact hFWPop.delta_nonneg N hN
  have hFBeats : ∀ M : Finset (Fin 5), example1Graph.IsMatching M → M ≠ F →
      example1Instance.deltaVote M F < 0 := by
    intro M hM hneF
    have hU0_le : example1Instance.voteU M F 0 ≤ if (3 : Fin 5) ∈ M then 0 else -1 := by
      by_cases h3 : (3 : Fin 5) ∈ M
      · simp only [h3, ↓reduceIte]
        have hp : example1Graph.partnerU M 0 = some 3 :=
          (example1Graph.partnerU_eq_some_iff hM).2 ⟨h3, rfl⟩
        rw [example1Instance.voteU_eq_zero_of_eq (hp.trans hpU_F0.symm)]
      · simp only [h3, ↓reduceIte]
        have hlt : example1Instance.valOptU 0 (example1Graph.partnerU M 0) <
            example1Instance.valOptU 0 (example1Graph.partnerU F 0) := by
          rw [hpU_F0, PrefInstance.valOptU_some]
          cases hp : example1Graph.partnerU M 0 with
          | none => rw [PrefInstance.valOptU_none]; simp [example1Instance]; norm_num
          | some e =>
            have ⟨heM, heu⟩ := (example1Graph.partnerU_eq_some_iff hM).1 hp
            rw [PrefInstance.valOptU_some]
            fin_cases e <;> simp [example1Graph] at heu
            · simp [example1Instance]
            · exact absurd heM h3
        rw [example1Instance.voteU_eq_neg_one hlt]
    have hU1_le : example1Instance.voteU M F 1 ≤ if (4 : Fin 5) ∈ M then 0 else -1 := by
      by_cases h4 : (4 : Fin 5) ∈ M
      · simp only [h4, ↓reduceIte]
        have hp : example1Graph.partnerU M 1 = some 4 :=
          (example1Graph.partnerU_eq_some_iff hM).2 ⟨h4, rfl⟩
        rw [example1Instance.voteU_eq_zero_of_eq (hp.trans hpU_F1.symm)]
      · simp only [h4, ↓reduceIte]
        have hlt : example1Instance.valOptU 1 (example1Graph.partnerU M 1) <
            example1Instance.valOptU 1 (example1Graph.partnerU F 1) := by
          rw [hpU_F1, PrefInstance.valOptU_some]
          cases hp : example1Graph.partnerU M 1 with
          | none => rw [PrefInstance.valOptU_none]; simp [example1Instance]; norm_num
          | some e =>
            have ⟨heM, heu⟩ := (example1Graph.partnerU_eq_some_iff hM).1 hp
            rw [PrefInstance.valOptU_some]
            fin_cases e <;> simp [example1Graph] at heu
            · simp [example1Instance]
            · exact absurd heM h4
        rw [example1Instance.voteU_eq_neg_one hlt]
    have hW1_le : example1Instance.voteW M F 1 ≤ if (3 : Fin 5) ∈ M then 0 else -1 := by
      by_cases h3 : (3 : Fin 5) ∈ M
      · simp only [h3, ↓reduceIte]
        have hp : example1Graph.partnerW M 1 = some 3 :=
          (example1Graph.partnerW_eq_some_iff hM).2 ⟨h3, rfl⟩
        rw [example1Instance.voteW_eq_zero_of_eq (hp.trans hpW_F1.symm)]
      · simp only [h3, ↓reduceIte]
        have hlt : example1Instance.valOptW 1 (example1Graph.partnerW M 1) <
            example1Instance.valOptW 1 (example1Graph.partnerW F 1) := by
          rw [hpW_F1, PrefInstance.valOptW_some]
          cases hp : example1Graph.partnerW M 1 with
          | none => rw [PrefInstance.valOptW_none]; simp [example1Instance]; norm_num
          | some e =>
            have ⟨heM, hew⟩ := (example1Graph.partnerW_eq_some_iff hM).1 hp
            rw [PrefInstance.valOptW_some]
            fin_cases e <;> simp [example1Graph] at hew
            · simp [example1Instance]
            · exact absurd heM h3
        rw [example1Instance.voteW_eq_neg_one hlt]
    have hW2_le : example1Instance.voteW M F 2 ≤ if (4 : Fin 5) ∈ M then 0 else -1 := by
      by_cases h4 : (4 : Fin 5) ∈ M
      · simp only [h4, ↓reduceIte]
        have hp : example1Graph.partnerW M 2 = some 4 :=
          (example1Graph.partnerW_eq_some_iff hM).2 ⟨h4, rfl⟩
        rw [example1Instance.voteW_eq_zero_of_eq (hp.trans hpW_F2.symm)]
      · simp only [h4, ↓reduceIte]
        have hlt : example1Instance.valOptW 2 (example1Graph.partnerW M 2) <
            example1Instance.valOptW 2 (example1Graph.partnerW F 2) := by
          rw [hpW_F2, PrefInstance.valOptW_some]
          cases hp : example1Graph.partnerW M 2 with
          | none => rw [PrefInstance.valOptW_none]; simp [example1Instance]; norm_num
          | some e =>
            have ⟨heM, hew⟩ := (example1Graph.partnerW_eq_some_iff hM).1 hp
            rw [PrefInstance.valOptW_some]
            fin_cases e <;> simp [example1Graph] at hew
            · simp [example1Instance]
            · exact absurd heM h4
        rw [example1Instance.voteW_eq_neg_one hlt]
    have hU2_le : example1Instance.voteU M F 2 ≤ if (4 : Fin 5) ∈ M then 0 else 1 := by
      by_cases h4 : (4 : Fin 5) ∈ M
      · simp only [h4, ↓reduceIte]
        have h2not : (2 : Fin 5) ∉ M := fun h2 =>
          absurd (hM.wEnd_inj 2 h2 4 h4 rfl) (by decide)
        have hpM : example1Graph.partnerU M 2 = none := by
          rw [example1Graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heM, heu⟩
          fin_cases e <;> simp [example1Graph] at heu
          exact h2not heM
        have hpF : example1Graph.partnerU F 2 = none := by
          rw [example1Graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heF, heu⟩
          simp only [F, mem_insert, mem_singleton] at heF
          rcases heF with rfl | rfl <;> simp [example1Graph] at heu
        rw [example1Instance.voteU_eq_zero_of_eq (hpM.trans hpF.symm)]
      · simp only [h4, ↓reduceIte]; exact example1Instance.voteU_le_one M F 2
    have hW0_le : example1Instance.voteW M F 0 ≤ if (3 : Fin 5) ∈ M then 0 else 1 := by
      by_cases h3 : (3 : Fin 5) ∈ M
      · simp only [h3, ↓reduceIte]
        have h0not : (0 : Fin 5) ∉ M := fun h0 =>
          absurd (hM.uEnd_inj 0 h0 3 h3 rfl) (by decide)
        have hpM : example1Graph.partnerW M 0 = none := by
          rw [example1Graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heM, hew⟩
          fin_cases e <;> simp [example1Graph] at hew
          exact h0not heM
        have hpF : example1Graph.partnerW F 0 = none := by
          rw [example1Graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heF, hew⟩
          simp only [F, mem_insert, mem_singleton] at heF
          rcases heF with rfl | rfl <;> simp [example1Graph] at hew
        rw [example1Instance.voteW_eq_zero_of_eq (hpM.trans hpF.symm)]
      · simp only [h3, ↓reduceIte]; exact example1Instance.voteW_le_one M F 0
    have hDelta : example1Instance.deltaVote M F =
        (example1Instance.voteU M F 0 + example1Instance.voteU M F 1 +
          example1Instance.voteU M F 2) +
        (example1Instance.voteW M F 0 + example1Instance.voteW M F 1 +
          example1Instance.voteW M F 2) := by
      rw [example1Instance.deltaVote_eq_sum_add, Fin.sum_univ_three, Fin.sum_univ_three]
    by_cases h3 : (3 : Fin 5) ∈ M <;> by_cases h4 : (4 : Fin 5) ∈ M
    · exfalso; apply hneF
      ext e; simp only [F, mem_insert, mem_singleton]
      constructor
      · intro heM
        fin_cases e
        · exact absurd (hM.uEnd_inj 0 heM 3 h3 rfl) (by decide)
        · exact absurd (hM.uEnd_inj 1 heM 4 h4 rfl) (by decide)
        · exact absurd (hM.wEnd_inj 2 heM 4 h4 rfl) (by decide)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    · simp only [h3, h4, ↓reduceIte] at hU0_le hU1_le hW1_le hW2_le hU2_le hW0_le; omega
    · simp only [h3, h4, ↓reduceIte] at hU0_le hU1_le hW1_le hW2_le hU2_le hW0_le; omega
    · simp only [h3, h4, ↓reduceIte] at hU0_le hU1_le hW1_le hW2_le hU2_le hW0_le; omega
  have hUniqPop : ∀ M, example1Instance.IsPopular M → M = F := fun M hM => by
    by_contra hne
    have hlt := hFBeats M hM.isMatching hne
    have hge := hM.delta_nonneg F hF
    linarith
  have hUniqWPop : ∀ M, example1Instance.IsWeaklyPopular M → M = F := fun M hM => by
    by_contra hne
    have hlt := hFBeats M hM.isMatching hne
    have hge := hM.delta_nonneg F hF
    rw [example1Instance.deltaVoteWeak_eq_deltaVote_of_strict hStrictU hStrictW hStrictAcc
      hM.isMatching hF] at hge
    linarith
  exact ⟨hE, hFPop, hFWPop, hUniqPop, hUniqWPop, by decide⟩

/-! ### Example 2 (`main.tex:453-464`): Tightness of the $3/4$ bound -/

/-- Underlying 7-edge path graph of Example 2 (`main.tex:454`). Edges `0..3` are $e_1..e_4$ and
edges `4..6` are $f_1..f_3$. -/
def example2Graph : BipartiteGraph (Fin 4) (Fin 4) (Fin 7) where
  uEnd
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 2
  wEnd
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 3

/-- One-sided-tie $\gamma$-instance (with $\gamma \equiv 1$, matching ordinary weak preferences)
for Example 2 (`main.tex:456`):
$u_i : f_i \succ e_i$ ($i \le 3$), $u_4 : e_4$,
$w_1 : e_1$, $w_2 : f_1 \sim e_2$, $w_3 : f_2 \sim e_3$, $w_4 : f_3 \succ e_4$. -/
def example2Instance : GammaInstance (Fin 4) (Fin 4) (Fin 7) where
  graph := example2Graph
  valU
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 1
    | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => 2
  valW
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => 1
    | ⟨6, _⟩ => 2
  emptyU _ := -1
  emptyW _ := -1
  valU_nonneg e := by fin_cases e <;> norm_num
  valW_nonneg e := by fin_cases e <;> norm_num
  emptyU_nonpos _ := by norm_num
  emptyW_nonpos _ := by norm_num
  gammaU _ := 1
  gammaW _ := 1
  gammaU_pos _ := by norm_num
  gammaW_pos _ := by norm_num

/-- **Example 2** (`main.tex:453-464`): In `example2Instance` (ordinary weak preferences with
one-sided ties on $W$ only), $N = E = \{e_1, e_2, e_3, e_4\}$ is weakly-popular, the duplicated
matching $M' = \{b(f_1), c(f_2), y(f_3)\}$ is stable in $I'$ under the tie-breaking
$f_1 \succ_{w_2} e_2, f_2 \succ_{w_3} e_3$, projects to $M = F = \{f_1, f_2, f_3\}$, and
satisfies $4|F| = 3|E|$. -/
theorem example2_tight_three_fourths :
    let E : Finset (Fin 7) := {0, 1, 2, 3}
    let F : Finset (Fin 7) := {4, 5, 6}
    let M' : Finset (DupEdge (Fin 7)) := {⟨.b, 4⟩, ⟨.c, 5⟩, ⟨.y, 6⟩}
    let tie : Fin 7 → ℕ := fun i => i.val
    have htie : Function.Injective tie := fun _ _ h => Fin.ext h
    (∀ e₁ e₂ : Fin 7, e₁ ≠ e₂ → example2Graph.uEnd e₁ = example2Graph.uEnd e₂ →
      example2Instance.valU e₁ ≠ example2Instance.valU e₂) ∧
    example2Instance.toPrefInstance.IsWeaklyPopular E ∧
    (dupStrictPref example2Instance tie tie htie htie).IsStrictStable M' ∧
    projectMatching M' = F ∧
    4 * F.card = 3 * E.card := by
  let E : Finset (Fin 7) := {0, 1, 2, 3}
  let F : Finset (Fin 7) := {4, 5, 6}
  let M' : Finset (DupEdge (Fin 7)) := {⟨.b, 4⟩, ⟨.c, 5⟩, ⟨.y, 6⟩}
  let tie : Fin 7 → ℕ := fun i => i.val
  have htie : Function.Injective tie := fun _ _ h => Fin.ext h
  have hOneSided : ∀ e₁ e₂ : Fin 7, e₁ ≠ e₂ →
      example2Graph.uEnd e₁ = example2Graph.uEnd e₂ →
      example2Instance.valU e₁ ≠ example2Instance.valU e₂ := by
    intro e₁ e₂ hne hu
    fin_cases e₁ <;> fin_cases e₂ <;> simp [example2Graph] at hu <;>
      first | exact absurd rfl hne | (simp [example2Instance])
  have hE : example2Graph.IsMatching E := isMatching_of_decide _ _ (by decide) (by decide)
  have hpU_E : ∀ i : Fin 4, example2Graph.partnerU E i = some ⟨i.val, by omega⟩ := by
    intro i; apply (example2Graph.partnerU_eq_some_iff hE).2
    fin_cases i <;> exact ⟨by simp [E], rfl⟩
  have hpW_E : ∀ i : Fin 4, example2Graph.partnerW E i = some ⟨i.val, by omega⟩ := by
    intro i; apply (example2Graph.partnerW_eq_some_iff hE).2
    fin_cases i <;> exact ⟨by simp [E], rfl⟩
  have hEWPop : example2Instance.toPrefInstance.IsWeaklyPopular E := by
    refine ⟨hE, fun N hN => ?_⟩
    rw [example2Instance.toPrefInstance.deltaVoteWeak_eq_sum_add,
        Fin.sum_univ_four, Fin.sum_univ_four]
    have hPair0 : example2Instance.toPrefInstance.voteWeakU E N 0 +
        example2Instance.toPrefInstance.voteWeakW E N 0 ≥ 0 := by
      by_cases h0 : (0 : Fin 7) ∈ N
      · have hpu := (example2Graph.partnerU_eq_some_iff hN).2 ⟨h0, rfl⟩
        have hpw := (example2Graph.partnerW_eq_some_iff hN).2 ⟨h0, rfl⟩
        rw [example2Instance.toPrefInstance.voteWeakU_eq_zero_of_eq ((hpU_E 0).trans hpu.symm),
            example2Instance.toPrefInstance.voteWeakW_eq_zero_of_eq ((hpW_E 0).trans hpw.symm)]
        omega
      · have hpw : example2Graph.partnerW N 0 = none := by
          rw [example2Graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e, heN, hew⟩; fin_cases e <;> simp [example2Graph] at hew; exact h0 heN
        have hw1 := example2Instance.toPrefInstance.voteWeakW_of_some_none (hpW_E 0) hpw
        have hu := example2Instance.toPrefInstance.neg_one_le_voteWeakU E N 0
        omega
    have hPair1 : example2Instance.toPrefInstance.voteWeakU E N 1 +
        example2Instance.toPrefInstance.voteWeakW E N 1 ≥ 0 := by
      by_cases h1 : (1 : Fin 7) ∈ N
      · have hpu := (example2Graph.partnerU_eq_some_iff hN).2 ⟨h1, rfl⟩
        have hpw := (example2Graph.partnerW_eq_some_iff hN).2 ⟨h1, rfl⟩
        rw [example2Instance.toPrefInstance.voteWeakU_eq_zero_of_eq ((hpU_E 1).trans hpu.symm),
            example2Instance.toPrefInstance.voteWeakW_eq_zero_of_eq ((hpW_E 1).trans hpw.symm)]
        omega
      · have hw1 : example2Instance.toPrefInstance.voteWeakW E N 1 = 1 := by
          cases hpw : example2Graph.partnerW N 1 with
          | none => exact example2Instance.toPrefInstance.voteWeakW_of_some_none (hpW_E 1) hpw
          | some e =>
            have ⟨heN, hew⟩ := (example2Graph.partnerW_eq_some_iff hN).1 hpw
            have hne : (1 : Fin 7) ≠ e := fun h => h1 (h ▸ heN)
            apply example2Instance.toPrefInstance.voteWeakW_eq_one
            · change example2Graph.partnerW E 1 ≠ example2Graph.partnerW N 1
              rw [hpW_E 1, hpw]; exact fun h => hne (Option.some.inj h)
            · change example2Instance.valOptW 1 (example2Graph.partnerW N 1) ≤
                example2Instance.valOptW 1 (example2Graph.partnerW E 1)
              rw [hpW_E 1, hpw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
              fin_cases e <;> simp [example2Graph] at hew <;>
                first | exact absurd rfl hne | (simp [example2Instance])
        have hu := example2Instance.toPrefInstance.neg_one_le_voteWeakU E N 1
        omega
    have hPair2 : example2Instance.toPrefInstance.voteWeakU E N 2 +
        example2Instance.toPrefInstance.voteWeakW E N 2 ≥ 0 := by
      by_cases h2 : (2 : Fin 7) ∈ N
      · have hpu := (example2Graph.partnerU_eq_some_iff hN).2 ⟨h2, rfl⟩
        have hpw := (example2Graph.partnerW_eq_some_iff hN).2 ⟨h2, rfl⟩
        rw [example2Instance.toPrefInstance.voteWeakU_eq_zero_of_eq ((hpU_E 2).trans hpu.symm),
            example2Instance.toPrefInstance.voteWeakW_eq_zero_of_eq ((hpW_E 2).trans hpw.symm)]
        omega
      · have hw1 : example2Instance.toPrefInstance.voteWeakW E N 2 = 1 := by
          cases hpw : example2Graph.partnerW N 2 with
          | none => exact example2Instance.toPrefInstance.voteWeakW_of_some_none (hpW_E 2) hpw
          | some e =>
            have ⟨heN, hew⟩ := (example2Graph.partnerW_eq_some_iff hN).1 hpw
            have hne : (2 : Fin 7) ≠ e := fun h => h2 (h ▸ heN)
            apply example2Instance.toPrefInstance.voteWeakW_eq_one
            · change example2Graph.partnerW E 2 ≠ example2Graph.partnerW N 2
              rw [hpW_E 2, hpw]; exact fun h => hne (Option.some.inj h)
            · change example2Instance.valOptW 2 (example2Graph.partnerW N 2) ≤
                example2Instance.valOptW 2 (example2Graph.partnerW E 2)
              rw [hpW_E 2, hpw, PrefInstance.valOptW_some, PrefInstance.valOptW_some]
              fin_cases e <;> simp [example2Graph] at hew <;>
                first | exact absurd rfl hne | (simp [example2Instance])
        have hu := example2Instance.toPrefInstance.neg_one_le_voteWeakU E N 2
        omega
    have hPair3 : example2Instance.toPrefInstance.voteWeakU E N 3 +
        example2Instance.toPrefInstance.voteWeakW E N 3 ≥ 0 := by
      by_cases h3 : (3 : Fin 7) ∈ N
      · have hpu := (example2Graph.partnerU_eq_some_iff hN).2 ⟨h3, rfl⟩
        have hpw := (example2Graph.partnerW_eq_some_iff hN).2 ⟨h3, rfl⟩
        rw [example2Instance.toPrefInstance.voteWeakU_eq_zero_of_eq ((hpU_E 3).trans hpu.symm),
            example2Instance.toPrefInstance.voteWeakW_eq_zero_of_eq ((hpW_E 3).trans hpw.symm)]
        omega
      · have hpu : example2Graph.partnerU N 3 = none := by
          rw [example2Graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e, heN, heu⟩; fin_cases e <;> simp [example2Graph] at heu; exact h3 heN
        have hu1 := example2Instance.toPrefInstance.voteWeakU_of_some_none (hpU_E 3) hpu
        have hw := example2Instance.toPrefInstance.neg_one_le_voteWeakW E N 3
        omega
    omega
  have hM' : (dupGraph example2Graph).IsMatching M' := by
    constructor
    · intro d₁ h₁ d₂ h₂ h
      simp only [M', mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
        first | rfl | (simp only [dupGraph_uEnd, example2Graph] at h; exact absurd h (by decide))
    · intro d₁ h₁ d₂ h₂ h
      simp only [M', mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
        first | rfl | (simp only [dupGraph_wEnd, example2Graph] at h; exact absurd h (by decide))
  have hpu0 : (dupGraph example2Graph).partnerU M' 0 = some ⟨.b, 4⟩ :=
    ((dupGraph example2Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpu1 : (dupGraph example2Graph).partnerU M' 1 = some ⟨.c, 5⟩ :=
    ((dupGraph example2Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpu2 : (dupGraph example2Graph).partnerU M' 2 = some ⟨.y, 6⟩ :=
    ((dupGraph example2Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw1 : (dupGraph example2Graph).partnerW M' 1 = some ⟨.b, 4⟩ :=
    ((dupGraph example2Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw2 : (dupGraph example2Graph).partnerW M' 2 = some ⟨.c, 5⟩ :=
    ((dupGraph example2Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw3 : (dupGraph example2Graph).partnerW M' 3 = some ⟨.y, 6⟩ :=
    ((dupGraph example2Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hStab : (dupStrictPref example2Instance tie tie htie htie).IsStrictStable M' := by
    refine ⟨hM', fun ⟨cp, e⟩ ⟨hnotM', hu, hw⟩ => ?_⟩
    fin_cases e
    · change (dupStrictPref example2Instance tie tie htie htie).uPrefersOpt ⟨cp, 0⟩
        ((dupGraph example2Graph).partnerU M' 0) at hu
      rw [hpu0] at hu
      exact dupUKey_le_of_lex (by
        cases cp <;> simp [example2Instance, tie]; norm_num) hu
    · change (dupStrictPref example2Instance tie tie htie htie).uPrefersOpt ⟨cp, 1⟩
        ((dupGraph example2Graph).partnerU M' 1) at hu
      change (dupStrictPref example2Instance tie tie htie htie).wPrefersOpt ⟨cp, 1⟩
        ((dupGraph example2Graph).partnerW M' 1) at hw
      rw [hpu1] at hu; rw [hpw1] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex
          (by simp [example2Instance, tie]) hw
      · exact dupUKey_le_of_lex
          (by simp [example2Instance]) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example2Instance tie tie htie htie).uPrefersOpt ⟨cp, 2⟩
        ((dupGraph example2Graph).partnerU M' 2) at hu
      change (dupStrictPref example2Instance tie tie htie htie).wPrefersOpt ⟨cp, 2⟩
        ((dupGraph example2Graph).partnerW M' 2) at hw
      rw [hpu2] at hu; rw [hpw2] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex
          (by simp [example2Instance]) hw
      · exact dupWKey_le_of_lex
          (by simp [example2Instance, tie]) hw
      · exact dupUKey_le_of_lex
          (by simp [example2Instance]; norm_num) hu
      · exact dupUKey_le_of_lex
          (by simp [example2Instance]) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example2Instance tie tie htie htie).wPrefersOpt ⟨cp, 3⟩
        ((dupGraph example2Graph).partnerW M' 3) at hw
      rw [hpw3] at hw
      exact dupWKey_le_of_lex (by
        cases cp <;> simp [example2Instance, tie]; norm_num) hw
    · change (dupStrictPref example2Instance tie tie htie htie).uPrefersOpt ⟨cp, 4⟩
        ((dupGraph example2Graph).partnerU M' 0) at hu
      change (dupStrictPref example2Instance tie tie htie htie).wPrefersOpt ⟨cp, 4⟩
        ((dupGraph example2Graph).partnerW M' 1) at hw
      rw [hpu0] at hu; rw [hpw1] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact hnotM' (by simp [M'])
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example2Instance tie tie htie htie).uPrefersOpt ⟨cp, 5⟩
        ((dupGraph example2Graph).partnerU M' 1) at hu
      change (dupStrictPref example2Instance tie tie htie htie).wPrefersOpt ⟨cp, 5⟩
        ((dupGraph example2Graph).partnerW M' 2) at hw
      rw [hpu1] at hu; rw [hpw2] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex
          (by simp [example2Instance]) hw
      · exact hnotM' (by simp [M'])
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example2Instance tie tie htie htie).uPrefersOpt ⟨cp, 6⟩
        ((dupGraph example2Graph).partnerU M' 2) at hu
      change (dupStrictPref example2Instance tie tie htie htie).wPrefersOpt ⟨cp, 6⟩
        ((dupGraph example2Graph).partnerW M' 3) at hw
      rw [hpu2] at hu; rw [hpw3] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact hnotM' (by simp [M'])
      · exact dupUKey_le_of_lex (by simp) hu
  have hProj : projectMatching M' = F := by
    ext e; simp only [mem_projectMatching_iff, M', F, mem_insert, mem_singleton, DupEdge.mk.injEq]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨.b, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨.c, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨.y, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  exact ⟨hOneSided, hEWPop, hStab, hProj, by decide⟩

/-! ### Example 3 (`main.tex:466-474`): Tightness of the $4/5$ bound -/

/-- Underlying 9-edge path graph of Example 3 (`main.tex:467`). Edges `0..4` are $e_1..e_5$ and
edges `5..8` are $f_1..f_4$. -/
def example3Graph : BipartiteGraph (Fin 5) (Fin 5) (Fin 9) where
  uEnd
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4
    | ⟨5, _⟩ => 0 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 3
  wEnd
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4
    | ⟨5, _⟩ => 1 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 4

/-- One-sided-tie $\gamma$-instance (with $\gamma \equiv 1$, matching ordinary weak preferences)
for Example 3 (`main.tex:469`):
$u_1: f_1 \succ e_1$, $u_2: f_2 \succ e_2$, $u_3: f_3 \succ e_3$, $u_4: e_4 \succ f_4$, $u_5: e_5$;
$w_1: e_1$, $w_2: f_1 \sim e_2$, $w_3: f_2 \sim e_3$, $w_4: f_3 \sim e_4$, $w_5: f_4 \succ e_5$. -/
def example3Instance : GammaInstance (Fin 5) (Fin 5) (Fin 9) where
  graph := example3Graph
  valU
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ | ⟨8, _⟩ => 1
    | ⟨3, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => 2
  valW
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => 1
    | ⟨8, _⟩ => 2
  emptyU _ := -1
  emptyW _ := -1
  valU_nonneg e := by fin_cases e <;> norm_num
  valW_nonneg e := by fin_cases e <;> norm_num
  emptyU_nonpos _ := by norm_num
  emptyW_nonpos _ := by norm_num
  gammaU _ := 1
  gammaW _ := 1
  gammaU_pos _ := by norm_num
  gammaW_pos _ := by norm_num

/-- Counterexample to the literal copy choice $M'(f_3) = x(f_3)$ in Example 3 (`main.tex:473`):
$M'_{\text{lit}} = \{b(f_1), c(f_2), x(f_3), y(f_4)\}$ is NOT stable in $I'$ because $y(e_4)$
blocks it for any tie-breaking function. -/
theorem example3_literal_witness_not_stable (tieU tieW : Fin 9 → ℕ)
    (htieU : Function.Injective tieU) (htieW : Function.Injective tieW) :
    let M' : Finset (DupEdge (Fin 9)) := {⟨.b, 5⟩, ⟨.c, 6⟩, ⟨.x, 7⟩, ⟨.y, 8⟩}
    ¬ (dupStrictPref example3Instance tieU tieW htieU htieW).IsStrictStable M' := by
  intro M' hStab
  have hM' := hStab.isMatching
  have hdu : (dupGraph example3Graph).partnerU M' (example3Graph.uEnd 3) = some ⟨.y, 8⟩ :=
    ((dupGraph example3Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hdw : (dupGraph example3Graph).partnerW M' (example3Graph.wEnd 3) = some ⟨.x, 7⟩ :=
    ((dupGraph example3Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hnotM' : (⟨.y, 3⟩ : DupEdge (Fin 9)) ∉ M' := by simp [M']
  have hu : dupUKey example3Instance tieU ⟨.y, 8⟩ < dupUKey example3Instance tieU ⟨.y, 3⟩ :=
    dupUKey_lt_of_score_lt rfl (by simp [example3Instance])
  have hw : dupWKey example3Instance tieW ⟨.x, 7⟩ < dupWKey example3Instance tieW ⟨.y, 3⟩ :=
    dupWKey_lt_of_tier_lt example3Instance tieW (by simp)
  exact hStab.no_blocking ⟨.y, 3⟩ ⟨hnotM', by
    change (dupStrictPref example3Instance tieU tieW htieU htieW).uPrefersOpt ⟨.y, 3⟩
      ((dupGraph example3Graph).partnerU M' (example3Graph.uEnd 3))
    rw [hdu]; exact hu, by
    change (dupStrictPref example3Instance tieU tieW htieU htieW).wPrefersOpt ⟨.y, 3⟩
      ((dupGraph example3Graph).partnerW M' (example3Graph.wEnd 3))
    rw [hdw]; exact hw⟩

/-- **Example 3 (repaired witness)** (`main.tex:466-474`): In `example3Instance` (ordinary weak
preferences with one-sided ties on $W$ only), $N = E = \{e_1, \dots, e_5\}$ is weakly stable, the
repaired duplicated matching $M' = \{b(f_1), c(f_2), y(f_3), y(f_4)\}$ is stable in $I'$ under
the tie-breaking $f_1 \succ_{w_2} e_2, f_2 \succ_{w_3} e_3, f_3 \succ_{w_4} e_4$, projects to
$M = F = \{f_1, f_2, f_3, f_4\}$, and satisfies $5|F| = 4|E|$. -/
theorem example3_tight_four_fifths :
    let E : Finset (Fin 9) := {0, 1, 2, 3, 4}
    let F : Finset (Fin 9) := {5, 6, 7, 8}
    let M' : Finset (DupEdge (Fin 9)) := {⟨.b, 5⟩, ⟨.c, 6⟩, ⟨.y, 7⟩, ⟨.y, 8⟩}
    let tie : Fin 9 → ℕ := fun i => i.val
    have htie : Function.Injective tie := fun _ _ h => Fin.ext h
    (∀ e₁ e₂ : Fin 9, e₁ ≠ e₂ → example3Graph.uEnd e₁ = example3Graph.uEnd e₂ →
      example3Instance.valU e₁ ≠ example3Instance.valU e₂) ∧
    example3Instance.toPrefInstance.IsWeaklyStable E ∧
    (dupStrictPref example3Instance tie tie htie htie).IsStrictStable M' ∧
    projectMatching M' = F ∧
    5 * F.card = 4 * E.card := by
  let E : Finset (Fin 9) := {0, 1, 2, 3, 4}
  let F : Finset (Fin 9) := {5, 6, 7, 8}
  let M' : Finset (DupEdge (Fin 9)) := {⟨.b, 5⟩, ⟨.c, 6⟩, ⟨.y, 7⟩, ⟨.y, 8⟩}
  let tie : Fin 9 → ℕ := fun i => i.val
  have htie : Function.Injective tie := fun _ _ h => Fin.ext h
  have hOneSided : ∀ e₁ e₂ : Fin 9, e₁ ≠ e₂ →
      example3Graph.uEnd e₁ = example3Graph.uEnd e₂ →
      example3Instance.valU e₁ ≠ example3Instance.valU e₂ := by
    intro e₁ e₂ hne hu
    fin_cases e₁ <;> fin_cases e₂ <;> simp [example3Graph] at hu <;>
      first | exact absurd rfl hne | (simp [example3Instance])
  have hE : example3Graph.IsMatching E := isMatching_of_decide _ _ (by decide) (by decide)
  have hpU_E : ∀ i : Fin 5, example3Graph.partnerU E i = some ⟨i.val, by omega⟩ := by
    intro i; apply (example3Graph.partnerU_eq_some_iff hE).2
    fin_cases i <;> exact ⟨by simp [E], rfl⟩
  have hpW_E : ∀ i : Fin 5, example3Graph.partnerW E i = some ⟨i.val, by omega⟩ := by
    intro i; apply (example3Graph.partnerW_eq_some_iff hE).2
    fin_cases i <;> exact ⟨by simp [E], rfl⟩
  have hEWStab : example3Instance.toPrefInstance.IsWeaklyStable E := by
    refine ⟨hE, fun e ⟨heNotE, hu, hw⟩ => ?_⟩
    fin_cases e
    · exact heNotE (by simp [E])
    · exact heNotE (by simp [E])
    · exact heNotE (by simp [E])
    · exact heNotE (by simp [E])
    · exact heNotE (by simp [E])
    · change example3Instance.valOptW 1 (example3Graph.partnerW E 1) <
        example3Instance.valW 5 at hw
      rw [hpW_E 1, PrefInstance.valOptW_some] at hw
      simp [example3Instance] at hw
    · change example3Instance.valOptW 2 (example3Graph.partnerW E 2) <
        example3Instance.valW 6 at hw
      rw [hpW_E 2, PrefInstance.valOptW_some] at hw
      simp [example3Instance] at hw
    · change example3Instance.valOptW 3 (example3Graph.partnerW E 3) <
        example3Instance.valW 7 at hw
      rw [hpW_E 3, PrefInstance.valOptW_some] at hw
      simp [example3Instance] at hw
    · change example3Instance.valOptU 3 (example3Graph.partnerU E 3) <
        example3Instance.valU 8 at hu
      rw [hpU_E 3, PrefInstance.valOptU_some] at hu
      simp [example3Instance] at hu
  have hM' : (dupGraph example3Graph).IsMatching M' := by
    constructor
    · intro d₁ h₁ d₂ h₂ h
      simp only [M', mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [dupGraph_uEnd, example3Graph] at h; exact absurd h (by decide))
    · intro d₁ h₁ d₂ h₂ h
      simp only [M', mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        first | rfl | (simp only [dupGraph_wEnd, example3Graph] at h; exact absurd h (by decide))
  have hpu0 : (dupGraph example3Graph).partnerU M' 0 = some ⟨.b, 5⟩ :=
    ((dupGraph example3Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpu1 : (dupGraph example3Graph).partnerU M' 1 = some ⟨.c, 6⟩ :=
    ((dupGraph example3Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpu2 : (dupGraph example3Graph).partnerU M' 2 = some ⟨.y, 7⟩ :=
    ((dupGraph example3Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpu3 : (dupGraph example3Graph).partnerU M' 3 = some ⟨.y, 8⟩ :=
    ((dupGraph example3Graph).partnerU_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw1 : (dupGraph example3Graph).partnerW M' 1 = some ⟨.b, 5⟩ :=
    ((dupGraph example3Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw2 : (dupGraph example3Graph).partnerW M' 2 = some ⟨.c, 6⟩ :=
    ((dupGraph example3Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw3 : (dupGraph example3Graph).partnerW M' 3 = some ⟨.y, 7⟩ :=
    ((dupGraph example3Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hpw4 : (dupGraph example3Graph).partnerW M' 4 = some ⟨.y, 8⟩ :=
    ((dupGraph example3Graph).partnerW_eq_some_iff hM').2 ⟨by simp [M'], rfl⟩
  have hStab : (dupStrictPref example3Instance tie tie htie htie).IsStrictStable M' := by
    refine ⟨hM', fun ⟨cp, e⟩ ⟨hnotM', hu, hw⟩ => ?_⟩
    fin_cases e
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 0⟩
        ((dupGraph example3Graph).partnerU M' 0) at hu
      rw [hpu0] at hu
      exact dupUKey_le_of_lex (by
        cases cp <;> simp [example3Instance, tie]; norm_num) hu
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 1⟩
        ((dupGraph example3Graph).partnerU M' 1) at hu
      change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 1⟩
        ((dupGraph example3Graph).partnerW M' 1) at hw
      rw [hpu1] at hu; rw [hpw1] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex
          (by simp [example3Instance, tie]) hw
      · exact dupUKey_le_of_lex
          (by simp [example3Instance]) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 2⟩
        ((dupGraph example3Graph).partnerU M' 2) at hu
      change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 2⟩
        ((dupGraph example3Graph).partnerW M' 2) at hw
      rw [hpu2] at hu; rw [hpw2] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex
          (by simp [example3Instance]) hw
      · exact dupWKey_le_of_lex
          (by simp [example3Instance, tie]) hw
      · exact dupUKey_le_of_lex
          (by simp [example3Instance]; norm_num) hu
      · exact dupUKey_le_of_lex
          (by simp [example3Instance]) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 3⟩
        ((dupGraph example3Graph).partnerU M' 3) at hu
      change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 3⟩
        ((dupGraph example3Graph).partnerW M' 3) at hw
      rw [hpu3] at hu; rw [hpw3] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex
          (by simp [example3Instance, tie]) hw
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 4⟩
        ((dupGraph example3Graph).partnerW M' 4) at hw
      rw [hpw4] at hw
      exact dupWKey_le_of_lex (by
        cases cp <;> simp [example3Instance, tie]; norm_num) hw
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 5⟩
        ((dupGraph example3Graph).partnerU M' 0) at hu
      change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 5⟩
        ((dupGraph example3Graph).partnerW M' 1) at hw
      rw [hpu0] at hu; rw [hpw1] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact hnotM' (by simp [M'])
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 6⟩
        ((dupGraph example3Graph).partnerU M' 1) at hu
      change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 6⟩
        ((dupGraph example3Graph).partnerW M' 2) at hw
      rw [hpu1] at hu; rw [hpw2] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex
          (by simp [example3Instance]) hw
      · exact hnotM' (by simp [M'])
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 7⟩
        ((dupGraph example3Graph).partnerU M' 2) at hu
      change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 7⟩
        ((dupGraph example3Graph).partnerW M' 3) at hw
      rw [hpu2] at hu; rw [hpw3] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact hnotM' (by simp [M'])
      · exact dupUKey_le_of_lex (by simp) hu
    · change (dupStrictPref example3Instance tie tie htie htie).uPrefersOpt ⟨cp, 8⟩
        ((dupGraph example3Graph).partnerU M' 3) at hu
      change (dupStrictPref example3Instance tie tie htie htie).wPrefersOpt ⟨cp, 8⟩
        ((dupGraph example3Graph).partnerW M' 4) at hw
      rw [hpu3] at hu; rw [hpw4] at hw
      cases cp
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact dupWKey_le_of_lex (by simp) hw
      · exact hnotM' (by simp [M'])
      · exact dupUKey_le_of_lex (by simp) hu
  have hProj : projectMatching M' = F := by
    ext e; simp only [mem_projectMatching_iff, M', F, mem_insert, mem_singleton, DupEdge.mk.injEq]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨.b, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨.c, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨.y, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨.y, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  exact ⟨hOneSided, hEWStab, hStab, hProj, by decide⟩

end

end Papers.arxiv_2310_12269
