module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braden L. Crimmins, J. Alex Halderman,
   Bradley Sturt, "Improving the Security of United States Elections with Robust Optimization",
   arXiv:2308.02306 (v2), https://arxiv.org/abs/2308.02306v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2308_02306.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Robust Logic and Accuracy Testing: Swap Detection Characterization

Formalizes Section 3.4 (structural characterization of swap detection and `(RO-Σ)` feasibility,
existence of feasible and optimal `(RO-Σ)` test decks) and the motivating two-contest example
(Figures 2 and 3) from Crimmins, Halderman, and Sturt (`arXiv:2308.02306v2`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle.swapTally_ne_honestTally_iff`: necessary and sufficient
  conditions for `T^σ(β) ≠ T*(β)` on overvote-free decks (`thm:diff_votes`).
- `Papers.arxiv_2308_02306.BallotStyle.isFeasibleROSwap_iff`: characterization of feasible
  solutions `(B, β_1, …, β_B)` for `(RO-Σ)` (`cor:diff_votes`).
- `Papers.arxiv_2308_02306.BallotStyle.exists_isFeasibleROSwap` and
  `BallotStyle.exists_isOptimalROSwap`: existence of feasible and minimum-length `(RO-Σ)` decks.
- `Papers.arxiv_2308_02306.exampleTwoContestStyle` and `exampleSixBallotDeck`: two-contest
  presidential/senatorial heuristic test deck and swap-detection checks (`fig:testdeck`,
  `fig:latesting_simpleexample`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v2`), lines 285–350
  (`fig:testdeck`, `fig:latesting_simpleexample`) and lines 535–561 (`sec:math:discussion`,
  `thm:diff_votes`, `cor:diff_votes`), with proof of `thm:diff_votes` at lines 1481–1515.

## Formalization Notes

- In the illustrative schematic Figure 3 (`main.tex` lines 320–350, `figures/sarah_example_1.pdf`
  and `figures/sarah_example_2.pdf` of `arXiv:2308.02306v2`), for the six-ballot deck of Figure 2
  (`honestTally = ![1, 2, 3, 1, 2]` on Washington, Jefferson, Adams, Lincoln, Clay):
  1. Under Figure 3(a)'s cross-contest transposition `Equiv.swap 1 3` (`exampleFig3aPerm`), ballots
     `1` and `2` (`{1, 4}`) incur senatorial overvotes (crossed out in the center diagram of
     `sarah_example_1.pdf`), so Clay's machine tally is `0` (`swapTally = ![0, 0, 3, 0, 0]`,
     `exampleSixBallotDeck_swapTally_fig3a`) rather than `2` as printed in the right-hand output
     box of `sarah_example_1.pdf` and omitted in caption `main.tex:348`.
  2. Under Figure 3(b)'s overvote-free 3-cycle `1 ↦ 4 ↦ 3 ↦ 1` (`exampleFig3bPerm`, where target
     `1` maps to Lincoln `3`, target `3` maps to Clay `4`, and target `4` maps to Jefferson `1`),
     Jefferson receives 2 votes on ballots `1` and `2` (`swapTally = ![1, 2, 3, 2, 1]`,
     `exampleSixBallotDeck_swapTally_fig3b`), equal to `honestTally` (`2`) rather than `1` as
     printed in the right-hand output box of `sarah_example_2.pdf` and listed in caption
     `main.tex:348`.
  In both cases `swapTally ≠ honestTally`, so both misconfigurations are detected as stated. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_02306

section Characterization

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Sum of raw target counts over `Cand` is invariant under any candidate permutation `σ`. -/
theorem sum_voteCount_comp_perm {B : ℕ} (β : Fin B → Finset Cand) (σ : Equiv.Perm Cand) :
    ∑ i : Cand, voteCount β (σ i) = ∑ i : Cand, voteCount β i :=
  Equiv.sum_comp σ (voteCount β)

/-- Sum of `T^σ_i` is bounded above by the sum of `T*_i` on any overvote-free deck. -/
theorem sum_swapTally_le_sum_honestTally (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {B : ℕ} {β : Fin B → Finset Cand}
    (hβ : ∀ b : Fin B, β b ∈ S.validBallots) :
    ∑ i : Cand, S.swapTally σ β i ≤ ∑ i : Cand, S.honestTally β i := by
  classical
  have hhon : ∑ i : Cand, S.honestTally β i = ∑ i : Cand, voteCount β (σ i) := by
    calc
      ∑ i : Cand, S.honestTally β i = ∑ i : Cand, voteCount β i :=
        Finset.sum_congr rfl fun i _ ↦ S.honestTally_eq_voteCount hβ i
      _ = ∑ i : Cand, voteCount β (σ i) := (sum_voteCount_comp_perm β σ).symm
  rw [hhon]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [S.swapTally_eq_sum_ite σ β i, voteCount_eq_sum_ite]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd h₁.1 h₂
  · exact Nat.zero_le 1
  · exact le_rfl

/-- Exact equality characterization `T^σ(β) = T*(β)` on an overvote-free deck for any candidate
permutation `σ`. -/
theorem swapTally_eq_honestTally_iff (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (σ : Equiv.Perm Cand) :
    S.swapTally σ β = S.honestTally β ↔
      (∀ i : Cand, voteCount β i = voteCount β (σ i)) ∧
        (∀ (c : Contest) (b : Fin B), S.swapContestCount σ c (β b) ≤ S.maxVotes c) := by
  classical
  constructor
  · intro heq
    have hsum_eq :
        ∑ i : Cand, S.swapTally σ β i = ∑ i : Cand, voteCount β (σ i) := by
      calc
        ∑ i : Cand, S.swapTally σ β i = ∑ i : Cand, S.honestTally β i := by rw [heq]
        _ = ∑ i : Cand, voteCount β i :=
          Finset.sum_congr rfl fun i _ ↦ S.honestTally_eq_voteCount hβ i
        _ = ∑ i : Cand, voteCount β (σ i) := (sum_voteCount_comp_perm β σ).symm
    have hterm_le : ∀ i : Cand, S.swapTally σ β i ≤ voteCount β (σ i) := by
      intro i
      rw [S.swapTally_eq_sum_ite σ β i, voteCount_eq_sum_ite]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      split_ifs with h₁ h₂ <;> simp_all
    have hterm_eq : ∀ i ∈ (Finset.univ : Finset Cand),
        S.swapTally σ β i = voteCount β (σ i) :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_le i).mp hsum_eq
    have hno_overvote :
        ∀ (c : Contest) (b : Fin B), S.swapContestCount σ c (β b) ≤ S.maxVotes c := by
      intro c b
      by_contra hgt
      rw [not_le] at hgt
      have hpos : 0 < S.swapContestCount σ c (β b) :=
        lt_of_le_of_lt (Nat.zero_le _) hgt
      rw [swapContestCount_eq_card_filter, Finset.card_pos] at hpos
      obtain ⟨j, hj⟩ := hpos
      rw [Finset.mem_filter] at hj
      have hj_contest : S.contestOf j = c := S.contestOf_eq_iff.mpr hj.1
      have hballot_le : ∀ b' : Fin B,
          (if σ j ∈ β b' ∧
              S.swapContestCount σ (S.contestOf j) (β b') ≤ S.maxVotes (S.contestOf j)
            then 1 else 0) ≤ (if σ j ∈ β b' then 1 else 0) := by
        intro b'
        split_ifs with h₁ h₂ <;> simp_all
      have hballot_eq :=
        (Finset.sum_eq_sum_iff_of_le fun b' _ ↦ hballot_le b').mp (by
          have hj_eq := hterm_eq j (Finset.mem_univ j)
          rw [S.swapTally_eq_sum_ite σ β j, voteCount_eq_sum_ite] at hj_eq
          exact hj_eq)
      have hb := hballot_eq b (Finset.mem_univ b)
      rw [hj_contest] at hb
      have hnot : ¬ S.swapContestCount σ c (β b) ≤ S.maxVotes c := not_le.mpr hgt
      simp [hj.2, hnot] at hb
    refine ⟨fun i ↦ ?_, hno_overvote⟩
    have hi_eq : S.swapTally σ β i = S.honestTally β i := congr_fun heq i
    rw [S.honestTally_eq_voteCount hβ i] at hi_eq
    exact hi_eq.symm.trans (hterm_eq i (Finset.mem_univ i))
  · rintro ⟨hvotes, hover⟩
    ext i
    rw [S.swapTally_eq_sum_ite σ β i, S.honestTally_eq_voteCount hβ i, hvotes i,
      voteCount_eq_sum_ite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hle := hover (S.contestOf i) b
    by_cases hm : σ i ∈ β b <;> simp [hm, hle]

/-- For an overvote-free deck `β_1, …, β_B ∈ ℬ` and any candidate permutation `σ`, the machine
outputs satisfy `T^σ(β) ≠ T*(β)` if and only if either some candidate `i` and `σ(i)` receive
different numbers of selections or some ballot induces an overvote under `σ` (`thm:diff_votes`). -/
theorem swapTally_ne_honestTally_iff (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (σ : Equiv.Perm Cand) :
    S.swapTally σ β ≠ S.honestTally β ↔
      (∃ i : Cand, voteCount β i ≠ voteCount β (σ i)) ∨
        (∃ (c : Contest) (b : Fin B), S.maxVotes c < S.swapContestCount σ c (β b)) := by
  rw [ne_eq, S.swapTally_eq_honestTally_iff hβ σ, not_and_or]
  simp only [not_forall, not_le]

/-- Characterization of feasible solutions `(B, β_1, …, β_B)` for `(RO-Σ)` in terms of candidate
vote-count mismatches and swap-induced overvotes (`cor:diff_votes`). -/
theorem isFeasibleROSwap_iff (S : BallotStyle Cand Contest) (B : ℕ)
    (β : Fin B → Finset Cand) :
    S.IsFeasibleROSwap B β ↔
      0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
        ∀ σ ∈ swapSet Cand,
          (∃ i : Cand, voteCount β i ≠ voteCount β (σ i)) ∨
            (∃ (c : Contest) (b : Fin B), S.maxVotes c < S.swapContestCount σ c (β b)) := by
  rw [isFeasibleROSwap_def]
  constructor
  · rintro ⟨hB, hval, hdet⟩
    exact ⟨hB, hval, fun σ hσ ↦ (S.swapTally_ne_honestTally_iff hval σ).mp (hdet σ hσ)⟩
  · rintro ⟨hB, hval, hcond⟩
    exact ⟨hB, hval, fun σ hσ ↦ (S.swapTally_ne_honestTally_iff hval σ).mpr (hcond σ hσ)⟩

/-- Any positive-length overvote-free deck assigning pairwise distinct vote counts across all
candidates is feasible for `(RO-Σ)`. -/
theorem isFeasibleROSwap_of_injective_voteCount (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hB : 0 < B) (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (hinj : Function.Injective (voteCount β)) :
    S.IsFeasibleROSwap B β := by
  rw [S.isFeasibleROSwap_iff]
  refine ⟨hB, hβ, fun σ hσ ↦ Or.inl ?_⟩
  obtain ⟨i, hi⟩ := mem_swapSet_iff_exists_ne.mp hσ
  exact ⟨i, fun heq ↦ hi (hinj heq).symm⟩

/-- Every ballot style admits a feasible test deck for `(RO-Σ)`. -/
theorem exists_isFeasibleROSwap (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsFeasibleROSwap B β := by
  classical
  let N := Fintype.card Cand
  have hN : 0 < N := S.card_cand_pos
  let e : Cand ≃ Fin N := Fintype.equivFin Cand
  let β : Fin (N * N) → Finset Cand := fun b ↦
    let p := finProdFinEquiv.symm b
    if p.2.val ≤ p.1.val then {e.symm p.1} else ∅
  refine ⟨N * N, β, ?_⟩
  refine S.isFeasibleROSwap_of_injective_voteCount (Nat.mul_pos hN hN) (fun b ↦ ?_) ?_
  · dsimp only [β]
    split_ifs
    · exact S.singleton_mem_validBallots _
    · exact S.empty_mem_validBallots
  · intro i₁ i₂ heq
    have hcount : ∀ i : Cand, voteCount β i = (e i).val + 1 := by
      intro i
      rw [voteCount_eq_card_filter]
      have hbij :
          (Finset.univ.filter fun b : Fin (N * N) ↦ i ∈ β b).card =
            (Finset.Iic (e i)).card := by
        refine Finset.card_bij (fun b _ ↦ (finProdFinEquiv.symm b).2) ?_ ?_ ?_
        · intro b hb
          rcases Finset.mem_filter.mp hb with ⟨_, hmem⟩
          dsimp only [β] at hmem
          split_ifs at hmem with hle
          · rw [Finset.mem_singleton] at hmem
            have hp1 : (finProdFinEquiv.symm b).1 = e i := by
              simpa using congr_arg e hmem.symm
            rw [Finset.mem_Iic, Fin.le_iff_val_le_val, ← hp1]
            exact hle
          · simp at hmem
        · intro b₁ hb₁ b₂ hb₂ h2
          rcases Finset.mem_filter.mp hb₁ with ⟨_, hmem₁⟩
          rcases Finset.mem_filter.mp hb₂ with ⟨_, hmem₂⟩
          dsimp only [β] at hmem₁ hmem₂
          split_ifs at hmem₁ with hle₁
          · split_ifs at hmem₂ with hle₂
            · rw [Finset.mem_singleton] at hmem₁ hmem₂
              have hp1₁ : (finProdFinEquiv.symm b₁).1 = e i := by
                simpa using congr_arg e hmem₁.symm
              have hp1₂ : (finProdFinEquiv.symm b₂).1 = e i := by
                simpa using congr_arg e hmem₂.symm
              exact finProdFinEquiv.symm.injective (Prod.ext (hp1₁.trans hp1₂.symm) h2)
            · simp at hmem₂
          · simp at hmem₁
        · intro t ht
          rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at ht
          refine ⟨finProdFinEquiv (e i, t), ?_, by simp⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [β]
          rw [finProdFinEquiv.symm_apply_apply]
          simp [ht]
      rw [hbij, Fin.card_Iic]
    rw [hcount i₁, hcount i₂] at heq
    exact e.injective (Fin.ext (Nat.succ.inj heq))

/-- Every ballot style admits an optimal (minimum-length) test deck for `(RO-Σ)`. -/
theorem exists_isOptimalROSwap (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsOptimalROSwap B β := by
  classical
  have hex : ∃ B : ℕ, ∃ β : Fin B → Finset Cand, S.IsFeasibleROSwap B β :=
    S.exists_isFeasibleROSwap
  let B_opt := Nat.find hex
  obtain ⟨β_opt, hβ_opt⟩ := Nat.find_spec hex
  exact ⟨B_opt, β_opt,
    (S.isOptimalROSwap_iff B_opt β_opt).mpr ⟨hβ_opt, fun B' β' hB' ↦ Nat.find_min' hex ⟨β', hB'⟩⟩⟩

end BallotStyle

end Characterization

section MotivatingExample

/-! ### Motivating two-contest example (`fig:testdeck`, `fig:latesting_simpleexample`) -/

/-- Candidate sets for the two-contest presidential (`{0, 1, 2}`) and senatorial (`{3, 4}`)
ballot style from `fig:testdeck`. -/
def exampleTwoContestCandidates : Fin 2 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {3, 4}

/-- The two-contest ballot style from `fig:testdeck` (3 presidential candidates, 2 senatorial
candidates, maximum 1 selection per contest). -/
def exampleTwoContestStyle : BallotStyle (Fin 5) (Fin 2) where
  candidates := exampleTwoContestCandidates
  maxVotes := fun _ ↦ 1
  contest_nonempty := ⟨0⟩
  exists_contest := fun i ↦ by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  pairwiseDisjoint := fun c₁ c₂ hne ↦ by
    fin_cases c₁ <;> fin_cases c₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  one_le_maxVotes := fun _ ↦ le_rfl
  maxVotes_le_card := fun c ↦ by
    fin_cases c <;> decide

/-- The six-ballot heuristic test deck from `fig:testdeck` (`figures/sarah_example.pdf`):
Presidential candidates Washington (`0`, 1 vote), Jefferson (`1`, 2 votes), Adams (`2`, 3 votes);
Senatorial candidates Lincoln (`3`, 1 vote), Clay (`4`, 2 votes). -/
def exampleSixBallotDeck : Fin 6 → Finset (Fin 5)
  | 0 => {0, 3}
  | 1 => {1, 4}
  | 2 => {1, 4}
  | 3 => {2}
  | 4 => {2}
  | 5 => {2}

/-- Every ballot in the six-ballot deck from `fig:testdeck` is overvote-free (`∈ ℬ`). -/
theorem exampleSixBallotDeck_mem_validBallots (b : Fin 6) :
    exampleSixBallotDeck b ∈ exampleTwoContestStyle.validBallots := by
  rw [BallotStyle.mem_validBallots_iff]
  intro c
  rw [BallotStyle.contestCount_eq_card_inter]
  fin_cases b <;> fin_cases c <;> decide

/-- Honest machine tally `T* = (1, 2, 3, 1, 2)` on `(Washington, Jefferson, Adams, Lincoln, Clay)`
for the six-ballot deck from `fig:testdeck` (`figures/sarah_example.pdf`). -/
theorem exampleSixBallotDeck_honestTally :
    exampleTwoContestStyle.honestTally exampleSixBallotDeck = ![1, 2, 3, 1, 2] := by
  ext i
  rw [exampleTwoContestStyle.honestTally_eq_voteCount exampleSixBallotDeck_mem_validBallots,
    voteCount_eq_card_filter]
  fin_cases i <;> decide

/-- Misconfigured bijection from Figure 3(a) (`figures/sarah_example_1.pdf`,
`fig:latesting_simpleexample:swap_jefferson_lincoln`), swapping Jefferson (`1`) and Lincoln
(`3`) across contests. -/
def exampleFig3aPerm : Equiv.Perm (Fin 5) := Equiv.swap 1 3

/-- Explicit candidate mapping `(0, 3, 2, 1, 4)` of `exampleFig3aPerm`. -/
theorem exampleFig3aPerm_apply_vec :
    (fun i : Fin 5 ↦ exampleFig3aPerm i) = ![0, 3, 2, 1, 4] := by
  ext i; fin_cases i <;> decide

/-- Under Figure 3(a)'s cross-contest swap `exampleFig3aPerm`, ballot `0` incurs a presidential
overvote and ballots `1` and `2` incur senatorial overvotes (`figures/sarah_example_1.pdf`). -/
theorem exampleSixBallotDeck_overvotes_fig3a :
    exampleTwoContestStyle.swapContestCount exampleFig3aPerm 0 (exampleSixBallotDeck 0) = 2 ∧
      exampleTwoContestStyle.swapContestCount exampleFig3aPerm 1 (exampleSixBallotDeck 1) = 2 ∧
      exampleTwoContestStyle.swapContestCount exampleFig3aPerm 1 (exampleSixBallotDeck 2) = 2 := by
  simp only [BallotStyle.swapContestCount_eq_card_filter]
  decide

/-- Exact swapped machine tally `T^σ = (0, 0, 3, 0, 0)` under Figure 3(a)'s cross-contest swap
`exampleFig3aPerm` (note Clay `4` receives `0` votes due to the senatorial overvotes on ballots `1`
and `2`). -/
theorem exampleSixBallotDeck_swapTally_fig3a :
    exampleTwoContestStyle.swapTally exampleFig3aPerm exampleSixBallotDeck = ![0, 0, 3, 0, 0] := by
  ext i
  fin_cases i
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 0) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 0) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 0) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 1) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 1) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide

/-- Cross-contest swap of Jefferson (`1`) and Lincoln (`3`) in Figure 3(a) is detected by the
six-ballot deck (`fig:latesting_simpleexample:swap_jefferson_lincoln`). -/
theorem exampleSixBallotDeck_detects_swap_jefferson_lincoln :
    exampleTwoContestStyle.swapTally exampleFig3aPerm exampleSixBallotDeck ≠
      exampleTwoContestStyle.honestTally exampleSixBallotDeck := by
  rw [exampleSixBallotDeck_swapTally_fig3a, exampleSixBallotDeck_honestTally]
  decide

/-- Misconfigured candidate-to-target 3-cycle bijection `1 ↦ 4 ↦ 3 ↦ 1` from Figure 3(b)
(`figures/sarah_example_2.pdf`, `fig:latesting_simpleexample:swap_lincoln_clay`), under which
target `1` is read as Lincoln (`3`), target `3` as Clay (`4`), and target `4` as Jefferson (`1`). -/
def exampleFig3bPerm : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 1 4

/-- Explicit candidate-to-target mapping `(0, 4, 2, 1, 3)` of `exampleFig3bPerm`. -/
theorem exampleFig3bPerm_apply_vec :
    (fun i : Fin 5 ↦ exampleFig3bPerm i) = ![0, 4, 2, 1, 3] := by
  ext i; fin_cases i <;> decide

/-- Figure 3(b)'s 3-cycle `exampleFig3bPerm` induces zero overvotes on all six ballots of
`exampleSixBallotDeck` (`figures/sarah_example_2.pdf`). -/
theorem exampleSixBallotDeck_no_overvote_fig3b (c : Fin 2) (b : Fin 6) :
    exampleTwoContestStyle.swapContestCount exampleFig3bPerm c (exampleSixBallotDeck b) ≤
      exampleTwoContestStyle.maxVotes c := by
  rw [BallotStyle.swapContestCount_eq_card_filter]
  fin_cases c <;> fin_cases b <;> decide

/-- Exact swapped machine tally `T^σ = (1, 2, 3, 2, 1)` under Figure 3(b)'s 3-cycle
`exampleFig3bPerm` (`figures/sarah_example_2.pdf`). -/
theorem exampleSixBallotDeck_swapTally_fig3b :
    exampleTwoContestStyle.swapTally exampleFig3bPerm exampleSixBallotDeck = ![1, 2, 3, 2, 1] := by
  ext i
  fin_cases i
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 0) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 0) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 0) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 1) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide
  · rw [exampleTwoContestStyle.swapTally_of_mem_candidates _ _ (c := 1) (by decide)]
    simp only [BallotStyle.swapContestCount_eq_card_filter]; decide

/-- Under Figure 3(b)'s 3-cycle `exampleFig3bPerm`, Jefferson (`1`) receives 2 votes, equal to
Jefferson's honest tally `T*_1 = 2`. -/
theorem exampleSixBallotDeck_fig3b_jefferson_tally_eq :
    exampleTwoContestStyle.swapTally exampleFig3bPerm exampleSixBallotDeck 1 =
      exampleTwoContestStyle.honestTally exampleSixBallotDeck 1 := by
  rw [exampleSixBallotDeck_swapTally_fig3b, exampleSixBallotDeck_honestTally]
  rfl

/-- Figure 3(b)'s 3-cycle `exampleFig3bPerm` is detected by the six-ballot deck via the changed
Senatorial tallies of Lincoln (`3`) and Clay (`4`)
(`fig:latesting_simpleexample:swap_lincoln_clay`). -/
theorem exampleSixBallotDeck_detects_fig3b :
    exampleTwoContestStyle.swapTally exampleFig3bPerm exampleSixBallotDeck ≠
      exampleTwoContestStyle.honestTally exampleSixBallotDeck := by
  rw [exampleSixBallotDeck_swapTally_fig3b, exampleSixBallotDeck_honestTally]
  decide

/-- Cross-contest swap of Jefferson (`1`) and Clay (`4`) in Figure 3(c)
(`figures/sarah_example_3.pdf`) goes undetected by the six-ballot heuristic deck
(`fig:latesting_simpleexample:swap_jefferson_clay`). -/
theorem exampleSixBallotDeck_undetected_swap_jefferson_clay :
    exampleTwoContestStyle.swapTally (Equiv.swap (1 : Fin 5) 4) exampleSixBallotDeck =
      exampleTwoContestStyle.honestTally exampleSixBallotDeck := by
  have hval := exampleSixBallotDeck_mem_validBallots
  rw [exampleTwoContestStyle.swapTally_eq_honestTally_iff hval]
  constructor
  · intro i
    rw [voteCount_eq_card_filter, voteCount_eq_card_filter]
    fin_cases i <;> decide
  · intro c b
    rw [BallotStyle.swapContestCount_eq_card_filter]
    fin_cases c <;> fin_cases b <;> decide

/-- Consequently, the six-ballot heuristic deck from `fig:testdeck` is not feasible for `(RO-Σ)`. -/
theorem not_isFeasibleROSwap_exampleSixBallotDeck :
    ¬ exampleTwoContestStyle.IsFeasibleROSwap 6 exampleSixBallotDeck := by
  intro hfeas
  have hσ : Equiv.swap (1 : Fin 5) 4 ∈ swapSet (Fin 5) := by
    rw [mem_swapSet_iff_exists_ne]
    exact ⟨1, by decide⟩
  exact ((exampleTwoContestStyle.isFeasibleROSwap_def 6 exampleSixBallotDeck).mp hfeas).2.2 _ hσ
    exampleSixBallotDeck_undetected_swap_jefferson_clay

end MotivatingExample

end Papers.arxiv_2308_02306
