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

public import PaperLib.Optimization.Convex.BallotStyle.Basic

/-!
# Robust Logic and Accuracy Testing: Core Definitions

Formalizes the core ballot-style, voting-machine, and robust optimization definitions of Robust
Logic and Accuracy Testing (RLAT) from Crimmins, Halderman, and Sturt (`arXiv:2308.02306v2`,
Sections 3.1–3.3 and Section 4.1 problem definitions) under standard Lean axioms, reusing the
general ballot-style, valid-ballot, and swap-tally library in
`PaperLib.Optimization.Convex.BallotStyle.Basic`.

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle`: ballot style specifying the partition of candidates
  into contests and per-contest vote limits `1 ≤ v_c ≤ |𝒩_c|`.
- `Papers.arxiv_2308_02306.BallotStyle.validBallots`: set `ℬ` of filled-out ballots without
  overvotes in any contest.
- `Papers.arxiv_2308_02306.voteCount` and `BallotStyle.honestTally`: raw target selection counts
  and the honest voting-machine output `T*`.
- `Papers.arxiv_2308_02306.BallotStyle.honestTally_eq_voteCount`: vote-count simplification for
  overvote-free decks (`remark:overvotes`).
- `Papers.arxiv_2308_02306.swapSet`, `BallotStyle.swapTally`, and
  `BallotStyle.swapUncertaintySet`: non-identity candidate-target bijections `Σ`, misconfigured
  machine tallies `T^σ`, and the swap uncertainty set `𝒰`.
- `Papers.arxiv_2308_02306.BallotStyle.IsFeasibleRO`, `IsOptimalRO`, `IsFeasibleROSwap`,
  `IsOptimalROSwap`, `IsFeasibleROSubset`, `IsOptimalROSubset`, and `IsFeasibleOracle`:
  optimization problems `(RO)`, `(RO-Σ)`, `(RO-Σ̂)`, and `(CUT)`, together with uncertainty-set
  monotonicity (`remark:uncertainty_set`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v2`), lines 404–534 (`sec:math`,
  `remark:overvotes`, `prob:robust_general`, `prob:robust`, `remark:uncertainty_set`) and
  lines 589–606 (`prob:robust-subset`, `prob:oracle`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

/-- A ballot style partitioning a finite set of candidates `Cand` across a nonempty finite set of
contests `Contest`, with per-contest vote limits `1 ≤ v_c ≤ |𝒩_c|`. -/
abbrev BallotStyle (Cand Contest : Type*) [Fintype Cand] [Fintype Contest] :=
  Optimization.BallotStyle Cand Contest

section VoteCount

/-- Total number of ballots in a deck `β` that select target `i` (`|{b : i ∈ β_b}|`). -/
noncomputable abbrev voteCount {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) : ℕ :=
  Optimization.voteCount β i

theorem voteCount_eq_sum_ite {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (i : Cand) [DecidablePred fun b : Fin B ↦ i ∈ β b] :
    voteCount β i = ∑ b : Fin B, if i ∈ β b then 1 else 0 :=
  Optimization.voteCount_eq_sum_ite β i

theorem voteCount_eq_card_filter {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (i : Cand) [DecidablePred fun b : Fin B ↦ i ∈ β b] :
    voteCount β i = (Finset.univ.filter fun b : Fin B ↦ i ∈ β b).card :=
  Optimization.voteCount_eq_card_filter β i

theorem voteCount_le_length {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) :
    voteCount β i ≤ B :=
  Optimization.voteCount_le_length β i

theorem voteCount_zero {Cand : Type*} (β : Fin 0 → Finset Cand) (i : Cand) :
    voteCount β i = 0 :=
  Optimization.voteCount_zero β i

end VoteCount

/-- A voting-machine tally function mapping any deck `(β_1, …, β_B)` to candidate vote totals. -/
abbrev VotingMachine (Cand : Type*) := Optimization.VotingMachine Cand

section SwapSet

/-- The finite set `Σ` of all non-identity bijections `σ : Cand ≃ Cand`. -/
noncomputable abbrev swapSet (Cand : Type*) [Fintype Cand] : Finset (Equiv.Perm Cand) :=
  Optimization.swapSet Cand

theorem mem_swapSet_iff {Cand : Type*} [Fintype Cand] {σ : Equiv.Perm Cand} :
    σ ∈ swapSet Cand ↔ σ ≠ 1 :=
  Optimization.mem_swapSet_iff

/-- A permutation belongs to `Σ` if and only if it moves at least one candidate. -/
theorem mem_swapSet_iff_exists_ne {Cand : Type*} [Fintype Cand] {σ : Equiv.Perm Cand} :
    σ ∈ swapSet Cand ↔ ∃ i : Cand, σ i ≠ i :=
  Optimization.mem_swapSet_iff_exists_ne

/-- The number of non-identity candidate-target bijections is `|Σ| = N! - 1`. -/
theorem card_swapSet (Cand : Type*) [Fintype Cand] :
    (swapSet Cand).card = (Fintype.card Cand).factorial - 1 :=
  Optimization.card_swapSet Cand

end SwapSet

section BallotStyleAPI

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Every contest in a ballot style contains at least one candidate. -/
theorem card_candidates_pos (S : BallotStyle Cand Contest) (c : Contest) :
    0 < (S.candidates c).card :=
  Optimization.BallotStyle.card_candidates_pos S c

/-- Every contest's candidate set is nonempty. -/
theorem candidates_nonempty (S : BallotStyle Cand Contest) (c : Contest) :
    (S.candidates c).Nonempty :=
  Optimization.BallotStyle.candidates_nonempty S c

/-- Every ballot style has at least one candidate. -/
theorem cand_nonempty (S : BallotStyle Cand Contest) : Nonempty Cand :=
  Optimization.BallotStyle.cand_nonempty S

/-- The total number of candidates in any ballot style is positive. -/
theorem card_cand_pos (S : BallotStyle Cand Contest) : 0 < Fintype.card Cand :=
  Optimization.BallotStyle.card_cand_pos S

/-- Two contests sharing a candidate must be equal. -/
theorem contest_eq_of_mem (S : BallotStyle Cand Contest) {c₁ c₂ : Contest} {i : Cand}
    (h₁ : i ∈ S.candidates c₁) (h₂ : i ∈ S.candidates c₂) : c₁ = c₂ :=
  Optimization.BallotStyle.contest_eq_of_mem S h₁ h₂

/-- Each candidate belongs to a unique contest. -/
theorem existsUnique_contest (S : BallotStyle Cand Contest) (i : Cand) :
    ∃! c : Contest, i ∈ S.candidates c :=
  Optimization.BallotStyle.existsUnique_contest S i

/-- The unique contest containing candidate `i`. -/
noncomputable abbrev contestOf (S : BallotStyle Cand Contest) (i : Cand) : Contest :=
  Optimization.BallotStyle.contestOf S i

theorem mem_candidates_contestOf (S : BallotStyle Cand Contest) (i : Cand) :
    i ∈ S.candidates (S.contestOf i) :=
  Optimization.BallotStyle.mem_candidates_contestOf S i

theorem contestOf_eq_iff (S : BallotStyle Cand Contest) {i : Cand} {c : Contest} :
    S.contestOf i = c ↔ i ∈ S.candidates c :=
  Optimization.BallotStyle.contestOf_eq_iff S

/-- The contest candidate sets partition the full candidate set. -/
theorem biUnion_candidates (S : BallotStyle Cand Contest) [DecidableEq Cand] :
    Finset.univ.biUnion S.candidates = Finset.univ :=
  Optimization.BallotStyle.biUnion_candidates S

/-- Summing contest cardinalities yields the total number of candidates. -/
theorem sum_card_candidates (S : BallotStyle Cand Contest) :
    ∑ c : Contest, (S.candidates c).card = Fintype.card Cand :=
  Optimization.BallotStyle.sum_card_candidates S

/-- A contest `c` is noncompetitive if `|𝒩_c| = v_c`. -/
abbrev IsNoncompetitive (S : BallotStyle Cand Contest) (c : Contest) : Prop :=
  Optimization.BallotStyle.IsNoncompetitive S c

theorem isNoncompetitive_iff (S : BallotStyle Cand Contest) (c : Contest) :
    S.IsNoncompetitive c ↔ (S.candidates c).card = S.maxVotes c :=
  Optimization.BallotStyle.isNoncompetitive_iff S c

/-- A contest `c` is competitive if `v_c < |𝒩_c|`. -/
abbrev IsCompetitive (S : BallotStyle Cand Contest) (c : Contest) : Prop :=
  Optimization.BallotStyle.IsCompetitive S c

theorem isCompetitive_iff (S : BallotStyle Cand Contest) (c : Contest) :
    S.IsCompetitive c ↔ S.maxVotes c < (S.candidates c).card :=
  Optimization.BallotStyle.isCompetitive_iff S c

/-- Every contest in a ballot style is either competitive or noncompetitive. -/
theorem isCompetitive_or_isNoncompetitive (S : BallotStyle Cand Contest) (c : Contest) :
    S.IsCompetitive c ∨ S.IsNoncompetitive c :=
  Optimization.BallotStyle.isCompetitive_or_isNoncompetitive S c

theorem not_isCompetitive_iff_isNoncompetitive (S : BallotStyle Cand Contest) (c : Contest) :
    ¬ S.IsCompetitive c ↔ S.IsNoncompetitive c :=
  Optimization.BallotStyle.not_isCompetitive_iff_isNoncompetitive S c

/-- Number of targets in contest `c` selected by a filled-out ballot `β` (`|𝒩_c ∩ β|`). -/
noncomputable abbrev contestCount (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) : ℕ :=
  Optimization.BallotStyle.contestCount S c β

theorem contestCount_eq_card_inter (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) [DecidableEq Cand] :
    S.contestCount c β = (S.candidates c ∩ β).card :=
  Optimization.BallotStyle.contestCount_eq_card_inter S c β

theorem contestCount_eq_card_filter (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) [DecidablePred (· ∈ β)] :
    S.contestCount c β = ((S.candidates c).filter (· ∈ β)).card :=
  Optimization.BallotStyle.contestCount_eq_card_filter S c β

theorem contestCount_le_card_candidates (S : BallotStyle Cand Contest) (c : Contest)
    (β : Finset Cand) :
    S.contestCount c β ≤ (S.candidates c).card :=
  Optimization.BallotStyle.contestCount_le_card_candidates S c β

theorem contestCount_empty (S : BallotStyle Cand Contest) (c : Contest) :
    S.contestCount c ∅ = 0 :=
  Optimization.BallotStyle.contestCount_empty S c

/-- The set `ℬ` of filled-out ballots that do not overvote any contest. -/
abbrev validBallots (S : BallotStyle Cand Contest) : Set (Finset Cand) :=
  Optimization.BallotStyle.validBallots S

theorem validBallots_def (S : BallotStyle Cand Contest) :
    S.validBallots = {β | ∀ c : Contest, S.contestCount c β ≤ S.maxVotes c} :=
  Optimization.BallotStyle.validBallots_def S

theorem mem_validBallots_iff (S : BallotStyle Cand Contest) {β : Finset Cand} :
    β ∈ S.validBallots ↔ ∀ c : Contest, S.contestCount c β ≤ S.maxVotes c :=
  Optimization.BallotStyle.mem_validBallots_iff S

/-- The empty ballot never overvotes any contest. -/
theorem empty_mem_validBallots (S : BallotStyle Cand Contest) : ∅ ∈ S.validBallots :=
  Optimization.BallotStyle.empty_mem_validBallots S

/-- Any singleton ballot `{i}` belongs to `ℬ` because `1 ≤ v_c` for every contest `c`. -/
theorem singleton_mem_validBallots (S : BallotStyle Cand Contest) (i : Cand) :
    ({i} : Finset Cand) ∈ S.validBallots :=
  Optimization.BallotStyle.singleton_mem_validBallots S i

/-- Any subset of an overvote-free ballot is also overvote-free. -/
theorem subset_mem_validBallots (S : BallotStyle Cand Contest) {β₁ β₂ : Finset Cand}
    (hsub : β₁ ⊆ β₂) (hβ₂ : β₂ ∈ S.validBallots) : β₁ ∈ S.validBallots :=
  Optimization.BallotStyle.subset_mem_validBallots S hsub hβ₂

/-- Output `T*_i(β_1, …, β_B)` of a properly operating voting machine for candidate `i`. -/
noncomputable abbrev honestTally (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) : ℕ :=
  Optimization.BallotStyle.honestTally S β i

/-- Characterization of `T*_i` directly in terms of the contest `c` containing candidate `i`. -/
theorem honestTally_of_mem_candidates (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) {c : Contest} {i : Cand} (hi : i ∈ S.candidates c)
    [∀ b, Decidable (i ∈ β b)] :
    S.honestTally β i =
      ∑ b : Fin B, if i ∈ β b ∧ S.contestCount c (β b) ≤ S.maxVotes c then 1 else 0 :=
  Optimization.BallotStyle.honestTally_of_mem_candidates S β hi

theorem honestTally_eq_sum_ite (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) [∀ b, Decidable (i ∈ β b)] :
    S.honestTally β i =
      ∑ b : Fin B,
        if i ∈ β b ∧ S.contestCount (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i)
        then 1 else 0 :=
  Optimization.BallotStyle.honestTally_eq_sum_ite S β i

/-- For an overvote-free deck `β_1, …, β_B ∈ ℬ`, the honest tally `T*_i(β_1, …, β_B)` equals
the raw number of ballots selecting target `i` (`remark:overvotes`). -/
theorem honestTally_eq_voteCount (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots) (i : Cand) :
    S.honestTally β i = voteCount β i :=
  Optimization.BallotStyle.honestTally_eq_voteCount S hβ i

/-- A voting machine `T̂` is operating incorrectly if its output differs from `T*` on some deck
and candidate. -/
abbrev IsOperatingIncorrectly (S : BallotStyle Cand Contest)
    (T_hat : VotingMachine Cand) : Prop :=
  Optimization.BallotStyle.IsOperatingIncorrectly S T_hat

theorem isOperatingIncorrectly_iff (S : BallotStyle Cand Contest)
    (T_hat : VotingMachine Cand) :
    S.IsOperatingIncorrectly T_hat ↔
      ∃ (B : ℕ) (β : Fin B → Finset Cand) (i : Cand), T_hat B β i ≠ S.honestTally β i :=
  Optimization.BallotStyle.isOperatingIncorrectly_iff S T_hat

/-- Feasibility of `(B, β_1, …, β_B)` for the general RLAT robust optimization problem `(RO)`
with uncertainty set `𝒰`. -/
def IsFeasibleRO (S : BallotStyle Cand Contest) (U : Set (VotingMachine Cand))
    (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧ ∀ T_hat ∈ U, T_hat B β ≠ S.honestTally β

@[simp]
theorem isFeasibleRO_iff (S : BallotStyle Cand Contest) (U : Set (VotingMachine Cand))
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleRO U B β ↔
      0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧ ∀ T_hat ∈ U, T_hat B β ≠ S.honestTally β := by
  rfl

/-- Optimality of `(B, β_1, …, β_B)` for the general RLAT robust optimization problem `(RO)`. -/
def IsOptimalRO (S : BallotStyle Cand Contest) (U : Set (VotingMachine Cand))
    (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  S.IsFeasibleRO U B β ∧
    ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleRO U B' β' → B ≤ B'

@[simp]
theorem isOptimalRO_iff (S : BallotStyle Cand Contest) (U : Set (VotingMachine Cand))
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsOptimalRO U B β ↔
      S.IsFeasibleRO U B β ∧
        ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleRO U B' β' → B ≤ B' := by
  rfl

/-- Narrowing the uncertainty set `𝒰₁ ⊆ 𝒰₂` enlarges the feasible region of `(RO)`. -/
theorem isFeasibleRO_anti (S : BallotStyle Cand Contest) {U₁ U₂ : Set (VotingMachine Cand)}
    (hU : U₁ ⊆ U₂) {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleRO U₂ B β) :
    S.IsFeasibleRO U₁ B β := by
  rw [isFeasibleRO_iff] at hfeas ⊢
  exact ⟨hfeas.1, hfeas.2.1, fun T_hat hT ↦ hfeas.2.2 T_hat (hU hT)⟩

/-- Narrowing the uncertainty set `𝒰₁ ⊆ 𝒰₂` cannot increase the optimal deck length of `(RO)`. -/
theorem optimalLength_mono_uncertaintySet (S : BallotStyle Cand Contest)
    {U₁ U₂ : Set (VotingMachine Cand)} (hU : U₁ ⊆ U₂)
    {B₁ B₂ : ℕ} {β₁ : Fin B₁ → Finset Cand} {β₂ : Fin B₂ → Finset Cand}
    (hopt₁ : S.IsOptimalRO U₁ B₁ β₁) (hopt₂ : S.IsOptimalRO U₂ B₂ β₂) :
    B₁ ≤ B₂ := by
  rw [isOptimalRO_iff] at hopt₁ hopt₂
  exact hopt₁.2 B₂ β₂ (S.isFeasibleRO_anti hU hopt₂.1)

/-- Number of candidates `j ∈ 𝒩_c` whose mapped target `σ(j)` is marked on ballot `β`
(`|{σ(j) ∈ β : j ∈ 𝒩_c}|`). -/
noncomputable abbrev swapContestCount (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (c : Contest) (β : Finset Cand) : ℕ :=
  Optimization.BallotStyle.swapContestCount S σ c β

theorem swapContestCount_eq_card_filter (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (c : Contest) (β : Finset Cand) [DecidablePred fun j : Cand ↦ σ j ∈ β] :
    S.swapContestCount σ c β = ((S.candidates c).filter fun j ↦ σ j ∈ β).card :=
  Optimization.BallotStyle.swapContestCount_eq_card_filter S σ c β

theorem swapContestCount_one (S : BallotStyle Cand Contest) (c : Contest) (β : Finset Cand) :
    S.swapContestCount 1 c β = S.contestCount c β :=
  Optimization.BallotStyle.swapContestCount_one S c β

theorem swapContestCount_le_card_candidates (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : Contest) (β : Finset Cand) :
    S.swapContestCount σ c β ≤ (S.candidates c).card :=
  Optimization.BallotStyle.swapContestCount_le_card_candidates S σ c β

/-- Output `T^σ_i(β_1, …, β_B)` of a voting machine configured with bijection `σ`. -/
noncomputable abbrev swapTally (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) : ℕ :=
  Optimization.BallotStyle.swapTally S σ β i

theorem swapTally_of_mem_candidates (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) {c : Contest} {i : Cand} (hi : i ∈ S.candidates c)
    [∀ b, Decidable (σ i ∈ β b)] :
    S.swapTally σ β i =
      ∑ b : Fin B, if σ i ∈ β b ∧ S.swapContestCount σ c (β b) ≤ S.maxVotes c then 1 else 0 :=
  Optimization.BallotStyle.swapTally_of_mem_candidates S σ β hi

theorem swapTally_eq_sum_ite (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) [∀ b, Decidable (σ i ∈ β b)] :
    S.swapTally σ β i =
      ∑ b : Fin B,
        if σ i ∈ β b ∧ S.swapContestCount σ (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i)
        then 1 else 0 :=
  Optimization.BallotStyle.swapTally_eq_sum_ite S σ β i

/-- Under the identity bijection `1`, `T^1` coincides with the honest machine `T*`. -/
theorem swapTally_one (S : BallotStyle Cand Contest) {B : ℕ} (β : Fin B → Finset Cand) :
    S.swapTally 1 β = S.honestTally β :=
  Optimization.BallotStyle.swapTally_one S β

/-- The swap uncertainty set `𝒰 = {T^σ : σ ∈ Σ}` of all misconfigured candidate-swap machines. -/
abbrev swapUncertaintySet (S : BallotStyle Cand Contest) : Set (VotingMachine Cand) :=
  Optimization.BallotStyle.swapUncertaintySet S

theorem swapUncertaintySet_def (S : BallotStyle Cand Contest) :
    S.swapUncertaintySet =
      {T_hat | ∃ σ ∈ swapSet Cand,
        ∀ (B : ℕ) (β : Fin B → Finset Cand), T_hat B β = S.swapTally σ β} :=
  Optimization.BallotStyle.swapUncertaintySet_def S

theorem mem_swapUncertaintySet_iff (S : BallotStyle Cand Contest) {T_hat : VotingMachine Cand} :
    T_hat ∈ S.swapUncertaintySet ↔
      ∃ σ ∈ swapSet Cand, ∀ (B : ℕ) (β : Fin B → Finset Cand), T_hat B β = S.swapTally σ β :=
  Optimization.BallotStyle.mem_swapUncertaintySet_iff S

/-- Feasibility of `(B, β_1, …, β_B)` for `(RO-Σ)` (`prob:robust`). -/
def IsFeasibleROSwap (S : BallotStyle Cand Contest) (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
    ∀ σ ∈ swapSet Cand, S.swapTally σ β ≠ S.honestTally β

theorem isFeasibleROSwap_def (S : BallotStyle Cand Contest) (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleROSwap B β ↔
      0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
        ∀ σ ∈ swapSet Cand, S.swapTally σ β ≠ S.honestTally β := by
  rfl

/-- Optimality of `(B, β_1, …, β_B)` for `(RO-Σ)` (`prob:robust`). -/
def IsOptimalROSwap (S : BallotStyle Cand Contest) (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  S.IsFeasibleROSwap B β ∧
    ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSwap B' β' → B ≤ B'

@[simp]
theorem isOptimalROSwap_iff (S : BallotStyle Cand Contest) (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsOptimalROSwap B β ↔
      S.IsFeasibleROSwap B β ∧
        ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSwap B' β' → B ≤ B' := by
  rfl

/-- `(RO-Σ)` is equivalent to `(RO)` instantiated at the swap uncertainty set `𝒰`. -/
theorem isFeasibleRO_swapUncertaintySet_iff (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleRO S.swapUncertaintySet B β ↔ S.IsFeasibleROSwap B β := by
  rw [isFeasibleRO_iff, isFeasibleROSwap_def]
  constructor
  · rintro ⟨hB, hval, hdet⟩
    refine ⟨hB, hval, fun σ hσ ↦ ?_⟩
    exact hdet (fun _ β' ↦ S.swapTally σ β')
      (S.mem_swapUncertaintySet_iff.mpr ⟨σ, hσ, fun _ _ ↦ rfl⟩)
  · rintro ⟨hB, hval, hdet⟩
    refine ⟨hB, hval, ?_⟩
    intro T_hat hmem
    obtain ⟨σ, hσ, hT⟩ := S.mem_swapUncertaintySet_iff.mp hmem
    rw [hT B β]
    exact hdet σ hσ

/-- Optimality for `(RO)` with `𝒰 = swapUncertaintySet` coincides with optimality for `(RO-Σ)`. -/
theorem isOptimalRO_swapUncertaintySet_iff (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsOptimalRO S.swapUncertaintySet B β ↔ S.IsOptimalROSwap B β := by
  simp only [isOptimalRO_iff, isOptimalROSwap_iff, isFeasibleRO_swapUncertaintySet_iff]

/-- Feasibility of `(B, β_1, …, β_B)` for the relaxed subset problem `(RO-Σ̂)`
(`prob:robust-subset`). -/
def IsFeasibleROSubset (S : BallotStyle Cand Contest) (SigmaHat : Finset (Equiv.Perm Cand))
    (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
    ∀ σ ∈ SigmaHat, S.swapTally σ β ≠ S.honestTally β

@[simp]
theorem isFeasibleROSubset_iff (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleROSubset SigmaHat B β ↔
      0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
        ∀ σ ∈ SigmaHat, S.swapTally σ β ≠ S.honestTally β := by
  rfl

theorem isFeasibleROSubset_swapSet_iff (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleROSubset (swapSet Cand) B β ↔ S.IsFeasibleROSwap B β := by
  rfl

/-- Optimality of `(B, β_1, …, β_B)` for `(RO-Σ̂)` (`prob:robust-subset`). -/
def IsOptimalROSubset (S : BallotStyle Cand Contest) (SigmaHat : Finset (Equiv.Perm Cand))
    (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  S.IsFeasibleROSubset SigmaHat B β ∧
    ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSubset SigmaHat B' β' → B ≤ B'

@[simp]
theorem isOptimalROSubset_iff (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsOptimalROSubset SigmaHat B β ↔
      S.IsFeasibleROSubset SigmaHat B β ∧
        ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSubset SigmaHat B' β' → B ≤ B' := by
  rfl

/-- The set `ℱ(Σ̂)` of all test decks `(B, β_1, …, β_B)` feasible for `(RO-Σ̂)`. -/
def feasibleSetROSubset (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) : Set (Σ B : ℕ, Fin B → Finset Cand) :=
  {d | S.IsFeasibleROSubset SigmaHat d.1 d.2}

theorem feasibleSetROSubset_def (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) :
    S.feasibleSetROSubset SigmaHat = {d | S.IsFeasibleROSubset SigmaHat d.1 d.2} := by
  rfl

@[simp]
theorem mem_feasibleSetROSubset_iff (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) {d : Σ B : ℕ, Fin B → Finset Cand} :
    d ∈ S.feasibleSetROSubset SigmaHat ↔ S.IsFeasibleROSubset SigmaHat d.1 d.2 := by
  rfl

/-- Feasibility of `σ` for the separation / cut-generation problem `(CUT)` (`prob:oracle`). -/
def IsFeasibleOracle (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (σ : Equiv.Perm Cand) : Prop :=
  σ ∈ swapSet Cand ∧ S.swapTally σ β = S.honestTally β

@[simp]
theorem isFeasibleOracle_iff (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (σ : Equiv.Perm Cand) :
    S.IsFeasibleOracle β σ ↔ σ ∈ swapSet Cand ∧ S.swapTally σ β = S.honestTally β := by
  rfl

end BallotStyle

end BallotStyleAPI

end Papers.arxiv_2308_02306
