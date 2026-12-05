module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braden L. Crimmins, J. Alex Halderman,
   Bradley Sturt, "Improving the Security of United States Elections with Robust Optimization",
   arXiv:2308.02306 (v1), https://arxiv.org/abs/2308.02306v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02306.MIPReformulations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Robust Logic and Accuracy Testing: State-Level Requirements

Formalizes state-level statutory and procedural test-deck requirements from Appendix D of
Crimmins, Halderman, and Sturt (`arXiv:2308.02306v1`) under standard Lean axioms:
- Appendix D.1 (`appx:statelaws:atleastone`, `prob:remove_zero_gamma`): enforcing at least one vote
  per candidate via `γ_{i,0} = 0` in the master MIP and solvability of positive-vote `(RO-Σ)`.
- Appendix D.3 (`appx:statelaws:overvotes`, Propositions 7 and 8, Assumption 1): augmenting a
  feasible `(RO-Σ)` test deck with an all-targets overvoted ballot (`prop:overvote_1`) or a
  minimal `v_c + 1` overvoted ballot (`prop:overvote_2`) under the ballot-level overvote-alert
  functionality model (`ass:functionality`).

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle.masterMIP_gamma_eq_one_iff`,
  `BallotStyle.masterMIP_gamma_zero_eq_zero_iff_one_le_voteCount`, and
  `BallotStyle.masterMIP_gamma_zero_eq_zero_iff_one_le_honestTally`: indicator characterization of
  `γ_{i,g}` and exact equivalence of `∀ i, γ i 0 = 0` with positive per-candidate vote totals
  (`prob:remove_zero_gamma`).
- `Papers.arxiv_2308_02306.BallotStyle.IsFeasibleROSwapPositive`,
  `BallotStyle.IsOptimalROSwapPositive`, `BallotStyle.exists_isFeasibleROSwapPositive`, and
  `BallotStyle.exists_isOptimalROSwapPositive`: feasibility and existence of optimal `(RO-Σ)` decks
  with at least one vote per candidate (`appx:statelaws:atleastone`).
- `Papers.arxiv_2308_02306.appendBallot`, `Papers.arxiv_2308_02306.fullBallot`, and
  `BallotStyle.swapTally_appendBallot_fullBallot_ne_honestTally`: appending the all-targets ballot
  preserves swap detection for every `σ ∈ Σ` (`prop:overvote_1`).
- `Papers.arxiv_2308_02306.BallotStyle.IsMinimalOvervoteBallot`,
  `BallotStyle.exists_isMinimalOvervoteBallot`, and
  `BallotStyle.overvote_or_swapTally_appendBallot_ne_honestTally`: existence of a minimal
  `v_c + 1` overvoted ballot and the dichotomy between swap-induced overvotes on the first `B`
  ballots and tally mismatch on the augmented deck (`prop:overvote_2`).
- `Papers.arxiv_2308_02306.BallotStyle.honestOvervoteAlert`,
  `BallotStyle.swapOvervoteAlert`, `BallotStyle.honestAlertBallots`,
  `BallotStyle.swapAlertBallots`, and
  `BallotStyle.swapTally_and_alertBallots_appendBallot_ne`: ballot-level overvote-alert model and
  full distinguishability of every `σ ∈ Σ` from the honest machine (`ass:functionality`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v1`), lines 1376–1439
  (`appx:statelaws`, `appx:statelaws:atleastone`, `prob:remove_zero_gamma`,
  `appx:statelaws:overvotes`, `prop:overvote_1`, `ass:functionality`, `prop:overvote_2`) and
  lines 1885–1953 (proofs of `prop:overvote_1` and `prop:overvote_2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

/-! ### At Least One Vote Per Candidate (`appx:statelaws:atleastone`, `prob:remove_zero_gamma`) -/

section AtLeastOneVote

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- In any feasible solution `(β_bin, γ, y, p)` of the master MIP, the binary indicator `γ i g`
equals `1` if and only if candidate `i` receives exactly `g` votes in `deckOfBinary β_bin`
(`appx:statelaws:atleastone`). -/
theorem masterMIP_gamma_eq_one_iff (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y : Cand → Cand → ℝ} {p : Equiv.Perm Cand → Fin B → Contest → ℝ}
    (hmip : S.MasterMIPFeasible SigmaHat B β_bin γ y p) (i : Cand) (g : Fin (B + 1)) :
    γ i g = 1 ↔ voteCount (deckOfBinary β_bin) i = g.val := by
  rcases (S.masterMIPFeasible_iff SigmaHat B β_bin γ y p).mp hmip with
    ⟨hβ01, hγ01, _, _, _, h1b, h1c, _, _, _⟩
  obtain ⟨g₀, hg₀, huniq⟩ := existsUnique_eq_one_of_sum_eq_one (hγ01 i) (h1b i)
  have hc := h1c i
  rw [sum_binary_ballots_eq_voteCount hβ01 i] at hc
  have hsum_g : ∑ g' : Fin (B + 1), (g'.val : ℝ) * γ i g' = (g₀.val : ℝ) := by
    rw [Finset.sum_eq_single g₀]
    · simp [hg₀]
    · intro g' _ hgne
      have h0 : γ i g' = 0 := (hγ01 i g').resolve_right fun h1 ↦ hgne (huniq g' h1)
      simp [h0]
    · exact fun hnot ↦ absurd (Finset.mem_univ g₀) hnot
  rw [hsum_g] at hc
  have hvote_eq : voteCount (deckOfBinary β_bin) i = g₀.val := by exact_mod_cast hc
  constructor
  · intro h1
    rw [hvote_eq, huniq g h1]
  · intro hval
    have hg_eq : g = g₀ := Fin.ext (hval.symm.trans hvote_eq)
    rwa [hg_eq]

/-- In any feasible solution `(β_bin, γ, y, p)` of the master MIP, `γ i g = 0` holds if and only
if candidate `i` does not receive `g` votes in `deckOfBinary β_bin` (`prob:remove_zero_gamma`). -/
theorem masterMIP_gamma_eq_zero_iff (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y : Cand → Cand → ℝ} {p : Equiv.Perm Cand → Fin B → Contest → ℝ}
    (hmip : S.MasterMIPFeasible SigmaHat B β_bin γ y p) (i : Cand) (g : Fin (B + 1)) :
    γ i g = 0 ↔ voteCount (deckOfBinary β_bin) i ≠ g.val := by
  have h01 := ((S.masterMIPFeasible_iff SigmaHat B β_bin γ y p).mp hmip).2.1 i g
  rw [ne_eq, ← S.masterMIP_gamma_eq_one_iff hmip i g]
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Adding the constraint `∀ i, γ i 0 = 0` (`prob:remove_zero_gamma`) to a feasible master MIP
solution is equivalent to requiring every candidate to receive at least one raw vote. -/
theorem masterMIP_gamma_zero_eq_zero_iff_one_le_voteCount (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y : Cand → Cand → ℝ} {p : Equiv.Perm Cand → Fin B → Contest → ℝ}
    (hmip : S.MasterMIPFeasible SigmaHat B β_bin γ y p) :
    (∀ i : Cand, γ i 0 = 0) ↔ ∀ i : Cand, 1 ≤ voteCount (deckOfBinary β_bin) i := by
  refine forall_congr' fun i ↦ ?_
  rw [S.masterMIP_gamma_eq_zero_iff hmip i 0, Fin.val_zero]
  omega

/-- Adding the constraint `∀ i, γ i 0 = 0` (`prob:remove_zero_gamma`) to a feasible master MIP
solution is equivalent to requiring `1 ≤ T*_i` for every candidate `i`. -/
theorem masterMIP_gamma_zero_eq_zero_iff_one_le_honestTally (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y : Cand → Cand → ℝ} {p : Equiv.Perm Cand → Fin B → Contest → ℝ}
    (hmip : S.MasterMIPFeasible SigmaHat B β_bin γ y p) :
    (∀ i : Cand, γ i 0 = 0) ↔ ∀ i : Cand, 1 ≤ S.honestTally (deckOfBinary β_bin) i := by
  have hvalid := ((S.isFeasibleROSubsetB_iff SigmaHat B (deckOfBinary β_bin)).mp
    (S.isFeasibleROSubsetB_deckOfBinary hmip)).1
  rw [S.masterMIP_gamma_zero_eq_zero_iff_one_le_voteCount hmip]
  exact forall_congr' fun i ↦ by rw [S.honestTally_eq_voteCount hvalid i]

/-- Exact equivalence between fixed-length `(RO-Σ̂-B)` with at least one vote per candidate and the
master MIP augmented with `∀ i, γ i 0 = 0` (`prob:remove_zero_gamma`). -/
theorem isFeasibleROSubsetB_and_one_le_honestTally_iff_exists_masterMIPFeasible
    (S : BallotStyle Cand Contest) (SigmaHat : Finset (Equiv.Perm Cand))
    {B : ℕ} {β : Fin B → Finset Cand} :
    (S.IsFeasibleROSubsetB SigmaHat B β ∧ ∀ i : Cand, 1 ≤ S.honestTally β i) ↔
      ∃ (γ : Cand → Fin (B + 1) → ℝ) (y : Cand → Cand → ℝ)
        (p : Equiv.Perm Cand → Fin B → Contest → ℝ),
        S.MasterMIPFeasible SigmaHat B (binaryOfDeck β) γ y p ∧ ∀ i : Cand, γ i 0 = 0 := by
  constructor
  · rintro ⟨hfeas, hpos⟩
    obtain ⟨γ, y, p, hmip⟩ := S.exists_masterMIPFeasible_of_isFeasibleROSubsetB hfeas
    refine ⟨γ, y, p, hmip, (S.masterMIP_gamma_zero_eq_zero_iff_one_le_honestTally hmip).mpr ?_⟩
    simpa only [deckOfBinary_binaryOfDeck] using hpos
  · rintro ⟨γ, y, p, hmip, hγ0⟩
    have hfeas : S.IsFeasibleROSubsetB SigmaHat B β := by
      simpa only [deckOfBinary_binaryOfDeck] using S.isFeasibleROSubsetB_deckOfBinary hmip
    have hpos := (S.masterMIP_gamma_zero_eq_zero_iff_one_le_honestTally hmip).mp hγ0
    simpa only [deckOfBinary_binaryOfDeck] using And.intro hfeas hpos

/-- Feasibility of `(B, β)` for `(RO-Σ)` augmented with the state requirement that every candidate
receives at least one vote (`appx:statelaws:atleastone`). -/
def IsFeasibleROSwapPositive (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  S.IsFeasibleROSwap B β ∧ ∀ i : Cand, 1 ≤ S.honestTally β i

theorem isFeasibleROSwapPositive_def (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleROSwapPositive B β ↔
      S.IsFeasibleROSwap B β ∧ ∀ i : Cand, 1 ≤ S.honestTally β i := by rfl

@[simp]
theorem isFeasibleROSwapPositive_iff (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsFeasibleROSwapPositive B β ↔
      S.IsFeasibleROSwap B β ∧ ∀ i : Cand, 1 ≤ S.honestTally β i := by rfl

/-- Optimality of `(B, β)` among `(RO-Σ)`-feasible decks giving every candidate at least one vote
(`appx:statelaws:atleastone`). -/
def IsOptimalROSwapPositive (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  S.IsFeasibleROSwapPositive B β ∧
    ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSwapPositive B' β' → B ≤ B'

@[simp]
theorem isOptimalROSwapPositive_iff (S : BallotStyle Cand Contest)
    (B : ℕ) (β : Fin B → Finset Cand) :
    S.IsOptimalROSwapPositive B β ↔
      S.IsFeasibleROSwapPositive B β ∧
        ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleROSwapPositive B' β' → B ≤ B' := by
  rfl

/-- Every ballot style admits a feasible `(RO-Σ)` test deck giving every candidate at least one
vote (`appx:statelaws:atleastone`). -/
theorem exists_isFeasibleROSwapPositive (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsFeasibleROSwapPositive B β := by
  classical
  let N := Fintype.card Cand
  have hN : 0 < N := S.card_cand_pos
  let e : Cand ≃ Fin N := Fintype.equivFin Cand
  let β : Fin (N * N) → Finset Cand := fun b ↦
    let p := finProdFinEquiv.symm b
    if p.2.val ≤ p.1.val then {e.symm p.1} else ∅
  have hval : ∀ b : Fin (N * N), β b ∈ S.validBallots := fun b ↦ by
    dsimp only [β]
    split_ifs
    · exact S.singleton_mem_validBallots _
    · exact S.empty_mem_validBallots
  have hcount : ∀ i : Cand, voteCount β i = (e i).val + 1 := fun i ↦ by
    rw [voteCount_eq_card_filter]
    have hbij : (Finset.Iic (e i)).card =
        (Finset.univ.filter fun b : Fin (N * N) ↦ i ∈ β b).card := by
      refine Finset.card_bij (fun t _ ↦ finProdFinEquiv (e i, t)) (fun t ht ↦ ?_)
        (fun t₁ _ t₂ _ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2) (fun b hb ↦ ?_)
      · rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at ht
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [β]
        rw [finProdFinEquiv.symm_apply_apply]
        simp [ht]
      · have hmem : i ∈ β b := (Finset.mem_filter.mp hb).2
        dsimp only [β] at hmem
        split_ifs at hmem with hle
        · rw [Finset.mem_singleton] at hmem
          have hp1 : (finProdFinEquiv.symm b).1 = e i := by simpa using congr_arg e hmem.symm
          refine ⟨(finProdFinEquiv.symm b).2, ?_, ?_⟩
          · rw [Finset.mem_Iic, Fin.le_iff_val_le_val, ← hp1]; exact hle
          · rw [← hp1, Prod.eta, finProdFinEquiv.apply_symm_apply]
        · simp at hmem
    rw [← hbij, Fin.card_Iic]
  refine ⟨N * N, β, (S.isFeasibleROSwapPositive_iff (N * N) β).mpr ⟨?_, fun i ↦ ?_⟩⟩
  · refine S.isFeasibleROSwap_of_injective_voteCount (Nat.mul_pos hN hN) hval fun i₁ i₂ heq ↦ ?_
    rw [hcount i₁, hcount i₂] at heq
    exact e.injective (Fin.ext (Nat.succ.inj heq))
  · rw [S.honestTally_eq_voteCount hval i, hcount i]
    exact Nat.succ_pos _

/-- Every ballot style admits a minimum-length `(RO-Σ)` test deck giving every candidate at least
one vote (`appx:statelaws:atleastone`). -/
theorem exists_isOptimalROSwapPositive (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsOptimalROSwapPositive B β := by
  classical
  have hex := S.exists_isFeasibleROSwapPositive
  let B_opt := Nat.find hex
  obtain ⟨β_opt, hβ_opt⟩ := Nat.find_spec hex
  exact ⟨B_opt, β_opt, (S.isOptimalROSwapPositive_iff B_opt β_opt).mpr
    ⟨hβ_opt, fun B' β' hB' ↦ Nat.find_min' hex ⟨β', hB'⟩⟩⟩

end BallotStyle

end AtLeastOneVote

/-! ### Deck Augmentation and Overvoted Ballots (`appx:statelaws:overvotes`) -/

section DeckAugmentation

/-- Appends a single extra filled-out ballot `β_extra` to the end of a length-`B` deck `β`
(`appx:statelaws:overvotes`). -/
def appendBallot {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (β_extra : Finset Cand) : Fin (B + 1) → Finset Cand :=
  Fin.snoc β β_extra

theorem appendBallot_def {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (β_extra : Finset Cand) :
    appendBallot β β_extra = Fin.snoc β β_extra := by rfl

@[simp]
theorem appendBallot_castSucc {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (β_extra : Finset Cand) (b : Fin B) :
    appendBallot β β_extra (Fin.castSucc b) = β b := by
  rw [appendBallot_def, Fin.snoc_castSucc]

@[simp]
theorem appendBallot_last {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (β_extra : Finset Cand) :
    appendBallot β β_extra (Fin.last B) = β_extra := by
  rw [appendBallot_def, Fin.snoc_last]

/-- The filled-out ballot `β̄ = 𝒩` marking every candidate in every contest (`prop:overvote_1`). -/
def fullBallot (Cand : Type*) [Fintype Cand] : Finset Cand :=
  Finset.univ

theorem fullBallot_def (Cand : Type*) [Fintype Cand] :
    fullBallot Cand = Finset.univ := by rfl

@[simp]
theorem mem_fullBallot {Cand : Type*} [Fintype Cand] (i : Cand) :
    i ∈ fullBallot Cand := by
  rw [fullBallot_def]
  exact Finset.mem_univ i

end DeckAugmentation

section OvervotedBallots

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Honest tally of an augmented deck `(β_1, …, β_B, β_extra)` decomposes into `T*_i(β)` plus the
single-ballot indicator of `β_extra` (`appx:statelaws:overvotes`). -/
theorem honestTally_appendBallot (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (β_extra : Finset Cand) (i : Cand) [Decidable (i ∈ β_extra)] :
    S.honestTally (appendBallot β β_extra) i = S.honestTally β i +
      if i ∈ β_extra ∧ S.contestCount (S.contestOf i) β_extra ≤ S.maxVotes (S.contestOf i)
      then 1 else 0 := by
  classical
  rw [S.honestTally_eq_sum_ite, Fin.sum_univ_castSucc, S.honestTally_eq_sum_ite]
  simp only [appendBallot_castSucc, appendBallot_last]

/-- Misconfigured tally `T^σ_i` of an augmented deck `(β_1, …, β_B, β_extra)` decomposes into
`T^σ_i(β)` plus the single-ballot indicator of `β_extra` (`appx:statelaws:overvotes`). -/
theorem swapTally_appendBallot (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (β_extra : Finset Cand) (i : Cand) [Decidable (σ i ∈ β_extra)] :
    S.swapTally σ (appendBallot β β_extra) i = S.swapTally σ β i +
      if σ i ∈ β_extra ∧ S.swapContestCount σ (S.contestOf i) β_extra ≤ S.maxVotes (S.contestOf i)
      then 1 else 0 := by
  classical
  rw [S.swapTally_eq_sum_ite, Fin.sum_univ_castSucc, S.swapTally_eq_sum_ite]
  simp only [appendBallot_castSucc, appendBallot_last]

@[simp]
theorem contestCount_fullBallot (S : BallotStyle Cand Contest) (c : Contest) :
    S.contestCount c (fullBallot Cand) = (S.candidates c).card := by
  classical
  rw [S.contestCount_eq_card_filter]
  simp

@[simp]
theorem swapContestCount_fullBallot (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : Contest) :
    S.swapContestCount σ c (fullBallot Cand) = (S.candidates c).card := by
  classical
  rw [S.swapContestCount_eq_card_filter]
  simp

/-- The all-targets ballot `fullBallot Cand` contains an overvote (`∉ ℬ`) if and only if the
ballot style has at least one competitive contest (`appx:statelaws:overvotes`). -/
theorem fullBallot_notMem_validBallots_iff (S : BallotStyle Cand Contest) :
    fullBallot Cand ∉ S.validBallots ↔ ∃ c : Contest, S.IsCompetitive c := by
  rw [S.mem_validBallots_iff, not_forall]
  exact exists_congr fun c ↦ by rw [S.contestCount_fullBallot, not_le, S.isCompetitive_iff]

theorem honestTally_appendBallot_fullBallot (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) :
    S.honestTally (appendBallot β (fullBallot Cand)) i = S.honestTally β i +
      if (S.candidates (S.contestOf i)).card ≤ S.maxVotes (S.contestOf i) then 1 else 0 := by
  classical
  rw [S.honestTally_appendBallot]
  simp

theorem swapTally_appendBallot_fullBallot (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) :
    S.swapTally σ (appendBallot β (fullBallot Cand)) i = S.swapTally σ β i +
      if (S.candidates (S.contestOf i)).card ≤ S.maxVotes (S.contestOf i) then 1 else 0 := by
  classical
  rw [S.swapTally_appendBallot]
  simp

/-- Appending the all-targets ballot `β̄ = 𝒩` to any `(RO-Σ)`-feasible test deck `(B, β)` preserves
detection of every non-identity bijection `σ ∈ Σ` (`prop:overvote_1`). -/
theorem swapTally_appendBallot_fullBallot_ne_honestTally (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β) :
    ∀ σ ∈ swapSet Cand,
      S.swapTally σ (appendBallot β (fullBallot Cand)) ≠
        S.honestTally (appendBallot β (fullBallot Cand)) := by
  rcases (S.isFeasibleROSwap_def B β).mp hfeas with ⟨_, _, hdet⟩
  intro σ hσ heq
  refine hdet σ hσ ?_
  ext i
  have hi := congr_fun heq i
  rw [S.swapTally_appendBallot_fullBallot, S.honestTally_appendBallot_fullBallot] at hi
  exact Nat.add_right_cancel hi

/-- A filled-out ballot `β̃` satisfies the strict minimal-overvote state requirement if it marks
precisely `v_c + 1` targets in every competitive contest (`|𝒩_c| > v_c`) and `0` targets in every
noncompetitive contest (`prop:overvote_2`). -/
def IsMinimalOvervoteBallot (S : BallotStyle Cand Contest) (β_tilde : Finset Cand) : Prop :=
  ∀ c : Contest,
    S.contestCount c β_tilde =
      if S.maxVotes c < (S.candidates c).card then S.maxVotes c + 1 else 0

theorem isMinimalOvervoteBallot_def (S : BallotStyle Cand Contest) (β_tilde : Finset Cand) :
    S.IsMinimalOvervoteBallot β_tilde ↔
      ∀ c : Contest,
        S.contestCount c β_tilde =
          if S.maxVotes c < (S.candidates c).card then S.maxVotes c + 1 else 0 := by rfl

@[simp]
theorem isMinimalOvervoteBallot_iff (S : BallotStyle Cand Contest) (β_tilde : Finset Cand) :
    S.IsMinimalOvervoteBallot β_tilde ↔
      ∀ c : Contest,
        S.contestCount c β_tilde =
          if S.maxVotes c < (S.candidates c).card then S.maxVotes c + 1 else 0 := by rfl

/-- Every ballot style admits a filled-out ballot `β̃` satisfying `IsMinimalOvervoteBallot`
(`prop:overvote_2`). -/
theorem exists_isMinimalOvervoteBallot (S : BallotStyle Cand Contest) :
    ∃ β_tilde : Finset Cand, S.IsMinimalOvervoteBallot β_tilde := by
  classical
  have hchoice : ∀ c : Contest, ∃ s : Finset Cand, s ⊆ S.candidates c ∧
      s.card = if S.maxVotes c < (S.candidates c).card then S.maxVotes c + 1 else 0 := fun c ↦ by
    by_cases hc : S.maxVotes c < (S.candidates c).card
    · simp only [hc, ↓reduceIte]
      exact Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    · simp only [hc, ↓reduceIte]
      exact ⟨∅, Finset.empty_subset _, Finset.card_empty⟩
  let part : Contest → Finset Cand := fun c ↦ (hchoice c).choose
  have hsub : ∀ c : Contest, part c ⊆ S.candidates c := fun c ↦ (hchoice c).choose_spec.1
  have hcard : ∀ c : Contest,
      (part c).card = if S.maxVotes c < (S.candidates c).card then S.maxVotes c + 1 else 0 :=
    fun c ↦ (hchoice c).choose_spec.2
  refine ⟨Finset.univ.biUnion part, (S.isMinimalOvervoteBallot_iff _).mpr fun c ↦ ?_⟩
  rw [S.contestCount_eq_card_inter]
  have hinter : S.candidates c ∩ Finset.univ.biUnion part = part c := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hic, c', hip⟩ ↦ ?_, fun hip ↦ ⟨hsub c hip, c, hip⟩⟩
    have hc_eq : c = c' := S.contest_eq_of_mem hic (hsub c' hip)
    rwa [hc_eq]
  rw [hinter, hcard c]

/-- Any `IsMinimalOvervoteBallot` overvotes (`∉ ℬ`) if and only if some contest is competitive. -/
theorem isMinimalOvervoteBallot_notMem_validBallots_iff (S : BallotStyle Cand Contest)
    {β_tilde : Finset Cand} (hβ_tilde : S.IsMinimalOvervoteBallot β_tilde) :
    β_tilde ∉ S.validBallots ↔ ∃ c : Contest, S.IsCompetitive c := by
  rw [S.mem_validBallots_iff, not_forall]
  refine exists_congr fun c ↦ ?_
  rw [(S.isMinimalOvervoteBallot_iff β_tilde).mp hβ_tilde c, S.isCompetitive_iff]
  by_cases hc : S.maxVotes c < (S.candidates c).card <;> simp [hc]

/-- When no ballot in an overvote-free deck `β` induces an overvote under `σ`, the total sum of
`T*_i(β)` across all contests and candidates equals the total sum of `T^σ_i(β)`
(`line:bradenname`). -/
theorem sum_honestTally_eq_sum_swapTally_of_forall_swapContestCount_le
    (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (hover : ∀ (b : Fin B) (c : Contest), S.swapContestCount σ c (β b) ≤ S.maxVotes c) :
    ∑ i : Cand, S.honestTally β i = ∑ i : Cand, S.swapTally σ β i := by
  classical
  have hswap_eq : ∀ i : Cand, S.swapTally σ β i = voteCount β (σ i) := fun i ↦ by
    rw [S.swapTally_eq_sum_ite, voteCount_eq_sum_ite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hle := hover b (S.contestOf i)
    by_cases hm : σ i ∈ β b <;> simp [hm, hle]
  calc
    ∑ i : Cand, S.honestTally β i = ∑ i : Cand, voteCount β i :=
      Finset.sum_congr rfl fun i _ ↦ S.honestTally_eq_voteCount hβ i
    _ = ∑ i : Cand, voteCount β (σ i) := (sum_voteCount_comp_perm β σ).symm
    _ = ∑ i : Cand, S.swapTally σ β i := Finset.sum_congr rfl fun i _ ↦ (hswap_eq i).symm

/-- Appending a `IsMinimalOvervoteBallot` `β̃` leaves the honest tally `T*_i` unchanged for every
candidate `i` (`prop:overvote_2`). -/
theorem honestTally_appendBallot_of_isMinimalOvervoteBallot (S : BallotStyle Cand Contest)
    {B : ℕ} (β : Fin B → Finset Cand) {β_tilde : Finset Cand}
    (hβ_tilde : S.IsMinimalOvervoteBallot β_tilde) (i : Cand) :
    S.honestTally (appendBallot β β_tilde) i = S.honestTally β i := by
  classical
  rw [S.honestTally_appendBallot]
  have hc := (S.isMinimalOvervoteBallot_iff β_tilde).mp hβ_tilde (S.contestOf i)
  have hnot : ¬ (i ∈ β_tilde ∧
      S.contestCount (S.contestOf i) β_tilde ≤ S.maxVotes (S.contestOf i)) := by
    rintro ⟨hi_mem, hle⟩
    rw [hc] at hle
    by_cases hcomp : S.maxVotes (S.contestOf i) < (S.candidates (S.contestOf i)).card
    · simp [hcomp] at hle
    · rw [S.contestCount_eq_card_inter] at hc
      simp only [hcomp, ↓reduceIte, Finset.card_eq_zero] at hc
      have hmem_inter : i ∈ S.candidates (S.contestOf i) ∩ β_tilde :=
        Finset.mem_inter.mpr ⟨S.mem_candidates_contestOf i, hi_mem⟩
      rw [hc] at hmem_inter
      exact Finset.notMem_empty i hmem_inter
  simp [hnot]

/-- Appending any extra ballot `β_extra` cannot decrease `T^σ_i` (`prop:overvote_2`). -/
theorem swapTally_le_swapTally_appendBallot (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand)
    (β_extra : Finset Cand) (i : Cand) :
    S.swapTally σ β i ≤ S.swapTally σ (appendBallot β β_extra) i := by
  classical
  rw [S.swapTally_appendBallot]
  exact Nat.le_add_right _ _

/-- Augmenting any `(RO-Σ)`-feasible deck `(B, β)` with a minimal overvoted ballot `β̃` guarantees
that for every `σ ∈ Σ`, either one of the first `B` valid ballots is interpreted under `σ` as
containing an overvote, or `T^σ(β_1, …, β_B, β̃) ≠ T*(β_1, …, β_B, β̃)` (`prop:overvote_2`). -/
theorem overvote_or_swapTally_appendBallot_ne_honestTally (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β)
    {β_tilde : Finset Cand} (hβ_tilde : S.IsMinimalOvervoteBallot β_tilde) :
    ∀ σ ∈ swapSet Cand,
      (∃ (b : Fin B) (c : Contest), S.maxVotes c < S.swapContestCount σ c (β b)) ∨
        S.swapTally σ (appendBallot β β_tilde) ≠ S.honestTally (appendBallot β β_tilde) := by
  rcases (S.isFeasibleROSwap_def B β).mp hfeas with ⟨_, hval, hdet⟩
  intro σ hσ
  by_cases hover : ∃ (b : Fin B) (c : Contest), S.maxVotes c < S.swapContestCount σ c (β b)
  · exact Or.inl hover
  · refine Or.inr ?_
    have hover_le : ∀ (b : Fin B) (c : Contest), S.swapContestCount σ c (β b) ≤ S.maxVotes c := by
      intro b c; push Not at hover; exact hover b c
    have hsum_eq := S.sum_honestTally_eq_sum_swapTally_of_forall_swapContestCount_le σ hval hover_le
    have hex_lt : ∃ i : Cand, S.honestTally β i < S.swapTally σ β i := by
      by_contra hall
      push Not at hall
      have hpt := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hall i).mp hsum_eq.symm
      exact hdet σ hσ (funext fun i ↦ hpt i (Finset.mem_univ i))
    obtain ⟨i, hlt⟩ := hex_lt
    intro heq
    have hi := congr_fun heq i
    rw [S.honestTally_appendBallot_of_isMinimalOvervoteBallot β hβ_tilde i] at hi
    have hle := S.swapTally_le_swapTally_appendBallot σ β β_tilde i
    omega

/-! ### Ballot-Level Overvote-Alert Functionality Model (`ass:functionality`) -/

/-- Ballot-level overvote-alert predicate of a properly operating voting machine on ballot `b` of
deck `β`, indicating that at least one contest on `β b` contains an overvote without revealing
which contest(s) overvoted (`ass:functionality`). -/
def honestOvervoteAlert (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) : Prop :=
  ∃ c : Contest, S.maxVotes c < S.contestCount c (β b)

theorem honestOvervoteAlert_def (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    S.honestOvervoteAlert β b ↔ ∃ c : Contest, S.maxVotes c < S.contestCount c (β b) := by rfl

@[simp]
theorem honestOvervoteAlert_iff (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    S.honestOvervoteAlert β b ↔ ∃ c : Contest, S.maxVotes c < S.contestCount c (β b) := by rfl

theorem honestOvervoteAlert_iff_notMem_validBallots (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    S.honestOvervoteAlert β b ↔ β b ∉ S.validBallots := by
  rw [S.honestOvervoteAlert_iff, S.mem_validBallots_iff, not_forall]
  exact exists_congr fun _ ↦ not_le.symm

/-- Ballot-level overvote-alert predicate of a voting machine configured with mapping `σ` on
ballot `b` of deck `β` (`ass:functionality`). -/
def swapOvervoteAlert (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) : Prop :=
  ∃ c : Contest, S.maxVotes c < S.swapContestCount σ c (β b)

theorem swapOvervoteAlert_def (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    S.swapOvervoteAlert σ β b ↔
      ∃ c : Contest, S.maxVotes c < S.swapContestCount σ c (β b) := by rfl

@[simp]
theorem swapOvervoteAlert_iff (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    S.swapOvervoteAlert σ β b ↔
      ∃ c : Contest, S.maxVotes c < S.swapContestCount σ c (β b) := by rfl

theorem swapOvervoteAlert_one (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    S.swapOvervoteAlert 1 β b ↔ S.honestOvervoteAlert β b := by
  simp

/-- Set of ballot indices in deck `β` triggering an overvote alert on a properly operating machine
(`ass:functionality`). -/
noncomputable def honestAlertBallots (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) : Finset (Fin B) := by
  classical
  exact Finset.univ.filter fun b ↦ S.honestOvervoteAlert β b

@[simp]
theorem mem_honestAlertBallots_iff (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} {b : Fin B} :
    b ∈ S.honestAlertBallots β ↔ S.honestOvervoteAlert β b := by
  classical
  simp [honestAlertBallots]

/-- Set of ballot indices in deck `β` triggering an overvote alert on a machine configured with
mapping `σ` (`ass:functionality`). -/
noncomputable def swapAlertBallots (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) : Finset (Fin B) := by
  classical
  exact Finset.univ.filter fun b ↦ S.swapOvervoteAlert σ β b

@[simp]
theorem mem_swapAlertBallots_iff (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) {B : ℕ}
    {β : Fin B → Finset Cand} {b : Fin B} :
    b ∈ S.swapAlertBallots σ β ↔ S.swapOvervoteAlert σ β b := by
  classical
  simp [swapAlertBallots]

/-- None of the first `B` valid ballots in `appendBallot β β_extra` produces an overvote alert on
the honest machine (`ass:functionality`). -/
theorem not_honestOvervoteAlert_castSucc (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (β_extra : Finset Cand) (b : Fin B) :
    ¬ S.honestOvervoteAlert (appendBallot β β_extra) (Fin.castSucc b) := by
  rw [S.honestOvervoteAlert_iff_notMem_validBallots, appendBallot_castSucc, not_not]
  exact hβ b

/-- On `appendBallot β β_tilde` with `IsMinimalOvervoteBallot β_tilde`, the final ballot triggers
an honest overvote alert if and only if some contest is competitive (`ass:functionality`). -/
theorem honestOvervoteAlert_last_iff_exists_isCompetitive (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) {β_tilde : Finset Cand}
    (hβ_tilde : S.IsMinimalOvervoteBallot β_tilde) :
    S.honestOvervoteAlert (appendBallot β β_tilde) (Fin.last B) ↔
      ∃ c : Contest, S.IsCompetitive c := by
  rw [S.honestOvervoteAlert_iff_notMem_validBallots, appendBallot_last,
    S.isMinimalOvervoteBallot_notMem_validBallots_iff hβ_tilde]

/-- Under `ass:functionality`, for every `(RO-Σ)`-feasible `(B, β)`, minimal overvoted ballot
`β̃`, and misconfiguration `σ ∈ Σ`, the augmented deck `appendBallot β β_tilde` either triggers an
unexpected overvote alert on one of the first `B` valid ballots or produces a candidate tally
mismatch (`prop:overvote_2`, `ass:functionality`). -/
theorem unexpected_alert_or_tally_ne_appendBallot (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β)
    {β_tilde : Finset Cand} (hβ_tilde : S.IsMinimalOvervoteBallot β_tilde) :
    ∀ σ ∈ swapSet Cand,
      (∃ b : Fin B,
        S.swapOvervoteAlert σ (appendBallot β β_tilde) (Fin.castSucc b) ∧
          ¬ S.honestOvervoteAlert (appendBallot β β_tilde) (Fin.castSucc b)) ∨
        S.swapTally σ (appendBallot β β_tilde) ≠ S.honestTally (appendBallot β β_tilde) := by
  have hval := ((S.isFeasibleROSwap_def B β).mp hfeas).2.1
  intro σ hσ
  rcases S.overvote_or_swapTally_appendBallot_ne_honestTally hfeas hβ_tilde σ hσ with
    ⟨b, c, hover⟩ | hne
  · refine Or.inl ⟨b, ?_, S.not_honestOvervoteAlert_castSucc hval β_tilde b⟩
    rw [S.swapOvervoteAlert_iff, appendBallot_castSucc]
    exact ⟨c, hover⟩
  · exact Or.inr hne

/-- Full observable distinguishability under `ass:functionality`: for every `(RO-Σ)`-feasible
`(B, β)`, minimal overvoted ballot `β̃`, and `σ ∈ Σ`, the combined `(tally, alertBallots)` output
of machine `σ` on `appendBallot β β_tilde` differs from that of a properly operating machine. -/
theorem swapTally_and_alertBallots_appendBallot_ne (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β)
    {β_tilde : Finset Cand} (hβ_tilde : S.IsMinimalOvervoteBallot β_tilde) :
    ∀ σ ∈ swapSet Cand,
      (S.swapTally σ (appendBallot β β_tilde),
          S.swapAlertBallots σ (appendBallot β β_tilde)) ≠
        (S.honestTally (appendBallot β β_tilde),
          S.honestAlertBallots (appendBallot β β_tilde)) := by
  intro σ hσ heq
  rcases Prod.mk.inj heq with ⟨htally, halerts⟩
  rcases S.unexpected_alert_or_tally_ne_appendBallot hfeas hβ_tilde σ hσ with
    ⟨b, hswap_al, hnot_hon_al⟩ | hne
  · have hmem : Fin.castSucc b ∈ S.swapAlertBallots σ (appendBallot β β_tilde) :=
      (S.mem_swapAlertBallots_iff σ).mpr hswap_al
    rw [halerts, S.mem_honestAlertBallots_iff] at hmem
    exact hnot_hon_al hmem
  · exact hne htally

end BallotStyle

end OvervotedBallots

end Papers.arxiv_2308_02306
