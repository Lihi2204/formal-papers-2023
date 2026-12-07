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
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Papers.arxiv_2308_02306.CuttingPlane
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Robust Logic and Accuracy Testing: Combining Noncompetitive Contests and Deck-Length Formulas

Formalizes Improvement 5 (Section 5.5, Proposition 3 and Example 1, with proof in Appendix F.6)
and the deck-length comparison quantities `NC`, `H`, and Remark 5 (Section 6.1) from Crimmins,
Halderman, and Sturt (`arXiv:2308.02306v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle.CombinedContest`, `BallotStyle.combinedCandidates`,
  `BallotStyle.combinedMaxVotes`, `BallotStyle.combinedSwapTally_eq_swapTally`,
  `BallotStyle.combinedHonestTally_eq_honestTally`, and `BallotStyle.combineNoncompetitive`
  (`prop:noncompetitive`).
- `Papers.arxiv_2308_02306.exampleNoncompOrigStyle` and `exampleNoncompCombStyle`
  (`example:noncompetitive`).
- `Papers.arxiv_2308_02306.BallotStyle.noncompetitiveCandCount`,
  `BallotStyle.michiganHeuristicLength`, and `remark5Style` (`O = 4 > max(H, NC) = 3`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v2`), lines 973–1044, 1093–1118,
  and 1739–1764.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

section CombiningNoncompetitive

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Computable decidability of whether a contest is competitive. -/
instance instDecidableIsCompetitive (S : BallotStyle Cand Contest) (c : Contest) :
    Decidable (S.IsCompetitive c) :=
  decidable_of_iff' (S.maxVotes c < (S.candidates c).card) (S.isCompetitive_iff c)

/-- Computable decidability of whether a contest is noncompetitive. -/
instance instDecidableIsNoncompetitive (S : BallotStyle Cand Contest) (c : Contest) :
    Decidable (S.IsNoncompetitive c) :=
  decidable_of_iff' ((S.candidates c).card = S.maxVotes c) (S.isNoncompetitive_iff c)

/-- Combined contest index type `𝒞̃ = {0} ∪ {c ∈ 𝒞 : |𝒩_c| > v_c}`. -/
abbrev CombinedContest (S : BallotStyle Cand Contest) : Type _ :=
  Option {c : Contest // S.IsCompetitive c}

/-- Candidate sets `𝒩̃_c` in the combined representation. -/
noncomputable def combinedCandidates (S : BallotStyle Cand Contest) :
    S.CombinedContest → Finset Cand
  | none => Finset.univ.filter fun i ↦ S.IsNoncompetitive (S.contestOf i)
  | some c => S.candidates c.1

@[simp] theorem combinedCandidates_none (S : BallotStyle Cand Contest) :
    S.combinedCandidates none =
      Finset.univ.filter fun i ↦ S.IsNoncompetitive (S.contestOf i) := by rfl
@[simp] theorem combinedCandidates_some (S : BallotStyle Cand Contest)
    (c : {c : Contest // S.IsCompetitive c}) :
    S.combinedCandidates (some c) = S.candidates c.1 := by rfl

theorem mem_combinedCandidates_none_iff (S : BallotStyle Cand Contest) {i : Cand} :
    i ∈ S.combinedCandidates none ↔ S.IsNoncompetitive (S.contestOf i) := by
  simp [combinedCandidates]
theorem mem_combinedCandidates_some_iff (S : BallotStyle Cand Contest)
    {c : {c : Contest // S.IsCompetitive c}} {i : Cand} :
    i ∈ S.combinedCandidates (some c) ↔ i ∈ S.candidates c.1 := by rfl

theorem combinedCandidates_none_eq_biUnion (S : BallotStyle Cand Contest) [DecidableEq Cand] :
    S.combinedCandidates none = (Finset.univ.filter S.IsNoncompetitive).biUnion S.candidates := by
  ext i; simp only [mem_combinedCandidates_none_iff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun hnc ↦ ⟨S.contestOf i, hnc, S.mem_candidates_contestOf i⟩,
    fun ⟨_, hnc, hi⟩ ↦ by rwa [S.contestOf_eq_iff.mpr hi]⟩

/-- Per-contest selection limits `ṽ_c` in the combined representation. -/
noncomputable def combinedMaxVotes (S : BallotStyle Cand Contest) : S.CombinedContest → ℕ
  | none => (S.combinedCandidates none).card
  | some c => S.maxVotes c.1

@[simp] theorem combinedMaxVotes_none (S : BallotStyle Cand Contest) :
    S.combinedMaxVotes none = (S.combinedCandidates none).card := by rfl
@[simp] theorem combinedMaxVotes_some (S : BallotStyle Cand Contest)
    (c : {c : Contest // S.IsCompetitive c}) :
    S.combinedMaxVotes (some c) = S.maxVotes c.1 := by rfl

/-- Unique contest in `S.CombinedContest` containing candidate `i`. -/
noncomputable def combinedContestOf (S : BallotStyle Cand Contest) (i : Cand) :
    S.CombinedContest :=
  if hc : S.IsCompetitive (S.contestOf i) then some ⟨S.contestOf i, hc⟩ else none

@[simp] theorem mem_combinedCandidates_combinedContestOf (S : BallotStyle Cand Contest)
    (i : Cand) : i ∈ S.combinedCandidates (S.combinedContestOf i) := by
  rw [combinedContestOf]; split_ifs with hc
  · exact S.mem_candidates_contestOf i
  · exact (S.mem_combinedCandidates_none_iff).mpr
      ((S.not_isCompetitive_iff_isNoncompetitive _).mp hc)

theorem combinedCandidates_pairwiseDisjoint (S : BallotStyle Cand Contest) :
    Pairwise fun c₁ c₂ ↦ Disjoint (S.combinedCandidates c₁) (S.combinedCandidates c₂) := by
  rintro (_ | c₁) (_ | c₂) hne
  · exact absurd rfl hne
  · refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    rw [mem_combinedCandidates_none_iff, S.contestOf_eq_iff.mpr hi₂] at hi₁
    exact (S.not_isCompetitive_iff_isNoncompetitive c₂.1).mpr hi₁ c₂.2
  · refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    rw [mem_combinedCandidates_none_iff, S.contestOf_eq_iff.mpr hi₁] at hi₂
    exact (S.not_isCompetitive_iff_isNoncompetitive c₁.1).mpr hi₂ c₁.2
  · exact S.pairwiseDisjoint fun h ↦ hne (congrArg some (Subtype.ext h))

theorem combinedContestOf_eq_iff (S : BallotStyle Cand Contest) {i : Cand}
    {c : S.CombinedContest} : S.combinedContestOf i = c ↔ i ∈ S.combinedCandidates c :=
  ⟨fun h ↦ h ▸ S.mem_combinedCandidates_combinedContestOf i, fun hi ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (S.combinedCandidates_pairwiseDisjoint hne)
      (S.mem_combinedCandidates_combinedContestOf i) hi⟩

/-- Number of candidates `j ∈ 𝒩̃_c` whose mapped target `σ(j)` is marked on ballot `β`. -/
noncomputable def combinedSwapContestCount (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    (c : S.CombinedContest) (β : Finset Cand) : ℕ := by
  classical exact ((S.combinedCandidates c).filter fun j ↦ σ j ∈ β).card

theorem combinedSwapContestCount_eq_card_filter (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : S.CombinedContest) (β : Finset Cand)
    [DecidablePred fun j : Cand ↦ σ j ∈ β] :
    S.combinedSwapContestCount σ c β =
      ((S.combinedCandidates c).filter fun j ↦ σ j ∈ β).card := by
  classical rw [combinedSwapContestCount]; congr 1; ext j; simp
theorem combinedSwapContestCount_le_card (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : S.CombinedContest) (β : Finset Cand) :
    S.combinedSwapContestCount σ c β ≤ (S.combinedCandidates c).card := by
  classical exact Finset.card_le_card (Finset.filter_subset _ _)
@[simp] theorem combinedSwapContestCount_some (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : {c : Contest // S.IsCompetitive c}) (β : Finset Cand) :
    S.combinedSwapContestCount σ (some c) β = S.swapContestCount σ c.1 β := by
  classical rw [combinedSwapContestCount, swapContestCount_eq_card_filter, combinedCandidates_some]

/-- Voting-machine output `T̃^σ_i(β_1, …, β_B)` in the combined contest representation. -/
noncomputable def combinedSwapTally (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand)
    {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) : ℕ := by
  classical
  exact ∑ b : Fin B,
    if σ i ∈ β b ∧ S.combinedSwapContestCount σ (S.combinedContestOf i) (β b) ≤
        S.combinedMaxVotes (S.combinedContestOf i)
    then 1 else 0

theorem combinedSwapTally_of_mem_combinedCandidates (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand) {c : S.CombinedContest} {i : Cand}
    (hi : i ∈ S.combinedCandidates c) [∀ b, Decidable (σ i ∈ β b)] :
    S.combinedSwapTally σ β i =
      ∑ b : Fin B,
        if σ i ∈ β b ∧ S.combinedSwapContestCount σ c (β b) ≤ S.combinedMaxVotes c
        then 1 else 0 := by
  classical
  rw [combinedSwapTally, S.combinedContestOf_eq_iff.mpr hi]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : σ i ∈ β b ∧ S.combinedSwapContestCount σ c (β b) ≤ S.combinedMaxVotes c <;> simp [h]

/-- Honest voting-machine output `T̃*_i(β_1, …, β_B)` in the combined representation. -/
noncomputable def combinedHonestTally (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) : ℕ := S.combinedSwapTally 1 β i

theorem combinedSwapTally_one (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) : S.combinedSwapTally 1 β = S.combinedHonestTally β := by rfl

theorem swapTally_eq_voteCount_of_isNoncompetitive (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand) {i : Cand}
    (hnc : S.IsNoncompetitive (S.contestOf i)) :
    S.swapTally σ β i = voteCount β (σ i) := by
  classical
  rw [S.swapTally_eq_sum_ite σ β i, voteCount_eq_sum_ite]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hle : S.swapContestCount σ (S.contestOf i) (β b) ≤ S.maxVotes (S.contestOf i) :=
    (S.isNoncompetitive_iff _).mp hnc ▸ S.swapContestCount_le_card_candidates σ (S.contestOf i) _
  by_cases hm : σ i ∈ β b <;> simp [hm, hle]

/-- Combining all noncompetitive contests preserves `T^σ_i(β_1, …, β_B)` across all subsets. -/
@[simp] theorem combinedSwapTally_eq_swapTally (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) :
    S.combinedSwapTally σ β i = S.swapTally σ β i := by
  classical
  by_cases hc : S.IsCompetitive (S.contestOf i)
  · have hmem : i ∈ S.combinedCandidates (some ⟨S.contestOf i, hc⟩) := S.mem_candidates_contestOf i
    rw [S.combinedSwapTally_of_mem_combinedCandidates σ β hmem,
      S.swapTally_of_mem_candidates σ β (S.mem_candidates_contestOf i)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [combinedSwapContestCount_some, combinedMaxVotes_some]
  · have hnc := (S.not_isCompetitive_iff_isNoncompetitive _).mp hc
    rw [S.combinedSwapTally_of_mem_combinedCandidates σ β
        ((S.mem_combinedCandidates_none_iff).mpr hnc),
      S.swapTally_eq_voteCount_of_isNoncompetitive σ β hnc, voteCount_eq_sum_ite]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hle := S.combinedSwapContestCount_le_card σ none (β b)
    by_cases hm : σ i ∈ β b <;> simp only [combinedMaxVotes_none, hm, hle, and_self, false_and,
      ↓reduceIte]

/-- Combining all noncompetitive contests preserves `T*_i(β_1, …, β_B)` across all subsets. -/
@[simp] theorem combinedHonestTally_eq_honestTally (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) :
    S.combinedHonestTally β i = S.honestTally β i := by
  rw [combinedHonestTally, S.combinedSwapTally_eq_swapTally 1 β i]
  exact congr_fun (S.swapTally_one β) i

/-- Genuine `BallotStyle` formed by merging all noncompetitive contests of `S` into `none`. -/
noncomputable def combineNoncompetitive (S : BallotStyle Cand Contest)
    (hnc : ∃ c : Contest, S.IsNoncompetitive c) : BallotStyle Cand S.CombinedContest where
  candidates := S.combinedCandidates
  maxVotes := S.combinedMaxVotes
  contest_nonempty := ⟨none⟩
  exists_contest := fun i ↦ ⟨S.combinedContestOf i, S.mem_combinedCandidates_combinedContestOf i⟩
  pairwiseDisjoint := S.combinedCandidates_pairwiseDisjoint
  one_le_maxVotes := fun
    | none => by
      obtain ⟨c₀, hc₀⟩ := hnc; obtain ⟨i₀, hi₀⟩ := S.candidates_nonempty c₀
      exact Finset.card_pos.mpr
        ⟨i₀, (S.mem_combinedCandidates_none_iff).mpr ((S.contestOf_eq_iff.mpr hi₀).symm ▸ hc₀)⟩
    | some c => S.one_le_maxVotes c.1
  maxVotes_le_card := fun | none => le_rfl | some c => S.maxVotes_le_card c.1

@[simp] theorem combineNoncompetitive_candidates (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) :
    (S.combineNoncompetitive hnc).candidates = S.combinedCandidates := by rfl
@[simp] theorem combineNoncompetitive_maxVotes (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) :
    (S.combineNoncompetitive hnc).maxVotes = S.combinedMaxVotes := by rfl

@[simp] theorem combineNoncompetitive_validBallots (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) :
    (S.combineNoncompetitive hnc).validBallots = S.validBallots := by
  classical
  ext β; simp only [mem_validBallots_iff]; refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · by_cases hc : S.IsCompetitive c
    · simpa [contestCount_eq_card_inter, combineNoncompetitive] using h (some ⟨c, hc⟩)
    · rw [← (S.isNoncompetitive_iff c).mp ((S.not_isCompetitive_iff_isNoncompetitive c).mp hc)]
      exact S.contestCount_le_card_candidates c β
  · cases c with
    | none => exact (S.combineNoncompetitive hnc).contestCount_le_card_candidates none β
    | some c => simpa [contestCount_eq_card_inter, combineNoncompetitive] using h c.1

@[simp] theorem combineNoncompetitive_swapTally_apply (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand) :
    (S.combineNoncompetitive hnc).swapTally σ β = S.swapTally σ β := by
  classical
  ext i
  have hmem : i ∈ (S.combineNoncompetitive hnc).candidates (S.combinedContestOf i) :=
    S.mem_combinedCandidates_combinedContestOf i
  rw [(S.combineNoncompetitive hnc).swapTally_of_mem_candidates σ β hmem,
    ← S.combinedSwapTally_eq_swapTally σ β i,
    S.combinedSwapTally_of_mem_combinedCandidates σ β
      (S.mem_combinedCandidates_combinedContestOf i)]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [swapContestCount_eq_card_filter, combinedSwapContestCount_eq_card_filter,
      combineNoncompetitive_candidates, combineNoncompetitive_maxVotes]
theorem combineNoncompetitive_swapTally (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) :
    @swapTally Cand S.CombinedContest _ _ (S.combineNoncompetitive hnc) =
      @swapTally Cand Contest _ _ S := by
  funext σ B β; exact S.combineNoncompetitive_swapTally_apply hnc σ β

@[simp] theorem combineNoncompetitive_honestTally_apply (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) {B : ℕ} (β : Fin B → Finset Cand) :
    (S.combineNoncompetitive hnc).honestTally β = S.honestTally β := by
  rw [← (S.combineNoncompetitive hnc).swapTally_one β,
    S.combineNoncompetitive_swapTally_apply hnc 1 β, S.swapTally_one]
theorem combineNoncompetitive_honestTally (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) :
    @honestTally Cand S.CombinedContest _ _ (S.combineNoncompetitive hnc) =
      @honestTally Cand Contest _ _ S := by
  funext B β; exact S.combineNoncompetitive_honestTally_apply hnc β

theorem combineNoncompetitive_isFeasibleROSwap (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) :
    (S.combineNoncompetitive hnc).IsFeasibleROSwap = S.IsFeasibleROSwap := by
  ext B β; simp only [isFeasibleROSwap_def, combineNoncompetitive_validBallots,
    combineNoncompetitive_swapTally_apply, combineNoncompetitive_honestTally_apply]
@[simp] theorem combineNoncompetitive_isFeasibleROSwap_iff (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) (B : ℕ) (β : Fin B → Finset Cand) :
    (S.combineNoncompetitive hnc).IsFeasibleROSwap B β ↔ S.IsFeasibleROSwap B β := by
  rw [combineNoncompetitive_isFeasibleROSwap]

/-- Combining noncompetitive contests preserves the set of optimal solutions of `(RO-Σ)`. -/
theorem combineNoncompetitive_isOptimalROSwap (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) :
    (S.combineNoncompetitive hnc).IsOptimalROSwap = S.IsOptimalROSwap := by
  ext B β; simp only [isOptimalROSwap_iff, combineNoncompetitive_isFeasibleROSwap_iff]
theorem combineNoncompetitive_isOptimalROSwap_iff (S : BallotStyle Cand Contest)
    (hnc : ∃ c, S.IsNoncompetitive c) (B : ℕ) (β : Fin B → Finset Cand) :
    (S.combineNoncompetitive hnc).IsOptimalROSwap B β ↔ S.IsOptimalROSwap B β := by
  rw [combineNoncompetitive_isOptimalROSwap]

/-- Any `(RO-Σ)`-feasible deck assigns pairwise distinct vote counts across all candidates in all
noncompetitive contests. -/
theorem injOn_voteCount_combinedCandidates_none (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β) :
    Set.InjOn (voteCount β) (S.combinedCandidates none : Set Cand) := by
  classical
  intro i hi j hj hv
  by_contra hij
  obtain ⟨_, hval, hdet⟩ := (S.isFeasibleROSwap_def B β).mp hfeas
  have hi_nc := (S.mem_combinedCandidates_none_iff).mp hi
  have hj_nc := (S.mem_combinedCandidates_none_iff).mp hj
  have hσ : Equiv.swap i j ∈ swapSet Cand :=
    mem_swapSet_iff_exists_ne.mpr ⟨i, by rw [Equiv.swap_apply_left]; exact Ne.symm hij⟩
  refine hdet (Equiv.swap i j) hσ ((S.swapTally_eq_honestTally_iff hval _).mpr ⟨fun k ↦ ?_, ?_⟩)
  · by_cases hki : k = i
    · subst hki; simp [hv]
    · by_cases hkj : k = j
      · subst hkj; simp [hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  · intro c b
    by_cases hci : c = S.contestOf i
    · subst hci
      exact (S.isNoncompetitive_iff _).mp hi_nc ▸ S.swapContestCount_le_card_candidates _ _ _
    · by_cases hcj : c = S.contestOf j
      · subst hcj
        exact (S.isNoncompetitive_iff _).mp hj_nc ▸ S.swapContestCount_le_card_candidates _ _ _
      · have hsame : S.swapContestCount (Equiv.swap i j) c (β b) = S.contestCount c (β b) := by
          rw [swapContestCount_eq_card_filter, contestCount_eq_card_filter]
          refine congrArg Finset.card (Finset.filter_congr fun k hk ↦ ?_)
          have hki : k ≠ i := fun h ↦ hci (h ▸ (S.contestOf_eq_iff.mpr hk).symm)
          have hkj : k ≠ j := fun h ↦ hcj (h ▸ (S.contestOf_eq_iff.mpr hk).symm)
          rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [hsame]; exact (S.mem_validBallots_iff.mp (hval b)) c

end BallotStyle

end CombiningNoncompetitive

section NoncompetitiveExample

/-! ### Two-Contest Noncompetitive Iteration Example (`example:noncompetitive`) -/

/-- Original two-contest ballot style with `𝒩_1 = {1}, v_1 = 1` and `𝒩_2 = {2, 3}, v_2 = 2`. -/
def exampleNoncompOrigStyle : BallotStyle (Fin 3) (Fin 2) where
  candidates := fun | 0 => {0} | 1 => {1, 2}
  maxVotes := fun | 0 => 1 | 1 => 2
  contest_nonempty := ⟨0⟩
  exists_contest := fun i ↦ by fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  pairwiseDisjoint := fun c₁ c₂ hne ↦ by
    fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd rfl hne | decide
  one_le_maxVotes := fun c ↦ by fin_cases c <;> decide
  maxVotes_le_card := fun c ↦ by fin_cases c <;> decide

theorem exampleNoncompOrigStyle_isNoncompetitive (c : Fin 2) :
    exampleNoncompOrigStyle.IsNoncompetitive c := by
  rw [BallotStyle.isNoncompetitive_iff]; fin_cases c <;> decide

/-- Combined single-contest ballot style with `𝒩̃_0 = {0, 1, 2}` and `ṽ_0 = 3`. -/
def exampleNoncompCombStyle : BallotStyle (Fin 3) (Fin 1) where
  candidates := fun _ ↦ {0, 1, 2}
  maxVotes := fun _ ↦ 3
  contest_nonempty := ⟨0⟩
  exists_contest := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
  pairwiseDisjoint := fun c₁ c₂ hne ↦ by fin_cases c₁; fin_cases c₂; exact absurd rfl hne
  one_le_maxVotes := fun _ ↦ by decide
  maxVotes_le_card := fun _ ↦ by decide

theorem mem_validBallots_exampleNoncompOrigStyle (b : Finset (Fin 3)) :
    b ∈ exampleNoncompOrigStyle.validBallots := by
  rw [BallotStyle.mem_validBallots_iff]; intro c
  rw [← (exampleNoncompOrigStyle.isNoncompetitive_iff c).mp
      (exampleNoncompOrigStyle_isNoncompetitive c)]
  exact exampleNoncompOrigStyle.contestCount_le_card_candidates c b

theorem mem_validBallots_exampleNoncompCombStyle (b : Finset (Fin 3)) :
    b ∈ exampleNoncompCombStyle.validBallots := by
  rw [BallotStyle.mem_validBallots_iff]; intro c; fin_cases c
  exact (exampleNoncompCombStyle.contestCount_le_card_candidates 0 b).trans (by decide)

/-- Iteration-1 (`Σ̂ = ∅`) feasibility with symmetry breaking on the combined style. -/
def IsFeasibleExamplePart1 (B : ℕ) (β : Fin B → Finset (Fin 3)) : Prop :=
  exampleNoncompCombStyle.IsFeasibleROSubset ∅ B β ∧
    exampleNoncompCombStyle.honestTally β 0 < exampleNoncompCombStyle.honestTally β 1 ∧
    exampleNoncompCombStyle.honestTally β 1 < exampleNoncompCombStyle.honestTally β 2
/-- Iteration-1 (`Σ̂ = ∅`) optimality with symmetry breaking on the combined style. -/
def IsOptimalExamplePart1 (B : ℕ) (β : Fin B → Finset (Fin 3)) : Prop :=
  IsFeasibleExamplePart1 B β ∧
    ∀ (B' : ℕ) (β' : Fin B' → Finset (Fin 3)), IsFeasibleExamplePart1 B' β' → B ≤ B'
/-- First optimal length-`2` test deck `({1, 2}, {2})` for the combined iteration-1 problem. -/
def examplePart1Deck1 : Fin 2 → Finset (Fin 3) := ![{1, 2}, {2}]
/-- Second optimal length-`2` test deck `({2}, {1, 2})` for the combined iteration-1 problem. -/
def examplePart1Deck2 : Fin 2 → Finset (Fin 3) := ![{2}, {1, 2}]

theorem two_le_of_isFeasibleExamplePart1 {B : ℕ} {β : Fin B → Finset (Fin 3)}
    (h : IsFeasibleExamplePart1 B β) : 2 ≤ B := by
  rcases h with ⟨hfeas, h01, h12⟩
  have hval := (exampleNoncompCombStyle.isFeasibleROSubset_iff ∅ B β).mp hfeas |>.2.1
  rw [exampleNoncompCombStyle.honestTally_eq_voteCount hval 0,
    exampleNoncompCombStyle.honestTally_eq_voteCount hval 1] at h01
  rw [exampleNoncompCombStyle.honestTally_eq_voteCount hval 1,
    exampleNoncompCombStyle.honestTally_eq_voteCount hval 2] at h12
  have hle := voteCount_le_length β 2; omega

/-- The unique length-`2` optimal decks on the combined style are `![{1, 2}, {2}]` and
`![{2}, {1, 2}]`. -/
theorem isOptimalExamplePart1_two_iff (β : Fin 2 → Finset (Fin 3)) :
    IsOptimalExamplePart1 2 β ↔ β = examplePart1Deck1 ∨ β = examplePart1Deck2 := by
  have hfeas_iff : ∀ γ : Fin 2 → Finset (Fin 3),
      IsFeasibleExamplePart1 2 γ ↔ voteCount γ 0 < voteCount γ 1 ∧ voteCount γ 1 < voteCount γ 2 :=
    fun γ ↦ by
      have hval := fun b ↦ mem_validBallots_exampleNoncompCombStyle (γ b)
      rw [IsFeasibleExamplePart1, exampleNoncompCombStyle.isFeasibleROSubset_iff,
        exampleNoncompCombStyle.honestTally_eq_voteCount hval 0,
        exampleNoncompCombStyle.honestTally_eq_voteCount hval 1,
        exampleNoncompCombStyle.honestTally_eq_voteCount hval 2]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by decide, hval, by simp⟩, h⟩⟩
  refine ⟨fun hopt ↦ ?_, fun hor ↦ ⟨(hfeas_iff β).mpr ?_,
    fun _ _ h' ↦ two_le_of_isFeasibleExamplePart1 h'⟩⟩
  · obtain ⟨h01, h12⟩ := (hfeas_iff β).mp hopt.1
    have h2 := voteCount_le_length β 2
    have hc0 : voteCount β 0 = 0 := by omega
    have hc1 : voteCount β 1 = 1 := by omega
    have hc2 : voteCount β 2 = 2 := by omega
    rw [voteCount_eq_sum_ite, Fin.sum_univ_two] at hc0 hc1 hc2
    have h00 : (0 : Fin 3) ∉ β 0 := fun h ↦ by simp [h] at hc0
    have h01' : (0 : Fin 3) ∉ β 1 := fun h ↦ by simp [h] at hc0
    have h20 : (2 : Fin 3) ∈ β 0 := by by_contra h; simp [h] at hc2; split_ifs at hc2; omega
    have h21 : (2 : Fin 3) ∈ β 1 := by by_contra h; simp [h20, h] at hc2
    by_cases h10 : (1 : Fin 3) ∈ β 0
    · have h11 : (1 : Fin 3) ∉ β 1 := fun h ↦ by simp [h10, h] at hc1
      exact Or.inl (funext fun b ↦ by
        fin_cases b <;> ext i <;> fin_cases i <;> simp [examplePart1Deck1, h00, h01', h10, h11,
          h20, h21])
    · have h11 : (1 : Fin 3) ∈ β 1 := by by_contra h; simp [h10, h] at hc1
      exact Or.inr (funext fun b ↦ by
        fin_cases b <;> ext i <;> fin_cases i <;> simp [examplePart1Deck2, h00, h01', h10, h11,
          h20, h21])
  · rcases hor with rfl | rfl <;> simp only [voteCount_eq_card_filter] <;> decide

theorem eq_two_of_isOptimalExamplePart1 {B : ℕ} {β : Fin B → Finset (Fin 3)}
    (hopt : IsOptimalExamplePart1 B β) : B = 2 := by
  have hopt1 := (isOptimalExamplePart1_two_iff examplePart1Deck1).mpr (Or.inl rfl)
  exact le_antisymm (hopt.2 2 examplePart1Deck1 hopt1.1) (two_le_of_isFeasibleExamplePart1 hopt.1)

/-- Both optimal solutions of the combined iteration-1 problem are optimal for `(RO-Σ)`. -/
theorem isOptimalROSwap_examplePart1Decks :
    exampleNoncompCombStyle.IsOptimalROSwap 2 examplePart1Deck1 ∧
      exampleNoncompCombStyle.IsOptimalROSwap 2 examplePart1Deck2 := by
  have hfeas : ∀ γ : Fin 2 → Finset (Fin 3),
      Function.Injective (voteCount γ) → exampleNoncompCombStyle.IsFeasibleROSwap 2 γ :=
    fun γ hinj ↦ exampleNoncompCombStyle.isFeasibleROSwap_of_injective_voteCount (by decide)
      (fun _ ↦ mem_validBallots_exampleNoncompCombStyle _) hinj
  have hlb : ∀ (B' : ℕ) (β' : Fin B' → Finset (Fin 3)),
      exampleNoncompCombStyle.IsFeasibleROSwap B' β' → 2 ≤ B' := fun B' β' hfeas' ↦ by
    have hall : exampleNoncompCombStyle.combinedCandidates none = Finset.univ := by
      ext i; simp only [BallotStyle.mem_combinedCandidates_none_iff, Finset.mem_univ, iff_true]
      rw [Subsingleton.elim (exampleNoncompCombStyle.contestOf i) 0,
        BallotStyle.isNoncompetitive_iff]; decide
    have hinj := hall ▸ exampleNoncompCombStyle.injOn_voteCount_combinedCandidates_none hfeas'
    have hcard := Finset.card_le_card_of_injOn (voteCount β')
      (s := (Finset.univ : Finset (Fin 3))) (t := Finset.Iic B')
      (fun i _ ↦ Finset.mem_Iic.mpr (voteCount_le_length β' i)) hinj
    simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Iic] at hcard; omega
  refine ⟨(exampleNoncompCombStyle.isOptimalROSwap_iff 2 _).mpr ⟨hfeas _ fun i j hij ↦ ?_, hlb⟩,
    (exampleNoncompCombStyle.isOptimalROSwap_iff 2 _).mpr ⟨hfeas _ fun i j hij ↦ ?_, hlb⟩⟩ <;>
    (rw [voteCount_eq_card_filter, voteCount_eq_card_filter] at hij; revert i j hij; decide)

/-- Iteration-1 (`Σ̂ = ∅`) feasibility with symmetry breaking on the uncombined style. -/
def IsFeasibleExamplePart2 (B : ℕ) (β : Fin B → Finset (Fin 3)) : Prop :=
  exampleNoncompOrigStyle.IsFeasibleROSubset ∅ B β ∧
    exampleNoncompOrigStyle.honestTally β 1 < exampleNoncompOrigStyle.honestTally β 2
/-- Iteration-1 (`Σ̂ = ∅`) optimality with symmetry breaking on the uncombined style. -/
def IsOptimalExamplePart2 (B : ℕ) (β : Fin B → Finset (Fin 3)) : Prop :=
  IsFeasibleExamplePart2 B β ∧
    ∀ (B' : ℕ) (β' : Fin B' → Finset (Fin 3)), IsFeasibleExamplePart2 B' β' → B ≤ B'
/-- First optimal length-`1` test deck `({2})` for the uncombined iteration-1 problem. -/
def examplePart2Deck1 : Fin 1 → Finset (Fin 3) := ![{2}]
/-- Second optimal length-`1` test deck `({0, 2})` for the uncombined iteration-1 problem. -/
def examplePart2Deck2 : Fin 1 → Finset (Fin 3) := ![{0, 2}]

/-- The unique length-`1` optimal decks on the uncombined style are `![{2}]` and `![{0, 2}]`. -/
theorem isOptimalExamplePart2_one_iff (β : Fin 1 → Finset (Fin 3)) :
    IsOptimalExamplePart2 1 β ↔ β = examplePart2Deck1 ∨ β = examplePart2Deck2 := by
  have hfeas_iff : ∀ γ : Fin 1 → Finset (Fin 3),
      IsFeasibleExamplePart2 1 γ ↔ voteCount γ 1 < voteCount γ 2 := fun γ ↦ by
    have hval := fun b ↦ mem_validBallots_exampleNoncompOrigStyle (γ b)
    rw [IsFeasibleExamplePart2, exampleNoncompOrigStyle.isFeasibleROSubset_iff,
      exampleNoncompOrigStyle.honestTally_eq_voteCount hval 1,
      exampleNoncompOrigStyle.honestTally_eq_voteCount hval 2]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by decide, hval, by simp⟩, h⟩⟩
  refine ⟨fun hopt ↦ ?_, fun hor ↦ ⟨(hfeas_iff β).mpr ?_, fun B' β' h' ↦
    (exampleNoncompOrigStyle.isFeasibleROSubset_iff ∅ B' β').mp h'.1 |>.1⟩⟩
  · have h12 := (hfeas_iff β).mp hopt.1
    have h2 := voteCount_le_length β 2
    have hc1 : voteCount β 1 = 0 := by omega
    have hc2 : voteCount β 2 = 1 := by omega
    rw [voteCount_eq_sum_ite, Fin.sum_univ_one] at hc1 hc2
    have h10 : (1 : Fin 3) ∉ β 0 := fun h ↦ by simp [h] at hc1
    have h20 : (2 : Fin 3) ∈ β 0 := by by_contra h; simp [h] at hc2
    by_cases h00 : (0 : Fin 3) ∈ β 0
    · exact Or.inr (funext fun b ↦ by
        fin_cases b; ext i; fin_cases i <;> simp [examplePart2Deck2, h00, h10, h20])
    · exact Or.inl (funext fun b ↦ by
        fin_cases b; ext i; fin_cases i <;> simp [examplePart2Deck1, h00, h10, h20])
  · rcases hor with rfl | rfl <;> simp only [voteCount_eq_card_filter] <;> decide

theorem eq_one_of_isOptimalExamplePart2 {B : ℕ} {β : Fin B → Finset (Fin 3)}
    (hopt : IsOptimalExamplePart2 B β) : B = 1 := by
  have hopt1 := (isOptimalExamplePart2_one_iff examplePart2Deck1).mpr (Or.inl rfl)
  exact le_antisymm (hopt.2 1 examplePart2Deck1 hopt1.1)
    ((exampleNoncompOrigStyle.isFeasibleROSubset_iff ∅ B β).mp hopt.1.1 |>.1)

theorem optimalLength_roSwap_exampleNoncompOrigStyle :
    exampleNoncompOrigStyle.IsOptimalROSwap 2 examplePart1Deck1 ∧
      ∀ (B : ℕ) (β : Fin B → Finset (Fin 3)),
        exampleNoncompOrigStyle.IsOptimalROSwap B β → B = 2 := by
  have heq_swap : ∀ (σ : Equiv.Perm (Fin 3)) {B : ℕ} (β : Fin B → Finset (Fin 3)),
      exampleNoncompOrigStyle.swapTally σ β = exampleNoncompCombStyle.swapTally σ β := by
    intro σ B β; ext i
    have hnc_comb :
        exampleNoncompCombStyle.IsNoncompetitive (exampleNoncompCombStyle.contestOf i) := by
      rw [Subsingleton.elim (exampleNoncompCombStyle.contestOf i) 0,
        BallotStyle.isNoncompetitive_iff]; decide
    rw [exampleNoncompOrigStyle.swapTally_eq_voteCount_of_isNoncompetitive σ β
        (exampleNoncompOrigStyle_isNoncompetitive _),
      exampleNoncompCombStyle.swapTally_eq_voteCount_of_isNoncompetitive σ β hnc_comb]
  have heq_opt : ∀ (B : ℕ) (β : Fin B → Finset (Fin 3)),
      exampleNoncompOrigStyle.IsOptimalROSwap B β ↔
        exampleNoncompCombStyle.IsOptimalROSwap B β := fun B β ↦ by
    simp only [BallotStyle.isOptimalROSwap_iff, BallotStyle.isFeasibleROSwap_def,
      mem_validBallots_exampleNoncompOrigStyle, mem_validBallots_exampleNoncompCombStyle,
      heq_swap, ← BallotStyle.swapTally_one]
  have hcomb1 := isOptimalROSwap_examplePart1Decks.1
  refine ⟨(heq_opt 2 examplePart1Deck1).mpr hcomb1, fun B β hopt ↦ ?_⟩
  have hopt_comb := (heq_opt B β).mp hopt
  rw [BallotStyle.isOptimalROSwap_iff] at hopt_comb hcomb1
  exact le_antisymm (hopt_comb.2 2 examplePart1Deck1 hcomb1.1) (hcomb1.2 B β hopt_comb.1)

/-- No optimal solution of the uncombined iteration-1 problem is feasible for `(RO-Σ)`. -/
theorem not_isFeasibleROSwap_of_isOptimalExamplePart2 {B : ℕ} {β : Fin B → Finset (Fin 3)}
    (hopt : IsOptimalExamplePart2 B β) : ¬ exampleNoncompOrigStyle.IsFeasibleROSwap B β :=
  fun hfeas ↦ by
    have hB1 := eq_one_of_isOptimalExamplePart2 hopt
    have h2le := ((exampleNoncompOrigStyle.isOptimalROSwap_iff 2 examplePart1Deck1).mp
      optimalLength_roSwap_exampleNoncompOrigStyle.1).2 B β hfeas
    omega

end NoncompetitiveExample

section HeuristicLengthAndRemark5

/-! ### Deck-Length Quantities `NC`, `H`, and Counterexample to `O = max(H, NC)` -/

private theorem card_mul_succ_le_two_mul_sum_of_pos :
    ∀ (n : ℕ) (s : Finset ℕ), s.card = n → (∀ x ∈ s, 1 ≤ x) → n * (n + 1) ≤ 2 * ∑ x ∈ s, x
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, s, hcard, hpos => by
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hs
    have hm_mem : m ∈ s := Finset.max'_mem s hs
    have hcard_le : n + 1 ≤ m := by
      have hle := Finset.card_le_card (t := Finset.Icc 1 m) fun x hx ↦
        Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
      rw [hcard, Nat.card_Icc] at hle; omega
    have ih := card_mul_succ_le_two_mul_sum_of_pos n (s.erase m)
      (by rw [Finset.card_erase_of_mem hm_mem, hcard]; rfl)
      (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx))
    have hsum : ∑ x ∈ s.erase m, x + m = ∑ x ∈ s, x := Finset.sum_erase_add s id hm_mem
    have hstep : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.mul_add (n + 1) n 2, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
    rw [hstep]; omega

private theorem sum_voteCount_candidates_le {Cand Contest : Type*} [Fintype Cand]
    [Fintype Contest] (S : BallotStyle Cand Contest) {B : ℕ} {β : Fin B → Finset Cand}
    (hβ : ∀ b : Fin B, β b ∈ S.validBallots) (c : Contest) :
    ∑ i ∈ S.candidates c, voteCount β i ≤ B * S.maxVotes c := by
  classical
  calc
    ∑ i ∈ S.candidates c, voteCount β i = ∑ b : Fin B, S.contestCount c (β b) := by
      rw [Finset.sum_congr rfl fun i _ ↦ voteCount_eq_sum_ite β i, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [S.contestCount_eq_card_filter c (β b), Finset.card_filter]
    _ ≤ ∑ _b : Fin B, S.maxVotes c :=
      Finset.sum_le_sum fun b _ ↦ (S.mem_validBallots_iff.mp (hβ b)) c
    _ = B * S.maxVotes c := by simp

namespace BallotStyle

section GeneralBounds

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

/-- Total number `NC = ∑_{c : |𝒩_c| = v_c} |𝒩_c|` of candidates across noncompetitive contests. -/
def noncompetitiveCandCount (S : BallotStyle Cand Contest) : ℕ :=
  ∑ c ∈ Finset.univ.filter S.IsNoncompetitive, (S.candidates c).card
theorem noncompetitiveCandCount_eq_card_combinedCandidates_none (S : BallotStyle Cand Contest) :
    S.noncompetitiveCandCount = (S.combinedCandidates none).card := by
  classical
  rw [combinedCandidates_none_eq_biUnion, noncompetitiveCandCount, Finset.card_biUnion]
  exact fun _ _ _ _ hne ↦ S.pairwiseDisjoint hne

/-- Every `(RO-Σ)`-feasible deck with positive vote counts has length at least `NC`. -/
theorem noncompetitiveCandCount_le_of_isFeasibleROSwap (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β)
    (hpos : ∀ i : Cand, 1 ≤ voteCount β i) : S.noncompetitiveCandCount ≤ B := by
  rw [S.noncompetitiveCandCount_eq_card_combinedCandidates_none]
  have hle := Finset.card_le_card_of_injOn (voteCount β) (t := Finset.Icc 1 B)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨hpos i, voteCount_le_length β i⟩)
    (S.injOn_voteCount_combinedCandidates_none hfeas)
  rw [Nat.card_Icc] at hle; omega

/-- Minimum heuristic deck length `H = max_{c ∈ 𝒞} max(|𝒩_c|, ⌈|𝒩_c|(|𝒩_c| + 1) / (2 v_c)⌉)`. -/
def michiganHeuristicLength (S : BallotStyle Cand Contest) : ℕ :=
  Finset.univ.sup fun c ↦ max (S.candidates c).card
    (((S.candidates c).card * ((S.candidates c).card + 1) + 2 * S.maxVotes c - 1) /
      (2 * S.maxVotes c))

/-- Compliance of a valid deck `(B, β)` with within-contest distinct positive vote counts. -/
def IsMichiganCompliant (S : BallotStyle Cand Contest) (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  (∀ b : Fin B, β b ∈ S.validBallots) ∧
    (∀ c : Contest, Set.InjOn (voteCount β) (S.candidates c : Set Cand)) ∧
    (∀ i : Cand, 1 ≤ voteCount β i)
theorem isMichiganCompliant_iff (S : BallotStyle Cand Contest) (B : ℕ)
    (β : Fin B → Finset Cand) :
    S.IsMichiganCompliant B β ↔
      (∀ b : Fin B, β b ∈ S.validBallots) ∧
        (∀ c : Contest, Set.InjOn (voteCount β) (S.candidates c : Set Cand)) ∧
        (∀ i : Cand, 1 ≤ voteCount β i) := by rfl

/-- Every overvote-free deck with within-contest distinct positive vote counts has `H ≤ B`. -/
theorem michiganHeuristicLength_le (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (hdist : ∀ c : Contest, Set.InjOn (voteCount β) (S.candidates c : Set Cand))
    (hpos : ∀ i : Cand, 1 ≤ voteCount β i) : S.michiganHeuristicLength ≤ B := by
  classical
  rw [michiganHeuristicLength]
  refine Finset.sup_le fun c _ ↦ max_le ?_ ?_
  · have hle := Finset.card_le_card_of_injOn (voteCount β) (t := Finset.Icc 1 B)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨hpos i, voteCount_le_length β i⟩) (hdist c)
    rw [Nat.card_Icc] at hle; omega
  · let n := (S.candidates c).card; let v := S.maxVotes c
    let s := (S.candidates c).image (voteCount β)
    have htri : n * (n + 1) ≤ 2 * ∑ x ∈ s, x :=
      card_mul_succ_le_two_mul_sum_of_pos n s (Finset.card_image_of_injOn (hdist c))
        (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpos i)
    have hsum_img : ∑ x ∈ s, x = ∑ i ∈ S.candidates c, voteCount β i := Finset.sum_image (hdist c)
    have hsum_ballots : ∑ i ∈ S.candidates c, voteCount β i ≤ B * v :=
      sum_voteCount_candidates_le S hβ c
    have hv_pos : 1 ≤ v := S.one_le_maxVotes c
    have h2bv : 2 * (B * v) + 2 * v = 2 * v * (B + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm 2 B v, Nat.mul_comm B (2 * v)]
    have hmul : n * (n + 1) + 2 * v - 1 < 2 * v * (B + 1) := by omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hmul)

end GeneralBounds
end BallotStyle

/-- Two-contest `2 + 2` ballot style (`|𝒩_1| = |𝒩_2| = 2`, `v_1 = v_2 = 1`) refuting
`O = max(H, NC)`. -/
def remark5Style : BallotStyle (Fin 4) (Fin 2) where
  candidates := fun | 0 => {0, 1} | 1 => {2, 3}
  maxVotes := fun _ ↦ 1
  contest_nonempty := ⟨0⟩
  exists_contest := fun i ↦ by fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  pairwiseDisjoint := fun c₁ c₂ hne ↦ by
    fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd rfl hne | decide
  one_le_maxVotes := fun _ ↦ le_rfl
  maxVotes_le_card := fun c ↦ by fin_cases c <;> decide

@[simp] theorem remark5Style_noncompetitiveCandCount :
    remark5Style.noncompetitiveCandCount = 0 := by decide
@[simp] theorem remark5Style_michiganHeuristicLength :
    remark5Style.michiganHeuristicLength = 3 := by decide

/-- Length-`3` legally compliant heuristic test deck achieving `H = 3` on `remark5Style`. -/
def remark5HeuristicDeck : Fin 3 → Finset (Fin 4) := ![{0, 2}, {1, 3}, {1, 3}]
theorem isMichiganCompliant_remark5HeuristicDeck :
    remark5Style.IsMichiganCompliant 3 remark5HeuristicDeck := by
  rw [BallotStyle.isMichiganCompliant_iff]
  refine ⟨fun b ↦ ?_, fun c i hi j hj hv ↦ ?_, fun i ↦ ?_⟩
  · rw [BallotStyle.mem_validBallots_iff]; intro c; rw [BallotStyle.contestCount_eq_card_inter]
    fin_cases b <;> fin_cases c <;> decide
  · rw [voteCount_eq_card_filter, voteCount_eq_card_filter] at hv; revert c i j hi hj hv; decide
  · rw [voteCount_eq_card_filter]; fin_cases i <;> decide

/-- Length-`4` optimal `(RO-Σ)` test deck with positive vote counts on `remark5Style`. -/
def remark5OptimalDeck : Fin 4 → Finset (Fin 4) := ![{0, 3}, {1, 2}, {1, 3}, {3}]
theorem isFeasibleROSwap_and_compliant_remark5OptimalDeck :
    remark5Style.IsFeasibleROSwap 4 remark5OptimalDeck ∧
      remark5Style.IsMichiganCompliant 4 remark5OptimalDeck := by
  have hval : ∀ b : Fin 4, remark5OptimalDeck b ∈ remark5Style.validBallots := fun b ↦ by
    rw [BallotStyle.mem_validBallots_iff]; intro c; rw [BallotStyle.contestCount_eq_card_inter]
    fin_cases b <;> fin_cases c <;> decide
  refine ⟨(remark5Style.isFeasibleROSwap_iff 4 remark5OptimalDeck).mpr ⟨by decide, hval,
      fun σ hσ ↦ ?_⟩,
    (remark5Style.isMichiganCompliant_iff 4 remark5OptimalDeck).mpr ⟨hval,
      fun c i hi j hj hv ↦ ?_, fun i ↦ ?_⟩⟩
  · rw [mem_swapSet_iff] at hσ
    simp only [voteCount_eq_card_filter, BallotStyle.swapContestCount_eq_card_filter]
    revert σ hσ; decide
  · rw [voteCount_eq_card_filter, voteCount_eq_card_filter] at hv; revert c i j hi hj hv; decide
  · rw [voteCount_eq_card_filter]; fin_cases i <;> decide

theorem four_le_of_isFeasibleROSwap_remark5Style {B : ℕ} {β : Fin B → Finset (Fin 4)}
    (hfeas : remark5Style.IsFeasibleROSwap B β) (hpos : ∀ i : Fin 4, 1 ≤ voteCount β i) :
    4 ≤ B := by
  by_contra hlt
  obtain ⟨_, hval, hdet⟩ := (remark5Style.isFeasibleROSwap_def B β).mp hfeas
  have perm_undetected : ∀ (σ : Equiv.Perm (Fin 4)) (f : Fin 2 → Fin 2),
      σ ≠ 1 → (∀ i : Fin 4, voteCount β i = voteCount β (σ i)) →
      (∀ c : Fin 2, (remark5Style.candidates c).image σ = remark5Style.candidates (f c)) →
      False := fun σ f hσ_ne hv_eq himg ↦
    hdet σ (mem_swapSet_iff.mpr hσ_ne)
      ((remark5Style.swapTally_eq_honestTally_iff hval σ).mpr ⟨hv_eq, fun c b ↦ by
        have hcard : remark5Style.swapContestCount σ c (β b) =
            remark5Style.contestCount (f c) (β b) := by
          rw [BallotStyle.swapContestCount_eq_card_filter, BallotStyle.contestCount_eq_card_filter,
            ← himg c, Finset.filter_image]
          exact (Finset.card_image_of_injective _ σ.injective).symm
        rw [hcard]; exact (remark5Style.mem_validBallots_iff.mp (hval b)) (f c)⟩)
  have hdist0 : voteCount β 0 ≠ voteCount β 1 := fun hv ↦
    perm_undetected (Equiv.swap 0 1) id (by decide)
      (fun k ↦ by fin_cases k <;> simp [Equiv.swap_apply_def, hv])
      (fun c ↦ by fin_cases c <;> decide)
  have hdist1 : voteCount β 2 ≠ voteCount β 3 := fun hv ↦
    perm_undetected (Equiv.swap 2 3) id (by decide)
      (fun k ↦ by fin_cases k <;> simp [Equiv.swap_apply_def, hv])
      (fun c ↦ by fin_cases c <;> decide)
  have hsum0 : voteCount β 0 + voteCount β 1 ≤ B := by
    simpa [remark5Style] using sum_voteCount_candidates_le remark5Style hval 0
  have hsum1 : voteCount β 2 + voteCount β 3 ≤ B := by
    simpa [remark5Style] using sum_voteCount_candidates_le remark5Style hval 1
  have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2; have hp3 := hpos 3
  have hmatch : (voteCount β 0 = voteCount β 2 ∧ voteCount β 1 = voteCount β 3) ∨
      (voteCount β 0 = voteCount β 3 ∧ voteCount β 1 = voteCount β 2) := by omega
  rcases hmatch with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact perm_undetected (Equiv.swap 0 2 * Equiv.swap 1 3) (1 - ·) (by decide)
      (fun i ↦ by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h0, h1])
      (fun c ↦ by fin_cases c <;> decide)
  · exact perm_undetected (Equiv.swap 0 3 * Equiv.swap 1 2) (1 - ·) (by decide)
      (fun i ↦ by fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h0, h1])
      (fun c ↦ by fin_cases c <;> decide)

/-- Counterexample to `O = max(H, NC)`: `max(H, NC) = 3` whereas optimal `(RO-Σ)` length is `4`. -/
theorem remark5_counterexample :
    max remark5Style.michiganHeuristicLength remark5Style.noncompetitiveCandCount = 3 ∧
      remark5Style.IsFeasibleROSwap 4 remark5OptimalDeck ∧
      remark5Style.IsMichiganCompliant 4 remark5OptimalDeck ∧
      (∀ (B : ℕ) (β : Fin B → Finset (Fin 4)),
        remark5Style.IsFeasibleROSwap B β → remark5Style.IsMichiganCompliant B β → 4 ≤ B) :=
  ⟨by simp, isFeasibleROSwap_and_compliant_remark5OptimalDeck.1,
    isFeasibleROSwap_and_compliant_remark5OptimalDeck.2, fun _ _ hfeas hcomp ↦
      four_le_of_isFeasibleROSwap_remark5Style hfeas
        ((remark5Style.isMichiganCompliant_iff _ _).mp hcomp).2.2⟩

end HeuristicLengthAndRemark5

end Papers.arxiv_2308_02306
