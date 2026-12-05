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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2308_02306.MIPReformulations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Robust Logic and Accuracy Testing: Within-Contest Symmetry Breaking

Formalizes Section 5.2 (Improvement 2: distinct votes for candidates in the same contest and
adjacent-difference mixed-integer linear symmetry-breaking constraints) and its proofs from
Appendix F.3 of Crimmins, Halderman, and Sturt (`arXiv:2308.02306v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02306.relabelDeck`: deck relabeling action by candidate permutations and
  equivariance of `contestCount`, `validBallots`, `swapContestCount`, `swapTally`, `honestTally`,
  `IsFeasibleROSwap`, and `IsOptimalROSwap` under contest- and vote-limit-preserving permutations.
- `Papers.arxiv_2308_02306.BallotStyle.voteCount_ne_of_same_contest` and
  `BallotStyle.voteCount_ne_of_lt_same_contest`: distinctness of within-contest candidate vote
  counts in every `(RO-Σ)`-feasible deck (`lem:symmetry_withincontest`).
- `Papers.arxiv_2308_02306.BallotStyle.contestCandidate` and `BallotStyle.fiberPerm`: ordered
  contest candidates `𝒩_c^k` and fiberwise contest/candidate permutations.
- `Papers.arxiv_2308_02306.BallotStyle.exists_isOptimalROSwap_voteCount_strictMono_withinContest`:
  existence of an optimal `(RO-Σ)` test deck with strictly increasing vote counts within each
  contest (`prop:symmetry_withincontest`).
- `Papers.arxiv_2308_02306.BallotStyle.SatisfiesWithinContestMIP`,
  `BallotStyle.satisfiesWithinContestMIP_iff_voteCount_lt`, and
  `BallotStyle.satisfiesWithinContestMIP_deckOfBinary_iff`: equivalence of the adjacent-difference
  MIP constraints with strict within-contest vote-count monotonicity
  (`prob:complete_transposition:extra_withincontest`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v1`), lines 778–814
  (`appx:improvements:symmetry`, `lem:symmetry_withincontest`, `prop:symmetry_withincontest`,
  `prob:complete_transposition:extra_withincontest`) and lines 1532–1584.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

section RelabelDeck

/-- Relabels a test deck `β` along a candidate bijection `π` so that ballot `b` selects `i` if
and only if `β b` selects `π i`. -/
def relabelDeck {Cand : Type*} (π : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) : Fin B → Finset Cand :=
  fun b ↦ (β b).map ⟨π.symm, π.symm.injective⟩

theorem relabelDeck_def {Cand : Type*} (π : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) :
    relabelDeck π β = fun b ↦ (β b).map ⟨π.symm, π.symm.injective⟩ := by
  rfl

theorem relabelDeck_apply {Cand : Type*} (π : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    relabelDeck π β b = (β b).map ⟨π.symm, π.symm.injective⟩ := by
  rfl

@[simp]
theorem mem_relabelDeck_iff {Cand : Type*} {π : Equiv.Perm Cand} {B : ℕ}
    {β : Fin B → Finset Cand} {b : Fin B} {i : Cand} :
    i ∈ relabelDeck π β b ↔ π i ∈ β b := by
  rw [relabelDeck_apply, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hi
    exact ⟨π i, hi, π.symm_apply_apply i⟩

@[simp]
theorem relabelDeck_one {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand) :
    relabelDeck (1 : Equiv.Perm Cand) β = β := by
  ext b i
  simp

theorem relabelDeck_relabelDeck {Cand : Type*} (π₁ π₂ : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) :
    relabelDeck π₁ (relabelDeck π₂ β) = relabelDeck (π₂ * π₁) β := by
  ext b i
  simp

@[simp]
theorem voteCount_relabelDeck {Cand : Type*} (π : Equiv.Perm Cand) {B : ℕ}
    (β : Fin B → Finset Cand) (i : Cand) :
    voteCount (relabelDeck π β) i = voteCount β (π i) := by
  classical
  simp only [voteCount_eq_card_filter, mem_relabelDeck_iff]

end RelabelDeck

section WithinContestSymmetry

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-! ### Symmetry action of contest- and vote-limit-preserving permutations -/

private lemma mem_candidates_perm_iff (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    {c : Contest} {i : Cand} :
    π i ∈ S.candidates (τ c) ↔ i ∈ S.candidates c := by
  rw [← S.contestOf_eq_iff, ← S.contestOf_eq_iff, hcontest i, τ.injective.eq_iff]

/-- Contest selection count transforms equivariantly under any contest-preserving candidate
permutation. -/
theorem contestCount_relabelDeck (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    {B : ℕ} (β : Fin B → Finset Cand) (c : Contest) (b : Fin B) :
    S.contestCount c (relabelDeck π β b) = S.contestCount (τ c) (β b) := by
  classical
  rw [S.contestCount_eq_card_filter, S.contestCount_eq_card_filter]
  refine Finset.card_bij (fun j _ ↦ π j) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjc, hjβ⟩
    exact Finset.mem_filter.mpr
      ⟨(S.mem_candidates_perm_iff hcontest).mpr hjc, mem_relabelDeck_iff.mp hjβ⟩
  · intro j₁ _ j₂ _ heq
    exact π.injective heq
  · intro j' hj'
    rcases Finset.mem_filter.mp hj' with ⟨hj'c, hj'β⟩
    refine ⟨π.symm j', Finset.mem_filter.mpr ⟨?_, ?_⟩, π.apply_symm_apply j'⟩
    · exact (S.mem_candidates_perm_iff hcontest).mp (by simpa using hj'c)
    · rw [mem_relabelDeck_iff, π.apply_symm_apply]
      exact hj'β

/-- Relabeling an overvote-free ballot along a contest- and vote-limit-preserving permutation
preserves `validBallots`. -/
theorem relabelDeck_mem_validBallots (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    (hmax : ∀ c : Contest, S.maxVotes (τ c) = S.maxVotes c)
    {B : ℕ} {β : Fin B → Finset Cand} {b : Fin B} (hβ : β b ∈ S.validBallots) :
    relabelDeck π β b ∈ S.validBallots := by
  rw [S.mem_validBallots_iff] at hβ ⊢
  intro c
  rw [S.contestCount_relabelDeck hcontest β c b, ← hmax c]
  exact hβ (τ c)

/-- Swap-induced contest count under `relabelDeck π β` conjugates `σ` to `π * σ * π⁻¹`. -/
theorem swapContestCount_relabelDeck (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand) (c : Contest) (b : Fin B) :
    S.swapContestCount σ c (relabelDeck π β b) =
      S.swapContestCount (π * σ * π⁻¹) (τ c) (β b) := by
  classical
  rw [S.swapContestCount_eq_card_filter, S.swapContestCount_eq_card_filter]
  refine Finset.card_bij (fun j _ ↦ π j) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjc, hjβ⟩
    refine Finset.mem_filter.mpr ⟨(S.mem_candidates_perm_iff hcontest).mpr hjc, ?_⟩
    simpa [Equiv.Perm.mul_apply] using mem_relabelDeck_iff.mp hjβ
  · intro j₁ _ j₂ _ heq
    exact π.injective heq
  · intro j' hj'
    rcases Finset.mem_filter.mp hj' with ⟨hj'c, hj'β⟩
    refine ⟨π.symm j', Finset.mem_filter.mpr ⟨?_, ?_⟩, π.apply_symm_apply j'⟩
    · exact (S.mem_candidates_perm_iff hcontest).mp (by simpa using hj'c)
    · rw [mem_relabelDeck_iff]
      simpa [Equiv.Perm.mul_apply] using hj'β

/-- Swapped tally under `relabelDeck π β` equals the conjugated swap tally at `π i`. -/
theorem swapTally_relabelDeck (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    (hmax : ∀ c : Contest, S.maxVotes (τ c) = S.maxVotes c)
    (σ : Equiv.Perm Cand) {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) :
    S.swapTally σ (relabelDeck π β) i = S.swapTally (π * σ * π⁻¹) β (π i) := by
  classical
  rw [S.swapTally_eq_sum_ite, S.swapTally_eq_sum_ite]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcnt :
      S.swapContestCount σ (S.contestOf i) (relabelDeck π β b) =
        S.swapContestCount (π * σ * π⁻¹) (S.contestOf (π i)) (β b) := by
    rw [S.swapContestCount_relabelDeck hcontest σ β (S.contestOf i) b, hcontest i]
  have hv : S.maxVotes (S.contestOf i) = S.maxVotes (S.contestOf (π i)) := by
    rw [hcontest i, hmax]
  have hmem : σ i ∈ relabelDeck π β b ↔ (π * σ * π⁻¹) (π i) ∈ β b := by
    simp [Equiv.Perm.mul_apply]
  simp only [hmem, hcnt, hv]

/-- Honest tally under `relabelDeck π β` evaluates `honestTally β` at `π i`. -/
theorem honestTally_relabelDeck (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    (hmax : ∀ c : Contest, S.maxVotes (τ c) = S.maxVotes c)
    {B : ℕ} (β : Fin B → Finset Cand) (i : Cand) :
    S.honestTally (relabelDeck π β) i = S.honestTally β (π i) := by
  rw [← S.swapTally_one, S.swapTally_relabelDeck hcontest hmax 1 β i, mul_one, mul_inv_cancel,
    S.swapTally_one]

/-- Feasibility for `(RO-Σ)` is preserved by contest- and vote-limit-preserving candidate
permutations. -/
theorem IsFeasibleROSwap.relabelDeck (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    (hmax : ∀ c : Contest, S.maxVotes (τ c) = S.maxVotes c)
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β) :
    S.IsFeasibleROSwap B (Papers.arxiv_2308_02306.relabelDeck π β) := by
  rw [S.isFeasibleROSwap_def] at hfeas ⊢
  rcases hfeas with ⟨hB, hval, hdet⟩
  refine ⟨hB, fun b ↦ S.relabelDeck_mem_validBallots hcontest hmax (hval b), fun σ hσ heq ↦ ?_⟩
  have hσ' : π * σ * π⁻¹ ∈ swapSet Cand := by
    rw [mem_swapSet_iff] at hσ ⊢
    intro h1
    apply hσ
    ext x
    have hx := Equiv.congr_fun h1 (π x)
    exact π.injective (by simpa [Equiv.Perm.mul_apply] using hx)
  refine hdet (π * σ * π⁻¹) hσ' ?_
  ext j
  have hj := congr_fun heq (π⁻¹ j)
  rw [S.swapTally_relabelDeck hcontest hmax σ β (π⁻¹ j),
    S.honestTally_relabelDeck hcontest hmax β (π⁻¹ j)] at hj
  simpa using hj

/-- Optimality for `(RO-Σ)` is preserved by contest- and vote-limit-preserving candidate
permutations. -/
theorem IsOptimalROSwap.relabelDeck (S : BallotStyle Cand Contest)
    {π : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (π i) = τ (S.contestOf i))
    (hmax : ∀ c : Contest, S.maxVotes (τ c) = S.maxVotes c)
    {B : ℕ} {β : Fin B → Finset Cand} (hopt : S.IsOptimalROSwap B β) :
    S.IsOptimalROSwap B (Papers.arxiv_2308_02306.relabelDeck π β) := by
  rw [S.isOptimalROSwap_iff] at hopt ⊢
  exact ⟨hopt.1.relabelDeck S hcontest hmax, hopt.2⟩

/-- When `σ` permutes contests via `τ`, the `σ`-induced selection count in contest `c` equals the
raw selection count in contest `τ c`. -/
theorem swapContestCount_eq_contestCount_of_contestOf_perm
    (S : BallotStyle Cand Contest) {σ : Equiv.Perm Cand} {τ : Equiv.Perm Contest}
    (hcontest : ∀ i : Cand, S.contestOf (σ i) = τ (S.contestOf i))
    (c : Contest) (β : Finset Cand) :
    S.swapContestCount σ c β = S.contestCount (τ c) β := by
  classical
  rw [S.swapContestCount_eq_card_filter, S.contestCount_eq_card_filter]
  refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjc, hjβ⟩
    exact Finset.mem_filter.mpr ⟨(S.mem_candidates_perm_iff hcontest).mpr hjc, hjβ⟩
  · intro j₁ _ j₂ _ heq
    exact σ.injective heq
  · intro j' hj'
    rcases Finset.mem_filter.mp hj' with ⟨hj'c, hj'β⟩
    refine ⟨σ.symm j', Finset.mem_filter.mpr ⟨?_, ?_⟩, σ.apply_symm_apply j'⟩
    · exact (S.mem_candidates_perm_iff hcontest).mp (by simpa using hj'c)
    · simpa using hj'β

/-! ### Distinct votes within each contest (`lem:symmetry_withincontest`) -/

/-- Distinct candidates in the same contest receive distinct vote totals in every feasible
`(RO-Σ)` test deck (`lem:symmetry_withincontest`). -/
theorem voteCount_ne_of_same_contest (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β) {c : Contest} {i j : Cand}
    (hi : i ∈ S.candidates c) (hj : j ∈ S.candidates c) (hne : i ≠ j) :
    voteCount β i ≠ voteCount β j := by
  classical
  intro heq
  rw [S.isFeasibleROSwap_iff] at hfeas
  rcases hfeas with ⟨_, hval, hdet⟩
  let σ : Equiv.Perm Cand := Equiv.swap i j
  have hσ : σ ∈ swapSet Cand :=
    mem_swapSet_iff_exists_ne.mpr ⟨i, by simp [σ, hne.symm]⟩
  have hcontest : ∀ x : Cand, S.contestOf (σ x) = S.contestOf x := by
    intro x
    rcases eq_or_ne x i with rfl | hxi
    · simp [σ, S.contestOf_eq_iff.mpr hi, S.contestOf_eq_iff.mpr hj]
    · rcases eq_or_ne x j with rfl | hxj
      · simp [σ, S.contestOf_eq_iff.mpr hi, S.contestOf_eq_iff.mpr hj]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  rcases hdet σ hσ with ⟨x, hx⟩ | ⟨c', b, hover⟩
  · apply hx
    rcases eq_or_ne x i with rfl | hxi
    · simpa [σ] using heq
    · rcases eq_or_ne x j with rfl | hxj
      · simpa [σ] using heq.symm
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  · rw [S.swapContestCount_eq_contestCount_of_contestOf_perm
      (τ := 1) hcontest c' (β b)] at hover
    exact (not_le_of_gt hover) ((S.mem_validBallots_iff.mp (hval b)) c')

/-- In any feasible solution of `(RO-Σ)`, candidates `i < j` appearing in the same contest
receive distinct numbers of votes (`lem:symmetry_withincontest`). -/
theorem voteCount_ne_of_lt_same_contest [LinearOrder Cand] (S : BallotStyle Cand Contest)
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β) {c : Contest}
    {i j : Cand} (hi : i ∈ S.candidates c) (hj : j ∈ S.candidates c) (hlt : i < j) :
    voteCount β i ≠ voteCount β j :=
  S.voteCount_ne_of_same_contest hfeas hi hj hlt.ne

/-! ### Ordered contest candidates and fiber permutations -/

/-- The candidate `𝒩_c^k` with the `k`-th smallest index among candidates in contest `c`
(`appx:improvements:symmetry`). -/
def contestCandidate [LinearOrder Cand] (S : BallotStyle Cand Contest) (c : Contest)
    (k : Fin (S.candidates c).card) : Cand :=
  (S.candidates c).orderEmbOfFin rfl k

theorem contestCandidate_def [LinearOrder Cand] (S : BallotStyle Cand Contest) (c : Contest) :
    S.contestCandidate c = (S.candidates c).orderEmbOfFin rfl := by
  rfl

theorem contestCandidate_apply [LinearOrder Cand] (S : BallotStyle Cand Contest) (c : Contest)
    (k : Fin (S.candidates c).card) :
    S.contestCandidate c k = (S.candidates c).orderEmbOfFin rfl k := by
  rfl

@[simp]
theorem contestCandidate_mem [LinearOrder Cand] (S : BallotStyle Cand Contest) (c : Contest)
    (k : Fin (S.candidates c).card) :
    S.contestCandidate c k ∈ S.candidates c :=
  Finset.orderEmbOfFin_mem (S.candidates c) rfl k

@[simp]
theorem contestCandidate_strictMono [LinearOrder Cand] (S : BallotStyle Cand Contest)
    (c : Contest) :
    StrictMono (S.contestCandidate c) :=
  ((S.candidates c).orderEmbOfFin rfl).strictMono

@[simp]
theorem contestCandidate_lt_iff [LinearOrder Cand] (S : BallotStyle Cand Contest) (c : Contest)
    {k₁ k₂ : Fin (S.candidates c).card} :
    S.contestCandidate c k₁ < S.contestCandidate c k₂ ↔ k₁ < k₂ :=
  ((S.candidates c).orderEmbOfFin rfl).lt_iff_lt

@[simp]
theorem contestCandidate_le_iff [LinearOrder Cand] (S : BallotStyle Cand Contest) (c : Contest)
    {k₁ k₂ : Fin (S.candidates c).card} :
    S.contestCandidate c k₁ ≤ S.contestCandidate c k₂ ↔ k₁ ≤ k₂ :=
  ((S.candidates c).orderEmbOfFin rfl).le_iff_le

@[simp]
theorem contestCandidate_inj [LinearOrder Cand] (S : BallotStyle Cand Contest) (c : Contest)
    {k₁ k₂ : Fin (S.candidates c).card} :
    S.contestCandidate c k₁ = S.contestCandidate c k₂ ↔ k₁ = k₂ :=
  ((S.candidates c).orderEmbOfFin rfl).eq_iff_eq

/-- Every candidate in contest `c` equals `S.contestCandidate c k` for some rank `k`. -/
theorem exists_contestCandidate_eq [LinearOrder Cand] (S : BallotStyle Cand Contest)
    {c : Contest} {i : Cand} (hi : i ∈ S.candidates c) :
    ∃ k : Fin (S.candidates c).card, S.contestCandidate c k = i := by
  have hmem : i ∈ Set.range ((S.candidates c).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  exact hmem

private noncomputable def candSigmaEquiv [LinearOrder Cand]
    (S : BallotStyle Cand Contest) :
    (Σ c : Contest, Fin (S.candidates c).card) ≃ Cand :=
  (Equiv.sigmaCongrRight fun c ↦
    ((S.candidates c).orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ S.contestOf_eq_iff.symm)).trans
    (Equiv.sigmaFiberEquiv S.contestOf)

private lemma candSigmaEquiv_apply [LinearOrder Cand] (S : BallotStyle Cand Contest)
    (c : Contest) (k : Fin (S.candidates c).card) :
    S.candSigmaEquiv ⟨c, k⟩ = S.contestCandidate c k :=
  Finset.coe_orderIsoOfFin_apply (S.candidates c) rfl k

/-- Candidate permutation assembled from a contest permutation `τ` and rank bijections
`F c : Fin |𝒩_c| ≃ Fin |𝒩_{τ c}|` on each contest fiber. -/
noncomputable def fiberPerm [LinearOrder Cand] (S : BallotStyle Cand Contest)
    (τ : Equiv.Perm Contest)
    (F : ∀ c : Contest, Fin (S.candidates c).card ≃ Fin (S.candidates (τ c)).card) :
    Equiv.Perm Cand :=
  S.candSigmaEquiv.symm.trans ((Equiv.sigmaCongr τ F).trans S.candSigmaEquiv)

/-- `fiberPerm τ F` maps `S.contestCandidate c k` to `S.contestCandidate (τ c) (F c k)`. -/
@[simp]
theorem fiberPerm_contestCandidate [LinearOrder Cand] (S : BallotStyle Cand Contest)
    (τ : Equiv.Perm Contest)
    (F : ∀ c : Contest, Fin (S.candidates c).card ≃ Fin (S.candidates (τ c)).card)
    (c : Contest) (k : Fin (S.candidates c).card) :
    S.fiberPerm τ F (S.contestCandidate c k) = S.contestCandidate (τ c) (F c k) := by
  rw [← S.candSigmaEquiv_apply c k]
  change S.candSigmaEquiv
      (Equiv.sigmaCongr τ F (S.candSigmaEquiv.symm (S.candSigmaEquiv ⟨c, k⟩))) = _
  rw [Equiv.symm_apply_apply]
  exact S.candSigmaEquiv_apply (τ c) (F c k)

/-- `fiberPerm τ F` permutes candidate contests according to `τ`. -/
@[simp]
theorem contestOf_fiberPerm [LinearOrder Cand] (S : BallotStyle Cand Contest)
    (τ : Equiv.Perm Contest)
    (F : ∀ c : Contest, Fin (S.candidates c).card ≃ Fin (S.candidates (τ c)).card)
    (i : Cand) :
    S.contestOf (S.fiberPerm τ F i) = τ (S.contestOf i) := by
  obtain ⟨k, hk⟩ := S.exists_contestCandidate_eq (S.mem_candidates_contestOf i)
  rw [← hk, S.fiberPerm_contestCandidate,
    S.contestOf_eq_iff.mpr (S.contestCandidate_mem _ _),
    S.contestOf_eq_iff.mpr (S.contestCandidate_mem _ _)]

/-- Congruence for `contestCandidate` across equal contests and equal numeric ranks. -/
theorem contestCandidate_congr [LinearOrder Cand] (S : BallotStyle Cand Contest)
    {c₁ c₂ : Contest} (hc : c₁ = c₂)
    {k₁ : Fin (S.candidates c₁).card} {k₂ : Fin (S.candidates c₂).card}
    (hk : k₁.val = k₂.val) :
    S.contestCandidate c₁ k₁ = S.contestCandidate c₂ k₂ := by
  subst hc
  exact congr_arg (S.contestCandidate c₁) (Fin.ext hk)

/-- Candidate permutation lifting a cardinality-preserving contest permutation `τ` while
preserving internal rank `k` within every contest. -/
noncomputable def rankPreservingPerm [LinearOrder Cand]
    (S : BallotStyle Cand Contest) (τ : Equiv.Perm Contest)
    (hcard : ∀ d : Contest, (S.candidates d).card = (S.candidates (τ d)).card) :
    Equiv.Perm Cand :=
  S.fiberPerm τ fun d ↦ finCongr (hcard d)

/-- `rankPreservingPerm τ hcard` maps rank `k` in contest `d` to rank `k` in contest `τ d`. -/
@[simp]
theorem rankPreservingPerm_contestCandidate [LinearOrder Cand]
    (S : BallotStyle Cand Contest) (τ : Equiv.Perm Contest)
    (hcard : ∀ d : Contest, (S.candidates d).card = (S.candidates (τ d)).card)
    (d : Contest) (k : Fin (S.candidates d).card) :
    S.rankPreservingPerm τ hcard (S.contestCandidate d k) =
      S.contestCandidate (τ d) (k.cast (hcard d)) := by
  simp [rankPreservingPerm]

/-- `rankPreservingPerm τ hcard` permutes candidate contests via `τ`. -/
@[simp]
theorem contestOf_rankPreservingPerm [LinearOrder Cand]
    (S : BallotStyle Cand Contest) (τ : Equiv.Perm Contest)
    (hcard : ∀ d : Contest, (S.candidates d).card = (S.candidates (τ d)).card)
    (i : Cand) :
    S.contestOf (S.rankPreservingPerm τ hcard i) = τ (S.contestOf i) :=
  S.contestOf_fiberPerm τ (fun d ↦ finCongr (hcard d)) i

/-! ### Optimal within-contest monotone decks (`prop:symmetry_withincontest`) -/

private lemma exists_withinContest_sorted_perm [LinearOrder Cand]
    (S : BallotStyle Cand Contest) {B : ℕ} {β : Fin B → Finset Cand}
    (hfeas : S.IsFeasibleROSwap B β) :
    ∃ π : Equiv.Perm Cand,
      (∀ i : Cand, S.contestOf (π i) = S.contestOf i) ∧
      ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
        i < j → voteCount (relabelDeck π β) i < voteCount (relabelDeck π β) j := by
  let F : ∀ c : Contest, Equiv.Perm (Fin (S.candidates c).card) := fun c ↦
    Tuple.sort fun k ↦ voteCount β (S.contestCandidate c k)
  let π : Equiv.Perm Cand := S.fiberPerm 1 F
  have hcontest : ∀ i : Cand, S.contestOf (π i) = S.contestOf i :=
    S.contestOf_fiberPerm 1 F
  have hfeas' : S.IsFeasibleROSwap B (relabelDeck π β) :=
    hfeas.relabelDeck S (τ := 1) hcontest (fun _ ↦ rfl)
  refine ⟨π, hcontest, fun c i hi j hj hlt ↦ ?_⟩
  obtain ⟨k₁, rfl⟩ := S.exists_contestCandidate_eq hi
  obtain ⟨k₂, rfl⟩ := S.exists_contestCandidate_eq hj
  have hklt : k₁ < k₂ := (S.contestCandidate_lt_iff c).mp hlt
  have hmono : Monotone (fun k ↦ voteCount β (S.contestCandidate c (F c k))) :=
    Tuple.monotone_sort (fun k ↦ voteCount β (S.contestCandidate c k))
  have hle :
      voteCount (relabelDeck π β) (S.contestCandidate c k₁) ≤
        voteCount (relabelDeck π β) (S.contestCandidate c k₂) := by
    rw [voteCount_relabelDeck, voteCount_relabelDeck, S.fiberPerm_contestCandidate 1 F,
      S.fiberPerm_contestCandidate 1 F]
    exact hmono hklt.le
  exact lt_of_le_of_ne hle (S.voteCount_ne_of_lt_same_contest hfeas' hi hj hlt)

/-- There always exists an optimal solution for `(RO-Σ)` in which candidates appearing in the
same contest receive strictly increasing numbers of votes (`prop:symmetry_withincontest`). -/
theorem exists_isOptimalROSwap_voteCount_strictMono_withinContest [LinearOrder Cand]
    (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsOptimalROSwap B β ∧
      ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
        i < j → voteCount β i < voteCount β j := by
  obtain ⟨B, β, hopt⟩ := S.exists_isOptimalROSwap
  obtain ⟨π, hcontest, hmono⟩ :=
    S.exists_withinContest_sorted_perm ((S.isOptimalROSwap_iff B β).mp hopt).1
  exact ⟨B, relabelDeck π β, hopt.relabelDeck S (τ := 1) hcontest (fun _ ↦ rfl), hmono⟩

/-! ### Within-contest MIP constraints (`prob:complete_transposition:extra_withincontest`) -/

/-- Extra mixed-integer linear constraints (`prob:complete_transposition:extra_withincontest`)
requiring consecutive ordered candidates in each contest to increase in total votes by at least
`1`. -/
def SatisfiesWithinContestMIP [LinearOrder Cand] (S : BallotStyle Cand Contest) {B : ℕ}
    (β_bin : Fin B → Cand → ℝ) : Prop :=
  ∀ (c : Contest) (k : ℕ) (hk : k + 1 < (S.candidates c).card),
    (1 : ℝ) ≤ ∑ b : Fin B,
      (β_bin b (S.contestCandidate c ⟨k + 1, hk⟩) -
        β_bin b (S.contestCandidate c ⟨k, Nat.lt_of_succ_lt hk⟩))

theorem satisfiesWithinContestMIP_def [LinearOrder Cand] (S : BallotStyle Cand Contest)
    {B : ℕ} (β_bin : Fin B → Cand → ℝ) :
    S.SatisfiesWithinContestMIP β_bin =
      ∀ (c : Contest) (k : ℕ) (hk : k + 1 < (S.candidates c).card),
        (1 : ℝ) ≤ ∑ b : Fin B,
          (β_bin b (S.contestCandidate c ⟨k + 1, hk⟩) -
            β_bin b (S.contestCandidate c ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rfl

@[simp]
theorem satisfiesWithinContestMIP_iff [LinearOrder Cand] (S : BallotStyle Cand Contest)
    {B : ℕ} (β_bin : Fin B → Cand → ℝ) :
    S.SatisfiesWithinContestMIP β_bin ↔
      ∀ (c : Contest) (k : ℕ) (hk : k + 1 < (S.candidates c).card),
        (1 : ℝ) ≤ ∑ b : Fin B,
          (β_bin b (S.contestCandidate c ⟨k + 1, hk⟩) -
            β_bin b (S.contestCandidate c ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rfl

private lemma one_le_cast_sub_iff_lt {m n : ℕ} :
    (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) ↔ m < n := by
  rw [le_sub_iff_add_le', ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le, Nat.add_one_le_iff]

private lemma strictMono_of_lt_succ_fin {m : ℕ} {f : Fin m → ℕ}
    (hsucc : ∀ (k : ℕ) (hk : k + 1 < m), f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩) :
    StrictMono f := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  rw [Fin.mk_lt_mk] at hab
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ d ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact (ih (Nat.lt_of_succ_lt hb) hlt).trans (hsucc d hb)
    · exact hsucc a hb

/-- Equivalence between the linear adjacent-difference MIP constraint
(`prob:complete_transposition:extra_withincontest`) on binary indicator variables `β_bin` and
strict monotonicity of candidate vote counts within each contest. -/
theorem satisfiesWithinContestMIP_iff_voteCount_lt [LinearOrder Cand]
    (S : BallotStyle Cand Contest) {B : ℕ} {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    {β : Fin B → Finset Cand}
    (hβ : ∀ (b : Fin B) (i : Cand), i ∈ β b ↔ β_bin b i = 1) :
    S.SatisfiesWithinContestMIP β_bin ↔
      ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
        i < j → voteCount β i < voteCount β j := by
  have hβ_eq : β = deckOfBinary β_bin := by
    ext b i
    rw [hβ, mem_deckOfBinary_iff]
  subst hβ_eq
  rw [S.satisfiesWithinContestMIP_iff]
  constructor
  · intro hadj c i hi j hj hlt
    obtain ⟨k₁, rfl⟩ := S.exists_contestCandidate_eq hi
    obtain ⟨k₂, rfl⟩ := S.exists_contestCandidate_eq hj
    have hklt : k₁ < k₂ := (S.contestCandidate_lt_iff c).mp hlt
    refine strictMono_of_lt_succ_fin
      (f := fun k ↦ voteCount (deckOfBinary β_bin) (S.contestCandidate c k))
      (fun k hk ↦ ?_) hklt
    have hsum := hadj c k hk
    rw [Finset.sum_sub_distrib, sum_binary_ballots_eq_voteCount hbin,
      sum_binary_ballots_eq_voteCount hbin, one_le_cast_sub_iff_lt] at hsum
    exact hsum
  · intro hmono c k hk
    rw [Finset.sum_sub_distrib, sum_binary_ballots_eq_voteCount hbin,
      sum_binary_ballots_eq_voteCount hbin, one_le_cast_sub_iff_lt]
    refine hmono c _ (S.contestCandidate_mem c _) _ (S.contestCandidate_mem c _) ?_
    rw [S.contestCandidate_lt_iff]
    exact Nat.lt_succ_self k

/-- Specialization of `satisfiesWithinContestMIP_iff_voteCount_lt` to `deckOfBinary β_bin`. -/
theorem satisfiesWithinContestMIP_deckOfBinary_iff [LinearOrder Cand]
    (S : BallotStyle Cand Contest) {B : ℕ} {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) :
    S.SatisfiesWithinContestMIP β_bin ↔
      ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
        i < j → voteCount (deckOfBinary β_bin) i < voteCount (deckOfBinary β_bin) j :=
  S.satisfiesWithinContestMIP_iff_voteCount_lt hbin fun _ _ ↦ mem_deckOfBinary_iff

end BallotStyle

end WithinContestSymmetry

end Papers.arxiv_2308_02306
