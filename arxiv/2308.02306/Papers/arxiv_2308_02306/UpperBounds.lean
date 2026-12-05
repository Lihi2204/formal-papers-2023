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
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2308_02306.SwapCharacterization
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Robust Logic and Accuracy Testing: Heuristic Upper Bounds

Formalizes Appendix A (Propositions 4 and 5, optimization problem `(prob:distinct)`, mixed-integer
linear reformulation `(prob:distinct_mip)`, and the explicit round-robin deck construction, with
proofs from Appendix F.7) from Crimmins, Halderman, and Sturt (`arXiv:2308.02306v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02306.staircaseDeck`,
  `BallotStyle.exists_isFeasibleROSwap_eq_triangular`,
  `BallotStyle.exists_isFeasibleROSwap_le_triangular`, and
  `BallotStyle.IsOptimalROSwap.le_triangular`: singleton-ballot staircase test deck of length
  `N(N + 1) / 2` and closed-form upper bound on `(RO-Σ)` (`prop:heuristic1`).
- `Papers.arxiv_2308_02306.BallotStyle.IsFeasibleDistinct`,
  `BallotStyle.IsOptimalDistinct`, `BallotStyle.IsFeasibleDistinct.isFeasibleROSwap`, and
  `BallotStyle.exists_isOptimalDistinct`: minimum-length distinct-positive-votes heuristic problem
  `(prob:distinct)` and its upper bound on `(RO-Σ)`.
- `Papers.arxiv_2308_02306.VoteTarget`, `BallotStyle.DistinctMIPFeasible`,
  `BallotStyle.DistinctMIPOptimal`, `BallotStyle.deckOfDistinctMIP`,
  `BallotStyle.isFeasibleDistinct_deckOfDistinctMIP`,
  `BallotStyle.exists_distinctMIPFeasible_of_isFeasibleDistinct`,
  `BallotStyle.isOptimalDistinct_deckOfDistinctMIP`, and
  `BallotStyle.optimalValue_distinct_eq_distinctMIP`: mixed-integer linear reformulation
  `(prob:distinct_mip)`, round-robin construction, and exact equivalence (`prop:heuristic2`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v1`), lines 1220–1262
  (`appx:upperbound`, `prop:heuristic1`, `prob:distinct`, `prop:heuristic2`, `prob:distinct_mip`)
  and lines 1766–1846.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

section StaircaseHeuristic

/-! ### Singleton-Ballot Staircase Upper Bound (`prop:heuristic1`) -/

private theorem card_sigma_fin_succ (N : ℕ) :
    Fintype.card (Σ k : Fin N, Fin (k.val + 1)) = Fintype.card (Fin (N * (N + 1) / 2)) := by
  rw [Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) N]
  have hsucc := Finset.sum_range_succ' (fun k ↦ k) N
  have hid := Finset.sum_range_id (N + 1)
  rw [Nat.add_sub_cancel, Nat.mul_comm (N + 1) N] at hid
  omega

/-- Singleton-ballot staircase test deck of length `N(N + 1) / 2` in which the `k`-th candidate
under `Fintype.equivFin Cand` is selected on `k + 1` singleton ballots. -/
noncomputable def staircaseDeck (Cand : Type*) [Fintype Cand] :
    Fin (Fintype.card Cand * (Fintype.card Cand + 1) / 2) → Finset Cand :=
  let e := Fintype.equivFin Cand
  let φ : Fin (Fintype.card Cand * (Fintype.card Cand + 1) / 2) ≃
      Σ k : Fin (Fintype.card Cand), Fin (k.val + 1) :=
    (Fintype.equivOfCardEq (card_sigma_fin_succ (Fintype.card Cand))).symm
  fun b ↦ {e.symm (φ b).1}

/-- Every ballot in `staircaseDeck` selects exactly one candidate (`|β_b| = 1`). -/
@[simp] theorem card_staircaseDeck (Cand : Type*) [Fintype Cand]
    (b : Fin (Fintype.card Cand * (Fintype.card Cand + 1) / 2)) :
    (staircaseDeck Cand b).card = 1 := by
  exact Finset.card_singleton _

/-- Candidate `i` receives `(Fintype.equivFin Cand i).val + 1` votes in `staircaseDeck`. -/
theorem voteCount_staircaseDeck (Cand : Type*) [Fintype Cand] (i : Cand) :
    voteCount (staircaseDeck Cand) i = (Fintype.equivFin Cand i).val + 1 := by
  classical
  let N := Fintype.card Cand
  let e := Fintype.equivFin Cand
  let φ : Fin (N * (N + 1) / 2) ≃ Σ k : Fin N, Fin (k.val + 1) :=
    (Fintype.equivOfCardEq (card_sigma_fin_succ N)).symm
  rw [voteCount_eq_card_filter]
  have hbij :
      (Finset.univ.filter fun b : Fin (N * (N + 1) / 2) ↦ i ∈ staircaseDeck Cand b).card =
        (Finset.univ : Finset (Fin ((e i).val + 1))).card := by
    symm
    refine Finset.card_bij (fun r _ ↦ φ.symm ⟨e i, r⟩) (fun r _ ↦ by simp [staircaseDeck, e, φ])
      (fun r₁ _ r₂ _ heq ↦ eq_of_heq (Sigma.mk.inj_iff.mp (φ.symm.injective heq)).2) fun b hb ↦ ?_
    rcases Finset.mem_filter.mp hb with ⟨_, hmem⟩
    simp only [staircaseDeck, Finset.mem_singleton] at hmem
    have hfst : (φ b).1 = e i := by simpa [e, φ] using congrArg e hmem.symm
    refine ⟨Fin.cast (congrArg (fun x : Fin N ↦ x.val + 1) hfst) (φ b).2, Finset.mem_univ _, ?_⟩
    have hsig : (⟨e i, Fin.cast (congrArg (fun x : Fin N ↦ x.val + 1) hfst) (φ b).2⟩ :
        Σ k : Fin N, Fin (k.val + 1)) = φ b := by
      generalize hp : φ b = p at hfst ⊢
      rcases p with ⟨k, r⟩; dsimp only at hfst; subst hfst; rfl
    rw [hsig, φ.symm_apply_apply]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

theorem injective_voteCount_staircaseDeck (Cand : Type*) [Fintype Cand] :
    Function.Injective (voteCount (staircaseDeck Cand)) := fun _ _ heq ↦ by
  rw [voteCount_staircaseDeck, voteCount_staircaseDeck] at heq
  exact (Fintype.equivFin Cand).injective (Fin.ext (Nat.succ.inj heq))

theorem one_le_voteCount_staircaseDeck (Cand : Type*) [Fintype Cand] (i : Cand) :
    1 ≤ voteCount (staircaseDeck Cand) i := by
  rw [voteCount_staircaseDeck]; omega

namespace BallotStyle

section Heuristic1

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

theorem staircaseDeck_mem_validBallots (S : BallotStyle Cand Contest)
    (b : Fin (Fintype.card Cand * (Fintype.card Cand + 1) / 2)) :
    staircaseDeck Cand b ∈ S.validBallots := by
  exact S.singleton_mem_validBallots _

theorem triangular_cand_pos (S : BallotStyle Cand Contest) :
    0 < Fintype.card Cand * (Fintype.card Cand + 1) / 2 := by
  have hN : 1 ≤ Fintype.card Cand := S.card_cand_pos
  have h2 : 1 * 2 ≤ Fintype.card Cand * (Fintype.card Cand + 1) :=
    Nat.mul_le_mul hN (by omega)
  omega

/-- `staircaseDeck` is feasible for `(RO-Σ)` with length `N(N + 1) / 2`. -/
theorem isFeasibleROSwap_staircaseDeck (S : BallotStyle Cand Contest) :
    S.IsFeasibleROSwap (Fintype.card Cand * (Fintype.card Cand + 1) / 2) (staircaseDeck Cand) :=
  S.isFeasibleROSwap_of_injective_voteCount S.triangular_cand_pos S.staircaseDeck_mem_validBallots
    (injective_voteCount_staircaseDeck Cand)

/-- Existence of a singleton-ballot `(RO-Σ)`-feasible test deck of exact length `N(N + 1) / 2`. -/
theorem exists_isFeasibleROSwap_eq_triangular (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand),
      S.IsFeasibleROSwap B β ∧
        B = Fintype.card Cand * (Fintype.card Cand + 1) / 2 ∧
        ∀ b : Fin B, (β b).card = 1 :=
  ⟨_, staircaseDeck Cand, S.isFeasibleROSwap_staircaseDeck, rfl, card_staircaseDeck Cand⟩

/-- Existence of a feasible solution for `(RO-Σ)` satisfying `B ≤ N(N + 1) / 2`. -/
theorem exists_isFeasibleROSwap_le_triangular (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand),
      S.IsFeasibleROSwap B β ∧ B ≤ Fintype.card Cand * (Fintype.card Cand + 1) / 2 :=
  ⟨_, staircaseDeck Cand, S.isFeasibleROSwap_staircaseDeck, le_rfl⟩

/-- Closed-form upper bound on optimal `(RO-Σ)` test deck length: `B ≤ N(N + 1) / 2`. -/
theorem IsOptimalROSwap.le_triangular {S : BallotStyle Cand Contest} {B : ℕ}
    {β : Fin B → Finset Cand} (hopt : S.IsOptimalROSwap B β) :
    B ≤ Fintype.card Cand * (Fintype.card Cand + 1) / 2 :=
  ((S.isOptimalROSwap_iff B β).mp hopt).2 _ (staircaseDeck Cand) S.isFeasibleROSwap_staircaseDeck

end Heuristic1

end BallotStyle

end StaircaseHeuristic

section DistinctPositiveVotes

/-! ### Distinct-Positive-Votes Problem `(prob:distinct)` and MIP `(prob:distinct_mip)` -/

/-- Vote-count target set `{1, …, N}` indexing binary assignment variables `γ_{c, g}`. -/
abbrev VoteTarget (N : ℕ) := Set.Icc 1 N

/-- Explicit equivalence between `VoteTarget N` (`{1, …, N}`) and `Fin N` (`{0, …, N - 1}`). -/
def voteTargetEquivFin (N : ℕ) : VoteTarget N ≃ Fin N where
  toFun g := ⟨g.1 - 1, by have := g.2.1; have := g.2.2; omega⟩
  invFun k := ⟨k.val + 1, ⟨by omega, by omega⟩⟩
  left_inv g := Subtype.ext (by dsimp only; have := g.2.1; omega)
  right_inv k := Fin.ext (by dsimp only; omega)

theorem card_voteTarget (N : ℕ) : Fintype.card (VoteTarget N) = N := by
  rw [Fintype.card_congr (voteTargetEquivFin N), Fintype.card_fin]

private theorem strictMono_fin_ge_succ {N : ℕ} {f : Fin N → ℕ} (hmono : StrictMono f)
    (hpos : ∀ k : Fin N, 1 ≤ f k) : ∀ k : Fin N, k.val + 1 ≤ f k
  | ⟨0, hk⟩ => hpos ⟨0, hk⟩
  | ⟨k + 1, hk⟩ => by
    have hlt : f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ :=
      hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hprev : k + 1 ≤ f ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      strictMono_fin_ge_succ hmono hpos ⟨k, Nat.lt_of_succ_lt hk⟩
    change k + 1 + 1 ≤ f ⟨k + 1, hk⟩; omega

private theorem mod_injOn_Ico {B P W : ℕ} (hW : W ≤ B) :
    Set.InjOn (fun t : ℕ ↦ t % B) (Finset.Ico P (P + W) : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ hmod
  dsimp only at hmod
  rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
  have hdiv₁ := (Nat.div_add_mod t₁ B).symm
  have hdiv₂ := (Nat.div_add_mod t₂ B).symm
  rcases lt_trichotomy (t₁ / B) (t₂ / B) with hlt | heq | hgt
  · have hmul : B * (t₁ / B + 1) ≤ B * (t₂ / B) := Nat.mul_le_mul_left B hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · rw [heq, hmod] at hdiv₁; exact hdiv₁.trans hdiv₂.symm
  · have hmul : B * (t₂ / B + 1) ≤ B * (t₁ / B) := Nat.mul_le_mul_left B hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega

namespace BallotStyle

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

/-- Feasibility of `(B, β_1, …, β_B)` for the distinct-positive-votes heuristic problem. -/
def IsFeasibleDistinct (S : BallotStyle Cand Contest) (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
    Function.Injective (voteCount β) ∧ (∀ i : Cand, 1 ≤ voteCount β i)

theorem isFeasibleDistinct_def (S : BallotStyle Cand Contest) (B : ℕ)
    (β : Fin B → Finset Cand) :
    S.IsFeasibleDistinct B β ↔
      0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
        Function.Injective (voteCount β) ∧ (∀ i : Cand, 1 ≤ voteCount β i) := by rfl

/-- Explicit pairwise-disequality characterization of distinct-positive-votes feasibility. -/
theorem isFeasibleDistinct_iff (S : BallotStyle Cand Contest) (B : ℕ)
    (β : Fin B → Finset Cand) :
    S.IsFeasibleDistinct B β ↔
      0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
        (∀ i j : Cand, i ≠ j → voteCount β i ≠ voteCount β j) ∧
        (∀ i : Cand, 1 ≤ voteCount β i) := by
  rw [isFeasibleDistinct_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun hinj i j hij heq ↦ hij (hinj heq), fun hne i j heq ↦ by
    by_contra hij; exact hne i j hij heq⟩

/-- Optimality of `(B, β_1, …, β_B)` for the distinct-positive-votes heuristic problem. -/
def IsOptimalDistinct (S : BallotStyle Cand Contest) (B : ℕ) (β : Fin B → Finset Cand) : Prop :=
  S.IsFeasibleDistinct B β ∧
    ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleDistinct B' β' → B ≤ B'

theorem isOptimalDistinct_iff (S : BallotStyle Cand Contest) (B : ℕ)
    (β : Fin B → Finset Cand) :
    S.IsOptimalDistinct B β ↔
      S.IsFeasibleDistinct B β ∧
        ∀ (B' : ℕ) (β' : Fin B' → Finset Cand), S.IsFeasibleDistinct B' β' → B ≤ B' := by rfl

/-- Any feasible solution of the distinct-positive-votes problem is feasible for `(RO-Σ)`. -/
theorem IsFeasibleDistinct.isFeasibleROSwap {S : BallotStyle Cand Contest} {B : ℕ}
    {β : Fin B → Finset Cand} (h : S.IsFeasibleDistinct B β) :
    S.IsFeasibleROSwap B β := by
  obtain ⟨hB, hval, hinj, _⟩ := (S.isFeasibleDistinct_def B β).mp h
  exact S.isFeasibleROSwap_of_injective_voteCount hB hval hinj

/-- `staircaseDeck` is feasible for the distinct-positive-votes problem. -/
theorem isFeasibleDistinct_staircaseDeck (S : BallotStyle Cand Contest) :
    S.IsFeasibleDistinct (Fintype.card Cand * (Fintype.card Cand + 1) / 2)
      (staircaseDeck Cand) :=
  (S.isFeasibleDistinct_def _ _).mpr ⟨S.triangular_cand_pos, S.staircaseDeck_mem_validBallots,
    injective_voteCount_staircaseDeck Cand, one_le_voteCount_staircaseDeck Cand⟩

/-- Every ballot style admits a feasible solution with distinct positive vote counts. -/
theorem exists_isFeasibleDistinct (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsFeasibleDistinct B β :=
  ⟨_, staircaseDeck Cand, S.isFeasibleDistinct_staircaseDeck⟩

/-- Every ballot style admits a minimum-length solution with distinct positive vote counts. -/
theorem exists_isOptimalDistinct (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsOptimalDistinct B β := by
  classical
  have hex := S.exists_isFeasibleDistinct
  obtain ⟨β_opt, hβ_opt⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, β_opt,
    (S.isOptimalDistinct_iff _ β_opt).mpr ⟨hβ_opt, fun _ β' hB' ↦ Nat.find_min' hex ⟨β', hB'⟩⟩⟩

/-- Every feasible solution with distinct positive vote counts upper-bounds the optimal objective
value of `(RO-Σ)`. -/
theorem IsOptimalROSwap.le_of_isFeasibleDistinct {S : BallotStyle Cand Contest}
    {B₁ B₂ : ℕ} {β₁ : Fin B₁ → Finset Cand} {β₂ : Fin B₂ → Finset Cand}
    (hopt : S.IsOptimalROSwap B₁ β₁) (hdist : S.IsFeasibleDistinct B₂ β₂) :
    B₁ ≤ B₂ :=
  ((S.isOptimalROSwap_iff B₁ β₁).mp hopt).2 B₂ β₂ hdist.isFeasibleROSwap

/-- The optimal objective value of the distinct-positive-votes problem upper-bounds the optimal
objective value of `(RO-Σ)`. -/
theorem IsOptimalROSwap.le_of_isOptimalDistinct {S : BallotStyle Cand Contest}
    {B₁ B₂ : ℕ} {β₁ : Fin B₁ → Finset Cand} {β₂ : Fin B₂ → Finset Cand}
    (hopt₁ : S.IsOptimalROSwap B₁ β₁) (hopt₂ : S.IsOptimalDistinct B₂ β₂) :
    B₁ ≤ B₂ :=
  hopt₁.le_of_isFeasibleDistinct ((S.isOptimalDistinct_iff B₂ β₂).mp hopt₂).1

/-- Feasibility of `(B, γ)` for the mixed-integer linear reformulation of the
distinct-positive-votes heuristic. -/
def DistinctMIPFeasible (S : BallotStyle Cand Contest) (B : ℕ)
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) : Prop :=
  (∀ (c : Contest) (g : VoteTarget (Fintype.card Cand)), γ c g = 0 ∨ γ c g = 1) ∧
    (∀ c : Contest, ∑ g : VoteTarget (Fintype.card Cand), γ c g = (S.candidates c).card) ∧
    (∀ g : VoteTarget (Fintype.card Cand), ∑ c : Contest, γ c g = 1) ∧
    (∀ c : Contest,
      (B : ℝ) ≥ (1 / (S.maxVotes c : ℝ)) *
        ∑ g : VoteTarget (Fintype.card Cand), (g.1 : ℝ) * γ c g) ∧
    B ≥ Fintype.card Cand

theorem distinctMIPFeasible_iff (S : BallotStyle Cand Contest) (B : ℕ)
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) :
    S.DistinctMIPFeasible B γ ↔
      (∀ (c : Contest) (g : VoteTarget (Fintype.card Cand)), γ c g = 0 ∨ γ c g = 1) ∧
        (∀ c : Contest, ∑ g : VoteTarget (Fintype.card Cand), γ c g = (S.candidates c).card) ∧
        (∀ g : VoteTarget (Fintype.card Cand), ∑ c : Contest, γ c g = 1) ∧
        (∀ c : Contest,
          (B : ℝ) ≥ (1 / (S.maxVotes c : ℝ)) *
            ∑ g : VoteTarget (Fintype.card Cand), (g.1 : ℝ) * γ c g) ∧
        B ≥ Fintype.card Cand := by rfl

/-- Optimality of `(B, γ)` for the mixed-integer linear reformulation of the
distinct-positive-votes heuristic. -/
def DistinctMIPOptimal (S : BallotStyle Cand Contest) (B : ℕ)
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) : Prop :=
  S.DistinctMIPFeasible B γ ∧
    ∀ (B' : ℕ) (γ' : Contest → VoteTarget (Fintype.card Cand) → ℝ),
      S.DistinctMIPFeasible B' γ' → B ≤ B'

theorem distinctMIPOptimal_iff (S : BallotStyle Cand Contest) (B : ℕ)
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) :
    S.DistinctMIPOptimal B γ ↔
      S.DistinctMIPFeasible B γ ∧
        ∀ (B' : ℕ) (γ' : Contest → VoteTarget (Fintype.card Cand) → ℝ),
          S.DistinctMIPFeasible B' γ' → B ≤ B' := by rfl

private noncomputable def assignedTargets
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) (c : Contest) :
    Finset (VoteTarget (Fintype.card Cand)) := by
  classical exact Finset.univ.filter fun g ↦ γ c g = 1

private noncomputable def mipTargetVotes (S : BallotStyle Cand Contest)
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) (i : Cand) : ℕ := by
  classical
  let c := S.contestOf i
  by_cases hcard : Fintype.card (S.candidates c) = Fintype.card (assignedTargets γ c)
  · exact ((Fintype.equivOfCardEq hcard) ⟨i, S.mem_candidates_contestOf i⟩).1.1
  · exact 0

private theorem mipTargetVotes_of_mem (S : BallotStyle Cand Contest)
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) {c : Contest} {i : Cand}
    (hi : i ∈ S.candidates c)
    (hc : Fintype.card (S.candidates c) = Fintype.card (assignedTargets γ c)) :
    mipTargetVotes S γ i = ((Fintype.equivOfCardEq hc) ⟨i, hi⟩).1.1 := by
  classical
  have hci : S.contestOf i = c := S.contestOf_eq_iff.mpr hi
  subst hci; simp [mipTargetVotes, hc]

/-- Round-robin ballot construction transforming `(B, γ)` into a test deck `(β_1, …, β_B)` by
cycling through ballots `1, …, B` within each contest `c` and marking each candidate `i ∈ 𝒩_c` on
`π(i)` consecutive ballots modulo `B`. -/
noncomputable def deckOfDistinctMIP (S : BallotStyle Cand Contest) (B : ℕ)
    (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ) : Fin B → Finset Cand := by
  classical
  exact fun b ↦ Finset.univ.filter fun i ↦
    let c := S.contestOf i
    let eCand := Fintype.equivFin (S.candidates c)
    let r := eCand ⟨i, S.mem_candidates_contestOf i⟩
    let w : Fin (Fintype.card (S.candidates c)) → ℕ :=
      fun s ↦ mipTargetVotes S γ (eCand.symm s).1
    let P := ∑ s ∈ Finset.univ.filter (· < r), w s
    ∃ t ∈ Finset.Ico P (P + w r), t % B = b.val

/-- Every feasible solution `(B, γ)` of the mixed-integer linear reformulation transforms via
`deckOfDistinctMIP` into a feasible deck `(B, β)` with distinct positive vote counts. -/
theorem isFeasibleDistinct_deckOfDistinctMIP (S : BallotStyle Cand Contest) {B : ℕ}
    {γ : Contest → VoteTarget (Fintype.card Cand) → ℝ} (hfeas : S.DistinctMIPFeasible B γ) :
    S.IsFeasibleDistinct B (S.deckOfDistinctMIP B γ) := by
  classical
  obtain ⟨hbin, hcard_c, hsum_g, hbound_B, hBN⟩ := (S.distinctMIPFeasible_iff B γ).mp hfeas
  have hB_pos : 0 < B := lt_of_lt_of_le S.card_cand_pos hBN
  have hγ_ite : ∀ c g, γ c g = if g ∈ assignedTargets γ c then 1 else 0 := fun c g ↦ by
    simp only [assignedTargets, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbin c g with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcard_assigned : ∀ c : Contest,
      Fintype.card (S.candidates c) = Fintype.card (assignedTargets γ c) := fun c ↦ by
    have hc := hcard_c c
    simp only [hγ_ite c, Finset.sum_boole, Finset.filter_univ_mem] at hc
    rw [Fintype.card_coe, Fintype.card_coe]; exact (Nat.cast_inj.mp hc).symm
  have hdisj_assigned : Pairwise fun c₁ c₂ ↦
      Disjoint (assignedTargets γ c₁) (assignedTargets γ c₂) := fun c₁ c₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_
    have hg := hsum_g g
    have hpair : ∑ c ∈ ({c₁, c₂} : Finset Contest), γ c g ≤ ∑ c : Contest, γ c g :=
      Finset.sum_le_univ_sum_of_nonneg fun c ↦ by rcases hbin c g with h0 | h1 <;> linarith
    rw [Finset.sum_pair hne] at hpair
    simp only [assignedTargets, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    linarith
  have htarget_mem : ∀ i : Cand,
      ∃ g ∈ assignedTargets γ (S.contestOf i), mipTargetVotes S γ i = g.1 := fun i ↦ by
    have hc := hcard_assigned (S.contestOf i)
    let gsub := (Fintype.equivOfCardEq hc) ⟨i, S.mem_candidates_contestOf i⟩
    exact ⟨gsub.1, gsub.2, mipTargetVotes_of_mem S γ (S.mem_candidates_contestOf i) hc⟩
  have htarget_bounds : ∀ i : Cand,
      1 ≤ mipTargetVotes S γ i ∧ mipTargetVotes S γ i ≤ Fintype.card Cand := fun i ↦ by
    obtain ⟨g, _, hg⟩ := htarget_mem i; exact ⟨hg ▸ g.2.1, hg ▸ g.2.2⟩
  have htarget_inj : Function.Injective (mipTargetVotes S γ) := fun i₁ i₂ heq ↦ by
    by_cases hc_eq : S.contestOf i₁ = S.contestOf i₂
    · let c := S.contestOf i₁
      have hc := hcard_assigned c
      have hi₁ : i₁ ∈ S.candidates c := S.mem_candidates_contestOf i₁
      have hi₂ : i₂ ∈ S.candidates c := by
        dsimp only [c]; rw [hc_eq]; exact S.mem_candidates_contestOf i₂
      rw [mipTargetVotes_of_mem S γ hi₁ hc, mipTargetVotes_of_mem S γ hi₂ hc] at heq
      exact congrArg Subtype.val
        ((Fintype.equivOfCardEq hc).injective (Subtype.ext (Subtype.ext heq)))
    · obtain ⟨g₁, hg₁, hv₁⟩ := htarget_mem i₁
      obtain ⟨g₂, hg₂, hv₂⟩ := htarget_mem i₂
      have hgeq : g₁ = g₂ := Subtype.ext (hv₁.symm.trans (heq.trans hv₂))
      subst hgeq; exact absurd hg₂ (Finset.disjoint_left.mp (hdisj_assigned hc_eq) hg₁)
  have hsum_contest : ∀ c : Contest,
      ∑ i ∈ S.candidates c, mipTargetVotes S γ i ≤ B * S.maxVotes c := fun c ↦ by
    have hc := hcard_assigned c
    have hbij_sum : ∑ i ∈ S.candidates c, mipTargetVotes S γ i =
        ∑ g ∈ assignedTargets γ c, g.1 := by
      rw [← Finset.sum_attach (S.candidates c), ← Finset.sum_attach (assignedTargets γ c)]
      exact Fintype.sum_equiv (Fintype.equivOfCardEq hc) _ _
        fun x ↦ mipTargetVotes_of_mem S γ x.2 hc
    have hb := hbound_B c
    have hv_pos : (0 : ℝ) < (S.maxVotes c : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (S.one_le_maxVotes c))
    have hsum_eq : ∑ g : VoteTarget (Fintype.card Cand), (g.1 : ℝ) * γ c g =
        ∑ g ∈ assignedTargets γ c, (g.1 : ℝ) := by
      simp only [hγ_ite c, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_eq, ge_iff_le, one_div_mul_eq_div, div_le_iff₀ hv_pos] at hb
    exact (Nat.cast_le (α := ℝ)).mp (by rw [hbij_sum, Nat.cast_sum, Nat.cast_mul]; exact hb)
  have hvote_eq : ∀ i : Cand, voteCount (S.deckOfDistinctMIP B γ) i = mipTargetVotes S γ i := by
    intro i
    let c := S.contestOf i
    let eCand := Fintype.equivFin (S.candidates c)
    let r := eCand ⟨i, S.mem_candidates_contestOf i⟩
    let w : Fin (Fintype.card (S.candidates c)) → ℕ := fun s ↦ mipTargetVotes S γ (eCand.symm s).1
    let P := ∑ s ∈ Finset.univ.filter (· < r), w s
    have hwr : w r = mipTargetVotes S γ i := by simp [w, r]
    have hwB : w r ≤ B := (hwr ▸ (htarget_bounds i).2).trans hBN
    rw [voteCount_eq_card_filter]
    have himg : (Finset.univ.filter fun b : Fin B ↦ i ∈ S.deckOfDistinctMIP B γ b) =
        (Finset.Ico P (P + w r)).image (fun t ↦ (⟨t % B, Nat.mod_lt t hB_pos⟩ : Fin B)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, deckOfDistinctMIP,
        Finset.mem_image, Fin.ext_iff]
      rfl
    have hinj_mod : Set.InjOn (fun t ↦ (⟨t % B, Nat.mod_lt t hB_pos⟩ : Fin B))
        (Finset.Ico P (P + w r) : Set ℕ) :=
      fun t₁ ht₁ t₂ ht₂ heq ↦ mod_injOn_Ico hwB ht₁ ht₂ (congrArg Fin.val heq)
    rw [himg, Finset.card_image_of_injOn hinj_mod, Nat.card_Ico, Nat.add_sub_cancel_left, hwr]
  refine (S.isFeasibleDistinct_def B _).mpr ⟨hB_pos, fun b ↦ ?_,
    (funext hvote_eq).symm ▸ htarget_inj, fun i ↦ hvote_eq i ▸ (htarget_bounds i).1⟩
  rw [S.mem_validBallots_iff]; intro c; rw [S.contestCount_eq_card_inter]
  let eCand := Fintype.equivFin (S.candidates c)
  let w : Fin (Fintype.card (S.candidates c)) → ℕ := fun s ↦ mipTargetVotes S γ (eCand.symm s).1
  let P : Fin (Fintype.card (S.candidates c)) → ℕ := fun r ↦ ∑ s ∈ Finset.univ.filter (· < r), w s
  have hsum_w : ∑ s : Fin (Fintype.card (S.candidates c)), w s =
      ∑ i ∈ S.candidates c, mipTargetVotes S γ i := by
    rw [← Finset.sum_attach (S.candidates c)]
    exact Fintype.sum_equiv eCand.symm w (fun x ↦ mipTargetVotes S γ x.1) fun _ ↦ rfl
  have hP_step : ∀ {r₁ r₂ : Fin (Fintype.card (S.candidates c))},
      r₁ < r₂ → P r₁ + w r₁ ≤ P r₂ := fun {r₁ r₂} hlt ↦ by
    have hnot : r₁ ∉ Finset.univ.filter (· < r₁) := by simp
    have hsub : insert r₁ (Finset.univ.filter (· < r₁)) ⊆ Finset.univ.filter (· < r₂) :=
      fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs').2.trans hlt⟩
    have hle := Finset.sum_le_sum_of_subset (f := w) hsub
    rwa [Finset.sum_insert hnot, Nat.add_comm] at hle
  have hP_top : ∀ r : Fin (Fintype.card (S.candidates c)),
      P r + w r ≤ B * S.maxVotes c := fun r ↦ by
    have hnot : r ∉ Finset.univ.filter (· < r) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := w)
      (Finset.subset_univ (insert r (Finset.univ.filter (· < r))))
    rw [Finset.sum_insert hnot, Nat.add_comm, hsum_w] at hle
    exact hle.trans (hsum_contest c)
  let witnessT : ∀ i : Cand, i ∈ S.candidates c ∩ S.deckOfDistinctMIP B γ b → ℕ := fun i hi ↦ by
    rcases Finset.mem_inter.mp hi with ⟨_, hib⟩
    simp only [deckOfDistinctMIP, Finset.mem_filter, Finset.mem_univ, true_and] at hib
    exact hib.choose
  have hwit_spec : ∀ (i : Cand) (hi : i ∈ S.candidates c ∩ S.deckOfDistinctMIP B γ b),
      let r := eCand ⟨i, (Finset.mem_inter.mp hi).1⟩
      witnessT i hi ∈ Finset.Ico (P r) (P r + w r) ∧ witnessT i hi % B = b.val := fun i hi ↦ by
    rcases Finset.mem_inter.mp hi with ⟨hic, _⟩
    have hci : S.contestOf i = c := S.contestOf_eq_iff.mpr hic
    dsimp only [witnessT]; generalize_proofs _ hchoose
    have hs := hchoose.choose_spec; cases hci; exact hs
  let toSlot : ∀ i ∈ S.candidates c ∩ S.deckOfDistinctMIP B γ b, Fin (S.maxVotes c) :=
    fun i hi ↦ ⟨witnessT i hi / B,
      Nat.div_lt_of_lt_mul ((Finset.mem_Ico.mp (hwit_spec i hi).1).2.trans_le (hP_top _))⟩
  have hinj_slot : ∀ (i₁ : Cand) (hi₁ : i₁ ∈ S.candidates c ∩ S.deckOfDistinctMIP B γ b)
      (i₂ : Cand) (hi₂ : i₂ ∈ S.candidates c ∩ S.deckOfDistinctMIP B γ b),
      toSlot i₁ hi₁ = toSlot i₂ hi₂ → i₁ = i₂ := fun i₁ hi₁ i₂ hi₂ hslot ↦ by
    obtain ⟨hIco₁, hmod₁⟩ := hwit_spec i₁ hi₁
    obtain ⟨hIco₂, hmod₂⟩ := hwit_spec i₂ hi₂
    have hdiv_eq : witnessT i₁ hi₁ / B = witnessT i₂ hi₂ / B := congrArg Fin.val hslot
    have ht_eq : witnessT i₁ hi₁ = witnessT i₂ hi₂ := by
      have h₁ := (Nat.div_add_mod (witnessT i₁ hi₁) B).symm
      have h₂ := (Nat.div_add_mod (witnessT i₂ hi₂) B).symm
      rw [hdiv_eq, hmod₁, ← hmod₂] at h₁; exact h₁.trans h₂.symm
    let r₁ := eCand ⟨i₁, (Finset.mem_inter.mp hi₁).1⟩
    let r₂ := eCand ⟨i₂, (Finset.mem_inter.mp hi₂).1⟩
    rcases lt_trichotomy r₁ r₂ with hlt | hr_eq | hgt
    · have hp := hP_step hlt
      obtain ⟨_, hlt₁⟩ := Finset.mem_Ico.mp hIco₁; obtain ⟨hle₂, _⟩ := Finset.mem_Ico.mp hIco₂
      change _ < P r₁ + w r₁ at hlt₁; change P r₂ ≤ _ at hle₂; omega
    · exact congrArg Subtype.val (eCand.injective hr_eq)
    · have hp := hP_step hgt
      obtain ⟨hle₁, _⟩ := Finset.mem_Ico.mp hIco₁; obtain ⟨_, hlt₂⟩ := Finset.mem_Ico.mp hIco₂
      change P r₁ ≤ _ at hle₁; change _ < P r₂ + w r₂ at hlt₂; omega
  calc
    (S.candidates c ∩ S.deckOfDistinctMIP B γ b).card
        = (S.candidates c ∩ S.deckOfDistinctMIP B γ b).attach.card := (Finset.card_attach).symm
    _ ≤ (Finset.univ : Finset (Fin (S.maxVotes c))).card :=
      Finset.card_le_card_of_injOn (fun x ↦ toSlot x.1 x.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ _ x₂ _ heq ↦ Subtype.ext (hinj_slot x₁.1 x₁.2 x₂.1 x₂.2 heq))
    _ = S.maxVotes c := by simp

/-- Every feasible deck `(B, β)` with distinct positive vote counts yields a binary matrix `γ`
feasible for the mixed-integer linear reformulation. -/
theorem exists_distinctMIPFeasible_of_isFeasibleDistinct (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleDistinct B β) :
    ∃ γ : Contest → VoteTarget (Fintype.card Cand) → ℝ, S.DistinctMIPFeasible B γ := by
  classical
  obtain ⟨_, hval, hinj, hpos⟩ := (S.isFeasibleDistinct_def B β).mp hfeas
  let N := Fintype.card Cand
  let s : Finset ℕ := Finset.univ.image (voteCount β)
  have hs_card : s.card = N := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  let iso : Fin N ≃o s := s.orderIsoOfFin hs_card
  have hge : ∀ k : Fin N, k.val + 1 ≤ (iso k).1 :=
    strictMono_fin_ge_succ (fun _ _ hlt ↦ Subtype.mk_lt_mk.mp (iso.strictMono hlt)) fun k ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (iso k).2; exact hi ▸ hpos i
  let rankFn : Cand → Fin N := fun i ↦
    iso.symm ⟨voteCount β i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hrank_bij : Function.Bijective rankFn := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ heq ↦ hinj (congrArg Subtype.val (iso.symm.injective heq)), by simp [N]⟩
  let π : Cand ≃ VoteTarget N :=
    (Equiv.ofBijective rankFn hrank_bij).trans (voteTargetEquivFin N).symm
  have hπ_le : ∀ i : Cand, (π i).1 ≤ voteCount β i := fun i ↦ by
    have hiso : (iso (rankFn i)).1 = voteCount β i := by simp [rankFn]
    change (rankFn i).val + 1 ≤ voteCount β i; rw [← hiso]; exact hge (rankFn i)
  let γ : Contest → VoteTarget N → ℝ := fun c g ↦ if π.symm g ∈ S.candidates c then 1 else 0
  refine ⟨γ, (S.distinctMIPFeasible_iff B γ).mpr ⟨fun c g ↦ by dsimp only [γ]; split_ifs <;> simp,
    fun c ↦ ?_, fun g ↦ ?_, fun c ↦ ?_, ?_⟩⟩
  · rw [← Equiv.sum_comp π]
    simp only [γ, Equiv.symm_apply_apply, Finset.sum_boole, Finset.filter_univ_mem]
  · have huniq : ∀ c : Contest, π.symm g ∈ S.candidates c ↔ c = S.contestOf (π.symm g) :=
      fun c ↦ ⟨fun hc ↦ (S.contestOf_eq_iff.mpr hc).symm,
        fun hc ↦ hc ▸ S.mem_candidates_contestOf _⟩
    simp only [γ, huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hsum_γ : ∑ g : VoteTarget N, (g.1 : ℝ) * γ c g =
        ∑ i ∈ S.candidates c, ((π i).1 : ℝ) := by
      rw [← Equiv.sum_comp π]
      simp only [γ, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
    have hnat : ∑ i ∈ S.candidates c, (π i).1 ≤ B * S.maxVotes c :=
      calc
        ∑ i ∈ S.candidates c, (π i).1
            ≤ ∑ i ∈ S.candidates c, voteCount β i := Finset.sum_le_sum fun i _ ↦ hπ_le i
        _ = ∑ b : Fin B, S.contestCount c (β b) := by
          rw [Finset.sum_congr rfl fun i _ ↦ voteCount_eq_sum_ite β i, Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [S.contestCount_eq_card_filter c (β b), Finset.card_filter]
        _ ≤ ∑ _b : Fin B, S.maxVotes c :=
          Finset.sum_le_sum fun b _ ↦ (S.mem_validBallots_iff.mp (hval b)) c
        _ = B * S.maxVotes c := by simp
    have hv_pos : (0 : ℝ) < (S.maxVotes c : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (S.one_le_maxVotes c))
    rw [hsum_γ, ge_iff_le, one_div_mul_eq_div, div_le_iff₀ hv_pos]
    exact_mod_cast hnat
  · let gMax : VoteTarget N := ⟨N, ⟨S.card_cand_pos, le_rfl⟩⟩
    calc
      N = (π (π.symm gMax)).1 := by simp [gMax]
      _ ≤ voteCount β (π.symm gMax) := hπ_le _
      _ ≤ B := voteCount_le_length β _

/-- Exact feasibility equivalence at deck length `B` between the distinct-positive-votes problem
and its mixed-integer linear reformulation. -/
theorem exists_isFeasibleDistinct_iff_exists_distinctMIPFeasible (S : BallotStyle Cand Contest)
    (B : ℕ) :
    (∃ β : Fin B → Finset Cand, S.IsFeasibleDistinct B β) ↔
      ∃ γ : Contest → VoteTarget (Fintype.card Cand) → ℝ, S.DistinctMIPFeasible B γ :=
  ⟨fun ⟨_, hβ⟩ ↦ S.exists_distinctMIPFeasible_of_isFeasibleDistinct hβ,
    fun ⟨γ, hγ⟩ ↦ ⟨S.deckOfDistinctMIP B γ, S.isFeasibleDistinct_deckOfDistinctMIP hγ⟩⟩

/-- Every ballot style admits an optimal solution for the mixed-integer linear reformulation. -/
theorem exists_distinctMIPOptimal (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (γ : Contest → VoteTarget (Fintype.card Cand) → ℝ), S.DistinctMIPOptimal B γ := by
  obtain ⟨B, β, hopt⟩ := S.exists_isOptimalDistinct
  obtain ⟨hfeas, hmin⟩ := (S.isOptimalDistinct_iff B β).mp hopt
  obtain ⟨γ, hγ⟩ := S.exists_distinctMIPFeasible_of_isFeasibleDistinct hfeas
  exact ⟨B, γ, (S.distinctMIPOptimal_iff B γ).mpr ⟨hγ, fun B' γ' hγ' ↦
    hmin B' (S.deckOfDistinctMIP B' γ') (S.isFeasibleDistinct_deckOfDistinctMIP hγ')⟩⟩

/-- Every optimal solution `(B, γ)` of the mixed-integer linear reformulation transforms via
`deckOfDistinctMIP` into an optimal solution `(B, β)` of the distinct-positive-votes problem. -/
theorem isOptimalDistinct_deckOfDistinctMIP (S : BallotStyle Cand Contest) {B : ℕ}
    {γ : Contest → VoteTarget (Fintype.card Cand) → ℝ} (hopt : S.DistinctMIPOptimal B γ) :
    S.IsOptimalDistinct B (S.deckOfDistinctMIP B γ) := by
  obtain ⟨hfeas, hmin⟩ := (S.distinctMIPOptimal_iff B γ).mp hopt
  refine (S.isOptimalDistinct_iff B _).mpr ⟨S.isFeasibleDistinct_deckOfDistinctMIP hfeas,
    fun B' _ hfeas' ↦ ?_⟩
  obtain ⟨γ', hγ'⟩ := S.exists_distinctMIPFeasible_of_isFeasibleDistinct hfeas'
  exact hmin B' γ' hγ'

/-- Equality of optimal objective values between the distinct-positive-votes problem and its
mixed-integer linear reformulation. -/
theorem optimalValue_distinct_eq_distinctMIP (S : BallotStyle Cand Contest) {B₁ B₂ : ℕ}
    {β : Fin B₁ → Finset Cand} {γ : Contest → VoteTarget (Fintype.card Cand) → ℝ}
    (hopt₁ : S.IsOptimalDistinct B₁ β) (hopt₂ : S.DistinctMIPOptimal B₂ γ) :
    B₁ = B₂ := by
  have hopt₂' := S.isOptimalDistinct_deckOfDistinctMIP hopt₂
  rw [S.isOptimalDistinct_iff] at hopt₁ hopt₂'
  exact le_antisymm (hopt₁.2 B₂ _ hopt₂'.1) (hopt₂'.2 B₁ β hopt₁.1)

end BallotStyle

end DistinctPositiveVotes

end Papers.arxiv_2308_02306
