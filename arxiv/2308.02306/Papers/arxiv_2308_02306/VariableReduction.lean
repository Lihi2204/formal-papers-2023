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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Robust Logic and Accuracy Testing: Decision-Variable and Constraint Reduction

Formalizes Improvement 1 (Section 5.1, with proof of `lem:decrease_p` in Appendix F.2) from
Crimmins, Halderman, and Sturt (`arXiv:2308.02306v1`) under standard Lean axioms, eliminating
redundant overvote indicators `p^σ_{b, c}` outside `𝒞̂^σ` and continuous vote-equality variables
`y_{i, j}` outside `𝒫(Σ̂)`.

## Main declarations

- `Papers.arxiv_2308_02306.swappedPairs` and `Papers.arxiv_2308_02306.movedCandidates`: active
  swapped candidate pairs `𝒫(Σ̂)` and moved candidates under a permutation `σ`.
- `Papers.arxiv_2308_02306.BallotStyle.maxMappedVotes`,
  `BallotStyle.swapContestCount_le_maxMappedVotes`, and `BallotStyle.masterMIP_p_eq_one_of_le`:
  tight upper bound on selections mapped into contest `c` under `σ` and forced equality
  `p^σ_{b, c} = 1` when `maxMappedVotes σ c ≤ v_c` (`lem:decrease_p`).
- `Papers.arxiv_2308_02306.BallotStyle.overvotableContests`,
  `BallotStyle.ReducedMasterMIPFeasible`,
  `BallotStyle.exists_masterMIPFeasible_iff_exists_reducedMasterMIPFeasible`, and
  `BallotStyle.isFeasibleROSubsetB_iff_exists_reducedMasterMIPFeasible`: potentially overvoted
  contest sets `𝒞̂^σ`, reduced master MIP, and exact feasibility equivalence with `(RO-Σ̂-B)`
  (`prob:reduced_variables:p`, `prob:reduced_variables:defeated`, `prob:reduced_variables:y`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v1`), lines 700–776
  (`appx:improvements:reducingdecisions`, `lem:decrease_p`, `prob:reduced_variables:p`,
  `prob:reduced_variables:defeated`, `prob:reduced_variables:y`) and lines 1519–1531.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

section ReducedMasterMIP

/-- Finite set `𝒫(Σ̂)` of distinct candidate pairs `(i, j)` (`i ≠ j`) linked by at least one
bijection `σ ∈ Σ̂` with `σ(i) = j` (`appx:improvements:reducingdecisions`). -/
noncomputable def swappedPairs {Cand : Type*} [Fintype Cand]
    (SigmaHat : Finset (Equiv.Perm Cand)) : Finset (Cand × Cand) := by
  classical
  exact Finset.univ.filter fun uv ↦ uv.1 ≠ uv.2 ∧ ∃ σ ∈ SigmaHat, σ uv.1 = uv.2

@[simp]
theorem mem_swappedPairs_iff {Cand : Type*} [Fintype Cand]
    {SigmaHat : Finset (Equiv.Perm Cand)} {uv : Cand × Cand} :
    uv ∈ swappedPairs SigmaHat ↔ uv.1 ≠ uv.2 ∧ ∃ σ ∈ SigmaHat, σ uv.1 = uv.2 := by
  classical
  simp [swappedPairs]

/-- Finite set `{i ∈ 𝒩 : σ(i) ≠ i}` of candidates moved by a permutation `σ`. -/
noncomputable def movedCandidates {Cand : Type*} [Fintype Cand]
    (σ : Equiv.Perm Cand) : Finset Cand := by
  classical
  exact Finset.univ.filter fun i ↦ σ i ≠ i

@[simp]
theorem mem_movedCandidates_iff {Cand : Type*} [Fintype Cand]
    {σ : Equiv.Perm Cand} {i : Cand} :
    i ∈ movedCandidates σ ↔ σ i ≠ i := by
  classical
  simp [movedCandidates]

theorem mk_apply_mem_swappedPairs {Cand : Type*} [Fintype Cand]
    {SigmaHat : Finset (Equiv.Perm Cand)} {σ : Equiv.Perm Cand} (hσ : σ ∈ SigmaHat)
    {i : Cand} (hi : σ i ≠ i) :
    (i, σ i) ∈ swappedPairs SigmaHat := by
  rw [mem_swappedPairs_iff]
  exact ⟨hi.symm, σ, hσ, rfl⟩

private lemma nonneg_of_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

private lemma le_one_of_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Maximum number of selections from a valid ballot in `ℬ` that can be mapped into contest `c`
under permutation `σ` (`lem:decrease_p`). -/
noncomputable def maxMappedVotes (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : Contest) : ℕ := by
  classical
  exact ∑ c' : Contest,
    min ((S.candidates c).filter fun i ↦ σ i ∈ S.candidates c').card (S.maxVotes c')

theorem maxMappedVotes_eq_sum (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) (c : Contest)
    [∀ c', DecidablePred fun i : Cand ↦ σ i ∈ S.candidates c'] :
    S.maxMappedVotes σ c = ∑ c' : Contest,
      min ((S.candidates c).filter fun i ↦ σ i ∈ S.candidates c').card (S.maxVotes c') := by
  classical
  rw [maxMappedVotes]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  congr 2
  ext i
  simp

private lemma sum_candidates_comp_le_maxMappedVotes (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : Contest) {f : Cand → ℝ}
    (hf0 : ∀ i : Cand, 0 ≤ f i) (hf1 : ∀ i : Cand, f i ≤ 1)
    (hcap : ∀ c' : Contest, ∑ j ∈ S.candidates c', f j ≤ (S.maxVotes c' : ℝ)) :
    ∑ i ∈ S.candidates c, f (σ i) ≤ (S.maxMappedVotes σ c : ℝ) := by
  classical
  let part : Contest → Finset Cand :=
    fun c' ↦ (S.candidates c).filter fun i ↦ σ i ∈ S.candidates c'
  have hdisj : ((Finset.univ : Finset Contest) : Set Contest).PairwiseDisjoint part := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have h₁ : σ i ∈ S.candidates c₁ := (Finset.mem_filter.mp hi₁).2
    have h₂ : σ i ∈ S.candidates c₂ := (Finset.mem_filter.mp hi₂).2
    exact hne (S.contest_eq_of_mem h₁ h₂)
  have hbiUnion : Finset.univ.biUnion part = S.candidates c := by
    ext i
    simp only [part, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hi, _⟩ ↦ hi, fun hi ↦
      let ⟨c', hc'⟩ := S.exists_contest (σ i)
      ⟨c', hi, hc'⟩⟩
  rw [← hbiUnion, Finset.sum_biUnion hdisj, S.maxMappedVotes_eq_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun c' _ ↦ ?_
  rw [Nat.cast_min, le_min_iff]
  constructor
  · calc
      ∑ i ∈ part c', f (σ i) ≤ ∑ _i ∈ part c', (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hf1 (σ i)
      _ = ((part c').card : ℝ) := by simp
  · calc
      ∑ i ∈ part c', f (σ i) = ∑ j ∈ (part c').image σ, f j :=
        (Finset.sum_image fun i₁ _ i₂ _ heq ↦ σ.injective heq).symm
      _ ≤ ∑ j ∈ S.candidates c', f j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hf0 j
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      _ ≤ (S.maxVotes c' : ℝ) := hcap c'

/-- For every valid ballot `β ∈ ℬ`, the number of selections mapped into contest `c` under `σ`
is bounded above by `S.maxMappedVotes σ c`. -/
theorem swapContestCount_le_maxMappedVotes (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : Contest) {β : Finset Cand} (hβ : β ∈ S.validBallots) :
    S.swapContestCount σ c β ≤ S.maxMappedVotes σ c := by
  classical
  let β_deck : Fin 1 → Finset Cand := fun _ ↦ β
  have h01 := binaryOfDeck_eq_zero_or_one β_deck
  have hsum :
      ∑ i ∈ S.candidates c, binaryOfDeck β_deck 0 (σ i) = (S.swapContestCount σ c β : ℝ) := by
    rw [S.sum_binary_swap_eq_swapContestCount h01 σ 0 c, deckOfBinary_binaryOfDeck]
  have hle : ∑ i ∈ S.candidates c, binaryOfDeck β_deck 0 (σ i) ≤ (S.maxMappedVotes σ c : ℝ) := by
    refine S.sum_candidates_comp_le_maxMappedVotes σ c
      (fun i ↦ nonneg_of_zero_or_one (h01 0 i))
      (fun i ↦ le_one_of_zero_or_one (h01 0 i)) fun c' ↦ ?_
    rw [S.sum_binary_candidates_eq_contestCount h01 0 c', deckOfBinary_binaryOfDeck]
    exact_mod_cast (S.mem_validBallots_iff.mp hβ) c'
  rw [hsum] at hle
  exact_mod_cast hle

/-- If `maxMappedVotes σ c ≤ v_c`, then every feasible solution of the master MIP satisfies
`p σ b c = 1` for all ballots `b` (`lem:decrease_p`). -/
theorem masterMIP_p_eq_one_of_le (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y : Cand → Cand → ℝ} {p : Equiv.Perm Cand → Fin B → Contest → ℝ}
    {σ : Equiv.Perm Cand} (hσ : σ ∈ SigmaHat) {c : Contest}
    (hle : S.maxMappedVotes σ c ≤ S.maxVotes c)
    (hmip : S.MasterMIPFeasible SigmaHat B β_bin γ y p) (b : Fin B) :
    p σ b c = 1 := by
  rcases (S.masterMIPFeasible_iff SigmaHat B β_bin γ y p).mp hmip with
    ⟨hβ01, _, _, hp01, h1a, _, _, _, h1e, _⟩
  rcases hp01 σ hσ b c with hp0 | hp1
  · exfalso
    have hpe := h1e σ hσ b c
    rw [hp0] at hpe
    have hpos : (0 : ℝ) < (S.maxVotes c : ℝ) + 1 := by positivity
    have hfrac : 1 ≤ (1 / ((S.maxVotes c : ℝ) + 1)) * ∑ i ∈ S.candidates c, β_bin b (σ i) := by
      linarith
    rw [one_div, le_inv_mul_iff₀ hpos, mul_one] at hfrac
    have hbound : ∑ i ∈ S.candidates c, β_bin b (σ i) ≤ (S.maxMappedVotes σ c : ℝ) :=
      S.sum_candidates_comp_le_maxMappedVotes σ c
        (fun i ↦ nonneg_of_zero_or_one (hβ01 b i))
        (fun i ↦ le_one_of_zero_or_one (hβ01 b i)) (fun c' ↦ h1a b c')
    have hle_real : (S.maxMappedVotes σ c : ℝ) ≤ (S.maxVotes c : ℝ) := by exact_mod_cast hle
    linarith
  · exact hp1

/-- Subset `𝒞̂^σ` of contests that can potentially be overvoted under mapping `σ`
(`appx:improvements:reducingdecisions`). -/
noncomputable def overvotableContests (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) : Finset Contest := by
  classical
  exact Finset.univ.filter fun c ↦ S.maxVotes c + 1 ≤ S.maxMappedVotes σ c

@[simp]
theorem mem_overvotableContests_iff (S : BallotStyle Cand Contest)
    {σ : Equiv.Perm Cand} {c : Contest} :
    c ∈ S.overvotableContests σ ↔ S.maxVotes c + 1 ≤ S.maxMappedVotes σ c := by
  classical
  simp [overvotableContests]

theorem notMem_overvotableContests_iff (S : BallotStyle Cand Contest)
    {σ : Equiv.Perm Cand} {c : Contest} :
    c ∉ S.overvotableContests σ ↔ S.maxMappedVotes σ c ≤ S.maxVotes c := by
  rw [S.mem_overvotableContests_iff]
  omega

/-- Feasibility of `(β_bin, γ, y_red, p_red)` for the reduced master MIP obtained by restricting
`y` to `swappedPairs SigmaHat` (`𝒫(Σ̂)`) and `p^σ` to `S.overvotableContests σ` (`𝒞̂^σ`)
(`appx:improvements:reducingdecisions`). -/
def ReducedMasterMIPFeasible (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ)
    (β_bin : Fin B → Cand → ℝ) (γ : Cand → Fin (B + 1) → ℝ)
    (y_red : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat} → ℝ)
    (p_red : ∀ σ ∈ SigmaHat, Fin B → {c : Contest // c ∈ S.overvotableContests σ} → ℝ) : Prop :=
  (∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) ∧
    (∀ (i : Cand) (g : Fin (B + 1)), γ i g = 0 ∨ γ i g = 1) ∧
    (∀ uv : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat}, 0 ≤ y_red uv) ∧
    (∀ (σ : Equiv.Perm Cand) (hσ : σ ∈ SigmaHat) (b : Fin B)
      (c : {c : Contest // c ∈ S.overvotableContests σ}), p_red σ hσ b c = 0 ∨ p_red σ hσ b c = 1) ∧
    (∀ (b : Fin B) (c : Contest),
      ∑ i ∈ S.candidates c, β_bin b i ≤ (S.maxVotes c : ℝ)) ∧
    (∀ i : Cand, ∑ g : Fin (B + 1), γ i g = 1) ∧
    (∀ i : Cand,
      ∑ b : Fin B, β_bin b i = ∑ g : Fin (B + 1), (g.val : ℝ) * γ i g) ∧
    (∀ (uv : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat}) (g : Fin (B + 1)),
      y_red uv ≥ -1 + γ uv.1.1 g + γ uv.1.2 g) ∧
    (∀ (σ : Equiv.Perm Cand) (hσ : σ ∈ SigmaHat) (b : Fin B)
      (c : {c : Contest // c ∈ S.overvotableContests σ}),
      p_red σ hσ b c ≥
        1 - (1 / ((S.maxVotes c.1 : ℝ) + 1)) * ∑ i ∈ S.candidates c.1, β_bin b (σ i)) ∧
    (∀ (σ : Equiv.Perm Cand) (hσ : σ ∈ SigmaHat),
      ∑ i : {i : Cand // i ∈ movedCandidates σ},
        (1 - y_red ⟨(i.1, σ i.1),
          mk_apply_mem_swappedPairs hσ (mem_movedCandidates_iff.mp i.2)⟩) +
      ∑ b : Fin B, ∑ c : {c : Contest // c ∈ S.overvotableContests σ},
        (1 - p_red σ hσ b c) ≥ 1)

@[simp]
theorem reducedMasterMIPFeasible_iff (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ)
    (β_bin : Fin B → Cand → ℝ) (γ : Cand → Fin (B + 1) → ℝ)
    (y_red : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat} → ℝ)
    (p_red : ∀ σ ∈ SigmaHat, Fin B → {c : Contest // c ∈ S.overvotableContests σ} → ℝ) :
    S.ReducedMasterMIPFeasible SigmaHat B β_bin γ y_red p_red ↔
      (∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) ∧
        (∀ (i : Cand) (g : Fin (B + 1)), γ i g = 0 ∨ γ i g = 1) ∧
        (∀ uv : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat}, 0 ≤ y_red uv) ∧
        (∀ (σ : Equiv.Perm Cand) (hσ : σ ∈ SigmaHat) (b : Fin B)
          (c : {c : Contest // c ∈ S.overvotableContests σ}),
          p_red σ hσ b c = 0 ∨ p_red σ hσ b c = 1) ∧
        (∀ (b : Fin B) (c : Contest),
          ∑ i ∈ S.candidates c, β_bin b i ≤ (S.maxVotes c : ℝ)) ∧
        (∀ i : Cand, ∑ g : Fin (B + 1), γ i g = 1) ∧
        (∀ i : Cand,
          ∑ b : Fin B, β_bin b i = ∑ g : Fin (B + 1), (g.val : ℝ) * γ i g) ∧
        (∀ (uv : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat}) (g : Fin (B + 1)),
          y_red uv ≥ -1 + γ uv.1.1 g + γ uv.1.2 g) ∧
        (∀ (σ : Equiv.Perm Cand) (hσ : σ ∈ SigmaHat) (b : Fin B)
          (c : {c : Contest // c ∈ S.overvotableContests σ}),
          p_red σ hσ b c ≥
            1 - (1 / ((S.maxVotes c.1 : ℝ) + 1)) * ∑ i ∈ S.candidates c.1, β_bin b (σ i)) ∧
        (∀ (σ : Equiv.Perm Cand) (hσ : σ ∈ SigmaHat),
          ∑ i : {i : Cand // i ∈ movedCandidates σ},
            (1 - y_red ⟨(i.1, σ i.1),
              mk_apply_mem_swappedPairs hσ (mem_movedCandidates_iff.mp i.2)⟩) +
          ∑ b : Fin B, ∑ c : {c : Contest // c ∈ S.overvotableContests σ},
            (1 - p_red σ hσ b c) ≥ 1) := by
  rfl

/-- Restricting any feasible solution `(β_bin, γ, y, p)` of the master MIP to `𝒫(Σ̂)` and `𝒞̂^σ`
yields a feasible solution of the reduced master MIP (`appx:improvements:reducingdecisions`). -/
theorem reducedMasterMIPFeasible_of_masterMIPFeasible (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y : Cand → Cand → ℝ} {p : Equiv.Perm Cand → Fin B → Contest → ℝ}
    (hmip : S.MasterMIPFeasible SigmaHat B β_bin γ y p) :
    S.ReducedMasterMIPFeasible SigmaHat B β_bin γ
      (fun uv ↦ y uv.1.1 uv.1.2) (fun σ _ b c ↦ p σ b c.1) := by
  classical
  rcases (S.masterMIPFeasible_iff SigmaHat B β_bin γ y p).mp hmip with
    ⟨hβ01, hγ01, hy_nn, hp01, h1a, h1b, h1c, h1d, h1e, h1f⟩
  rw [S.reducedMasterMIPFeasible_iff]
  refine ⟨hβ01, hγ01, fun uv ↦ hy_nn uv.1.1 uv.1.2,
    fun σ hσ b c ↦ hp01 σ hσ b c.1, h1a, h1b, h1c,
    fun uv g ↦ h1d uv.1.1 uv.1.2 g, fun σ hσ b c ↦ h1e σ hσ b c.1, ?_⟩
  intro σ hσ
  have hy_diag : ∀ i : Cand, 1 ≤ y i i := by
    intro i
    obtain ⟨g₀, hg₀, _⟩ := existsUnique_eq_one_of_sum_eq_one (hγ01 i) (h1b i)
    linarith [h1d i i g₀]
  have hy_split : ∑ i : Cand, (1 - y i (σ i)) ≤
      ∑ i : {i : Cand // i ∈ movedCandidates σ}, (1 - y i.1 (σ i.1)) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach _ fun i ↦ 1 - y i (σ i)]
    rw [← Finset.sum_add_sum_compl (movedCandidates σ) fun i ↦ 1 - y i (σ i)]
    have hcompl : ∑ i ∈ (movedCandidates σ)ᶜ, (1 - y i (σ i)) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hfix : σ i = i := not_ne_iff.mp (mem_movedCandidates_iff.not.mp (Finset.mem_compl.mp hi))
      rw [hfix]
      linarith [hy_diag i]
    linarith
  have hp_split : ∀ b : Fin B, ∑ c : Contest, (1 - p σ b c) =
      ∑ c : {c : Contest // c ∈ S.overvotableContests σ}, (1 - p σ b c.1) := by
    intro b
    rw [Finset.univ_eq_attach, Finset.sum_attach _ fun c ↦ 1 - p σ b c]
    rw [← Finset.sum_add_sum_compl (S.overvotableContests σ) fun c ↦ 1 - p σ b c]
    have hcompl : ∑ c ∈ (S.overvotableContests σ)ᶜ, (1 - p σ b c) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hle : S.maxMappedVotes σ c ≤ S.maxVotes c :=
        S.notMem_overvotableContests_iff.mp (Finset.mem_compl.mp hc)
      rw [S.masterMIP_p_eq_one_of_le hσ hle hmip b]
      norm_num
    linarith
  have hsum_p : ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) =
      ∑ b : Fin B, ∑ c : {c : Contest // c ∈ S.overvotableContests σ}, (1 - p σ b c.1) :=
    Finset.sum_congr rfl fun b _ ↦ hp_split b
  have hdef := h1f σ hσ
  linarith

/-- Extending any feasible solution `(β_bin, γ, y_red, p_red)` of the reduced master MIP by `1`
outside `𝒫(Σ̂)` and `𝒞̂^σ` yields a feasible solution of the full master MIP
(`appx:improvements:reducingdecisions`). -/
theorem exists_masterMIPFeasible_of_reducedMasterMIPFeasible (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y_red : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat} → ℝ}
    {p_red : ∀ σ ∈ SigmaHat, Fin B → {c : Contest // c ∈ S.overvotableContests σ} → ℝ}
    (hred : S.ReducedMasterMIPFeasible SigmaHat B β_bin γ y_red p_red) :
    ∃ (y : Cand → Cand → ℝ) (p : Equiv.Perm Cand → Fin B → Contest → ℝ),
      S.MasterMIPFeasible SigmaHat B β_bin γ y p := by
  classical
  rcases (S.reducedMasterMIPFeasible_iff SigmaHat B β_bin γ y_red p_red).mp hred with
    ⟨hβ01, hγ01, hy_nn, hp01, h1a, h1b, h1c, h3c, h3a, h3b⟩
  let y : Cand → Cand → ℝ :=
    fun i j ↦ if h : (i, j) ∈ swappedPairs SigmaHat then y_red ⟨(i, j), h⟩ else 1
  let p : Equiv.Perm Cand → Fin B → Contest → ℝ :=
    fun σ b c ↦
      if hσ : σ ∈ SigmaHat then
        if hc : c ∈ S.overvotableContests σ then p_red σ hσ b ⟨c, hc⟩ else 1
      else 1
  refine ⟨y, p, ?_⟩
  rw [S.masterMIPFeasible_iff]
  refine ⟨hβ01, hγ01, ?_, ?_, h1a, h1b, h1c, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [y]
    split_ifs with h
    · exact hy_nn ⟨(i, j), h⟩
    · norm_num
  · intro σ hσ b c
    dsimp only [p]
    simp only [hσ, ↓reduceDIte]
    split_ifs with hc
    · exact hp01 σ hσ b ⟨c, hc⟩
    · exact Or.inr rfl
  · intro i j g
    dsimp only [y]
    split_ifs with h
    · exact h3c ⟨(i, j), h⟩ g
    · linarith [le_one_of_zero_or_one (hγ01 i g), le_one_of_zero_or_one (hγ01 j g)]
  · intro σ hσ b c
    dsimp only [p]
    simp only [hσ, ↓reduceDIte]
    split_ifs with hc
    · exact h3a σ hσ b ⟨c, hc⟩
    · have hsum_nn : 0 ≤ ∑ i ∈ S.candidates c, β_bin b (σ i) :=
        Finset.sum_nonneg fun i _ ↦ nonneg_of_zero_or_one (hβ01 b (σ i))
      have hpos : (0 : ℝ) < (S.maxVotes c : ℝ) + 1 := by positivity
      have hnn : 0 ≤ (1 / ((S.maxVotes c : ℝ) + 1)) * ∑ i ∈ S.candidates c, β_bin b (σ i) := by
        positivity
      linarith
  · intro σ hσ
    have hy_eq : ∑ i : Cand, (1 - y i (σ i)) =
        ∑ i : {i : Cand // i ∈ movedCandidates σ},
          (1 - y_red ⟨(i.1, σ i.1),
            mk_apply_mem_swappedPairs hσ (mem_movedCandidates_iff.mp i.2)⟩) := by
      rw [← Finset.sum_add_sum_compl (movedCandidates σ) fun i ↦ 1 - y i (σ i)]
      have hcompl : ∑ i ∈ (movedCandidates σ)ᶜ, (1 - y i (σ i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hfix : σ i = i :=
          not_ne_iff.mp (mem_movedCandidates_iff.not.mp (Finset.mem_compl.mp hi))
        have hnot : (i, σ i) ∉ swappedPairs SigmaHat := by
          rw [hfix, mem_swappedPairs_iff]
          exact fun h ↦ h.1 rfl
        dsimp only [y]
        simp only [hnot, ↓reduceDIte]
        norm_num
      rw [hcompl, add_zero, Finset.univ_eq_attach, ← Finset.sum_attach (movedCandidates σ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem := mk_apply_mem_swappedPairs hσ (mem_movedCandidates_iff.mp i.2)
      dsimp only [y]
      simp only [hmem, ↓reduceDIte]
    have hp_eq : ∀ b : Fin B, ∑ c : Contest, (1 - p σ b c) =
        ∑ c : {c : Contest // c ∈ S.overvotableContests σ}, (1 - p_red σ hσ b c) := by
      intro b
      rw [← Finset.sum_add_sum_compl (S.overvotableContests σ) fun c ↦ 1 - p σ b c]
      have hcompl : ∑ c ∈ (S.overvotableContests σ)ᶜ, (1 - p σ b c) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hnot : c ∉ S.overvotableContests σ := Finset.mem_compl.mp hc
        dsimp only [p]
        simp only [hσ, hnot, ↓reduceDIte]
        norm_num
      rw [hcompl, add_zero, Finset.univ_eq_attach,
        ← Finset.sum_attach (S.overvotableContests σ)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [p]
      simp only [hσ, c.2, ↓reduceDIte]
    have hsum_p : ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) =
        ∑ b : Fin B, ∑ c : {c : Contest // c ∈ S.overvotableContests σ}, (1 - p_red σ hσ b c) :=
      Finset.sum_congr rfl fun b _ ↦ hp_eq b
    rw [hy_eq, hsum_p]
    exact h3b σ hσ

/-- Exact feasibility equivalence between the full master MIP and the reduced master MIP for fixed
`(β_bin, γ)` (`appx:improvements:reducingdecisions`). -/
theorem exists_masterMIPFeasible_iff_exists_reducedMasterMIPFeasible
    (S : BallotStyle Cand Contest) (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ)
    (β_bin : Fin B → Cand → ℝ) (γ : Cand → Fin (B + 1) → ℝ) :
    (∃ (y : Cand → Cand → ℝ) (p : Equiv.Perm Cand → Fin B → Contest → ℝ),
      S.MasterMIPFeasible SigmaHat B β_bin γ y p) ↔
      ∃ (y_red : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat} → ℝ)
        (p_red : ∀ σ ∈ SigmaHat, Fin B → {c : Contest // c ∈ S.overvotableContests σ} → ℝ),
        S.ReducedMasterMIPFeasible SigmaHat B β_bin γ y_red p_red := by
  constructor
  · rintro ⟨y, p, hmip⟩
    exact ⟨_, _, S.reducedMasterMIPFeasible_of_masterMIPFeasible hmip⟩
  · rintro ⟨y_red, p_red, hred⟩
    exact S.exists_masterMIPFeasible_of_reducedMasterMIPFeasible hred

/-- Exact equivalence between `(RO-Σ̂-B)` and solvability of the reduced master MIP
(`appx:improvements:reducingdecisions`). -/
theorem isFeasibleROSubsetB_iff_exists_reducedMasterMIPFeasible (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand))
    {B : ℕ} {β : Fin B → Finset Cand} :
    S.IsFeasibleROSubsetB SigmaHat B β ↔
      ∃ (γ : Cand → Fin (B + 1) → ℝ)
        (y_red : {uv : Cand × Cand // uv ∈ swappedPairs SigmaHat} → ℝ)
        (p_red : ∀ σ ∈ SigmaHat, Fin B → {c : Contest // c ∈ S.overvotableContests σ} → ℝ),
        S.ReducedMasterMIPFeasible SigmaHat B (binaryOfDeck β) γ y_red p_red := by
  rw [S.isFeasibleROSubsetB_iff_exists_masterMIPFeasible SigmaHat]
  exact exists_congr fun γ ↦
    S.exists_masterMIPFeasible_iff_exists_reducedMasterMIPFeasible SigmaHat B (binaryOfDeck β) γ

end BallotStyle

end ReducedMasterMIP

end Papers.arxiv_2308_02306
