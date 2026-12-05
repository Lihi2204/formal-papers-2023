module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey Shallit, "A Dombi Counterexample with Positive Lower Density", arXiv:2302.02138
(2023-02-04), https://arxiv.org/abs/2302.02138v1. Original paper copyright (c) 2023 Jeffrey
Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2302_02138.Density
public import Papers.arxiv_2302_02138.GeneratingFunction

/-!
# Main Theorem and Positive-Lower-Density Dombi Counterexample

This module completes the inductive positivity proof for `Papers.arxiv_2302_02138.shallitDiff`,
establishes strict monotonicity of `Papers.arxiv_2302_02138.shallitRep3`, refutes
`Papers.arxiv_2302_02138.dombiConjecture 3`, and packages the full positive-lower-density
automatic counterexample from Jeffrey Shallit's paper *"A Dombi Counterexample with Positive Lower
Density"* (`arXiv:2302.02138`, `examp.tex`):

1. **Finite base checks**: positivity `0 < shallitDiff n` on `0 ≤ n < 87` and the linear threshold
   `(n : ℤ) + 35 < 5 * shallitDiff n` on `87 ≤ n < 348`, verified via the computable evaluator
   `Papers.arxiv_2302_02138.shallitDiffNat`.
2. **Inductive linear lower bound**: strong base-4 induction combining the `87 ≤ n < 348` base
   range with `Papers.arxiv_2302_02138.shallitDiff_ge_four_mul_sub_18`
   (`d(n) ≥ 4 * d(⌊n / 4⌋) - 18`) to yield `(n : ℤ) + 35 < 5 * shallitDiff n` and
   `(n : ℝ) / 5 + 7 < (shallitDiff n : ℝ)` for all `n ≥ 87`.
3. **Global positivity, strict monotonicity, and Dombi counterexample**: `0 < shallitDiff n` for
   all `n : ℕ`, `StrictMono shallitRep3`, `StrictMono (shallitSetᶜ.tupleRepCount 3)`,
   `¬ dombiConjecture 3`, and the combined existential theorem witnessing an infinite `2`-automatic
   set `F ⊆ ℕ` with `lowerAsymptoticDensity F = 1 / 9 > 0`, `upperNaturalDensity F = 1 / 3`, and
   `StrictMono (Fᶜ.tupleRepCount 3)`.

## Main declarations

- `Papers.arxiv_2302_02138.shallitDiff_pos_of_lt_87`,
  `Papers.arxiv_2302_02138.five_mul_shallitDiff_gt_of_le_lt`:
  finite base-case bounds on `0 ≤ n < 87` and `87 ≤ n < 348`.
- `Papers.arxiv_2302_02138.five_mul_shallitDiff_gt_of_le`,
  `Papers.arxiv_2302_02138.shallitDiff_gt_div_five_add_seven`:
  inductive linear lower bounds `5 * d(n) > n + 35` and `d(n) > n / 5 + 7` for `n ≥ 87`.
- `Papers.arxiv_2302_02138.shallitDiff_pos`,
  `Papers.arxiv_2302_02138.strictMono_shallitRep3`,
  `Papers.arxiv_2302_02138.strictMono_tupleRepCount_shallitSet_compl`: positivity of `d(n)` for
  all `n : ℕ` and strict monotonicity of `r(3, ℕ \ F, n)`.
- `Papers.arxiv_2302_02138.not_dombiConjecture_three`,
  `Papers.arxiv_2302_02138.exists_dombiCounterexample_pos_lowerDensity`: refutation of Dombi's
  conjecture at `k = 3` by an explicit `2`-automatic set of positive lower asymptotic
  density `1 / 9`.

## Source correspondence

- `examp.tex` (lines 314–326; Section 2, base cases and induction in
  the proof of Theorem 2, using ):
  `Papers.arxiv_2302_02138.shallitDiff_pos_of_lt_87`,
  `Papers.arxiv_2302_02138.five_mul_shallitDiff_gt_of_le_lt`,
  `Papers.arxiv_2302_02138.five_mul_shallitDiff_gt_of_le`,
  `Papers.arxiv_2302_02138.shallitDiff_gt_div_five_add_seven`,
  `Papers.arxiv_2302_02138.shallitDiff_pos`.
- `examp.tex` (lines 149–162, 325–327; Section 2, Theorem 2):
  `Papers.arxiv_2302_02138.strictMono_shallitRep3`,
  `Papers.arxiv_2302_02138.strictMono_tupleRepCount_shallitSet_compl`.
- `examp.tex` (lines 75–97, 125–127, 149–151; Abstract, Section 1,
  and Section 2, Proposition 1 and Theorem 2):
  `Papers.arxiv_2302_02138.not_dombiConjecture_three`,
  `Papers.arxiv_2302_02138.exists_dombiCounterexample_pos_lowerDensity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_02138

/-! ### 1. Finite base checks on `0 ≤ n < 87` and `87 ≤ n < 348` -/

section BaseChecks

private lemma shallitDiffNat_pos_range_87 :
    ∀ k ∈ Finset.range 87, 0 < shallitDiffNat k := by
  decide

/-- For `0 ≤ n < 87`, the first difference `shallitDiff n` is strictly positive. -/
theorem shallitDiff_pos_of_lt_87 {n : ℕ} (hn : n < 87) : 0 < shallitDiff n := by
  rw [← shallitDiffNat_eq_shallitDiff]
  exact shallitDiffNat_pos_range_87 n (Finset.mem_range.mpr hn)

private lemma five_mul_shallitDiffNat_gt_Ico_87_131 :
    ∀ k ∈ Finset.Ico (87 : ℕ) 131, (k : ℤ) + 35 < 5 * shallitDiffNat k := by
  decide

private lemma five_mul_shallitDiffNat_gt_Ico_131_175 :
    ∀ k ∈ Finset.Ico (131 : ℕ) 175, (k : ℤ) + 35 < 5 * shallitDiffNat k := by
  decide

private lemma five_mul_shallitDiffNat_gt_Ico_175_218 :
    ∀ k ∈ Finset.Ico (175 : ℕ) 218, (k : ℤ) + 35 < 5 * shallitDiffNat k := by
  decide

private lemma five_mul_shallitDiffNat_gt_Ico_218_262 :
    ∀ k ∈ Finset.Ico (218 : ℕ) 262, (k : ℤ) + 35 < 5 * shallitDiffNat k := by
  decide

private lemma five_mul_shallitDiffNat_gt_Ico_262_305 :
    ∀ k ∈ Finset.Ico (262 : ℕ) 305, (k : ℤ) + 35 < 5 * shallitDiffNat k := by
  decide

private lemma five_mul_shallitDiffNat_gt_Ico_305_348 :
    ∀ k ∈ Finset.Ico (305 : ℕ) 348, (k : ℤ) + 35 < 5 * shallitDiffNat k := by
  decide

/-- For `87 ≤ n < 348`, the first difference satisfies `(n : ℤ) + 35 < 5 * shallitDiff n`. -/
theorem five_mul_shallitDiff_gt_of_le_lt {n : ℕ} (hn1 : 87 ≤ n) (hn2 : n < 348) :
    (n : ℤ) + 35 < 5 * shallitDiff n := by
  rw [← shallitDiffNat_eq_shallitDiff]
  rcases lt_or_ge n 131 with h1 | h1
  · exact five_mul_shallitDiffNat_gt_Ico_87_131 n (Finset.mem_Ico.mpr ⟨hn1, h1⟩)
  · rcases lt_or_ge n 175 with h2 | h2
    · exact five_mul_shallitDiffNat_gt_Ico_131_175 n (Finset.mem_Ico.mpr ⟨h1, h2⟩)
    · rcases lt_or_ge n 218 with h3 | h3
      · exact five_mul_shallitDiffNat_gt_Ico_175_218 n (Finset.mem_Ico.mpr ⟨h2, h3⟩)
      · rcases lt_or_ge n 262 with h4 | h4
        · exact five_mul_shallitDiffNat_gt_Ico_218_262 n (Finset.mem_Ico.mpr ⟨h3, h4⟩)
        · rcases lt_or_ge n 305 with h5 | h5
          · exact five_mul_shallitDiffNat_gt_Ico_262_305 n (Finset.mem_Ico.mpr ⟨h4, h5⟩)
          · exact five_mul_shallitDiffNat_gt_Ico_305_348 n (Finset.mem_Ico.mpr ⟨h5, hn2⟩)

end BaseChecks

/-! ### 2. Inductive linear lower bound for `n ≥ 87` -/

section InductiveBound

/-- For all `n ≥ 87`, the first difference satisfies `(n : ℤ) + 35 < 5 * shallitDiff n`. -/
theorem five_mul_shallitDiff_gt_of_le {n : ℕ} (hn : 87 ≤ n) :
    (n : ℤ) + 35 < 5 * shallitDiff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 348 with hn348 | hn348
    · exact five_mul_shallitDiff_gt_of_le_lt hn hn348
    · have hih := ih (n / 4) (by omega) (by omega)
      have hrec := shallitDiff_ge_four_mul_sub_18 n
      omega

/-- For all `n ≥ 87`, the real-valued linear lower bound `(n : ℝ) / 5 + 7 < (shallitDiff n : ℝ)`
holds. -/
theorem shallitDiff_gt_div_five_add_seven {n : ℕ} (hn : 87 ≤ n) :
    (n : ℝ) / 5 + 7 < (shallitDiff n : ℝ) := by
  have h : ((n : ℤ) + 35 : ℝ) < ((5 * shallitDiff n : ℤ) : ℝ) := by
    exact_mod_cast five_mul_shallitDiff_gt_of_le hn
  push_cast at h
  linarith

end InductiveBound

/-! ### 3. Global positivity, strict monotonicity, and Dombi counterexample -/

section MainResults

/-- The first difference `shallitDiff n` is strictly positive for every `n : ℕ`. -/
theorem shallitDiff_pos (n : ℕ) : 0 < shallitDiff n := by
  rcases lt_or_ge n 87 with hn87 | hn87
  · exact shallitDiff_pos_of_lt_87 hn87
  · have h := five_mul_shallitDiff_gt_of_le hn87
    omega

/-- The 3-tuple representation count sequence `shallitRep3` (`r(3, ℕ \ F, n)`) is strictly
increasing. -/
theorem strictMono_shallitRep3 : StrictMono shallitRep3 :=
  strictMono_shallitRep3_of_forall_pos shallitDiff_pos

/-- The 3-tuple representation count sequence `(shallitSetᶜ).tupleRepCount 3` of the complement of
`shallitSet` is strictly increasing. -/
theorem strictMono_tupleRepCount_shallitSet_compl :
    StrictMono (shallitSetᶜ.tupleRepCount 3) := by
  have heq : shallitSetᶜ.tupleRepCount 3 = shallitRep3 := by
    rw [← shallitCompl_def]
    ext n
    exact (shallitRep3_def n).symm
  rw [heq]
  exact strictMono_shallitRep3

/-- Dombi's conjecture fails at tuple length `3`: there exists a co-infinite subset of `ℕ` whose
3-tuple additive representation count sequence is strictly increasing. -/
theorem not_dombiConjecture_three : ¬ dombiConjecture 3 := fun h ↦
  (dombiConjecture_iff_not_exists 3).mp h
    ⟨shallitSet, shallitSet_infinite, strictMono_tupleRepCount_shallitSet_compl⟩

/-- Explicit counterexample to Dombi's conjecture at `k = 3` with positive lower asymptotic
density: there exists an infinite `2`-automatic subset `F ⊆ ℕ` with lower asymptotic density
`1 / 9 > 0` and upper natural density `1 / 3` such that `Fᶜ.tupleRepCount 3` is strictly
increasing. -/
theorem exists_dombiCounterexample_pos_lowerDensity :
    ∃ F : Set ℕ,
      F.Infinite ∧
      0 < ProbabilityTheory.lowerAsymptoticDensity F ∧
      ProbabilityTheory.lowerAsymptoticDensity F = 1 / 9 ∧
      Dynamics.upperNaturalDensity F = 1 / 3 ∧
      TauCeti.IsAutomatic 2 (fun n ↦ @decide (n ∈ F) (Classical.propDecidable _)) ∧
      StrictMono (Fᶜ.tupleRepCount 3) := by
  refine ⟨shallitSet, shallitSet_infinite, pos_lowerAsymptoticDensity_shallitSet,
    lowerAsymptoticDensity_shallitSet, upperNaturalDensity_shallitSet, ?_,
    strictMono_tupleRepCount_shallitSet_compl⟩
  have hdec :
      (fun n ↦ @decide (n ∈ shallitSet) (Classical.propDecidable _)) =
        fun n ↦ decide (n ∈ shallitSet) := by
    funext n
    exact decide_eq_decide.mpr Iff.rfl
  rw [hdec]
  exact isAutomatic_shallitSet

end MainResults

end Papers.arxiv_2302_02138
