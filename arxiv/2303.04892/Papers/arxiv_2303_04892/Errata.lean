module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Wilkinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Conjectures
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Source Statement Discrepancies

Formal counterexamples on genuine matrix and subset carriers over `ℝ` (satisfying all standing
hypotheses of Edelman and Urschel, *Some New Results on the Maximum Growth Factor in Gaussian
Elimination*, `arXiv:2303.04892`) witnessing the statement discrepancies documented in
`Papers/arxiv_2303_04892/README.md` (`## Formalization Notes`), proved in Lean with standard
axioms:

1. **Rook pivoting power extrapolation without `2 ≤ k` or `0 ≤ α`**:
   * `erratum_prop_extrap_rp_iii_k_one`: at `k = 1`, `α = 2`, `n = 2`, `1 ^ 2 ≤ g[RP_1(ℝ)]` holds,
     yet `¬ (1 ^ (-2) * 2 ^ 2 ≤ g[RP_2(ℝ)])` since `g[RP_2(ℝ)] ≤ 2 < 4`.
   * `erratum_prop_extrap_rp_iii_neg_alpha`: at `k = 2`, `α = -1`, `n = 1`, `2 ^ (-1) ≤ g[RP_2(ℝ)]`
     holds, yet `¬ (2 ^ 1 * 1 ^ (-1) ≤ g[RP_1(ℝ)])` since `g[RP_1(ℝ)] = 1 < 2`.
2. **Entrywise stability ball without the final-pivot lower bound**:
   * `erratum_lm_cp_eps_ball_fin_two`: for `n = 2`, `A = !![1, 0; 0, 1 / 10] ∈ CP_2(ℝ)` and
     `ε = 1 / 10` satisfy the `k = 1` interior margin inequality `‖A i j‖ ≤ ‖A 0 0‖ - 2 * ε`, yet
     the singular perturbation `B = !![1, 0; 0, 0]` lies in the `ε`-ball around `A` and
     `B ∉ CP_2(ℝ)`.
   * `erratum_lm_cp_eps_ball_fin_one`: for `n = 1`, `A = !![1] ∈ CP_1(ℝ)` and `ε = 1` leave the
     `k < n - 1` margin condition vacuous, yet `B = !![0]` lies in the `1`-ball and `B ∉ CP_1(ℝ)`.
3. **Informal entry-restricted growth bound with `2 * max(S)` instead of `2 * max_{s ∈ S} |s|`**:
   * `erratum_thm_inform_restrict_max_without_abs`: for `n = 1` and `S = {-100, 1}`,
     `Metric.diam S / (2 * sSup S) * g[CP_1(ℝ)] = 101 / 2`, whereas Wilkinson's bound gives
     `g[CP_14(S)] ≤ g[CP_14(ℝ)] < 42 < 101 / 2`.

## Main declarations

* `Papers.arxiv_2303_04892.erratum_prop_extrap_rp_iii_k_one`
* `Papers.arxiv_2303_04892.erratum_prop_extrap_rp_iii_neg_alpha`
* `Papers.arxiv_2303_04892.erratum_lm_cp_eps_ball_fin_two`
* `Papers.arxiv_2303_04892.erratum_lm_cp_eps_ball_fin_one`
* `Papers.arxiv_2303_04892.erratum_thm_inform_restrict_max_without_abs`

## Source correspondence

Corresponds to counterexamples for `main.tex`:
* `\label{prop:extrap_rp}` (iii) (Section `\label{sec:rook}`):
  `erratum_prop_extrap_rp_iii_k_one`, `erratum_prop_extrap_rp_iii_neg_alpha`.
* `\label{lm:cp_eps_ball}` (Section `\label{sec:constrain}`):
  `erratum_lm_cp_eps_ball_fin_two`, `erratum_lm_cp_eps_ball_fin_one`.
* `\label{thm:inform_restrict}` (Section `\label{sec:intro}`):
  `erratum_thm_inform_restrict_max_without_abs`.

## Formalization Notes

See `Papers/arxiv_2303_04892/README.md` (`## Formalization Notes`) for full prose explanations
and repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

section RookExtrapolationErrata

private lemma growthFactorSup_rookPivotedSet_one_eq :
    Matrix.growthFactorSup (Matrix.rookPivotedSet 1 (Set.univ : Set ℝ)) = 1 := by
  have hbdd : BddAbove (Matrix.growthFactor '' Matrix.rookPivotedSet 1 (Set.univ : Set ℝ)) :=
    ⟨(2 : ℝ) ^ (1 - 1), fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
      Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.rookPivotedSet_subset_partialPivotedSet 1 Set.univ hA)⟩
  refine le_antisymm ?_ ?_
  · simpa using Matrix.growthFactorSup_le (by norm_num) fun A hA ↦
      Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.rookPivotedSet_subset_partialPivotedSet 1 Set.univ hA)
  · simpa [Matrix.growthFactor_one (by decide : 0 < 1)] using Matrix.le_growthFactorSup hbdd
      (Matrix.one_mem_rookPivotedSet (n := 1) (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)))

private lemma two_le_growthFactorSup_rookPivotedSet_two :
    (2 : ℝ) ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet 2 (Set.univ : Set ℝ)) := by
  have hbdd : BddAbove (Matrix.growthFactor '' Matrix.rookPivotedSet 2 (Set.univ : Set ℝ)) :=
    ⟨(2 : ℝ) ^ (2 - 1), fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
      Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.rookPivotedSet_subset_partialPivotedSet 2 Set.univ hA)⟩
  have hsub := Matrix.growthFactorSup_mono
    (Matrix.completePivotedSet_subset_rookPivotedSet 2 (Set.univ : Set ℝ)) hbdd
  exact le_trans (le_of_eq Matrix.growthFactorSup_completePivotedSet_two.symm) hsub

/-- Counterexample to `\label{prop:extrap_rp}` (iii) when `k = 1`: `1 ^ (2 : ℝ) ≤ g[RP_1(ℝ)]`
holds, yet `¬ ((1 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (2 : ℝ) ≤ g[RP_2(ℝ)])` because `g[RP_2(ℝ)] ≤ 2 < 4`.
-/
theorem erratum_prop_extrap_rp_iii_k_one :
    ((1 : ℕ) : ℝ) ^ (2 : ℝ) ≤
        Matrix.growthFactorSup (Matrix.rookPivotedSet 1 (Set.univ : Set ℝ)) ∧
      ¬ ((1 : ℕ) : ℝ) ^ (-(2 : ℝ)) * ((2 : ℕ) : ℝ) ^ (2 : ℝ) ≤
        Matrix.growthFactorSup (Matrix.rookPivotedSet 2 (Set.univ : Set ℝ)) := by
  have h1 : ((1 : ℕ) : ℝ) ^ (2 : ℝ) ≤
      Matrix.growthFactorSup (Matrix.rookPivotedSet 1 (Set.univ : Set ℝ)) := by
    rw [growthFactorSup_rookPivotedSet_one_eq]; norm_num
  have h2 : Matrix.growthFactorSup (Matrix.rookPivotedSet 2 (Set.univ : Set ℝ)) ≤ 2 := by
    simpa using Matrix.growthFactorSup_le (by norm_num) fun A hA ↦
      Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.rookPivotedSet_subset_partialPivotedSet 2 Set.univ hA)
  refine ⟨h1, fun hle ↦ ?_⟩
  norm_num at hle
  linarith

/-- Counterexample to `\label{prop:extrap_rp}` (iii) when `α < 0`: `2 ^ (-1 : ℝ) ≤ g[RP_2(ℝ)]`
holds, yet `¬ ((2 : ℝ) ^ (1 : ℝ) * (1 : ℝ) ^ (-1 : ℝ) ≤ g[RP_1(ℝ)])` because `g[RP_1(ℝ)] = 1 < 2`.
-/
theorem erratum_prop_extrap_rp_iii_neg_alpha :
    ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤
        Matrix.growthFactorSup (Matrix.rookPivotedSet 2 (Set.univ : Set ℝ)) ∧
      ¬ ((2 : ℕ) : ℝ) ^ (-(-(1 : ℝ))) * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤
        Matrix.growthFactorSup (Matrix.rookPivotedSet 1 (Set.univ : Set ℝ)) := by
  have h1 : ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤
      Matrix.growthFactorSup (Matrix.rookPivotedSet 2 (Set.univ : Set ℝ)) := by
    refine le_trans ?_ two_le_growthFactorSup_rookPivotedSet_two
    norm_num
  refine ⟨h1, fun hle ↦ ?_⟩
  rw [growthFactorSup_rookPivotedSet_one_eq] at hle
  norm_num at hle

end RookExtrapolationErrata

section PerturbationBallErrata

/-- Counterexample to `\label{lm:cp_eps_ball}` without a final-pivot lower bound at `n = 2`:
`A = !![1, 0; 0, 1 / 10] ∈ CP_2(ℝ)` and `ε = 1 / 10` satisfy the off-pivot margin inequality at
step `k = 1`, yet `B = !![1, 0; 0, 0]` lies within `ε` of `A` entrywise and `B ∉ CP_2(ℝ)`. -/
theorem erratum_lm_cp_eps_ball_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 10]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let ε : ℝ := 1 / 10
    A ∈ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) ∧
      0 < ε ∧
      (∀ (k : Fin (2 - 1)) (i j : Fin 2),
        Fin.castLE (Nat.sub_le 2 1) k ≤ i → Fin.castLE (Nat.sub_le 2 1) k ≤ j →
          (i, j) ≠ (Fin.castLE (Nat.sub_le 2 1) k, Fin.castLE (Nat.sub_le 2 1) k) →
          ‖Matrix.geIter A k.val i j‖ ≤
            ‖Matrix.geIter A k.val (Fin.castLE (Nat.sub_le 2 1) k)
              (Fin.castLE (Nat.sub_le 2 1) k)‖ - 2 * 4 ^ k.val * ε) ∧
      (∀ i j, ‖A i j - B i j‖ ≤ ε) ∧
      B ∉ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) := by
  intro A B ε
  have hA_mem : A ∈ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) := by
    refine ⟨by simp [A, Matrix.det_fin_two], fun _ _ ↦ Set.mem_univ _,
      fun k i j hik hjk ↦ ?_⟩
    fin_cases k
    · fin_cases i <;> fin_cases j <;> simp [A]; norm_num
    · have hi : i = 1 := by fin_cases i <;> [exact absurd hik (by decide); rfl]
      have hj : j = 1 := by fin_cases j <;> [exact absurd hjk (by decide); rfl]
      subst hi hj; exact le_rfl
  have hmargin : ∀ (k : Fin (2 - 1)) (i j : Fin 2),
      Fin.castLE (Nat.sub_le 2 1) k ≤ i → Fin.castLE (Nat.sub_le 2 1) k ≤ j →
        (i, j) ≠ (Fin.castLE (Nat.sub_le 2 1) k, Fin.castLE (Nat.sub_le 2 1) k) →
        ‖Matrix.geIter A k.val i j‖ ≤
          ‖Matrix.geIter A k.val (Fin.castLE (Nat.sub_le 2 1) k)
            (Fin.castLE (Nat.sub_le 2 1) k)‖ - 2 * 4 ^ k.val * ε := by
    intro k i j _ _ hij
    fin_cases k; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [A, ε]; norm_num
    · simp [A, ε]; norm_num
    · simp [A, ε]; norm_num
  have hball : ∀ i j, ‖A i j - B i j‖ ≤ ε := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, B, ε]
  have hB_nmem : B ∉ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) := fun hB ↦ by
    have hdet : B.det = 0 := by simp [B, Matrix.det_fin_two]
    exact hB.1 hdet
  exact ⟨hA_mem, by norm_num [ε], hmargin, hball, hB_nmem⟩

/-- Counterexample to `\label{lm:cp_eps_ball}` without a final-pivot lower bound at `n = 1`:
`A = !![1] ∈ CP_1(ℝ)` and `ε = 1` leave the `k < 0` margin hypothesis vacuous, yet `B = !![0]`
lies in the `1`-ball around `A` and `B ∉ CP_1(ℝ)`. -/
theorem erratum_lm_cp_eps_ball_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    let ε : ℝ := 1
    A ∈ Matrix.completePivotedSet 1 (Set.univ : Set ℝ) ∧
      0 < ε ∧
      (∀ (k : Fin (1 - 1)) (i j : Fin 1),
        Fin.castLE (Nat.sub_le 1 1) k ≤ i → Fin.castLE (Nat.sub_le 1 1) k ≤ j →
          (i, j) ≠ (Fin.castLE (Nat.sub_le 1 1) k, Fin.castLE (Nat.sub_le 1 1) k) →
          ‖Matrix.geIter A k.val i j‖ ≤
            ‖Matrix.geIter A k.val (Fin.castLE (Nat.sub_le 1 1) k)
              (Fin.castLE (Nat.sub_le 1 1) k)‖ - 2 * 4 ^ k.val * ε) ∧
      (∀ i j, ‖A i j - B i j‖ ≤ ε) ∧
      B ∉ Matrix.completePivotedSet 1 (Set.univ : Set ℝ) := by
  intro A B ε
  refine ⟨⟨by simp [A], fun _ _ ↦ Set.mem_univ _, fun k i j _ _ ↦ by
    fin_cases k; fin_cases i; fin_cases j; exact le_rfl⟩, by norm_num [ε],
    fun k ↦ k.elim0, fun i j ↦ by fin_cases i; fin_cases j; simp [A, B, ε], fun hB ↦ ?_⟩
  exact hB.1 (by simp [B])

end PerturbationBallErrata

section InformRestrictErrata

private lemma wilkinsonBound_fourteen_lt : Matrix.wilkinsonBound 14 < 42 := by
  have hprod_le :
      ∏ m ∈ Finset.Icc (2 : ℕ) 14, (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)) ≤ 125 := by
    let ub : ℕ → ℝ := fun m ↦
      if m = 2 then 2
      else if m = 3 then 7 / 4
      else if m = 4 then 8 / 5
      else if m = 5 then 3 / 2
      else if m = 6 then 29 / 20
      else if m = 7 then 7 / 5
      else if m = 8 then 27 / 20
      else 33 / 25
    have hterm : ∀ m ∈ Finset.Icc (2 : ℕ) 14,
        (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)) ≤ ub m := by
      intro m hm
      have hm_le : 2 ≤ m ∧ m ≤ 14 := Finset.mem_Icc.mp hm
      have hsub : ((m : ℕ) : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have rpow_inv_le : ∀ (c : ℝ), 0 ≤ c → (m : ℝ) ≤ c ^ (m - 1) →
          (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)) ≤ c := fun c hc hpow ↦ by
        rw [hsub]
        have := Real.rpow_le_rpow (Nat.cast_nonneg m) hpow
          (by positivity : (0 : ℝ) ≤ 1 / (m - 1 : ℕ))
        rw [← Real.rpow_natCast c (m - 1), ← Real.rpow_mul hc] at this
        have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simpa [hm1_ne] using this
      rcases hm_le with ⟨h2, h14⟩
      interval_cases m <;> dsimp [ub]
      · norm_num
      all_goals exact rpow_inv_le _ (by norm_num) (by norm_num)
    have hprod_bound :
        ∏ m ∈ Finset.Icc (2 : ℕ) 14, (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)) ≤
          ∏ m ∈ Finset.Icc (2 : ℕ) 14, ub m :=
      Finset.prod_le_prod₀ (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) hterm
    have hval : ∏ m ∈ Finset.Icc (2 : ℕ) 14, ub m ≤ 125 := by
      have hset : Finset.Icc (2 : ℕ) 14 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by
        decide
      rw [hset]
      norm_num [ub]
    exact le_trans hprod_bound hval
  rw [Matrix.wilkinsonBound_def]
  have hsq : Real.sqrt 14 * Real.sqrt (∏ m ∈ Finset.Icc (2 : ℕ) 14,
      (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1))) ≤ Real.sqrt 14 * Real.sqrt 125 :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (Real.sqrt_nonneg _)
  have h1750 : Real.sqrt 14 * Real.sqrt 125 < 42 := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  exact lt_of_le_of_lt (by simpa using hsq) h1750

/-- Counterexample to the literal `2 * max(S)` denominator in `\label{thm:inform_restrict}`:
for `n = 1` and `S = {-100, 1}`, `S` is bounded and nontrivial with
`diam S / (2 * sSup S) = 101 / 2`, whereas
`g[CP_14(S)] ≤ g[CP_14(ℝ)] ≤ wilkinsonBound 14 < 42 < 101 / 2`. -/
theorem erratum_thm_inform_restrict_max_without_abs :
    let S : Set ℝ := {-100, 1}
    Bornology.IsBounded S ∧ S.Nontrivial ∧
      Matrix.growthFactorSup (Matrix.completePivotedSet (14 * 1 ^ 2) S) <
        Metric.diam S / (2 * sSup S) *
          Matrix.growthFactorSup (Matrix.completePivotedSet 1 (Set.univ : Set ℝ)) := by
  intro S
  have hfin : S.Finite := by simp [S]
  have hS_bdd : Bornology.IsBounded S := hfin.isBounded
  have hS_nt : S.Nontrivial := ⟨-100, by simp [S], 1, by simp [S], by norm_num⟩
  have hsup : sSup S = 1 := by
    have hbdd : BddAbove S := hS_bdd.bddAbove
    refine le_antisymm (csSup_le ⟨1, by simp [S]⟩ fun x hx ↦ ?_)
      (le_csSup hbdd (by simp [S]))
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  have hdiam : Metric.diam S = 101 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_) ?_
    · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [Real.dist_eq] <;> norm_num
    · have hle := Metric.dist_le_diam_of_mem hS_bdd (show (-100 : ℝ) ∈ S by simp [S])
        (show (1 : ℝ) ∈ S by simp [S])
      simpa [Real.dist_eq] using le_trans (by norm_num : (101 : ℝ) ≤ |-100 - 1|) hle
  have hbdd14 : BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet 14 (Set.univ : Set ℝ)) :=
    ⟨(2 : ℝ) ^ (14 - 1), fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
      Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.completePivotedSet_subset_partialPivotedSet 14 Set.univ hA)⟩
  have hsub : Matrix.growthFactorSup (Matrix.completePivotedSet (14 * 1 ^ 2) S) ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet 14 (Set.univ : Set ℝ)) := by
    rw [show 14 * 1 ^ 2 = 14 by norm_num]
    exact Matrix.growthFactorSup_mono
      (fun _ hA ↦ ⟨hA.1, fun _ _ ↦ Set.mem_univ _, hA.2.2⟩) hbdd14
  have hwilk : Matrix.growthFactorSup (Matrix.completePivotedSet 14 (Set.univ : Set ℝ)) ≤
      Matrix.wilkinsonBound 14 :=
    Matrix.growthFactorSup_completePivotedSet_le_wilkinsonBound (by decide : 0 < 14)
  have hlt : Matrix.growthFactorSup (Matrix.completePivotedSet (14 * 1 ^ 2) S) < 42 :=
    lt_of_le_of_lt (le_trans hsub hwilk) wilkinsonBound_fourteen_lt
  refine ⟨hS_bdd, hS_nt, ?_⟩
  rw [hdiam, hsup, Matrix.growthFactorSup_completePivotedSet_one]
  linarith

end InformRestrictErrata

end Papers.arxiv_2303_04892
