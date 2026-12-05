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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth Factor for Constrained Entries

Formalization of Section 3 and Theorem `\label{thm:inform_restrict}`
of Edelman and Urschel, *Some New Results on the Maximum Growth Factor in Gaussian Elimination*
(`arXiv:2303.04892`), in Lean with standard axioms:

1. **Perturbation ball stability (`cp_eps_ball`)**: an entrywise `ε`-ball around a strictly
   interior completely pivoted matrix over `ℝ` or `ℂ` remains completely pivoted and admits a
   quantitative growth-factor lower bound (with the repaired final-pivot lower bound).
2. **Covering lower bound (`cp_eps_cover`)**: any subset `X` covering `CP_n(K)` up to scaled
   entrywise error `ε * ‖A 0 0‖` meets `CP_n(K)` and satisfies the quantitative lower bound on
   `growthFactorSup (CP_n(K) ∩ X)`. (The constrained-entry universality theorems `restrict_growth`
   and `inform_restrict` are formalized in `Papers/arxiv_2303_04892/Restrict.lean`.)

## Main declarations

* `Papers.arxiv_2303_04892.cp_eps_ball`
* `Papers.arxiv_2303_04892.cp_eps_ball_counterexample`
* `Papers.arxiv_2303_04892.cp_eps_cover`
* `Papers.arxiv_2303_04892.cp_eps_cover_unit_scale`

## Source correspondence

Corresponds to `main.tex`:
* `\label{lm:cp_eps_ball}` (Section `\label{sec:constrain}`): `cp_eps_ball` (with sharpness
  witness `cp_eps_ball_counterexample`).
* `\label{lm:cp_eps_cover}` (Section `\label{sec:constrain}`): `cp_eps_cover` and
  `cp_eps_cover_unit_scale`.

## Formalization Notes

* `\label{lm:cp_eps_ball}` requires the additional lower bound
  `4 ^ (n - 1) * ε < ‖geIter A (n - 1) (n - 1) (n - 1)‖` on the final pivot; see
  `cp_eps_ball_counterexample`, `Papers/arxiv_2303_04892/Errata.lean`, and
  `Papers/arxiv_2303_04892/README.md` (`## Formalization Notes`).
* `\label{thm:inform_restrict}` states `2 * max(S)` in place of `2 * max_{s ∈ S} |s|`
  (`2 * sSup (abs '' S)`); `inform_restrict` uses `2 * sSup (abs '' S)`.
  See `Papers/arxiv_2303_04892/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

/-! ### Section 1: Perturbation Ball Stability (`cp_eps_ball`) -/

section EpsBall

private lemma geIter_sc0_eq {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (k : ℕ) (i j : Fin (m + 1)) :
    Matrix.geIter (Matrix.schurComplement0 A) k i j =
      Matrix.geIter A (k + 1) i.succ j.succ := by
  rw [Matrix.geIter_submatrix_succ]; rfl

private lemma schurComplement0_diff_bound {m : ℕ} {K : Type*} [NormedField K]
    {A B : Matrix (Fin (m + 2)) (Fin (m + 2)) K} {ε : ℝ} (hε : 0 < ε)
    (hA_int : ∀ i j : Fin (m + 2), (i, j) ≠ (0, 0) → ‖A i j‖ ≤ ‖A 0 0‖ - 2 * ε)
    (hAB : ∀ i j : Fin (m + 2), ‖A i j - B i j‖ ≤ ε) :
    B 0 0 ≠ 0 ∧ (∀ i j : Fin (m + 2), ‖B i j‖ ≤ ‖B 0 0‖) ∧
      (∀ i j : Fin (m + 1),
        ‖Matrix.schurComplement0 A i j - Matrix.schurComplement0 B i j‖ ≤ 4 * ε) := by
  have h2ε : 2 * ε ≤ ‖A 0 0‖ := by linarith [hA_int 0 1 (by simp), norm_nonneg (A 0 1)]
  have hA00_pos : 0 < ‖A 0 0‖ := by linarith
  have hA00_ne : A 0 0 ≠ 0 := norm_pos_iff.mp hA00_pos
  have hB00_lb : ‖A 0 0‖ - ε ≤ ‖B 0 0‖ := by
    linarith [norm_sub_norm_le (A 0 0) (B 0 0), hAB 0 0]
  have hB00_pos : 0 < ‖B 0 0‖ := by linarith
  have hB00_ne : B 0 0 ≠ 0 := norm_ne_zero_iff.mp hB00_pos.ne'
  have hB_cp0 : ∀ i j : Fin (m + 2), ‖B i j‖ ≤ ‖B 0 0‖ := fun i j ↦ by
    by_cases hij : (i, j) = (0, 0)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; exact le_rfl
    · have htri : ‖B i j‖ ≤ ‖A i j‖ + ‖A i j - B i j‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le (A i j) (A i j - B i j)
      linarith [hA_int i j hij, hAB i j]
  refine ⟨hB00_ne, hB_cp0, fun i j ↦ ?_⟩
  let θ : Fin (m + 2) → Fin (m + 2) → K := fun r s ↦ B r s - A r s
  have hθ : ∀ r s, ‖θ r s‖ ≤ ε := fun r s ↦ by simpa [θ, norm_sub_rev] using hAB r s
  have hid : Matrix.schurComplement0 B i j - Matrix.schurComplement0 A i j =
      θ i.succ j.succ + θ 0 0 * (A i.succ 0 * A 0 j.succ) / (A 0 0 * B 0 0) -
        θ i.succ 0 * A 0 j.succ / B 0 0 - θ 0 j.succ * B i.succ 0 / B 0 0 := by
    have hB00 : B 0 0 = A 0 0 + θ 0 0 := by simp [θ]
    have hB00' : A 0 0 + θ 0 0 ≠ 0 := hB00 ▸ hB00_ne
    rw [Matrix.schurComplement0_apply, Matrix.schurComplement0_apply]
    simp only [show B i.succ 0 = A i.succ 0 + θ i.succ 0 by simp [θ],
      show B 0 j.succ = A 0 j.succ + θ 0 j.succ by simp [θ],
      show B i.succ j.succ = A i.succ j.succ + θ i.succ j.succ by simp [θ], hB00]
    field_simp [hA00_ne, hB00']; ring
  have hAi0_le : ‖A i.succ 0‖ ≤ ‖A 0 0‖ := by linarith [hA_int i.succ 0 (by simp)]
  have hA0j_le : ‖A 0 j.succ‖ ≤ ‖B 0 0‖ := by linarith [hA_int 0 j.succ (by simp), hB00_lb]
  have ht2 : ‖θ 0 0 * (A i.succ 0 * A 0 j.succ) / (A 0 0 * B 0 0)‖ ≤ ε := by
    rw [norm_div, norm_mul, norm_mul, norm_mul]
    calc _ ≤ ε * (‖A 0 0‖ * ‖B 0 0‖) / (‖A 0 0‖ * ‖B 0 0‖) := by gcongr; exact hθ 0 0
      _ = ε := by field_simp [hA00_pos.ne', hB00_pos.ne']
  have ht3 : ‖θ i.succ 0 * A 0 j.succ / B 0 0‖ ≤ ε := by
    rw [norm_div, norm_mul]
    calc _ ≤ ε * ‖B 0 0‖ / ‖B 0 0‖ := by gcongr; exact hθ _ _
      _ = ε := by field_simp [hB00_pos.ne']
  have ht4 : ‖θ 0 j.succ * B i.succ 0 / B 0 0‖ ≤ ε := by
    rw [norm_div, norm_mul]
    calc _ ≤ ε * ‖B 0 0‖ / ‖B 0 0‖ := by gcongr; exacts [hθ _ _, hB_cp0 i.succ 0]
      _ = ε := by field_simp [hB00_pos.ne']
  rw [norm_sub_rev, hid]
  have h1 := norm_sub_le (θ i.succ j.succ + θ 0 0 * (A i.succ 0 * A 0 j.succ) /
    (A 0 0 * B 0 0) - θ i.succ 0 * A 0 j.succ / B 0 0) (θ 0 j.succ * B i.succ 0 / B 0 0)
  have h2 := norm_sub_le (θ i.succ j.succ + θ 0 0 * (A i.succ 0 * A 0 j.succ) /
    (A 0 0 * B 0 0)) (θ i.succ 0 * A 0 j.succ / B 0 0)
  have h3 := norm_add_le (θ i.succ j.succ)
    (θ 0 0 * (A i.succ 0 * A 0 j.succ) / (A 0 0 * B 0 0))
  linarith [hθ i.succ j.succ]

private lemma cp_eps_ball_ind :
    ∀ {n : ℕ} {K : Type*} [NormedField K] (hn : 0 < n),
      ∀ {A : Matrix (Fin n) (Fin n) K}, A ∈ Matrix.completePivotedSet n (Set.univ : Set K) →
      ∀ {ε : ℝ}, 0 < ε →
      (∀ (k : Fin (n - 1)) (i j : Fin n),
        Fin.castLE (Nat.sub_le n 1) k ≤ i → Fin.castLE (Nat.sub_le n 1) k ≤ j →
        (i, j) ≠ (Fin.castLE (Nat.sub_le n 1) k, Fin.castLE (Nat.sub_le n 1) k) →
        ‖Matrix.geIter A k.val i j‖ ≤ ‖Matrix.geIter A k.val (Fin.castLE (Nat.sub_le n 1) k)
          (Fin.castLE (Nat.sub_le n 1) k)‖ - 2 * (4 : ℝ) ^ k.val * ε) →
      ((4 : ℝ) ^ (n - 1) * ε < ‖Matrix.geIter A (n - 1)
        ⟨n - 1, Nat.sub_lt ‹0 < n› zero_lt_one⟩ ⟨n - 1, Nat.sub_lt ‹0 < n› zero_lt_one⟩‖) →
      ∀ {B : Matrix (Fin n) (Fin n) K}, (∀ i j, ‖A i j - B i j‖ ≤ ε) →
      B ∈ Matrix.completePivotedSet n (Set.univ : Set K) ∧
        ∀ (k i j : Fin n), k ≤ i → k ≤ j →
          ‖Matrix.geIter A k.val i j - Matrix.geIter B k.val i j‖ ≤ (4 : ℝ) ^ k.val * ε
  | 0, _, _, hn, _, _, _, _, _, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _, _, A, _, ε, _, _, hlast, B, hAB => by
      have hlast' : ε < ‖A 0 0‖ := by simpa using hlast
      have hB00_lb : ‖A 0 0‖ - ε ≤ ‖B 0 0‖ := by
        linarith [norm_sub_norm_le (A 0 0) (B 0 0), hAB 0 0]
      refine ⟨⟨by simpa [Matrix.det_unique] using norm_pos_iff.mp (by linarith),
        fun _ _ ↦ Set.mem_univ _, fun k i j _ _ ↦ by
          fin_cases k; fin_cases i; fin_cases j; exact le_rfl⟩,
        fun k i j _ _ ↦ by fin_cases k; fin_cases i; fin_cases j; simpa using hAB 0 0⟩
  | m + 2, K, _, _, A, hA, ε, hε, hint, hlast, B, hAB => by
      have hA_int0 : ∀ i j : Fin (m + 2), (i, j) ≠ (0, 0) → ‖A i j‖ ≤ ‖A 0 0‖ - 2 * ε := by
        intro i j hij
        simpa using hint ⟨0, Nat.zero_lt_succ m⟩ i j (Nat.zero_le _) (Nat.zero_le _)
          (by simpa using hij)
      obtain ⟨hB00_ne, hB_cp0, hSC_diff⟩ := schurComplement0_diff_bound hε hA_int0 hAB
      let A' := Matrix.schurComplement0 A
      let B' := Matrix.schurComplement0 B
      have hint' : ∀ (k : Fin (m + 1 - 1)) (i j : Fin (m + 1)),
          Fin.castLE (Nat.sub_le (m + 1) 1) k ≤ i → Fin.castLE (Nat.sub_le (m + 1) 1) k ≤ j →
          (i, j) ≠ (Fin.castLE (Nat.sub_le (m + 1) 1) k,
            Fin.castLE (Nat.sub_le (m + 1) 1) k) →
          ‖Matrix.geIter A' k.val i j‖ ≤ ‖Matrix.geIter A' k.val (Fin.castLE (Nat.sub_le (m + 1) 1)
            k) (Fin.castLE (Nat.sub_le (m + 1) 1) k)‖ - 2 * (4 : ℝ) ^ k.val * (4 * ε) := by
        intro k i j hik hjk hij
        have h := hint k.succ i.succ j.succ (Fin.succ_le_succ_iff.mpr hik)
          (Fin.succ_le_succ_iff.mpr hjk) fun e ↦ hij (Prod.ext
            (Fin.succ_injective _ (Prod.ext_iff.mp e).1)
            (Fin.succ_injective _ (Prod.ext_iff.mp e).2))
        rw [geIter_sc0_eq, geIter_sc0_eq]
        simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using h
      have hlast' : (4 : ℝ) ^ (m + 1 - 1) * (4 * ε) < ‖Matrix.geIter A' (m + 1 - 1)
          ⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩
          ⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩‖ := by
        simp only [Nat.add_sub_cancel]
        rw [geIter_sc0_eq, mul_left_comm, ← mul_assoc, ← pow_succ']; simpa using hlast
      obtain ⟨hB', hdiff'⟩ := cp_eps_ball_ind (Nat.zero_lt_succ m)
        (Matrix.schurComplement0_mem_completePivotedSet hA) (by linarith) hint' hlast' hSC_diff
      refine ⟨⟨by rw [Matrix.det_eq_mul_det_schurComplement0 hB00_ne]
                  exact mul_ne_zero hB00_ne hB'.1,
        fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk ↦ ?_⟩, fun k i j hik hjk ↦ ?_⟩
      · cases k using Fin.cases with
        | zero => simpa using hB_cp0 i j
        | succ k' =>
            cases i using Fin.cases with | zero => simp at hik | succ i' =>
            cases j using Fin.cases with | zero => simp at hjk | succ j' =>
              simp only [Fin.val_succ]; rw [← geIter_sc0_eq, ← geIter_sc0_eq]
              exact hB'.2.2 k' i' j' (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)
      · cases k using Fin.cases with
        | zero => simpa using hAB i j
        | succ k' =>
            cases i using Fin.cases with | zero => simp at hik | succ i' =>
            cases j using Fin.cases with | zero => simp at hjk | succ j' =>
              have h := hdiff' k' i' j' (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)
              rw [geIter_sc0_eq, geIter_sc0_eq] at h
              simpa [pow_succ', mul_assoc, mul_left_comm, mul_comm] using h

/-- Perturbation ball stability: if `A ∈ CP_n(K)` (`K ∈ {ℝ, ℂ}`,
`0 < n`) satisfies the interior condition `‖geIter A k i j‖ ≤ ‖geIter A k k k‖ - 2 * 4^k * ε` for
`0 ≤ k < n - 1` and `(i, j) ≠ (k, k)`, together with the repaired final-pivot lower bound
`4^(n - 1) * ε < ‖geIter A (n - 1) (n - 1) (n - 1)‖`, then every matrix `B` within entrywise
`ℓ^∞`-distance `ε` of `A` lies in `CP_n(K)`, satisfies `‖geIter A k i j - geIter B k i j‖ ≤
4^k * ε` on active entries, and has `growthFactor B ≥ growthFactor A - ε * (4^(n - 1) +
growthFactor A) / ‖A 0 0‖`. -/
theorem cp_eps_ball {n : ℕ} {K : Type*} [RCLike K] (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ Matrix.completePivotedSet n (Set.univ : Set K))
    {ε : ℝ} (hε : 0 < ε)
    (hint : ∀ (k : Fin (n - 1)) (i j : Fin n),
      Fin.castLE (Nat.sub_le n 1) k ≤ i → Fin.castLE (Nat.sub_le n 1) k ≤ j →
      (i, j) ≠ (Fin.castLE (Nat.sub_le n 1) k, Fin.castLE (Nat.sub_le n 1) k) →
      ‖Matrix.geIter A k.val i j‖ ≤
        ‖Matrix.geIter A k.val (Fin.castLE (Nat.sub_le n 1) k)
          (Fin.castLE (Nat.sub_le n 1) k)‖ - 2 * (4 : ℝ) ^ k.val * ε)
    (hlast : (4 : ℝ) ^ (n - 1) * ε <
      ‖Matrix.geIter A (n - 1) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩‖)
    {B : Matrix (Fin n) (Fin n) K} (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    B ∈ Matrix.completePivotedSet n (Set.univ : Set K) ∧
      (∀ (k i j : Fin n), k ≤ i → k ≤ j →
        ‖Matrix.geIter A k.val i j - Matrix.geIter B k.val i j‖ ≤ (4 : ℝ) ^ k.val * ε) ∧
      Matrix.growthFactor A -
          ε * ((4 : ℝ) ^ (n - 1) + Matrix.growthFactor A) / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ ≤
        Matrix.growthFactor B := by
  obtain ⟨hB, hdiff⟩ := cp_eps_ball_ind hn hA hε hint hlast hAB
  refine ⟨hB, hdiff, ?_⟩
  have hA00_pos : 0 < ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ :=
    norm_pos_iff.mpr (Matrix.hasNonzeroPivots_of_mem_completePivotedSet hA ⟨0, hn⟩)
  have hB00_pos : 0 < ‖B ⟨0, hn⟩ ⟨0, hn⟩‖ :=
    norm_pos_iff.mpr (Matrix.hasNonzeroPivots_of_mem_completePivotedSet hB ⟨0, hn⟩)
  have hB00_le : ‖B ⟨0, hn⟩ ⟨0, hn⟩‖ ≤ ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ε := by
    have htri : ‖B ⟨0, hn⟩ ⟨0, hn⟩‖ ≤
        ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ‖A ⟨0, hn⟩ ⟨0, hn⟩ - B ⟨0, hn⟩ ⟨0, hn⟩‖ := by
      simpa [sub_eq_add_neg] using norm_sub_le (A ⟨0, hn⟩ ⟨0, hn⟩)
        (A ⟨0, hn⟩ ⟨0, hn⟩ - B ⟨0, hn⟩ ⟨0, hn⟩)
    linarith [hAB ⟨0, hn⟩ ⟨0, hn⟩]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : Fin n → ℝ := fun k ↦ ‖Matrix.geIter A k.val k k‖
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
  have hsup_f : (⨆ k : Fin n, f k) = f k₀ :=
    le_antisymm (ciSup_le fun k ↦ hk₀ ▸ Finset.le_sup' f (Finset.mem_univ k))
      (le_ciSup (Set.finite_range f).bddAbove k₀)
  let x := f k₀
  have hgfA : Matrix.growthFactor A = x / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ := by
    rw [Matrix.growthFactor_eq_sup_pivots_div hn hA]; exact congrArg (· / _) hsup_f
  have hx_pos : (4 : ℝ) ^ (n - 1) * ε < x := by
    refine lt_of_lt_of_le hlast ?_; dsimp only [x]; rw [← hsup_f]
    exact le_ciSup (Set.finite_range f).bddAbove ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hdiff_k₀ : ‖Matrix.geIter A k₀.val k₀ k₀ - Matrix.geIter B k₀.val k₀ k₀‖ ≤
      (4 : ℝ) ^ (n - 1) * ε :=
    le_trans (hdiff k₀ k₀ k₀ le_rfl le_rfl)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt k₀.isLt))
        hε.le)
  have hB_k₀ : x - (4 : ℝ) ^ (n - 1) * ε ≤ ‖Matrix.geIter B k₀.val k₀ k₀‖ := by
    linarith [norm_sub_norm_le (Matrix.geIter A k₀.val k₀ k₀) (Matrix.geIter B k₀.val k₀ k₀),
      show f k₀ = ‖Matrix.geIter A k₀.val k₀ k₀‖ from rfl]
  have hgfB : (x - (4 : ℝ) ^ (n - 1) * ε) / (‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ε) ≤
      Matrix.growthFactor B := by
    rw [Matrix.growthFactor_eq_sup_pivots_div hn hB]
    let g : Fin n → ℝ := fun k ↦ ‖Matrix.geIter B k.val k k‖
    exact le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hx_pos.le) hB00_pos hB00_le)
      (div_le_div_of_nonneg_right (le_trans hB_k₀ (le_ciSup (Set.finite_range g).bddAbove k₀))
        hB00_pos.le)
  have halg : Matrix.growthFactor A -
        ε * ((4 : ℝ) ^ (n - 1) + Matrix.growthFactor A) / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ ≤
      (x - (4 : ℝ) ^ (n - 1) * ε) / (‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ε) := by
    rw [hgfA]
    have hnum_nn : 0 ≤ ε * ((4 : ℝ) ^ (n - 1) + x / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖) :=
      mul_nonneg hε.le (add_nonneg (by positivity) (div_nonneg (norm_nonneg _) hA00_pos.le))
    have hid : x / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ -
        ε * ((4 : ℝ) ^ (n - 1) + x / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖) / (‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ε) =
        (x - (4 : ℝ) ^ (n - 1) * ε) / (‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ε) := by
      field_simp [hA00_pos.ne', (by linarith : ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ε ≠ 0)]; ring
    linarith [div_le_div_of_nonneg_left hnum_nn hA00_pos
      (by linarith : ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ ≤ ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ + ε)]
  exact le_trans halg hgfB

/-- Counterexample demonstrating why `lm:cp_eps_ball` requires a lower bound on the final pivot:
`A = !![1, 0; 0, 1 / 4]` satisfies `A ∈ CP_2(ℝ)` and the interior condition at `ε = 1 / 4`, yet
`B = !![1, 0; 0, 0]` lies within entrywise distance `ε` of `A` and is singular (`B ∉ CP_2(ℝ)`). -/
theorem cp_eps_ball_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let ε : ℝ := 1 / 4
    A ∈ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) ∧
      (∀ (k : Fin (2 - 1)) (i j : Fin 2),
        Fin.castLE (Nat.sub_le 2 1) k ≤ i → Fin.castLE (Nat.sub_le 2 1) k ≤ j →
        (i, j) ≠ (Fin.castLE (Nat.sub_le 2 1) k, Fin.castLE (Nat.sub_le 2 1) k) →
        ‖Matrix.geIter A k.val i j‖ ≤ ‖Matrix.geIter A k.val (Fin.castLE (Nat.sub_le 2 1) k)
          (Fin.castLE (Nat.sub_le 2 1) k)‖ - 2 * (4 : ℝ) ^ k.val * ε) ∧
      (∀ i j, ‖A i j - B i j‖ ≤ ε) ∧
      B ∉ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) := by
  intro A B ε
  refine ⟨⟨by simp [A, Matrix.det_fin_two], fun _ _ ↦ Set.mem_univ _,
    fun k i j hik hjk ↦ ?_⟩, fun k i j _ _ hij ↦ ?_, fun i j ↦ ?_, fun hB ↦ ?_⟩
  · fin_cases k
    · fin_cases i <;> fin_cases j <;> simp [A]; norm_num
    · have hi : i = 1 := Fin.le_antisymm (Fin.le_last i) hik
      have hj : j = 1 := Fin.le_antisymm (Fin.le_last j) hjk
      subst hi; subst hj; exact le_rfl
  · fin_cases k; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [A, ε]; norm_num
    · simp [A, ε]; norm_num
    · simp [A, ε]; norm_num
  · fin_cases i <;> fin_cases j <;> simp [A, B, ε]
  · have hdet := hB.1; simp [B, Matrix.det_fin_two] at hdet

end EpsBall

/-! ### Section 2: Covering Lower Bound (`cp_eps_cover`) -/

section EpsCover

private noncomputable def shiftBound :
    ∀ {m : ℕ} {K : Type*} [NormedField K],
      Matrix (Fin (m + 1)) (Fin (m + 1)) K → (Fin m → ℝ) → ℝ
  | 0, _, _, _, _ => 0
  | _ + 1, _, _, A, δ =>
      max (((1 / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖)
        (((-δ 0) * ‖A 0 0‖ + shiftBound (Matrix.schurComplement0 A) (Fin.tail δ)) / (1 + δ 0))

private lemma shiftBound_nonneg {K : Type*} [NormedField K] :
    ∀ {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {δ : Fin m → ℝ},
      (∀ k, -1 < δ k) → (∀ k, δ k ≤ 0) → 0 ≤ shiftBound A δ
  | 0, _, _, _, _ => le_rfl
  | _ + 1, A, δ, hδ_lb, hδ_ub => by
      have h1 : 0 < 1 + δ 0 := by linarith [hδ_lb 0]
      have h3 : 1 ≤ 1 / (1 + δ 0) := (one_le_div h1).mpr (by linarith [hδ_ub 0])
      exact le_max_of_le_left (mul_nonneg (by nlinarith) (norm_nonneg _))

private lemma prod_le_one_of_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hs_nn := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul (h1 a (Finset.mem_insert_self a s))
            (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
              (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))) hs_nn zero_le_one
        _ = 1 := one_mul 1

private lemma shiftBound_le_div_prod {K : Type*} [NormedField K] :
    ∀ {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {δ : Fin m → ℝ},
      (∀ k, -1 < δ k) → (∀ k, δ k ≤ 0) →
      ∀ {M S P : ℝ}, 0 ≤ M → 0 ≤ S → 0 < P → P ≤ 1 →
        (∀ k : Fin m, ((1 / (1 + δ k)) ^ 2 - 1) *
          ‖Matrix.geIter A k.val k.castSucc k.castSucc‖ ≤ M) →
        (∑ r : Fin m, if r.val + 1 < m then
          (-δ r) * ‖Matrix.geIter A r.val r.castSucc r.castSucc‖ else 0) ≤ S →
        P ≤ (∏ p : Fin m, if p.val + 1 < m then 1 + δ p else 1) →
        shiftBound A δ ≤ (M + S) / P
  | 0, _, _, _, _, M, S, P, hM, hS, hP, _, _, _, _ => by
      simp only [shiftBound]; exact div_nonneg (add_nonneg hM hS) hP.le
  | 1, A, δ, hδ_lb, hδ_ub, M, S, P, hM, hS, hP, hP_le1, hMk, _, _ => by
      have h1 : 0 < 1 + δ 0 := by linarith [hδ_lb 0]
      have hid : (1 / (1 + δ 0)) ^ 2 - 1 - (-δ 0) / (1 + δ 0) = (-δ 0) / (1 + δ 0) ^ 2 := by
        field_simp [h1.ne']; ring
      have hnn : 0 ≤ (-δ 0) / (1 + δ 0) ^ 2 := div_nonneg (by linarith [hδ_ub 0]) (sq_nonneg _)
      have h0le : (-δ 0) * ‖A 0 0‖ / (1 + δ 0) ≤ ((1 / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖ := by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hbound : ((1 / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖ ≤ (M + S) / P :=
        le_trans (by simpa using hMk 0) (le_trans (le_add_of_nonneg_right hS)
          (le_div_self (add_nonneg hM hS) hP hP_le1))
      simp only [shiftBound, add_zero]
      exact max_le hbound (le_trans h0le hbound)
  | m + 2, A, δ, hδ_lb, hδ_ub, M, S, P, hM, hS, hP, hP_le1, hMk, hS_sum, hP_prod => by
      let A' := Matrix.schurComplement0 A
      let δ' := Fin.tail δ
      let S' : ℝ := ∑ r' : Fin (m + 1), if r'.val + 1 < m + 1 then
        (-δ' r') * ‖Matrix.geIter A' r'.val r'.castSucc r'.castSucc‖ else 0
      let P' : ℝ := ∏ p' : Fin (m + 1), if p'.val + 1 < m + 1 then 1 + δ' p' else 1
      have hS'_nn : 0 ≤ S' := Finset.sum_nonneg fun r' _ ↦ by
        simp only [δ', Fin.tail]
        split_ifs <;> [exact mul_nonneg (by linarith [hδ_ub r'.succ]) (norm_nonneg _); exact le_rfl]
      have hP'_pos : 0 < P' := Finset.prod_pos fun p' _ ↦ by
        simp only [δ', Fin.tail]; split_ifs <;> [linarith [hδ_lb p'.succ]; exact zero_lt_one]
      have hP'_le1 : P' ≤ 1 := prod_le_one_of_Icc Finset.univ _
        (fun p' _ ↦ by simp only [δ', Fin.tail]; split_ifs <;> [linarith [hδ_lb p'.succ];
          exact zero_le_one])
        (fun p' _ ↦ by simp only [δ', Fin.tail]; split_ifs <;> [linarith [hδ_ub p'.succ];
          exact le_rfl])
      have hMk' : ∀ k' : Fin (m + 1), ((1 / (1 + δ' k')) ^ 2 - 1) *
          ‖Matrix.geIter A' k'.val k'.castSucc k'.castSucc‖ ≤ M := fun k' ↦ by
        rw [geIter_sc0_eq]; exact hMk k'.succ
      have ih := shiftBound_le_div_prod A' (fun k ↦ hδ_lb k.succ) (fun k ↦ hδ_ub k.succ)
        hM hS'_nn hP'_pos hP'_le1 hMk' le_rfl le_rfl
      have h1δ0 : 0 < 1 + δ 0 := by linarith [hδ_lb 0]
      have hS_split : (-δ 0) * ‖A 0 0‖ + S' ≤ S := by
        refine le_trans ?_ hS_sum
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_succ_succ, ↓reduceIte,
          Matrix.geIter_zero, Fin.castSucc_zero, Fin.val_succ, Nat.add_lt_add_iff_right]
        dsimp only [S']
        refine add_le_add_right (le_of_eq (Finset.sum_congr rfl fun r' _ ↦ ?_)) _
        simp only [δ', Fin.tail, Nat.add_lt_add_iff_right, Fin.castSucc_succ]; rw [geIter_sc0_eq]
      have hP_split : P ≤ (1 + δ 0) * P' := by
        refine le_trans hP_prod ?_
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_succ_succ, ↓reduceIte,
          Fin.val_succ, Nat.add_lt_add_iff_right]
        dsimp only [P']
        exact le_of_eq (congrArg ((1 + δ 0) * ·) (Finset.prod_congr rfl fun p' _ ↦ by
          simp only [δ', Fin.tail, Nat.add_lt_add_iff_right]))
      refine max_le (le_trans (by simpa using hMk 0) (le_trans (le_add_of_nonneg_right hS)
        (le_div_self (add_nonneg hM hS) hP hP_le1))) ?_
      have hY0 : (-δ 0) * ‖A 0 0‖ ≤ ((-δ 0) * ‖A 0 0‖) / P' :=
        le_div_self (mul_nonneg (by linarith [hδ_ub 0]) (norm_nonneg _)) hP'_pos hP'_le1
      change shiftBound A' δ' ≤ (M + S') / P' at ih
      calc ((-δ 0) * ‖A 0 0‖ + shiftBound A' δ') / (1 + δ 0)
          ≤ ((-δ 0) * ‖A 0 0‖ + (M + S') / P') / (1 + δ 0) :=
            div_le_div_of_nonneg_right (add_le_add_right ih _) h1δ0.le
        _ ≤ (((-δ 0) * ‖A 0 0‖) / P' + (M + S') / P') / (1 + δ 0) :=
            div_le_div_of_nonneg_right (add_le_add_left hY0 _) h1δ0.le
        _ = (M + ((-δ 0) * ‖A 0 0‖ + S')) / ((1 + δ 0) * P') := by
            field_simp [hP'_pos.ne', h1δ0.ne']; ring
        _ ≤ (M + S) / P :=
            div_le_div₀ (add_nonneg hM hS) (add_le_add_right hS_split M) hP hP_split

private lemma geLift_diff_eq0 {n : ℕ} {K : Type*} [Field K]
    {p : K} (hp : p ≠ 0) {s : K} (hs : s ≠ 0) (c r : Fin n → K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (B' A' : Matrix (Fin n) (Fin n) K)
    (hM : M = Matrix.geLift p c r A') (i j : Fin n) :
    Matrix.geLift (s ^ 2 * p) (fun a ↦ s * c a) (fun b ↦ s * r b) B' i.succ j.succ -
      M i.succ j.succ = B' i j - A' i j := by
  rw [hM]; simp only [Matrix.geLift_apply_succ_succ]
  have hterm : (s * c i) * (s * r j) / (s ^ 2 * p) = c i * r j / p := by field_simp [hp, hs]
  rw [hterm]; ring

private lemma cp_eps_stable_pivots_step {K : Type*} [RCLike K] {m : ℕ}
    {δ : Fin (m + 1) → ℝ} (hδ_lb : ∀ k, -1 < δ k) (hδ_ub : ∀ k, δ k ≤ 0)
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) K}
    (hA : A ∈ Matrix.completePivotedSet (m + 2) (Set.univ : Set K))
    (ih : ∃ B' ∈ Matrix.thresholdCompletePivotedSet (n := m + 1) (Set.univ : Set K) (Fin.tail δ),
      (∀ k : Fin (m + 1),
        ‖Matrix.geIter (Matrix.schurComplement0 A) k.val k k‖ ≤ ‖Matrix.geIter B' k.val k k‖) ∧
      ∀ i j : Fin (m + 1), ‖B' i j - Matrix.schurComplement0 A i j‖ ≤
        shiftBound (Matrix.schurComplement0 A) (Fin.tail δ)) :
    ∃ B ∈ Matrix.thresholdCompletePivotedSet (n := m + 2) (Set.univ : Set K) δ,
      (∀ k : Fin (m + 2), ‖Matrix.geIter A k.val k k‖ ≤ ‖Matrix.geIter B k.val k k‖) ∧
      ∀ i j : Fin (m + 2), ‖B i j - A i j‖ ≤ shiftBound A δ := by
  have hA00 : A 0 0 ≠ 0 := by simpa using Matrix.hasNonzeroPivots_of_mem_completePivotedSet hA 0
  have hA00_pos : 0 < ‖A 0 0‖ := norm_pos_iff.mpr hA00
  let A' := Matrix.schurComplement0 A
  obtain ⟨B', hB', hB'_piv, hB'_err⟩ := ih
  let D₀ : ℝ := shiftBound A δ; let γ₀ : ℝ := D₀ / ‖A 0 0‖
  have hD₀_nn : 0 ≤ D₀ := shiftBound_nonneg A hδ_lb hδ_ub
  let s : ℝ := Real.sqrt (1 + γ₀)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr
    (by linarith [div_nonneg hD₀_nn hA00_pos.le]))
  have hs_sq : s ^ 2 = 1 + γ₀ := Real.sq_sqrt (by linarith [div_nonneg hD₀_nn hA00_pos.le])
  let sK : K := (s : K)
  have hsK_norm : ‖sK‖ = s := by rw [RCLike.norm_ofReal, abs_of_pos hs_pos]
  have hsK_ne : sK ≠ 0 := norm_ne_zero_iff.mp (hsK_norm ▸ hs_pos.ne')
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
    Matrix.geLift (sK ^ 2 * A 0 0) (fun i ↦ sK * A i.succ 0) (fun j ↦ sK * A 0 j.succ) B'
  have hD₀_ge_sq : ((1 / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖ ≤ D₀ := le_max_left _ _
  have hD₀_ge_rec : ((-δ 0) * ‖A 0 0‖ + shiftBound A' (Fin.tail δ)) / (1 + δ 0) ≤ D₀ :=
    le_max_right _ _
  have h1δ0_pos : 0 < 1 + δ 0 := by linarith [hδ_lb 0]
  have hγ₀_ge_col : 1 / s ≤ 1 + δ 0 := by
    have h_le : 1 / (1 + δ 0) ≤ s := by
      refine le_of_sq_le_sq ?_ hs_pos.le; rw [hs_sq]
      linarith [(le_div_iff₀ hA00_pos).mpr hD₀_ge_sq]
    rw [div_le_iff₀ hs_pos]; rw [div_le_iff₀ h1δ0_pos] at h_le; linarith
  have hB_diff_succ : ∀ i j : Fin (m + 1), B i.succ j.succ - A i.succ j.succ = B' i j - A' i j :=
    fun i j ↦ geLift_diff_eq0 hA00 hsK_ne (fun a ↦ A a.succ 0) (fun b ↦ A 0 b.succ)
      A B' A' (Matrix.geLift_schurComplement0 A).symm i j
  have hA_off : ∀ i j : Fin (m + 2), ‖A i j‖ ≤ ‖A 0 0‖ := fun i j ↦ by
    simpa using hA.2.2 0 i j (Nat.zero_le _) (Nat.zero_le _)
  have hB00 : ‖B 0 0‖ = (1 + γ₀) * ‖A 0 0‖ := by simp [B, norm_mul, norm_pow, hsK_norm, hs_sq]
  have hrowcol_mem : ∀ x : K, ‖x‖ ≤ ‖A 0 0‖ → ‖sK * x‖ ≤ (1 + δ 0) * ‖B 0 0‖ := fun x hx ↦ by
    rw [norm_mul, hsK_norm, hB00, ← hs_sq]
    calc s * ‖x‖ ≤ s * ‖A 0 0‖ := mul_le_mul_of_nonneg_left hx hs_pos.le
      _ = (1 / s) * (s ^ 2 * ‖A 0 0‖) := by field_simp [hs_pos.ne']
      _ ≤ (1 + δ 0) * (s ^ 2 * ‖A 0 0‖) := mul_le_mul_of_nonneg_right hγ₀_ge_col (by positivity)
  have hrowcol_err : ∀ x : K, ‖x‖ ≤ ‖A 0 0‖ → ‖sK * x - x‖ ≤ D₀ := fun x hx ↦ by
    have hdiff : sK * x - x = ((s - 1 : ℝ) : K) * x := by simp only [sK]; push_cast; ring
    have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [div_nonneg hD₀_nn hA00_pos.le])
    have hmul : s - 1 ≤ γ₀ := by nlinarith [hs_sq]
    rw [hdiff, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
    calc (s - 1) * ‖x‖ ≤ (s - 1) * ‖A 0 0‖ := mul_le_mul_of_nonneg_left hx (by linarith)
      _ ≤ γ₀ * ‖A 0 0‖ := mul_le_mul_of_nonneg_right hmul hA00_pos.le
      _ = D₀ := by simp only [γ₀]; rw [div_mul_cancel₀ _ hA00_pos.ne']
  have hB_det : B.det ≠ 0 := by
    rw [Matrix.det_geLift (mul_ne_zero (pow_ne_zero 2 hsK_ne) hA00)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsK_ne) hA00) hB'.1
  have hD0_mul : ‖A 0 0‖ + shiftBound A' (Fin.tail δ) ≤ (1 + δ 0) * (‖A 0 0‖ + D₀) := by
    have hmul := mul_le_mul_of_nonneg_left hD₀_ge_rec h1δ0_pos.le
    rw [mul_div_cancel₀ _ h1δ0_pos.ne'] at hmul; linarith
  have hrec : shiftBound A' (Fin.tail δ) ≤ D₀ := by
    have hnn : 0 ≤ (-δ 0) * ‖A 0 0‖ := mul_nonneg (by linarith [hδ_ub 0]) hA00_pos.le
    have h1 : shiftBound A' (Fin.tail δ) ≤ (1 + δ 0) * D₀ := by
      have hmul := mul_le_mul_of_nonneg_left hD₀_ge_rec h1δ0_pos.le
      rw [mul_div_cancel₀ _ h1δ0_pos.ne'] at hmul; linarith
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right (by linarith [hδ_ub 0]) hD₀_nn)
      (one_mul D₀).le)
  refine ⟨B, ⟨hB_det, fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk hij ↦ ?_⟩, fun k ↦ ?_,
    fun i j ↦ ?_⟩
  · cases k using Fin.cases with
    | zero =>
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j' => simpa [B] using hrowcol_mem (A 0 j'.succ) (hA_off 0 j'.succ)
        | succ i' =>
            cases j using Fin.cases with
            | zero => simpa [B] using hrowcol_mem (A i'.succ 0) (hA_off i'.succ 0)
            | succ j' =>
                have htri : ‖B i'.succ j'.succ‖ ≤ ‖A i'.succ j'.succ‖ + ‖B' i' j' - A' i' j'‖ := by
                  rw [← hB_diff_succ i' j']
                  simpa [sub_eq_add_neg] using norm_add_le (A i'.succ j'.succ)
                    (B i'.succ j'.succ - A i'.succ j'.succ)
                have hB00_eq : (1 + δ 0) * ‖B 0 0‖ = (1 + δ 0) * (‖A 0 0‖ + D₀) := by
                  rw [hB00, show (1 + γ₀) * ‖A 0 0‖ = ‖A 0 0‖ + D₀ by
                    simp only [γ₀]; field_simp [hA00_pos.ne']]
                simp only [Fin.val_zero, Matrix.geIter_zero, Fin.castLE_zero] at htri ⊢
                rw [hB00_eq]
                exact le_trans htri (le_trans (add_le_add (hA_off i'.succ j'.succ) (hB'_err i' j'))
                  hD0_mul)
    | succ k' =>
        cases i using Fin.cases with | zero => simp at hik | succ i' =>
        cases j using Fin.cases with | zero => simp at hjk | succ j' =>
          change ‖(Matrix.geIter B (k'.val + 1)).submatrix Fin.succ Fin.succ i' j'‖ ≤
            (1 + δ k'.succ) * ‖(Matrix.geIter B (k'.val + 1)).submatrix Fin.succ Fin.succ
              (Fin.castLE (Nat.sub_le (m + 1) 1) k') (Fin.castLE (Nat.sub_le (m + 1) 1) k')‖
          rw [Matrix.geIter_geLift_succ_submatrix]
          exact hB'.2.2 k' i' j' (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)
            fun h ↦ hij (Prod.ext (congrArg Fin.succ (Prod.ext_iff.mp h).1)
              (congrArg Fin.succ (Prod.ext_iff.mp h).2))
  · cases k using Fin.cases with
    | zero =>
        simp only [Fin.val_zero, Matrix.geIter_zero]
        rw [hB00]; exact le_mul_of_one_le_left hA00_pos.le
          (by linarith [div_nonneg hD₀_nn hA00_pos.le])
    | succ k' =>
        change ‖(Matrix.geIter A (k'.val + 1)).submatrix Fin.succ Fin.succ k' k'‖ ≤
          ‖(Matrix.geIter B (k'.val + 1)).submatrix Fin.succ Fin.succ k' k'‖
        rw [← Matrix.geIter_submatrix_succ, Matrix.geIter_geLift_succ_submatrix]
        exact hB'_piv k'
  · cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero =>
            have hdiff : B 0 0 - A 0 0 = ((γ₀ : ℝ) : K) * A 0 0 := by
              simp only [B, Matrix.geLift_apply_zero_zero, sK]
              rw [show ((s : ℝ) : K) ^ 2 = ((1 + γ₀ : ℝ) : K) by exact_mod_cast hs_sq]
              push_cast; ring
            rw [hdiff, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg hD₀_nn hA00_pos.le)]
            change γ₀ * ‖A 0 0‖ ≤ D₀; simp only [γ₀]; rw [div_mul_cancel₀ _ hA00_pos.ne']
        | succ j' => simpa [B] using hrowcol_err (A 0 j'.succ) (hA_off 0 j'.succ)
    | succ i' =>
        cases j using Fin.cases with
        | zero => simpa [B] using hrowcol_err (A i'.succ 0) (hA_off i'.succ 0)
        | succ j' => rw [hB_diff_succ i' j']; exact le_trans (hB'_err i' j') hrec

private lemma cp_eps_stable_pivots {K : Type*} [RCLike K] :
    ∀ {m : ℕ} {δ : Fin m → ℝ},
      (∀ k, -1 < δ k) → (∀ k, δ k ≤ 0) →
      ∀ {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K},
        A ∈ Matrix.completePivotedSet (m + 1) (Set.univ : Set K) →
        ∃ C ∈ Matrix.thresholdCompletePivotedSet (n := m + 1) (Set.univ : Set K) δ,
          (∀ k : Fin (m + 1), ‖Matrix.geIter A k.val k k‖ ≤ ‖Matrix.geIter C k.val k k‖) ∧
          ∀ i j : Fin (m + 1), ‖C i j - A i j‖ ≤ shiftBound A δ
  | 0, _, _, _, A, hA =>
      ⟨A, ⟨hA.1, hA.2.1, fun k ↦ k.elim0⟩, fun _ ↦ le_rfl, fun i j ↦ by
        fin_cases i; fin_cases j; simp [shiftBound]⟩
  | m + 1, δ, hδ_lb, hδ_ub, A, hA =>
      cp_eps_stable_pivots_step (m := m) hδ_lb hδ_ub hA
        (cp_eps_stable_pivots (m := m) (fun k ↦ hδ_lb k.succ) (fun k ↦ hδ_ub k.succ)
          (Matrix.schurComplement0_mem_completePivotedSet hA))

private lemma geom_sum_four_id (k : ℕ) :
    3 * ∑ j ∈ Finset.range k, (4 : ℝ) ^ j + 1 = (4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; linarith [pow_succ' (4 : ℝ) k]

private lemma geIter_diagonal {n : ℕ} {K : Type*} [Field K] (v : Fin n → K) :
    ∀ k : ℕ, Matrix.geIter (Matrix.diagonal v) k = Matrix.diagonal v
  | 0 => rfl
  | k + 1 => by
      rw [Matrix.geIter_succ, geIter_diagonal v k]
      ext i j; rw [Matrix.geStep_apply]; split_ifs with hk hlt
      · have h1 : i ≠ ⟨k, hk⟩ := fun h ↦ by subst h; simp at hlt
        simp [Matrix.diagonal_apply_ne _ h1]
      all_goals rfl

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have ih' := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - f i) :=
        Finset.prod_nonneg fun i hi ↦ by linarith [h1 i (Finset.mem_insert_of_mem hi)]
      have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 - f a)
      have hnn : 0 ≤ f a * ∑ i ∈ s, f i :=
        mul_nonneg ha0 (Finset.sum_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      linarith

private lemma two_mul_four_pow_mul_eps_lt_one {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1))) :
    2 * (4 : ℝ) ^ (n - 1) * ε < 1 := by
  have h4 : (2 : ℝ) * (4 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (2 * n - 1) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, ← pow_succ]
    congr 1; omega
  have hz : (2 : ℝ) ^ (-(2 * (n : ℤ) - 1)) = ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
    rw [show (-(2 * (n : ℤ) - 1) : ℤ) = -((2 * n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [h4]; rw [hz] at hε1
  simpa [mul_comm] using mul_lt_mul_of_pos_right hε1
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1))

private lemma cp_eps_cover_nonempty {n : ℕ} {K : Type*} [RCLike K] (hn : 1 < n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1)))
    {X : Set (Matrix (Fin n) (Fin n) K)}
    (hX : ∀ A ∈ Matrix.completePivotedSet n (Set.univ : Set K), ∃ α : K, ∃ B ∈ X,
      ∀ i j, ‖A i j - α * B i j‖ ≤ ε * ‖A ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩‖) :
    (Matrix.completePivotedSet n (Set.univ : Set K) ∩ X).Nonempty := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  have hpow_lt : 2 * (4 : ℝ) ^ (n - 1) * ε < 1 := two_mul_four_pow_mul_eps_lt_one hn0 hε1
  let d : Fin n → ℝ := fun k ↦ 1 - 2 * (∑ j ∈ Finset.range k.val, (4 : ℝ) ^ j) * ε
  have hd_bd : ∀ k : Fin n, 2 / 3 < d k ∧ d k ≤ 1 := fun k ↦ by
    have h4k : (4 : ℝ) ^ k.val ≤ (4 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt k.isLt)
    have hsum_le : ∑ j ∈ Finset.range k.val, (4 : ℝ) ^ j ≤ ((4 : ℝ) ^ (n - 1) - 1) / 3 := by
      linarith [geom_sum_four_id k.val]
    have hsum : 2 * (∑ j ∈ Finset.range k.val, (4 : ℝ) ^ j) * ε < 1 / 3 := by nlinarith
    have hsum_nn : 0 ≤ 2 * (∑ j ∈ Finset.range k.val, (4 : ℝ) ^ j) * ε :=
      mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ by positivity)) hε0.le
    exact ⟨by dsimp only [d]; linarith, by dsimp only [d]; linarith⟩
  have hd_anti : ∀ {i j : Fin n}, i ≤ j → d j ≤ d i := fun {i j} hij ↦ by
    dsimp only [d]
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      fun (r : ℕ) _ _ ↦ pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) r
    nlinarith
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun k ↦ (d k : K)
  have hD_norm : ∀ k : Fin n, ‖(d k : K)‖ = d k := fun k ↦ by
    rw [RCLike.norm_ofReal, abs_of_pos (lt_trans (by norm_num) (hd_bd k).1)]
  have hD00 : D ⟨0, hn0⟩ ⟨0, hn0⟩ = 1 := by simp [D, Matrix.diagonal_apply_eq, d]
  have hD_mem : D ∈ Matrix.completePivotedSet n (Set.univ : Set K) := by
    refine ⟨?_, fun _ _ ↦ Set.mem_univ _, fun k i j hik _ ↦ ?_⟩
    · rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
      intro k _; exact_mod_cast (lt_trans (by norm_num) (hd_bd k).1).ne'
    · rw [geIter_diagonal]
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hD_norm, hD_norm]
        exact hd_anti hik
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_eq, norm_zero, hD_norm]
        exact (lt_trans (by norm_num) (hd_bd k).1).le
  have hD_int : ∀ (k : Fin (n - 1)) (i j : Fin n),
      Fin.castLE (Nat.sub_le n 1) k ≤ i → Fin.castLE (Nat.sub_le n 1) k ≤ j →
      (i, j) ≠ (Fin.castLE (Nat.sub_le n 1) k, Fin.castLE (Nat.sub_le n 1) k) →
      ‖Matrix.geIter D k.val i j‖ ≤
        ‖Matrix.geIter D k.val (Fin.castLE (Nat.sub_le n 1) k)
          (Fin.castLE (Nat.sub_le n 1) k)‖ - 2 * (4 : ℝ) ^ k.val * ε := by
    intro k i j hik _ hij
    rw [geIter_diagonal]
    let k' : Fin n := Fin.castLE (Nat.sub_le n 1) k
    let k1 : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    have hstep : d k' - 2 * (4 : ℝ) ^ k.val * ε = d k1 := by
      dsimp only [d, k', k1]; rw [Finset.sum_range_succ]; simp only [Fin.val_castLE]; ring
    by_cases h_eq : i = j
    · subst h_eq
      have hk1_le : k1 ≤ i := by
        have hlt : k' < i := lt_of_le_of_ne hik fun e ↦ hij (Prod.ext e.symm e.symm)
        change k1.val ≤ i.val
        exact Nat.succ_le_of_lt (by simpa [k', Fin.lt_def] using hlt : k.val < i.val)
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hD_norm, hD_norm, hstep]
      exact hd_anti hk1_le
    · rw [Matrix.diagonal_apply_ne _ h_eq, Matrix.diagonal_apply_eq, norm_zero, hD_norm, hstep]
      exact (lt_trans (by norm_num) (hd_bd k1).1).le
  have hD_last : (4 : ℝ) ^ (n - 1) * ε <
      ‖Matrix.geIter D (n - 1) ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩
        ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩‖ := by
    rw [geIter_diagonal, Matrix.diagonal_apply_eq, hD_norm]
    have h4lt : (4 : ℝ) ^ (n - 1) * ε < 1 / 2 := by linarith
    linarith [(hd_bd ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩).1]
  obtain ⟨α, B, hBX, hDB⟩ := hX D hD_mem
  obtain ⟨hαB_mem, _⟩ := cp_eps_ball hn0 hD_mem hε0 hD_int hD_last
    (fun i j ↦ by simpa [hD00] using hDB i j)
  have hα_ne : α ≠ 0 := by
    intro h0; subst h0
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hdet := hαB_mem.1
    have h0 : (fun (i j : Fin n) ↦ (0 : K) * B i j) = (0 : Matrix (Fin n) (Fin n) K) := by
      ext i j; simp
    rw [h0, Matrix.det_zero] at hdet; exact hdet rfl
  refine ⟨B, ?_, hBX⟩
  have hEq : α⁻¹ • (fun i j ↦ α * B i j) = B := by ext i j; simp [hα_ne]
  rw [← hEq]
  exact Matrix.smul_mem_completePivotedSet (inv_ne_zero hα_ne) (fun _ _ ↦ Set.mem_univ _) hαB_mem

private lemma nine_div_four_le_growthFactorSup_three {K : Type*} [RCLike K] :
    (9 / 4 : ℝ) ≤ Matrix.growthFactorSup (Matrix.completePivotedSet 3 (Set.univ : Set K)) := by
  let f : ℝ →+* K := algebraMap ℝ K
  have hf : ∀ x : ℝ, ‖f x‖ = ‖x‖ := fun x ↦ by
    change ‖((x : ℝ) : K)‖ = |x|; rw [RCLike.norm_ofReal]
  let D : Matrix (Fin 3) (Fin 3) K := Matrix.dayPetersonMatrix.map f
  have hD_mem : D ∈ Matrix.completePivotedSet 3 (Set.univ : Set K) := by
    have h1 := (Matrix.map_mem_completePivotedSet_iff f hf Set.univ Matrix.dayPetersonMatrix).mpr
      Matrix.dayPetersonMatrix_mem_completePivotedSet
    simpa using Matrix.completePivotedSet_subset_of_subset (Set.subset_univ _) h1
  have hD_gf : Matrix.growthFactor D = 9 / 4 := by
    rw [Matrix.growthFactor_map_of_norm_eq f hf, Matrix.growthFactor_dayPetersonMatrix]
  have hbdd : BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet 3 (Set.univ : Set K)) :=
    ⟨8, fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸ le_trans
      (Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
        (Matrix.completePivotedSet_subset_partialPivotedSet 3 Set.univ hA)) (by norm_num)⟩
  exact hD_gf ▸ Matrix.le_growthFactorSup hbdd hD_mem

private lemma qPochhammer_two_mul_eps_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1))) :
    TauCeti.qPochhammer (2 * ε) 4 n ≤ 1 - 2 * (4 : ℝ) ^ (n - 1) * ε := by
  rw [TauCeti.qPochhammer_def]
  have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (Nat.sub_lt hn zero_lt_one)
  have h24 : 2 * (4 : ℝ) ^ (n - 1) * ε < 1 := two_mul_four_pow_mul_eps_lt_one hn hε1
  have hfac_bd : ∀ j ∈ Finset.range n,
      0 ≤ 1 - 2 * ε * (4 : ℝ) ^ j ∧ 1 - 2 * ε * (4 : ℝ) ^ j ≤ 1 := fun j hj ↦ by
    have h4j : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt (Finset.mem_range.mp hj))
    have hprod_le : 2 * ε * (4 : ℝ) ^ j ≤ 2 * (4 : ℝ) ^ (n - 1) * ε := by
      have := mul_le_mul_of_nonneg_left h4j (by positivity : (0 : ℝ) ≤ 2 * ε); linarith
    exact ⟨by linarith, by linarith [show 0 ≤ 2 * ε * (4 : ℝ) ^ j by positivity]⟩
  rw [← Finset.mul_prod_erase (Finset.range n) (fun j ↦ 1 - 2 * ε * (4 : ℝ) ^ j) hmem]
  have hrest_le1 : ∏ j ∈ (Finset.range n).erase (n - 1), (1 - 2 * ε * (4 : ℝ) ^ j) ≤ 1 :=
    prod_le_one_of_Icc _ _ (fun j hj ↦ (hfac_bd j (Finset.erase_subset _ _ hj)).1)
      (fun j hj ↦ (hfac_bd j (Finset.erase_subset _ _ hj)).2)
  have hmul := mul_le_of_le_one_right (hfac_bd (n - 1) hmem).1 hrest_le1
  linarith [show 1 - 2 * ε * (4 : ℝ) ^ (n - 1) = 1 - 2 * (4 : ℝ) ^ (n - 1) * ε by ring]

private lemma shiftBound_cover_kappale {t G : ℝ}
    (ht : 0 ≤ t) (ht_lt : t < 1 / 8) (hG_t : G * t < (1 - 2 * t) / 3) :
    ((9 / 5 : ℝ) * t * G / (1 - (9 / 10 : ℝ) * t) ^ 2 + (3 / 10 : ℝ) * t * G) /
        (1 - (3 / 10 : ℝ) * t) ≤ 4 / 5 := by
  have hc1 : (0 : ℝ) < 1 - (9 / 10 : ℝ) * t := by linarith
  have hc2 : (0 : ℝ) < 1 - (3 / 10 : ℝ) * t := by linarith
  have hpoly : 0 ≤ t ^ 2 * (135 / 100 - 243 / 1000 * t) := mul_nonneg (sq_nonneg t) (by linarith)
  have h7 : 6 * (1 - 2 * t) ≤ 7 * ((1 - (9 / 10 : ℝ) * t) ^ 2 * (1 - (3 / 10 : ℝ) * t)) := by
    nlinarith
  have h1 : (9 / 5 : ℝ) * t * G / ((1 - (9 / 10 : ℝ) * t) ^ 2 * (1 - (3 / 10 : ℝ) * t)) ≤
      7 / 10 := by rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hc1) hc2)]; nlinarith
  have h2 : (3 / 10 : ℝ) * t * G / (1 - (3 / 10 : ℝ) * t) ≤ 1 / 10 := by
    rw [div_le_iff₀ hc2]; nlinarith
  rw [add_div, div_div]; linarith

private lemma shiftBound_cover_core3 {ε t G : ℝ} (ht : t = 16 * ε)
    (hG3 : 9 / 4 ≤ G) (ht_G : 3 * G * t < 1 - 2 * t) (ht_pos : 0 < t) :
    (4 : ℝ) ^ 2 * ((9 / 5 : ℝ) * ε) / G + (9 / 5 : ℝ) * ε +
      ((9 / 5 : ℝ) * t * 2 / (8 / 9 : ℝ) ^ 2 + (3 / 10 : ℝ) * t * G) / (33 / 35 : ℝ) ≤
        3 * t * G := by
  have ht3 : t < 4 / 35 := by linarith [show (27 / 4 : ℝ) * t ≤ 3 * G * t by nlinarith]
  have htG : 0 < t * G := mul_pos ht_pos (by linarith)
  have hM : (9 / 5 : ℝ) * t * 2 / ((8 / 9 : ℝ) ^ 2 * (33 / 35)) ≤ (43 / 20 : ℝ) * t * G := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hS : (3 / 10 : ℝ) * t * G / (33 / 35 : ℝ) ≤ (7 / 22 : ℝ) * t * G := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hA : (4 : ℝ) ^ 2 * ((9 / 5 : ℝ) * ε) / G ≤ (16 / 45 : ℝ) * t * G := by
    rw [show (4 : ℝ) ^ 2 * ((9 / 5 : ℝ) * ε) / G = (9 / 5 : ℝ) * t / G by rw [ht]; ring,
      div_le_iff₀ (by linarith)]; nlinarith
  have hB : (9 / 5 : ℝ) * ε ≤ (1 / 20 : ℝ) * t * G := by
    rw [show (9 / 5 : ℝ) * ε = (9 / 80 : ℝ) * t by rw [ht]; ring]; nlinarith
  rw [add_div, div_div]; linarith

private lemma shiftBound_cover_core4 {m'' : ℕ} {ε t G : ℝ} (hG2 : 2 ≤ G) (ht_pos : 0 < t)
    (ht : t = (4 : ℝ) ^ (m'' + 3) * ε) (h4pow : (64 : ℝ) ≤ (4 : ℝ) ^ (m'' + 3))
    (hε_pos : 0 < ε) :
    (4 : ℝ) ^ (m'' + 3) * ((9 / 5 : ℝ) * ε) / G + (9 / 5 : ℝ) * ε +
      ((9 / 5 : ℝ) * t * G / (71 / 80 : ℝ) ^ 2 + (3 / 10 : ℝ) * t * G) / (77 / 80 : ℝ) ≤
        ((m'' + 4 : ℕ) : ℝ) * t * G := by
  have h4n : (4 : ℝ) ≤ ((m'' + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m'' + 4)
  have htG : 0 < t * G := mul_pos ht_pos (by linarith)
  have ht64 : 64 * ε ≤ t := by rw [ht]; exact mul_le_mul_of_nonneg_right h4pow hε_pos.le
  have hM : (9 / 5 : ℝ) * t * G / ((71 / 80 : ℝ) ^ 2 * (77 / 80)) ≤ (5 / 2 : ℝ) * t * G := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hS : (3 / 10 : ℝ) * t * G / (77 / 80 : ℝ) ≤ (1 / 3 : ℝ) * t * G := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hA : (4 : ℝ) ^ (m'' + 3) * ((9 / 5 : ℝ) * ε) / G ≤ (9 / 20 : ℝ) * t * G := by
    rw [show (4 : ℝ) ^ (m'' + 3) * ((9 / 5 : ℝ) * ε) / G = (9 / 5 : ℝ) * t / G by rw [ht]; ring,
      div_le_iff₀ (by linarith)]; nlinarith
  have hB : (9 / 5 : ℝ) * ε ≤ (1 / 20 : ℝ) * t * G := by nlinarith
  have h4t : 4 * t * G ≤ ((m'' + 4 : ℕ) : ℝ) * t * G := by
    nlinarith [mul_le_mul_of_nonneg_right h4n htG.le]
  rw [add_div, div_div]; linarith

private lemma shiftBound_cover_est {m : ℕ} {K : Type*} [RCLike K] (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-(2 * ((m + 1 : ℕ) : ℤ) - 1)))
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hA : A ∈ Matrix.completePivotedSet (m + 1) (Set.univ : Set K)) (hA00 : A 0 0 = 1)
    (hAgf : Matrix.growthFactor A =
      Matrix.growthFactorSup (Matrix.completePivotedSet (m + 1) (Set.univ : Set K)))
    (hpos : 0 < 1 - ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m *
      Matrix.growthFactorSup (Matrix.completePivotedSet (m + 1) (Set.univ : Set K)) /
      TauCeti.qPochhammer (2 * ε) 4 (m + 1)) :
    let κ : ℝ := if m + 1 = 2 then 4 / 3 else 9 / 5; let ε' : ℝ := κ * ε
    let δ : Fin m → ℝ := fun k ↦ -2 * (4 : ℝ) ^ k.val * ε'
    let gCP := Matrix.growthFactorSup (Matrix.completePivotedSet (m + 1) (Set.univ : Set K))
    (∀ k, -1 < δ k ∧ δ k ≤ 0) ∧ (4 : ℝ) ^ m * ε' < 1 ∧ 1 + shiftBound A δ ≤ κ ∧
      (4 : ℝ) ^ m * ε' / gCP + ε' + shiftBound A δ ≤
        ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m * gCP / TauCeti.qPochhammer (2 * ε) 4 (m + 1) := by
  intro κ ε' δ gCP
  obtain ⟨hq_pos, hq_lt1⟩ :=
    NumericalAnalysis.qPochhammer_two_mul_eps_four_bounds (Nat.zero_lt_succ m) hε0 hε1
  have hlt_q : ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m * gCP <
      TauCeti.qPochhammer (2 * ε) 4 (m + 1) := (div_lt_one hq_pos).mp (sub_pos.mp hpos)
  have hq_le := qPochhammer_two_mul_eps_le (Nat.zero_lt_succ m) hε0 hε1
  have hgCP_ge2 : 2 ≤ gCP := Matrix.two_le_growthFactorSup_completePivotedSet (Nat.succ_lt_succ hm)
  have hpiv_le_gCP : ∀ k : Fin m, ‖Matrix.geIter A k.val k.castSucc k.castSucc‖ ≤ gCP := fun k ↦ by
    have h00_norm : ‖A ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩‖ = 1 := by
      simpa using congrArg norm hA00
    change ‖Matrix.geIter A k.val k.castSucc k.castSucc‖ ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet (m + 1) (Set.univ : Set K))
    rw [← hAgf, Matrix.growthFactor_eq_sup_pivots_div (Nat.zero_lt_succ m) hA, h00_norm, div_one]
    exact le_ciSup
      (Set.finite_range (fun r : Fin (m + 1) ↦ ‖Matrix.geIter A r.val r r‖)).bddAbove k.castSucc
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hκ : κ = 4 / 3 := by simp [κ]
    have hg2 : gCP = 2 := Matrix.growthFactorSup_completePivotedSet_two
    have hq_exp : TauCeti.qPochhammer (2 * ε) 4 2 = (1 - 2 * ε) * (1 - 8 * ε) := by
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_one]; ring
    have hε_ub : ε < 1 / 24 := by
      have h1 : ε * 2 * 4 * 2 < (1 - 2 * ε) * (1 - 8 * ε) := by simpa [hg2, hq_exp] using hlt_q
      have h2 : ε < 1 / 8 := by norm_num at hε1; exact hε1
      nlinarith
    have hδ_bd : ∀ k : Fin 1, -1 < δ k ∧ δ k ≤ 0 := fun k ↦ by
      fin_cases k; dsimp only [δ, ε']; rw [hκ]; exact ⟨by simp; linarith, by simp; linarith⟩
    have h4ε' : (4 : ℝ) ^ 1 * ε' < 1 := by dsimp only [ε']; rw [hκ]; linarith
    have hx_le : (1 / (1 - (8 / 3) * ε)) ^ 2 - 1 ≤ 27 / 4 * ε := by
      rw [show (1 / (1 - (8 / 3) * ε)) ^ 2 - 1 =
          ((8 / 3) * ε * (2 - (8 / 3) * ε)) / (1 - (8 / 3) * ε) ^ 2 by
        rw [div_pow, one_pow, div_sub_one (pow_ne_zero 2 (by linarith))]; ring,
        div_le_iff₀ (sq_pos_of_pos (by linarith))]
      have h1x : 8 / 9 < 1 - (8 / 3) * ε := by linarith
      nlinarith
    have hsb1 : shiftBound A δ ≤ 27 / 4 * ε := by
      have hMk : ∀ k : Fin 1, ((1 / (1 + δ k)) ^ 2 - 1) *
          ‖Matrix.geIter A k.val k.castSucc k.castSucc‖ ≤ 27 / 4 * ε := fun k ↦ by
        have hk0 : k = 0 := Subsingleton.elim k 0
        rw [hk0, show δ 0 = -(8 / 3) * ε by simp [δ, ε', hκ]; ring]
        simpa [hA00, sub_eq_add_neg, add_comm] using hx_le
      simpa using shiftBound_le_div_prod A (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2)
        (by positivity : 0 ≤ 27 / 4 * ε) le_rfl zero_lt_one le_rfl hMk (by simp) (by simp)
    have hdiv := le_div_self (by positivity : 0 ≤ ε * 2 * 4 * 2) hq_pos hq_lt1.le
    have hε'_eq : ε' = 4 / 3 * ε := by dsimp only [ε']; rw [hκ]
    refine ⟨hδ_bd, h4ε', by rw [hκ]; linarith, ?_⟩
    rw [hg2]; norm_num at hdiv ⊢; linarith
  · have hκ : κ = 9 / 5 := by simp [κ, show m + 1 ≠ 2 by omega]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm2
    have h3n : (3 : ℝ) ≤ ((m' + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m' + 3)
    set t : ℝ := (4 : ℝ) ^ (m' + 2) * ε; set G : ℝ := gCP
    have ht_pos : 0 < t := by positivity
    have ht_G : ((m' + 3 : ℕ) : ℝ) * G * t < 1 - 2 * t := by
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero] at hq_le
      have h1 := lt_of_lt_of_le hlt_q hq_le
      have h2 : ε * ((m' + 2 + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (m' + 2) * G =
          ((m' + 3 : ℕ) : ℝ) * G * t := by dsimp only [t]; push_cast; ring
      rw [show 1 - 2 * (4 : ℝ) ^ (m' + 2) * ε = 1 - 2 * t by dsimp only [t]; ring] at h1; linarith
    have ht_lt : t < 1 / 8 := by
      have h6 : (6 : ℝ) ≤ ((m' + 3 : ℕ) : ℝ) * G :=
        le_trans (by norm_num) (mul_le_mul h3n hgCP_ge2 (by norm_num) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_right h6 ht_pos.le]
    have hG_t : G * t < (1 - 2 * t) / 3 := by
      nlinarith [mul_le_mul_of_nonneg_right h3n (mul_nonneg (by linarith : 0 ≤ G) ht_pos.le)]
    have h4m2 : (4 : ℝ) ^ (m' + 2) = 4 * (4 : ℝ) ^ (m' + 1) := pow_succ' 4 (m' + 1)
    have hneg_bd : ∀ k : Fin (m' + 2), -δ k ≤ (9 / 10 : ℝ) * t := fun k ↦ by
      have h4k : (4 : ℝ) ^ k.val ≤ (4 : ℝ) ^ (m' + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt k.isLt)
      calc -δ k = 2 * (4 : ℝ) ^ k.val * (9 / 5 * ε) := by dsimp only [δ, ε']; rw [hκ]; ring
        _ ≤ 2 * (4 : ℝ) ^ (m' + 1) * (9 / 5 * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4k zero_le_two) (by positivity)
        _ = (9 / 10 : ℝ) * t := by dsimp only [t]; rw [h4m2]; ring
    have hδ_bd : ∀ k : Fin (m' + 2), -1 < δ k ∧ δ k ≤ 0 := fun k ↦ by
      have h0 : 0 ≤ 2 * (4 : ℝ) ^ k.val * ε' := by dsimp only [ε']; rw [hκ]; positivity
      exact ⟨by dsimp only [δ]; linarith [hneg_bd k], by dsimp only [δ]; linarith⟩
    have h4ε' : (4 : ℝ) ^ (m' + 2) * ε' < 1 := by
      rw [show (4 : ℝ) ^ (m' + 2) * ε' = t * κ by dsimp only [t, ε']; ring, hκ]; linarith
    have hsum_neg : (∑ p : Fin (m' + 2), if p.val + 1 < m' + 2 then -δ p else 0) ≤
        (3 / 10 : ℝ) * t := by
      have hrange : (∑ p : Fin (m' + 2), if p.val + 1 < m' + 2 then -δ p else 0) =
          2 * ε' * ∑ j ∈ Finset.range (m' + 1), (4 : ℝ) ^ j := by
        rw [Fin.sum_univ_castSucc, ite_eq_right_iff.mpr (fun h ↦ absurd h
            (by simp : ¬((Fin.last (m' + 1)).val + 1 < m' + 2))), add_zero, Finset.mul_sum,
          ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 2 * ε' * (4 : ℝ) ^ j) (m' + 1)]
        refine Finset.sum_congr rfl fun (j : Fin (m' + 1)) _ ↦ ?_
        simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, j.isLt, ↓reduceIte, δ]; ring
      have hgeom : ∑ j ∈ Finset.range (m' + 1), (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (m' + 1) / 3 := by
        linarith [geom_sum_four_id (m' + 1)]
      rw [hrange, ← show 2 * ε' * ((4 : ℝ) ^ (m' + 1) / 3) = (3 / 10 : ℝ) * t by
        dsimp only [ε', t]; rw [hκ, h4m2]; ring]
      exact mul_le_mul_of_nonneg_left hgeom (by dsimp only [ε']; rw [hκ]; positivity)
    have hprod_lb : 1 - (3 / 10 : ℝ) * t ≤
        ∏ p : Fin (m' + 2), if p.val + 1 < m' + 2 then 1 + δ p else 1 := by
      let f : Fin (m' + 2) → ℝ := fun p ↦ if p.val + 1 < m' + 2 then -δ p else 0
      rw [show (∏ p : Fin (m' + 2), if p.val + 1 < m' + 2 then 1 + δ p else 1) =
          ∏ p : Fin (m' + 2), (1 - f p) from
        Finset.prod_congr rfl fun p _ ↦ by dsimp only [f]; split_ifs <;> ring]
      linarith [one_sub_sum_le_prod Finset.univ f
        (fun p _ ↦ by dsimp only [f]; split_ifs <;> [linarith [(hδ_bd p).2]; exact le_rfl])
        (fun p _ ↦ by dsimp only [f]; split_ifs <;> [linarith [(hδ_bd p).1]; exact zero_le_one]),
        hsum_neg]
    have hsum_bd : (∑ r : Fin (m' + 2), if r.val + 1 < m' + 2 then
        (-δ r) * ‖Matrix.geIter A r.val r.castSucc r.castSucc‖ else 0) ≤ (3 / 10 : ℝ) * t * G :=
      calc _ ≤ ∑ r : Fin (m' + 2), (if r.val + 1 < m' + 2 then -δ r else 0) * G :=
            Finset.sum_le_sum fun r _ ↦ by
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hpiv_le_gCP r) (by linarith [(hδ_bd r).2])
              · simp
        _ = (∑ r : Fin (m' + 2), if r.val + 1 < m' + 2 then -δ r else 0) * G := by
            rw [Finset.sum_mul]
        _ ≤ (3 / 10 : ℝ) * t * G := mul_le_mul_of_nonneg_right hsum_neg (by linarith)
    have hlead_bd : ∀ {M c : ℝ}, 0 < c → (∀ k : Fin (m' + 2), c ≤ 1 + δ k) →
        (∀ k : Fin (m' + 2), ‖Matrix.geIter A k.val k.castSucc k.castSucc‖ ≤ M) →
        ∀ k : Fin (m' + 2), ((1 / (1 + δ k)) ^ 2 - 1) *
          ‖Matrix.geIter A k.val k.castSucc k.castSucc‖ ≤ (9 / 5 : ℝ) * t * M / c ^ 2 :=
      fun {M c} hc hck hkM k ↦ by
        have h1δ : 0 < 1 + δ k := by linarith [(hδ_bd k).1]
        have hneg_k : 0 ≤ -δ k := neg_nonneg.mpr (hδ_bd k).2
        have hsq : (1 / (1 + δ k)) ^ 2 - 1 ≤ 2 * (-δ k) / c ^ 2 := by
          rw [show (1 / (1 + δ k)) ^ 2 - 1 = (-δ k) * (2 + δ k) / (1 + δ k) ^ 2 by
            field_simp [h1δ.ne']; ring]
          calc (-δ k) * (2 + δ k) / (1 + δ k) ^ 2 ≤ (-δ k) * 2 / c ^ 2 :=
                div_le_div₀ (mul_nonneg hneg_k zero_le_two)
                  (mul_le_mul_of_nonneg_left (by linarith [(hδ_bd k).2]) hneg_k)
                  (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hck k) 2)
            _ = 2 * (-δ k) / c ^ 2 := by ring
        have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hkM k)
        calc ((1 / (1 + δ k)) ^ 2 - 1) * ‖Matrix.geIter A k.val k.castSucc k.castSucc‖
            ≤ (2 * (-δ k) / c ^ 2) * M := mul_le_mul hsq (hkM k) (norm_nonneg _)
              (div_nonneg (mul_nonneg zero_le_two hneg_k) (sq_nonneg c))
          _ ≤ (2 * ((9 / 10 : ℝ) * t) / c ^ 2) * M := by gcongr; exact hneg_bd k
          _ = (9 / 5 : ℝ) * t * M / c ^ 2 := by ring
    have hκ_le : 1 + shiftBound A δ ≤ κ := by
      have hsb := shiftBound_le_div_prod A (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2)
        (by positivity : 0 ≤ (9 / 5 : ℝ) * t * G / (1 - (9 / 10 : ℝ) * t) ^ 2)
        (by positivity) (by linarith : 0 < 1 - (3 / 10 : ℝ) * t) (by linarith)
        (hlead_bd (by linarith) (fun k ↦ by linarith [hneg_bd k]) hpiv_le_gCP) hsum_bd hprod_lb
      have harith := shiftBound_cover_kappale ht_pos.le ht_lt hG_t
      rw [hκ]; linarith
    have hε'_eq : ε' = (9 / 5 : ℝ) * ε := by dsimp only [ε']; rw [hκ]
    have hfinal_noq : (4 : ℝ) ^ (m' + 2) * ε' / G + ε' + shiftBound A δ ≤
        ((m' + 3 : ℕ) : ℝ) * t * G := by
      cases m' with
      | zero =>
          have hG3 : 9 / 4 ≤ G := nine_div_four_le_growthFactorSup_three
          have hsub_le2 :
              ∀ k : Fin 2, ‖Matrix.geIter A k.val k.castSucc k.castSucc‖ ≤ 2 := fun k ↦ by
            let A2 := A.submatrix (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE (by decide : 2 ≤ 3))
            have hA2 := Matrix.submatrix_castLE_mem_completePivotedSet (by decide : 2 ≤ 3) hA
            have hgf2 : Matrix.growthFactor A2 ≤ 2 := by
              simpa [Matrix.growthFactorSup_completePivotedSet_two] using
                Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
                  (Matrix.completePivotedSet_subset_partialPivotedSet 2 Set.univ hA2)
            have hmax2 : Matrix.geMaxNorm A2 = 1 := by
              rw [Matrix.geMaxNorm_eq_norm_zero_zero (by decide : 0 < 2) hA2]; simp [hA00]
            have heq : Matrix.geIter A2 k.val k k =
                Matrix.geIter A k.val k.castSucc k.castSucc := by
              rw [Matrix.geIter_submatrix_castLE]; rfl
            rw [Matrix.growthFactor_eq_div, hmax2, div_one] at hgf2
            exact le_trans (heq ▸ Matrix.norm_geIter_le_geTraceMaxNorm A2 k k k) hgf2
          have ht3 : t < 4 / 35 := by
            have h9 : (27 / 4 : ℝ) * t ≤ ((0 + 3 : ℕ) : ℝ) * G * t := by norm_num; nlinarith
            linarith
          have hcore := shiftBound_cover_core3 (ε := ε) (t := t) (G := G)
            (by dsimp only [t]; ring) hG3 (by simpa using ht_G) ht_pos
          have hsb3 := shiftBound_le_div_prod A (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2)
            (by positivity : 0 ≤ (9 / 5 : ℝ) * t * 2 / (8 / 9 : ℝ) ^ 2) (by positivity)
            (by norm_num : (0 : ℝ) < 33 / 35) (by norm_num)
            (hlead_bd (by norm_num) (fun k ↦ by linarith [hneg_bd k]) hsub_le2)
            hsum_bd (le_trans (by linarith) hprod_lb)
          have h3 : ((0 + 3 : ℕ) : ℝ) * t * G = 3 * t * G := by norm_num
          rw [hε'_eq, h3]; linarith
      | succ m'' =>
          have h4pow : (64 : ℝ) ≤ (4 : ℝ) ^ (m'' + 3) := le_trans (by norm_num)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 3 ≤ m'' + 3))
          have hsb4 := shiftBound_le_div_prod A (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2)
            (by positivity : 0 ≤ (9 / 5 : ℝ) * t * G / (71 / 80 : ℝ) ^ 2) (by positivity)
            (by norm_num : (0 : ℝ) < 77 / 80) (by norm_num)
            (hlead_bd (by norm_num) (fun k ↦ by linarith [hneg_bd k]) hpiv_le_gCP)
            hsum_bd (le_trans (by linarith) hprod_lb)
          have hcore := shiftBound_cover_core4 hgCP_ge2 ht_pos (by dsimp only [t]) h4pow hε0
          change (4 : ℝ) ^ (m'' + 3) * ε' / G + ε' + shiftBound A δ ≤
            ((m'' + 4 : ℕ) : ℝ) * t * G
          rw [hε'_eq]; linarith
    have hdiv_q : ((m' + 3 : ℕ) : ℝ) * t * G ≤
        ε * ((m' + 3 : ℕ) : ℝ) * (4 : ℝ) ^ (m' + 2) * G /
          TauCeti.qPochhammer (2 * ε) 4 (m' + 3) := by
      rw [show ((m' + 3 : ℕ) : ℝ) * t * G = ε * ((m' + 3 : ℕ) : ℝ) * (4 : ℝ) ^ (m' + 2) * G by
        dsimp only [t]; ring]
      exact le_div_self (by positivity) hq_pos hq_lt1.le
    exact ⟨hδ_bd, h4ε', hκ_le, le_trans hfinal_noq hdiv_q⟩

/-- Covering lower bound: for `1 < n`, `0 < ε < 2 ^ (-(2 * n - 1))`,
and `K ∈ {ℝ, ℂ}`, any subset `X` covering `CP_n(K)` up to scaled entrywise error `ε * ‖A 0 0‖`
intersects `CP_n(K)` nontrivially and achieves `growthFactorSup (CP_n(K) ∩ X) ≥
(1 - ε * n * 4 ^ (n - 1) * g[CP_n(K)] / (2ε; 4)_n) * g[CP_n(K)]`. -/
theorem cp_eps_cover {n : ℕ} {K : Type*} [RCLike K] (hn : 1 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1)))
    (X : Set (Matrix (Fin n) (Fin n) K))
    (hX : ∀ A ∈ Matrix.completePivotedSet n (Set.univ : Set K), ∃ α : K, ∃ B ∈ X,
      ∀ i j, ‖A i j - α * B i j‖ ≤ ε * ‖A ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩‖) :
    (Matrix.completePivotedSet n (Set.univ : Set K) ∩ X).Nonempty ∧
      (1 - ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) *
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) /
        TauCeti.qPochhammer (2 * ε) 4 n) *
          Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K) ∩ X) := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  refine ⟨cp_eps_cover_nonempty hn hε0 hε1 hX, ?_⟩
  let gCP := Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K))
  let q := TauCeti.qPochhammer (2 * ε) 4 n
  by_cases hpos : 0 < 1 - ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) * gCP / q
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
    have hm : 0 < m := Nat.lt_of_succ_lt_succ hn
    obtain ⟨A, hA, hAgreat, hA00, _, hApiv⟩ :=
      Matrix.exists_optimal_mem_completePivotedSet (K := K) hn0
    have hAgf : Matrix.growthFactor A = gCP := by
      simpa [gCP, Matrix.growthFactorSup_def] using hAgreat.csSup_eq.symm
    let κ : ℝ := if m + 1 = 2 then 4 / 3 else 9 / 5; let ε' : ℝ := κ * ε
    let δ : Fin m → ℝ := fun k ↦ -2 * (4 : ℝ) ^ k.val * ε'
    obtain ⟨hδ_bd, h4ε', hκ_le, hfinal⟩ :=
      shiftBound_cover_est hm hε0 hε1 hA (by simpa using hA00) hAgf hpos
    obtain ⟨C, hC_thr, hC_piv, hC_err⟩ := cp_eps_stable_pivots (δ := δ)
      (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2) hA
    have hC_cp : C ∈ Matrix.completePivotedSet (m + 1) (Set.univ : Set K) := by
      rw [← Matrix.thresholdCompletePivotedSet_zero]
      exact Matrix.thresholdCompletePivotedSet_mono (n := m + 1) (fun k ↦ (hδ_bd k).2) hC_thr
    have hC_ge1 : ∀ k : Fin (m + 1), 1 ≤ ‖Matrix.geIter C k.val k k‖ := fun k ↦
      le_trans (hApiv k) (hC_piv k)
    have hC00_le : ‖C 0 0‖ ≤ 1 + shiftBound A δ := by
      have htri : ‖C 0 0‖ ≤ ‖A 0 0‖ + ‖C 0 0 - A 0 0‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (A 0 0) (C 0 0 - A 0 0)
      have hA00' : A 0 0 = 1 := by simpa using hA00
      have herr0 := hC_err 0 0; rw [hA00'] at htri herr0; rw [norm_one] at htri; linarith
    obtain ⟨α, B, hBX, hCB⟩ := hX C hC_cp
    let B' := α • B
    have hε'_pos : 0 < ε' := mul_pos (by dsimp only [κ]; split_ifs <;> norm_num) hε0
    have hCB' : ∀ i j, ‖C i j - B' i j‖ ≤ ε' := fun i j ↦ by
      calc ‖C i j - B' i j‖ ≤ ε * ‖C 0 0‖ := by simpa [B'] using hCB i j
        _ ≤ ε * κ := mul_le_mul_of_nonneg_left (le_trans hC00_le hκ_le) hε0.le
        _ = ε' := by dsimp only [ε']; ring
    have hC_int : ∀ (k : Fin m) (i j : Fin (m + 1)),
        k.castSucc ≤ i → k.castSucc ≤ j → (i, j) ≠ (k.castSucc, k.castSucc) →
        ‖Matrix.geIter C k.val i j‖ ≤
          ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ - 2 * (4 : ℝ) ^ k.val * ε' := by
      intro k i j hik hjk hij
      have hk_thr := hC_thr.2.2 k i j hik hjk hij
      change ‖Matrix.geIter C k.val i j‖ ≤
        (1 + δ k) * ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ at hk_thr
      have hmul : (1 + δ k) * ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ =
          ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ -
            2 * (4 : ℝ) ^ k.val * ε' * ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ := by
        dsimp only [δ]; ring
      exact le_trans hk_thr (hmul ▸ sub_le_sub_left
        (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (4 : ℝ) ^ k.val * ε')
          (hC_ge1 k.castSucc)) _)
    have hC_last : (4 : ℝ) ^ m * ε' <
        ‖Matrix.geIter C m ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩‖ :=
      lt_of_lt_of_le h4ε' (hC_ge1 ⟨m, Nat.lt_succ_self m⟩)
    obtain ⟨hB'_cp, hdiff, _⟩ := cp_eps_ball hn0 hC_cp hε'_pos hC_int hC_last hCB'
    have hα_ne : α ≠ 0 := by
      intro h0; subst h0; have : Nonempty (Fin (m + 1)) := ⟨0⟩; have hdet := hB'_cp.1
      have h0 : B' = 0 := by ext i j; simp [B']
      rw [h0, Matrix.det_zero] at hdet; exact hdet rfl
    have hB_cp : B ∈ Matrix.completePivotedSet (m + 1) (Set.univ : Set K) := by
      have hEq : α⁻¹ • B' = B := by ext i j; simp [B', hα_ne]
      rw [← hEq]; exact Matrix.smul_mem_completePivotedSet (inv_ne_zero hα_ne)
        (fun _ _ ↦ Set.mem_univ _) hB'_cp
    let fA : Fin (m + 1) → ℝ := fun k ↦ ‖Matrix.geIter A k.val k k‖
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩ fA
    have hk₀_val : ‖Matrix.geIter A k₀.val k₀ k₀‖ = gCP := by
      have h00_norm : ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ = 1 := by simpa [norm_one] using congrArg norm hA00
      have hsup_eq := le_antisymm (ciSup_le fun k ↦ hk₀ ▸ Finset.le_sup' fA (Finset.mem_univ k))
        (le_ciSup (Set.finite_range fA).bddAbove k₀)
      rw [← hAgf, Matrix.growthFactor_eq_sup_pivots_div hn0 hA, h00_norm, div_one]
      exact hsup_eq.symm
    have hB'_k₀ : gCP - (4 : ℝ) ^ m * ε' ≤ ‖Matrix.geIter B' k₀.val k₀ k₀‖ := by
      have hpow : (4 : ℝ) ^ k₀.val ≤ (4 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt k₀.isLt)
      have hdiff_k₀ := le_trans (hdiff k₀ k₀ k₀ le_rfl le_rfl)
        (mul_le_mul_of_nonneg_right hpow hε'_pos.le)
      linarith [norm_sub_norm_le (Matrix.geIter C k₀.val k₀ k₀) (Matrix.geIter B' k₀.val k₀ k₀),
        hk₀_val ▸ hC_piv k₀]
    have hB'00_le : ‖B' 0 0‖ ≤ 1 + shiftBound A δ + ε' := by
      have htri : ‖B' 0 0‖ ≤ ‖C 0 0‖ + ‖C 0 0 - B' 0 0‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le (C 0 0) (C 0 0 - B' 0 0)
      linarith [hCB' 0 0]
    have hB'00_pos : 0 < ‖B' 0 0‖ :=
      norm_pos_iff.mpr (Matrix.hasNonzeroPivots_of_mem_completePivotedSet hB'_cp 0)
    have hgCP_ge2 : 2 ≤ gCP := Matrix.two_le_growthFactorSup_completePivotedSet hn
    have hB'_gf : (gCP - (4 : ℝ) ^ m * ε') / (1 + shiftBound A δ + ε') ≤
        Matrix.growthFactor B' := by
      rw [Matrix.growthFactor_eq_sup_pivots_div hn0 hB'_cp]
      let fB' : Fin (m + 1) → ℝ := fun k ↦ ‖Matrix.geIter B' k.val k k‖
      exact le_trans (div_le_div_of_nonneg_left (by linarith) hB'00_pos hB'00_le)
        (div_le_div_of_nonneg_right (le_trans hB'_k₀
          (le_ciSup (Set.finite_range fB').bddAbove k₀)) hB'00_pos.le)
    have hgf_lower : (1 - ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m * gCP / q) * gCP ≤
        Matrix.growthFactor B := by
      have hgCP_pos : 0 < gCP := lt_of_lt_of_le (by norm_num) hgCP_ge2
      let η : ℝ := shiftBound A δ
      have hη_nn : 0 ≤ η := shiftBound_nonneg A (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2)
      have halg : gCP * (1 - ((4 : ℝ) ^ m * ε' / gCP + η + ε')) ≤
          (gCP - (4 : ℝ) ^ m * ε') / (1 + η + ε') := by
        have h1 : (gCP - (4 : ℝ) ^ m * ε') / (1 + η + ε') =
            gCP - ((4 : ℝ) ^ m * ε' + gCP * (η + ε')) / (1 + η + ε') := by
          field_simp [(by linarith : 1 + η + ε' ≠ 0)]; ring
        have h2 := div_le_self (by positivity : 0 ≤ (4 : ℝ) ^ m * ε' + gCP * (η + ε'))
          (by linarith : 1 ≤ 1 + η + ε')
        have h3 : gCP * (1 - ((4 : ℝ) ^ m * ε' / gCP + η + ε')) =
            gCP - ((4 : ℝ) ^ m * ε' + gCP * (η + ε')) := by field_simp [hgCP_pos.ne']; ring
        linarith
      have hfinal' : (4 : ℝ) ^ m * ε' / gCP + ε' + η ≤
          ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m * gCP / q := by
        dsimp only [κ, ε', δ, gCP, q, η] at hfinal ⊢; exact hfinal
      have h4 : (1 - ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m * gCP / q) * gCP ≤
          gCP * (1 - ((4 : ℝ) ^ m * ε' / gCP + η + ε')) := by
        rw [mul_comm gCP]; exact mul_le_mul_of_nonneg_right (by linarith) hgCP_pos.le
      rw [← Matrix.growthFactor_smul hα_ne B]; exact le_trans h4 (le_trans halg hB'_gf)
    have hbdd : BddAbove (Matrix.growthFactor ''
        (Matrix.completePivotedSet (m + 1) (Set.univ : Set K) ∩ X)) :=
      ⟨(2 : ℝ) ^ m, fun _ ⟨_, hM, hgf⟩ ↦ hgf ▸
        Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
          (Matrix.completePivotedSet_subset_partialPivotedSet (m + 1) Set.univ hM.1)⟩
    exact le_trans hgf_lower (Matrix.le_growthFactorSup hbdd ⟨hB_cp, hBX⟩)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos)
      (Matrix.growthFactorSup_nonneg _)) (Matrix.growthFactorSup_nonneg _)

/-- Unit-pivot-scaled witness corollary of `cp_eps_cover`: when `X`
approximates every `A ∈ CP_n(K)` with scaling `α = ‖A 0 0‖`, there exist `B ∈ CP_n(K) ∩ X` and a
pivot index `k₀ : Fin n` whose `k₀`-th pivot norm achieves the covering lower bound. -/
theorem cp_eps_cover_unit_scale {n : ℕ} {K : Type*} [RCLike K] (hn : 1 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1)))
    (X : Set (Matrix (Fin n) (Fin n) K))
    (hX : ∀ A ∈ Matrix.completePivotedSet n (Set.univ : Set K), ∃ B ∈ X,
      ∀ i j, ‖A i j - (‖A ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩‖ : K) * B i j‖ ≤
        ε * ‖A ⟨0, Nat.zero_lt_of_lt hn⟩ ⟨0, Nat.zero_lt_of_lt hn⟩‖)
    (hpos : 0 < 1 - ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) *
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) /
      TauCeti.qPochhammer (2 * ε) 4 n) :
    ∃ B ∈ Matrix.completePivotedSet n (Set.univ : Set K) ∩ X, ∃ k₀ : Fin n,
      (1 - ε * (n : ℝ) * (4 : ℝ) ^ (n - 1) *
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) /
        TauCeti.qPochhammer (2 * ε) 4 n) *
          Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) ≤
        ‖Matrix.geIter B k₀.val k₀ k₀‖ := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  let gCP := Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K))
  let q := TauCeti.qPochhammer (2 * ε) 4 n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  have hm : 0 < m := Nat.lt_of_succ_lt_succ hn
  obtain ⟨A, hA, hAgreat, hA00, _, hApiv⟩ :=
    Matrix.exists_optimal_mem_completePivotedSet (K := K) hn0
  have hAgf : Matrix.growthFactor A = gCP := by
    simpa [gCP, Matrix.growthFactorSup_def] using hAgreat.csSup_eq.symm
  let κ : ℝ := if m + 1 = 2 then 4 / 3 else 9 / 5; let ε' : ℝ := κ * ε
  let δ : Fin m → ℝ := fun k ↦ -2 * (4 : ℝ) ^ k.val * ε'
  obtain ⟨hδ_bd, h4ε', hκ_le, hfinal⟩ :=
    shiftBound_cover_est hm hε0 hε1 hA (by simpa using hA00) hAgf hpos
  obtain ⟨C, hC_thr, hC_piv, hC_err⟩ := cp_eps_stable_pivots (δ := δ)
    (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2) hA
  have hC_cp : C ∈ Matrix.completePivotedSet (m + 1) (Set.univ : Set K) := by
    rw [← Matrix.thresholdCompletePivotedSet_zero]
    exact Matrix.thresholdCompletePivotedSet_mono (n := m + 1) (fun k ↦ (hδ_bd k).2) hC_thr
  have hC_ge1 : ∀ k : Fin (m + 1), 1 ≤ ‖Matrix.geIter C k.val k k‖ := fun k ↦
    le_trans (hApiv k) (hC_piv k)
  have hC00_le : ‖C 0 0‖ ≤ 1 + shiftBound A δ := by
    have htri : ‖C 0 0‖ ≤ ‖A 0 0‖ + ‖C 0 0 - A 0 0‖ := by
      simpa [sub_eq_add_neg] using norm_add_le (A 0 0) (C 0 0 - A 0 0)
    have hA00' : A 0 0 = 1 := by simpa using hA00
    have herr0 := hC_err 0 0; rw [hA00'] at htri herr0; rw [norm_one] at htri; linarith
  obtain ⟨B, hBX, hCB⟩ := hX C hC_cp
  let α : K := (‖C 0 0‖ : K)
  let B' := α • B
  have hε'_pos : 0 < ε' := mul_pos (by dsimp only [κ]; split_ifs <;> norm_num) hε0
  have hCB' : ∀ i j, ‖C i j - B' i j‖ ≤ ε' := fun i j ↦ by
    have hEq : B' i j = (‖C 0 0‖ : K) * B i j := rfl
    calc ‖C i j - B' i j‖ = ‖C i j - (‖C 0 0‖ : K) * B i j‖ := by rw [hEq]
      _ ≤ ε * ‖C 0 0‖ := hCB i j
      _ ≤ ε * κ := mul_le_mul_of_nonneg_left (le_trans hC00_le hκ_le) hε0.le
      _ = ε' := by dsimp only [ε']; ring
  have hC_int : ∀ (k : Fin m) (i j : Fin (m + 1)),
      k.castSucc ≤ i → k.castSucc ≤ j → (i, j) ≠ (k.castSucc, k.castSucc) →
      ‖Matrix.geIter C k.val i j‖ ≤
        ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ - 2 * (4 : ℝ) ^ k.val * ε' := by
    intro k i j hik hjk hij
    have hk_thr := hC_thr.2.2 k i j hik hjk hij
    change ‖Matrix.geIter C k.val i j‖ ≤
      (1 + δ k) * ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ at hk_thr
    have hmul : (1 + δ k) * ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ =
        ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ -
          2 * (4 : ℝ) ^ k.val * ε' * ‖Matrix.geIter C k.val k.castSucc k.castSucc‖ := by
      dsimp only [δ]; ring
    exact le_trans hk_thr (hmul ▸ sub_le_sub_left
      (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (4 : ℝ) ^ k.val * ε')
        (hC_ge1 k.castSucc)) _)
  have hC_last : (4 : ℝ) ^ m * ε' <
      ‖Matrix.geIter C m ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩‖ :=
    lt_of_lt_of_le h4ε' (hC_ge1 ⟨m, Nat.lt_succ_self m⟩)
  obtain ⟨hB'_cp, hdiff, _⟩ := cp_eps_ball hn0 hC_cp hε'_pos hC_int hC_last hCB'
  have hα_pos : 0 < ‖C 0 0‖ :=
    norm_pos_iff.mpr (Matrix.hasNonzeroPivots_of_mem_completePivotedSet hC_cp 0)
  have hα_ne : α ≠ 0 := by simp [α, hα_pos.ne']
  have hB_cp : B ∈ Matrix.completePivotedSet (m + 1) (Set.univ : Set K) := by
    have hEq : α⁻¹ • B' = B := by ext i j; simp [B', hα_ne]
    rw [← hEq]; exact Matrix.smul_mem_completePivotedSet (inv_ne_zero hα_ne)
      (fun _ _ ↦ Set.mem_univ _) hB'_cp
  let fA : Fin (m + 1) → ℝ := fun k ↦ ‖Matrix.geIter A k.val k k‖
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩ fA
  have hk₀_val : ‖Matrix.geIter A k₀.val k₀ k₀‖ = gCP := by
    have h00_norm : ‖A ⟨0, hn0⟩ ⟨0, hn0⟩‖ = 1 := by simpa [norm_one] using congrArg norm hA00
    have hsup_eq := le_antisymm (ciSup_le fun k ↦ hk₀ ▸ Finset.le_sup' fA (Finset.mem_univ k))
      (le_ciSup (Set.finite_range fA).bddAbove k₀)
    rw [← hAgf, Matrix.growthFactor_eq_sup_pivots_div hn0 hA, h00_norm, div_one]
    exact hsup_eq.symm
  have hB'_k₀ : gCP - (4 : ℝ) ^ m * ε' ≤ ‖Matrix.geIter B' k₀.val k₀ k₀‖ := by
    have hpow : (4 : ℝ) ^ k₀.val ≤ (4 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt k₀.isLt)
    have hdiff_k₀ := le_trans (hdiff k₀ k₀ k₀ le_rfl le_rfl)
      (mul_le_mul_of_nonneg_right hpow hε'_pos.le)
    linarith [norm_sub_norm_le (Matrix.geIter C k₀.val k₀ k₀) (Matrix.geIter B' k₀.val k₀ k₀),
      hk₀_val ▸ hC_piv k₀]
  have hB'_mul : ‖Matrix.geIter B' k₀.val k₀ k₀‖ ≤
      (1 + shiftBound A δ + ε') * ‖Matrix.geIter B k₀.val k₀ k₀‖ := by
    have heq : ‖Matrix.geIter B' k₀.val k₀ k₀‖ = ‖C 0 0‖ * ‖Matrix.geIter B k₀.val k₀ k₀‖ := by
      change ‖Matrix.geIter (α • B) k₀.val k₀ k₀‖ = _
      rw [Matrix.geIter_smul, Matrix.smul_apply, smul_eq_mul, norm_mul]
      simp [α]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hgCP_ge2 : 2 ≤ gCP := Matrix.two_le_growthFactorSup_completePivotedSet hn
  have hgCP_pos : 0 < gCP := lt_of_lt_of_le (by norm_num) hgCP_ge2
  let η : ℝ := shiftBound A δ
  have hη_nn : 0 ≤ η := shiftBound_nonneg A (fun k ↦ (hδ_bd k).1) (fun k ↦ (hδ_bd k).2)
  have hB_k₀ : (gCP - (4 : ℝ) ^ m * ε') / (1 + η + ε') ≤ ‖Matrix.geIter B k₀.val k₀ k₀‖ := by
    rw [div_le_iff₀ (by linarith)]
    linarith [hB'_k₀, hB'_mul]
  have halg : gCP * (1 - ((4 : ℝ) ^ m * ε' / gCP + η + ε')) ≤
      (gCP - (4 : ℝ) ^ m * ε') / (1 + η + ε') := by
    have h1 : (gCP - (4 : ℝ) ^ m * ε') / (1 + η + ε') =
        gCP - ((4 : ℝ) ^ m * ε' + gCP * (η + ε')) / (1 + η + ε') := by
      field_simp [(by linarith : 1 + η + ε' ≠ 0)]; ring
    have h2 := div_le_self (by positivity : 0 ≤ (4 : ℝ) ^ m * ε' + gCP * (η + ε'))
      (by linarith : 1 ≤ 1 + η + ε')
    have h3 : gCP * (1 - ((4 : ℝ) ^ m * ε' / gCP + η + ε')) =
        gCP - ((4 : ℝ) ^ m * ε' + gCP * (η + ε')) := by field_simp [hgCP_pos.ne']; ring
    linarith
  have hfinal' : (4 : ℝ) ^ m * ε' / gCP + ε' + η ≤
      ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m * gCP / q := by
    dsimp only [κ, ε', δ, gCP, q, η] at hfinal ⊢; exact hfinal
  have h4 : (1 - ε * ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m * gCP / q) * gCP ≤
      gCP * (1 - ((4 : ℝ) ^ m * ε' / gCP + η + ε')) := by
    rw [mul_comm gCP]; exact mul_le_mul_of_nonneg_right (by linarith) hgCP_pos.le
  exact ⟨B, ⟨hB_cp, hBX⟩, k₀, le_trans h4 (le_trans halg hB_k₀)⟩

end EpsCover

end Papers.arxiv_2303_04892
