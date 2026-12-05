module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.DiscontinuousRefined
public import Papers.arxiv_2303_15992.DiscontinuousCounterexample

import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy
import Papers.arxiv_2303_15992.RefinedBorelBernstein

/-!
# Main Theorems, Classical Discrepancy Corollaries, and Jump-Moment Counterexamples

This module formalizes the main rational-discontinuity results of Frühwirth and Hauke
(`arXiv:2303.15992`) together with the sharp counterexamples and repairs for the jump-moment
hypothesis of Theorem 7 and the Kronecker discrepancy specialization of Corollary 2:

1. **Counterexamples to Theorem 7's unshifted / prefix-sum moment condition**:
   - `not_thm7_prefixMoment_at_zero` (and constructive witness
     `counterexample_thm7_prefixMoment_at_zero`): for `f = symRatIntervalDiff 1 2 7` on
     `x = symRatBreakPts 1 2 7`, the printed prefix-sum moment `meanJumpMoment f x = 2 / 7 ≠ 0`,
     yet at `q = 0` and `ψ = prop35Psi` (`Monotone`, positive on `(0, ∞)`, divergent reciprocal
     series, and admitting a super-`K log K` monotone divergent majorant), the upper natural density
     of `birkhoffPosGeSet f α 0 (ψ ∘ log)` is strictly less than `1` for almost every `α ∈ [0, 1)`.
   - `not_thm7_unshifted_moment_for_all_rat` (and constructive witness
     `counterexample_thm7_unshifted_moment`): for `h₀ = symRatIntervalDiff 1 2 5` and
     `f(t) = h₀(t - 1 / 5)` on `x' = shiftedRatBreaks (symRatBreakPts 1 2 5) (-1 / 5)`, *both*
     unshifted moments are non-zero (`meanJumpMoment f x' = -1 ≠ 0` and
     `tailJumpMoment f x' = 1 ≠ 0`), yet at rational phase `q = 1 / 5` the upper natural density of
     `birkhoffPosGeSet f α (q : ℝ) (prop35Psi ∘ log)` is strictly less than `1` a.e.
2. **Theorem 1 (`\label{ThmUpperDensDiscFunctions}`)**:
   - Divergent half (`ae_restrict_Ico_piecewiseSmoothRatDisc_upperNaturalDensity_pos`, plus
     `_of_tendsto` and `_of_eventually_le`): positive upper natural density for both sets across all
     `IsPiecewiseSmoothRatDisc f` and `q : ℚ`.
   - Convergent half (`exists_const_ae_restrict_Ico_piecewiseSmoothRatDisc_finite`): when
     `∑ 1 / ψ(k + 1) < ∞`, existence of `c > 0` such that
     `{N ≥ 1 | |S_N(f, α, q)| ≥ ψ(log N) + c log N log(log N)}` is finite for a.e. `α ∈ [0, 1)`.
3. **Corollary 2 (`\label{special_fct_dens_1}`) and Kronecker discrepancy**:
   - Upper natural density `1` across all `q : ℚ` for the sawtooth observable
     `t ↦ Int.fract t - 1 / 2`, rational-endpoint local discrepancy observables (`Set.Icc` and
     `Set.Ico`), and Ralston's `1/2`-discrepancy observable.
   - Canonical Kronecker discrepancy `kroneckerDiscrepancy α N`, boundedness `D_N ≤ 1` yielding the
     counterexample `upperNaturalDensity_kroneckerDiscrepancy_id_eq_zero` for normalized `D_N` at
     `ψ = id`, and the repaired unnormalized density-`1` theorem
     `ae_restrict_Ico_natMul_kroneckerDiscrepancy_upperDensity_eq_one` for `N * D_N`.
4. **Theorem 4 (`\label{koks_sharp}`) and Corollary 5 (`\label{koks_dens1}`)**:
   - Positive upper natural density of Denjoy–Koksma exceedance sets for every
     `IsPiecewiseSmoothRatDisc f` and `q : ℚ`
     (`ae_restrict_Ico_koksma_sharp_piecewiseSmoothRatDisc`), and density `≥ r` for every
     `r ∈ (0, 1)` on the sawtooth, local discrepancy, and Ralston observables (`koksma_dens1_*` and
     `ae_restrict_Ico_koksma_dens1_*`).

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{ThmUpperDensDiscFunctions}` (Theorem 1, lines 162–174; proof, lines 498–517).
  - `\label{special_fct_dens_1}` (Corollary 2, lines 184–194; Kronecker discrepancy, lines 148,
    191).
  - `\label{koks_sharp}` (Theorem 4, lines 255–263; proof, lines 498–500).
  - `\label{koks_dens1}` (Corollary 5, lines 267–274; proof, lines 498–500).
  - `\label{ThmUpperDensDiscFunctionsRefined}` jump-moment analysis (lines 431–439, 857).

## Formalization notes

- **Jump-moment hypothesis in Theorem 7 (`arXiv:2303.15992`, lines 431–439, 857)**:
  `not_thm7_prefixMoment_at_zero` and `not_thm7_unshifted_moment_for_all_rat` demonstrate on
  genuine piecewise smooth step observables with rational breakpoints that neither the printed
  prefix-sum moment `∑ c_i (x_i - x_{i-1}) ≠ 0` at `q = 0` nor the unshifted tail-jump moment
  `∑ (∑_{j ≥ i} A_j) (x_i - x_{i-1}) ≠ 0` across arbitrary `q ∈ ℚ` guarantees upper natural density
  `1`; the sharp condition is `totalBreakJump f x ≠ 0 ∨ tailJumpMoment f_q x_q ≠ 0` formalized in
  `DiscontinuousRefined`.
- **Normalized vs. unnormalized Kronecker discrepancy in Corollary 2 (`arXiv:2303.15992`, lines
  148, 191)**: line 148 defines normalized discrepancy `D_N ∈ [0, 1]`, while line 191 writes
  `{N ∈ ℕ : D_N((nα)) ≥ ψ(log N)}`. For `ψ(x) = x`, `D_N ≤ 1 < log N` for `N ≥ 3`, so this set is
  finite of upper density `0` (`upperNaturalDensity_kroneckerDiscrepancy_id_eq_zero`); multiplying
  by `N` (`N * D_N ≥ ψ(log N)`) gives upper natural density `1`
  (`ae_restrict_Ico_natMul_kroneckerDiscrepancy_upperDensity_eq_one`).
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Counterexamples to Theorem 7's Unshifted / Prefix-Sum Jump-Moment Condition -/

section MomentCounterexamples

/-- `prop35Psi` is eventually bounded above by `iteratedLogBenchmark` (`C = 1`), and therefore
admits a monotone divergent super-`K log K` majorant. -/
theorem exists_super_klogk_majorant_prop35Psi :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ u, 0 < u → prop35Psi u ≤ φ u) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop := by
  have hle : ∃ C > 0, ∀ᶠ u : ℝ in atTop, prop35Psi u ≤ C * iteratedLogBenchmark u := by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (Real.exp (Real.exp (Real.exp 1))))] with u hu
    have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
    have hu_exp : Real.exp (Real.exp (Real.exp 1)) ≤ u := (le_max_right _ _).trans hu
    rw [prop35Psi_def, iteratedLogBenchmark_def]
    dsimp only
    rw [max_eq_left (by linarith : 0 ≤ u), max_eq_left hu1, one_mul]
    have hlog1 : Real.exp (Real.exp 1) < Real.log (u + 1024) := by
      rw [← Real.log_exp (Real.exp (Real.exp 1))]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hlog2 : Real.exp 1 < Real.log (Real.log (u + 1024)) := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_lt_log (Real.exp_pos _) hlog1
    have hlog3 : 1 < Real.log (Real.log (Real.log (u + 1024))) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hlog2
    have h1 : 0 < Real.log (u + 2) := Real.log_pos (by linarith)
    have h16 : 1 < Real.log (u + 16) := by
      have he4 : Real.exp 1 ≤ 4 := by
        have h12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have he12 : Real.exp (1 / 2) ≤ 2 := by
          rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
          exact inv_le_of_inv_le₀ two_pos (by linarith)
        calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
              rw [← Real.exp_add]; norm_num
          _ ≤ 2 * 2 := mul_le_mul he12 he12 (Real.exp_nonneg _) two_pos.le
          _ = 4 := by norm_num
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
    have h2 : 0 < Real.log (Real.log (u + 16)) := Real.log_pos h16
    have hbase_nn : 0 ≤ u * Real.log (u + 2) * Real.log (Real.log (u + 16)) := by positivity
    exact le_mul_of_one_le_right hbase_nn hlog3.le
  obtain ⟨φ, h1, h2, _, h4, h5⟩ :=
    exists_super_klogk_majorant_of_eventually_le monotone_prop35Psi hle
  exact ⟨φ, h1, h2, h4, h5⟩

private lemma meanJumpMoment_eq_of_fin_four (f : ℝ → ℝ) (x : Fin 4 → ℚ) :
    meanJumpMoment f x =
      breakJump f x 0 * (x 0 : ℝ) +
      (breakJump f x 0 + breakJump f x 1) * ((x 1 : ℝ) - (x 0 : ℝ)) +
      (breakJump f x 0 + breakJump f x 1 + breakJump f x 2) * ((x 2 : ℝ) - (x 1 : ℝ)) +
      (breakJump f x 0 + breakJump f x 1 + breakJump f x 2 + breakJump f x 3) *
        ((x 3 : ℝ) - (x 2 : ℝ)) := by
  have hf0 : Finset.univ.filter (· ≤ (0 : Fin 4)) = {0} := by decide
  have hf1 : Finset.univ.filter (· ≤ (1 : Fin 4)) = {0, 1} := by decide
  have hf2 : Finset.univ.filter (· ≤ (2 : Fin 4)) = {0, 1, 2} := by decide
  have hf3 : Finset.univ.filter (· ≤ (3 : Fin 4)) = {0, 1, 2, 3} := by decide
  have hc0 : cumBreakJump f x 0 = breakJump f x 0 := by
    rw [cumBreakJump_def, hf0, Finset.sum_singleton]
  have hc1 : cumBreakJump f x 1 = breakJump f x 0 + breakJump f x 1 := by
    rw [cumBreakJump_def, hf1, Finset.sum_pair (by decide)]
  have hc2 : cumBreakJump f x 2 = breakJump f x 0 + breakJump f x 1 + breakJump f x 2 := by
    rw [cumBreakJump_def, hf2,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_pair (by decide)]; ring
  have hc3 : cumBreakJump f x 3 =
      breakJump f x 0 + breakJump f x 1 + breakJump f x 2 + breakJump f x 3 := by
    rw [cumBreakJump_def, hf3,
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide)]; ring
  rw [meanJumpMoment_def, Fin.sum_univ_four, hc0, hc1, hc2, hc3]
  simp only [Fin.val_zero, ↓reduceDIte, sub_zero, Fin.val_one, one_ne_zero,
    show (1 : ℕ) - 1 = 0 from rfl, Fin.mk_zero, Fin.val_two, OfNat.ofNat_ne_zero,
    show (2 : ℕ) - 1 = 1 from rfl, show (⟨1, _⟩ : Fin 4) = 1 from rfl,
    show (3 : Fin 4).1 = 3 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
    show (⟨2, _⟩ : Fin 4) = 2 from rfl]

/-- Exact evaluation `meanJumpMoment (symRatIntervalDiff 1 2 7) (symRatBreakPts 1 2 7) = 2 / 7`. -/
theorem meanJumpMoment_symRatIntervalDiff_1_2_7 :
    meanJumpMoment (symRatIntervalDiff 1 2 7) (symRatBreakPts 1 2 7) = 2 / 7 := by
  obtain ⟨hj0, hj1, hj2, hj3⟩ :=
    breakJump_symRatIntervalDiff (u := 1) (v := 2) (w := 7) (by omega) (by omega) (by omega)
  obtain ⟨hx0, hx1, hx2, hx3⟩ := symRatBreakPts_apply 1 2 7
  rw [meanJumpMoment_eq_of_fin_four, hj0, hj1, hj2, hj3, hx0, hx1, hx2, hx3]
  push_cast
  norm_num

/-- Constructive witness showing that a piecewise smooth observable with rational breakpoints can
have non-zero prefix-sum moment `meanJumpMoment f x = 2 / 7 ≠ 0` at `q = 0`, yet for a monotone
positive divergent scale `ψ` admitting a super-`K log K` monotone divergent majorant,
`upperNaturalDensity (birkhoffPosGeSet f α 0 (ψ ∘ log)) < 1` almost everywhere on `[0, 1)`. -/
theorem counterexample_thm7_prefixMoment_at_zero :
    let f := symRatIntervalDiff 1 2 7
    let x := symRatBreakPts 1 2 7
    let ψ := prop35Psi
    HasRatBreakDecomp f x (fun _ ↦ 0) ∧
      meanJumpMoment f x = 2 / 7 ∧ meanJumpMoment f x ≠ 0 ∧
      Monotone ψ ∧ (∀ u, 0 < u → 0 < ψ u) ∧ ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) ∧
      (∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ u, 0 < u → ψ u ≤ φ u) ∧
        ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
        Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop) ∧
      (∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        upperNaturalDensity
          (birkhoffPosGeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) < 1) := by
  refine ⟨hasRatBreakDecomp_symRatIntervalDiff (by omega) (by omega) (by omega),
    meanJumpMoment_symRatIntervalDiff_1_2_7,
    by rw [meanJumpMoment_symRatIntervalDiff_1_2_7]; norm_num,
    monotone_prop35Psi, fun _ hu ↦ prop35Psi_pos hu, not_summable_one_div_prop35Psi_succ,
    exists_super_klogk_majorant_prop35Psi, ?_⟩
  obtain ⟨δ, hδ, hae⟩ := ae_restrict_Ico_upperNaturalDensity_symRatIntervalDiff_le
    (u := 1) (v := 2) (w := 7) (by omega) (by omega) (by omega) (by decide) (by decide)
  filter_upwards [hae] with α hα
  exact hα.2.1.trans_lt (by linarith [hδ.1])

/-- Replacing `tailJumpMoment` by the prefix-sum moment `meanJumpMoment` does not imply upper
natural density `1` even at rational phase `q = 0`. -/
theorem not_thm7_prefixMoment_at_zero :
    ¬ (∀ (f : ℝ → ℝ) (ν : ℕ) (x : Fin ν → ℚ) (h : ℝ → ℝ),
        HasRatBreakDecomp f x h →
        (totalBreakJump f x ≠ 0 ∨ meanJumpMoment f x ≠ 0) →
        ∀ (ψ : ℝ → ℝ), Monotone ψ → (∀ u, 0 < u → 0 < ψ u) →
          ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) →
          ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
            upperNaturalDensity
              (birkhoffPosGeSet f α 0 (fun N ↦ ψ (Real.log (N : ℝ)))) = 1) := by
  intro hall
  obtain ⟨hf, _, hmom_ne, hmono, hpos, hdiv, _, hae_lt⟩ :=
    counterexample_thm7_prefixMoment_at_zero
  have hae_eq := hall (symRatIntervalDiff 1 2 7) 4 (symRatBreakPts 1 2 7) (fun _ ↦ 0)
    hf (Or.inr hmom_ne) prop35Psi hmono hpos hdiv
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
  obtain ⟨α, hlt, heq⟩ := (hae_lt.and hae_eq).exists
  exact hlt.ne heq

private lemma shifted_symRatBreakPts_1_2_5 :
    let x₀ := symRatBreakPts 1 2 5
    let x' := shiftedRatBreaks x₀ (-1 / 5)
    let f := fun t : ℝ ↦ symRatIntervalDiff 1 2 5 (t + ((-1 / 5 : ℚ) : ℝ))
    x' 0 = 0 ∧ x' 1 = 2 / 5 ∧ x' 2 = 3 / 5 ∧ x' 3 = 4 / 5 ∧
      breakJump f x' 0 = -1 ∧ breakJump f x' 1 = -1 ∧
      breakJump f x' 2 = 1 ∧ breakJump f x' 3 = 1 := by
  intro x₀ x' f
  have hf₀ : HasRatBreakDecomp (symRatIntervalDiff 1 2 5) x₀ (fun _ ↦ 0) :=
    hasRatBreakDecomp_symRatIntervalDiff (by omega) (by omega) (by omega)
  have hf' := hf₀.translate_rat (-1 / 5)
  have hx'_mono : StrictMono x' := hf'.2.2.1
  let raw : Fin 4 → ℚ := fun k ↦ Int.fract (x₀ k - (-1 / 5))
  let σ : Equiv.Perm (Fin 4) := Tuple.sort raw
  have hraw0 : raw 0 = 2 / 5 := by
    dsimp only [raw, x₀]; rw [(symRatBreakPts_apply 1 2 5).1]; norm_num
  have hraw1 : raw 1 = 3 / 5 := by
    dsimp only [raw, x₀]; rw [(symRatBreakPts_apply 1 2 5).2.1]; norm_num
  have hraw2 : raw 2 = 4 / 5 := by
    dsimp only [raw, x₀]; rw [(symRatBreakPts_apply 1 2 5).2.2.1]; norm_num
  have hraw3 : raw 3 = 0 := by
    dsimp only [raw, x₀]; rw [(symRatBreakPts_apply 1 2 5).2.2.2]; norm_num
  have hraw_val : ∀ k : Fin 4,
      (k = 0 ∧ raw k = 2 / 5) ∨ (k = 1 ∧ raw k = 3 / 5) ∨
      (k = 2 ∧ raw k = 4 / 5) ∨ (k = 3 ∧ raw k = 0) := fun k ↦ by
    fin_cases k
    · exact Or.inl ⟨rfl, hraw0⟩
    · exact Or.inr (Or.inl ⟨rfl, hraw1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hraw2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hraw3⟩))
  have hx'_eq : ∀ i : Fin 4, x' i = raw (σ i) := fun i ↦ by
    dsimp only [x', σ, raw]; rfl
  have hvals : ∀ i : Fin 4,
      x' i = 0 ∨ x' i = 2 / 5 ∨ x' i = 3 / 5 ∨ x' i = 4 / 5 := fun i ↦ by
    rw [hx'_eq i]
    rcases hraw_val (σ i) with ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩ | ⟨_, hr⟩
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))
    · exact Or.inl hr
  have hx'_range : ∀ q ∈ ({0, 2 / 5, 3 / 5, 4 / 5} : Set ℚ), ∃ i : Fin 4, x' i = q := by
    rintro q (rfl | rfl | rfl | rfl)
    · exact ⟨σ.symm 3, by rw [hx'_eq, Equiv.apply_symm_apply, hraw3]⟩
    · exact ⟨σ.symm 0, by rw [hx'_eq, Equiv.apply_symm_apply, hraw0]⟩
    · exact ⟨σ.symm 1, by rw [hx'_eq, Equiv.apply_symm_apply, hraw1]⟩
    · exact ⟨σ.symm 2, by rw [hx'_eq, Equiv.apply_symm_apply, hraw2]⟩
  have hx0_nn : ∀ i : Fin 4, 0 ≤ x' i := fun i ↦ by
    rcases hvals i with h | h | h | h <;> linarith
  have hx3_le : ∀ i : Fin 4, x' i ≤ 4 / 5 := fun i ↦ by
    rcases hvals i with h | h | h | h <;> linarith
  have hx'0 : x' 0 = 0 := by
    obtain ⟨i, hi⟩ := hx'_range 0 (by simp)
    exact le_antisymm ((hx'_mono.monotone (Fin.zero_le i)).trans_eq hi) (hx0_nn 0)
  have hx'3 : x' 3 = 4 / 5 := by
    obtain ⟨i, hi⟩ := hx'_range (4 / 5) (by simp)
    exact le_antisymm (hx3_le 3) (hi.symm.trans_le (hx'_mono.monotone (by omega)))
  have hlt01 : x' 0 < x' 1 := hx'_mono (by decide)
  have hlt12 : x' 1 < x' 2 := hx'_mono (by decide)
  have hlt23 : x' 2 < x' 3 := hx'_mono (by decide)
  have hx'12 : x' 1 = 2 / 5 ∧ x' 2 = 3 / 5 := by
    rcases hvals 1 with h1 | h1 | h1 | h1 <;> rcases hvals 2 with h2 | h2 | h2 | h2
    all_goals try linarith
    exact ⟨h1, h2⟩
  obtain ⟨hj0, hj1, hj2, hj3⟩ :=
    breakJump_symRatIntervalDiff (u := 1) (v := 2) (w := 5) (by omega) (by omega) (by omega)
  have hσ0 : σ 0 = 3 := by
    have h := hx'0; rw [hx'_eq 0] at h
    rcases hraw_val (σ 0) with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ <;> [linarith; linarith;
      linarith; exact hk]
  have hσ1 : σ 1 = 0 := by
    have h := hx'12.1; rw [hx'_eq 1] at h
    rcases hraw_val (σ 1) with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ <;> [exact hk; linarith;
      linarith; linarith]
  have hσ2 : σ 2 = 1 := by
    have h := hx'12.2; rw [hx'_eq 2] at h
    rcases hraw_val (σ 2) with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ <;> [linarith; exact hk;
      linarith; linarith]
  have hσ3 : σ 3 = 2 := by
    have h := hx'3; rw [hx'_eq 3] at h
    rcases hraw_val (σ 3) with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ <;> [linarith; linarith;
      exact hk; linarith]
  have hbj : ∀ i : Fin 4, breakJump f x' i = breakJump (symRatIntervalDiff 1 2 5) x₀ (σ i) :=
    fun i ↦ breakJump_translate_rat (periodic_symRatIntervalDiff 1 2 5) x₀ (-1 / 5) i
  exact ⟨hx'0, hx'12.1, hx'12.2, hx'3,
    by rw [hbj 0, hσ0, hj3], by rw [hbj 1, hσ1, hj0],
    by rw [hbj 2, hσ2, hj1], by rw [hbj 3, hσ3, hj2]⟩

/-- Constructive witness showing that for `h₀ = symRatIntervalDiff 1 2 5` and
`f(t) = h₀(t - 1 / 5)`, `HasRatBreakDecomp f x' 0` holds with both `meanJumpMoment f x' = -1 ≠ 0`
and `tailJumpMoment f x' = 1 ≠ 0` at phase `0`, yet at `q = 1 / 5` and `ψ = prop35Psi`,
`upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ) (ψ ∘ log)) < 1` almost everywhere on `[0, 1)`. -/
theorem counterexample_thm7_unshifted_moment :
    let h₀ := symRatIntervalDiff 1 2 5
    let f := fun t : ℝ ↦ h₀ (t - (1 / 5 : ℝ))
    let x' := shiftedRatBreaks (symRatBreakPts 1 2 5) (-1 / 5)
    let q : ℚ := 1 / 5
    let ψ := prop35Psi
    HasRatBreakDecomp f x' (fun _ ↦ 0) ∧
      meanJumpMoment f x' = -1 ∧ meanJumpMoment f x' ≠ 0 ∧
      tailJumpMoment f x' = 1 ∧ tailJumpMoment f x' ≠ 0 ∧
      Monotone ψ ∧ (∀ u, 0 < u → 0 < ψ u) ∧ ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) ∧
      (∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ u, 0 < u → ψ u ≤ φ u) ∧
        ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
        Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop) ∧
      (∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        upperNaturalDensity
          (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) < 1) := by
  intro h₀ f x' q ψ
  let f₀ := fun t : ℝ ↦ h₀ (t + ((-1 / 5 : ℚ) : ℝ))
  have hf_eq : f = f₀ := by
    ext t; dsimp only [f, f₀]; congr 1; push_cast; ring
  have hf₀_decomp : HasRatBreakDecomp f₀ x' (fun _ ↦ 0) :=
    (hasRatBreakDecomp_symRatIntervalDiff (u := 1) (v := 2) (w := 5)
      (by omega) (by omega) (by omega)).translate_rat (-1 / 5)
  obtain ⟨hx0, hx1, hx2, hx3, hj0, hj1, hj2, hj3⟩ := shifted_symRatBreakPts_1_2_5
  change x' 0 = 0 at hx0; change x' 1 = 2 / 5 at hx1
  change x' 2 = 3 / 5 at hx2; change x' 3 = 4 / 5 at hx3
  change breakJump f₀ x' 0 = -1 at hj0; change breakJump f₀ x' 1 = -1 at hj1
  change breakJump f₀ x' 2 = 1 at hj2; change breakJump f₀ x' 3 = 1 at hj3
  have htail : tailJumpMoment f₀ x' = 1 := by
    rw [tailJumpMoment_eq_sum_breakJump_mul, Fin.sum_univ_four,
      hj0, hj1, hj2, hj3, hx0, hx1, hx2, hx3]
    norm_num
  have hmean : meanJumpMoment f₀ x' = -1 := by
    rw [meanJumpMoment_eq_of_fin_four, hj0, hj1, hj2, hj3, hx0, hx1, hx2, hx3]
    push_cast
    norm_num
  have hf_decomp : HasRatBreakDecomp f x' (fun _ ↦ 0) := hf_eq ▸ hf₀_decomp
  have hmean_f : meanJumpMoment f x' = -1 := hf_eq ▸ hmean
  have htail_f : tailJumpMoment f x' = 1 := hf_eq ▸ htail
  refine ⟨hf_decomp, hmean_f, by rw [hmean_f]; norm_num, htail_f, by rw [htail_f]; norm_num,
    monotone_prop35Psi, fun _ hu ↦ prop35Psi_pos hu, not_summable_one_div_prop35Psi_succ,
    exists_super_klogk_majorant_prop35Psi, ?_⟩
  obtain ⟨δ, hδ, hae⟩ := ae_restrict_Ico_upperNaturalDensity_symRatIntervalDiff_le
    (u := 1) (v := 2) (w := 5) (by omega) (by omega) (by omega) (by decide) (by decide)
  have hset_eq : ∀ α : ℝ,
      birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ))) =
        birkhoffPosGeSet h₀ α 0 (fun N ↦ prop35Psi (Real.log (N : ℝ))) := fun α ↦ by
    have hsh : (fun t : ℝ ↦ f (t + (q : ℝ))) = h₀ := by
      ext t; dsimp only [f, q]; congr 1; push_cast; ring
    dsimp only [ψ]
    rw [birkhoffPosGeSet_translate_rat hf_decomp.1, hsh]
  filter_upwards [hae] with α hα
  rw [hset_eq α]
  exact hα.2.1.trans_lt (by linarith [hδ.1])

/-- Unshifted `tailJumpMoment f x ≠ 0` at `q = 0` does not guarantee upper natural density `1`
across all rational phases `q ∈ ℚ`. -/
theorem not_thm7_unshifted_moment_for_all_rat :
    ¬ (∀ (f : ℝ → ℝ) (ν : ℕ) (x : Fin ν → ℚ) (h : ℝ → ℝ),
        HasRatBreakDecomp f x h →
        (totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0) →
        ∀ (q : ℚ) (ψ : ℝ → ℝ), Monotone ψ → (∀ u, 0 < u → 0 < ψ u) →
          ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) →
          ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
            upperNaturalDensity
              (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1) := by
  intro hall
  obtain ⟨hf, _, _, _, htail_ne, hmono, hpos, hdiv, _, hae_lt⟩ :=
    counterexample_thm7_unshifted_moment
  have hae_eq := hall (fun t : ℝ ↦ symRatIntervalDiff 1 2 5 (t - (1 / 5 : ℝ))) 4
    (shiftedRatBreaks (symRatBreakPts 1 2 5) (-1 / 5)) (fun _ ↦ 0)
    hf (Or.inr htail_ne) (1 / 5) prop35Psi hmono hpos hdiv
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
  obtain ⟨α, hlt, heq⟩ := (hae_lt.and hae_eq).exists
  exact hlt.ne heq

end MomentCounterexamples

/-! ### 2. Theorem 1 (`\label{ThmUpperDensDiscFunctions}`): Divergent and Convergent Halves -/

section Theorem1

/-- For every `IsPiecewiseSmoothRatDisc f`, `q : ℚ`, and monotone positive `ψ` with
`∑ 1 / ψ(k + 1) = ∞`, both `birkhoffPosGeSet` and `birkhoffNegLeSet` have strictly positive upper
natural density for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_piecewiseSmoothRatDisc_upperNaturalDensity_pos {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  obtain ⟨_, _, _, hdecomp⟩ := hf
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_pos hdecomp q hψ_mono hψ_pos hψ_div

/-- Positive-upper-density corollary for `IsPiecewiseSmoothRatDisc f` when `ψ` is monotone,
positive, has divergent reciprocal series, and satisfies `ψ(K) / (K log K) → ∞`. -/
theorem ae_restrict_Ico_piecewiseSmoothRatDisc_upperNaturalDensity_pos_of_tendsto {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (hψ_tend : Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  obtain ⟨_, _, _, hdecomp⟩ := hf
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_of_tendsto hdecomp q
    hψ_mono hψ_pos hψ_div hψ_tend

/-- Positive-upper-density corollary for `IsPiecewiseSmoothRatDisc f` when `ψ` is monotone,
positive, and satisfies `ψ(u) = O(iteratedLogBenchmark u)`. -/
theorem ae_restrict_Ico_piecewiseSmoothRatDisc_upperNaturalDensity_pos_of_eventually_le
    {f : ℝ → ℝ} (hf : IsPiecewiseSmoothRatDisc f) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_le : ∃ C > 0, ∀ᶠ u : ℝ in atTop, ψ u ≤ C * iteratedLogBenchmark u) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      0 < upperNaturalDensity
        (birkhoffPosGeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) ∧
      0 < upperNaturalDensity
        (birkhoffNegLeSet f α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) := by
  obtain ⟨_, _, _, hdecomp⟩ := hf
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_pos_of_eventually_le hdecomp q
    hψ_mono hψ_pos hψ_le

private lemma ae_restrict_Ico_irrational_main :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
  have hsub : {α : ℝ | ¬ (α ∈ Set.Ico (0 : ℝ) 1 → Irrational α)} ⊆
      Set.range (Rat.cast : ℚ → ℝ) := fun α hα ↦ by
    push Not at hα; obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hα.2; exact ⟨q, hq.symm⟩
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

private lemma tendsto_cfScaleIndex_atTop_main {α : ℝ} (hα : Irrational α) :
    Tendsto (cfScaleIndex α) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K₁
  refine ⟨max 1 (convDen α K₁), fun M hM ↦ ?_⟩
  obtain ⟨_, _, hlt⟩ := cfScaleIndex_spec hα ((le_max_left 1 _).trans hM)
  have hMq : convDen α K₁ ≤ M := (le_max_right 1 _).trans hM
  by_contra hnot
  have hK₁L : (K₁ : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hq_mono := convDen_mono_of_le_cfLength (Nat.lt_of_not_ge hnot).le hK₁L
  omega

/-- For every `IsPiecewiseSmoothRatDisc f`, `q : ℚ`, and monotone positive `ψ` with
`∑ 1 / ψ(k + 1) < ∞`, there exists `c > 0` such that for almost every `α ∈ [0, 1)` the exceedance
set `{N ≥ 1 | |S_N(f, α, q)| ≥ ψ(log N) + c log N log(log N)}` is finite. -/
theorem exists_const_ae_restrict_Ico_piecewiseSmoothRatDisc_finite {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_sum : Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∃ c > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {N : ℕ | 1 ≤ N ∧
        ψ (Real.log (N : ℝ)) + c * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          |periodicBirkhoffSum f α (q : ℝ) N|}.Finite := by
  have hf_per : Function.Periodic f 1 := let ⟨_, _, _, hd⟩ := hf; hd.1
  have hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1) := hf.boundedVariationOn_Icc
  let V_f : ℝ := max 1 (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal
  have hVf_ge1 : 1 ≤ V_f := le_max_left _ _
  have hVf_pos : 0 < V_f := zero_lt_one.trans_le hVf_ge1
  have hvar_le_Vf : (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal ≤ V_f := le_max_right _ _
  let c₁ : ℝ := 1 / V_f
  let c₂ : ℝ := 1 / 2
  let c : ℝ := 17 * V_f
  have hc₁_pos : 0 < c₁ := div_pos one_pos hVf_pos
  have hc₂_pos : 0 < c₂ := by norm_num
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let ψ_tilde : ℕ → ℝ := fun k ↦ c₁ * ψ (c₂ * (k : ℝ))
  have hψt_pos : ∀ k : ℕ, 1 ≤ k → 0 < ψ_tilde k := fun k hk ↦
    mul_pos hc₁_pos (hψ_pos _ (mul_pos hc₂_pos (Nat.cast_pos.mpr hk)))
  have hψt_sum : Summable (fun k : ℕ ↦ 1 / ψ_tilde (k + 1)) := by
    have h := summable_inv_comp_mul_of_monotone hψ_mono hψ_pos hψ_sum hc₁_pos hc₂_pos
    simpa only [ψ_tilde, Nat.cast_add, Nat.cast_one] using h
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [ae_restrict_Ico_irrational_main,
    GenContFract.ae_restrict_Ico_tendsto_log_convDen_div,
    GenContFract.ae_restrict_Ico_tendsto_trimmedPartQuotSum_div,
    ae_restrict_Ico_finite_mod_cfPartQuotNat_gt hψt_pos hψt_sum 1 1 0 0]
    with α hα hkl hdv hfin_bb
  have hbb_ev : ∀ᶠ K : ℕ in atTop, (cfPartQuotNat α K : ℝ) ≤ ψ_tilde K := by
    rw [eventually_atTop]
    obtain ⟨K₁, hK₁⟩ := hfin_bb.bddAbove
    refine ⟨K₁ + 1, fun K hK ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hmem : K ∈ {K : ℕ | 1 ≤ K ∧ K % 1 = 0 % 1 ∧ convDen α (K - 1) % 1 = 0 % 1 ∧
        ψ_tilde K < (cfPartQuotNat α K : ℝ)} :=
      ⟨by omega, Nat.mod_one _, Nat.mod_one _, hgt⟩
    have := hK₁ hmem
    omega
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hbb_ev
  let M_α : ℝ := ∑ i ∈ Finset.Icc 1 K₁, (cfPartQuotNat α i : ℝ)
  have hM_nn : 0 ≤ M_α := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmax_le : ∀ {K K₀ : ℕ}, 1 ≤ K → K₀ ∈ Finset.Icc 1 K →
      (cfPartQuotNat α K₀ : ℝ) ≤ ψ_tilde K + M_α := fun {K K₀} hK hK₀ ↦ by
    obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀
    by_cases hge : K₁ ≤ K₀
    · have h1 : (cfPartQuotNat α K₀ : ℝ) ≤ ψ_tilde K₀ := hK₁ K₀ hge
      have h2 : ψ_tilde K₀ ≤ ψ_tilde K := mul_le_mul_of_nonneg_left
        (hψ_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK₀K) hc₂_pos.le)) hc₁_pos.le
      linarith
    · have hmem_Icc : K₀ ∈ Finset.Icc 1 K₁ := Finset.mem_Icc.mpr ⟨hK₀1, by omega⟩
      have hle_sum : (cfPartQuotNat α K₀ : ℝ) ≤ M_α :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hmem_Icc
      have hψt_nn : 0 ≤ ψ_tilde K := (hψt_pos K hK).le
      linarith
  have hkl_ev : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log (convDen α k : ℝ) / (k : ℝ) :=
    (hkl.eventually (lt_mem_nhds GenContFract.one_lt_khintchineLevyConst)).mono fun _ h ↦ h.le
  have hdv_ev : ∀ᶠ K : ℕ in atTop,
      (GenContFract.trimmedPartQuotSum α K : ℝ) ≤ 4 * (K : ℝ) * Real.log (K : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h; linarith
    have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2_ge
    refine ((hdv.eventually (gt_mem_nhds one_lt_two)).and (eventually_ge_atTop 2)).mono
      fun K ⟨h2, hK2⟩ ↦ ?_
    have hden_pos : 0 < (K : ℝ) * Real.log (K : ℝ) / Real.log 2 :=
      div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hK2)))
        hlog2_pos
    have hlt := (div_lt_iff₀ hden_pos).mp h2
    have h2div : 2 / Real.log 2 ≤ 4 := by rw [div_le_iff₀ hlog2_pos]; linarith
    have hKL_nn : 0 ≤ (K : ℝ) * Real.log (K : ℝ) :=
      mul_nonneg (Nat.cast_nonneg K) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
    calc (GenContFract.trimmedPartQuotSum α K : ℝ)
        ≤ (2 / Real.log 2) * ((K : ℝ) * Real.log (K : ℝ)) := by
          linarith [show 2 * ((K : ℝ) * Real.log (K : ℝ) / Real.log 2) =
            (2 / Real.log 2) * ((K : ℝ) * Real.log (K : ℝ)) by ring]
      _ ≤ 4 * ((K : ℝ) * Real.log (K : ℝ)) := mul_le_mul_of_nonneg_right h2div hKL_nn
      _ = 4 * (K : ℝ) * Real.log (K : ℝ) := by ring
  obtain ⟨k_KL, hk_KL⟩ := eventually_atTop.mp hkl_ev
  obtain ⟨K_DV, hK_DV⟩ := eventually_atTop.mp hdv_ev
  have hscale_ev : ∀ᶠ N : ℕ in atTop, max 2 (max (k_KL + 1) K_DV) ≤ cfScaleIndex α N :=
    (tendsto_cfScaleIndex_atTop_main hα).eventually_ge_atTop _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hscale_ev
  let N_max : ℕ := max N₁ (⌈Real.exp (max 4 (M_α + 1))⌉₊ + 1)
  refine (Set.finite_Iio N_max).subset fun N ⟨hN1, hge⟩ ↦ ?_
  rw [Set.mem_Iio]
  by_contra hN_ge
  have hN_big : N_max ≤ N := not_lt.mp hN_ge
  have hK_ge : max 2 (max (k_KL + 1) K_DV) ≤ cfScaleIndex α N :=
    hN₁ N ((le_max_left _ _).trans hN_big)
  let K : ℕ := cfScaleIndex α N
  have hK2 : 2 ≤ K := (le_max_left 2 _).trans hK_ge
  have hK1 : 1 ≤ K := by omega
  have hk_KL_le : k_KL ≤ K - 1 := by
    have : k_KL + 1 ≤ K := ((le_max_left _ _).trans (le_max_right 2 _)).trans hK_ge
    omega
  have hK_DV_le : K_DV ≤ K :=
    ((le_max_right _ _).trans (le_max_right 2 _)).trans hK_ge
  obtain ⟨_, hq_le_N, hN_lt_q⟩ := cfScaleIndex_spec hα hN1
  change convDen α (K - 1) ≤ N at hq_le_N
  change N < convDen α K at hN_lt_q
  have hN_exp : Real.exp (max 4 (M_α + 1)) < (N : ℝ) := by
    have hlt_nat : ⌈Real.exp (max 4 (M_α + 1))⌉₊ < N := by
      have : ⌈Real.exp (max 4 (M_α + 1))⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN_big
      omega
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hlt_nat)
  have hlogN_gt : max 4 (M_α + 1) < Real.log (N : ℝ) := by
    rw [← Real.log_exp (max 4 (M_α + 1))]
    exact Real.log_lt_log (Real.exp_pos _) hN_exp
  have hlogN_gt4 : 4 < Real.log (N : ℝ) := (le_max_left 4 _).trans_lt hlogN_gt
  have hlogN_gtM : M_α + 1 < Real.log (N : ℝ) := (le_max_right 4 _).trans_lt hlogN_gt
  have hllogN_gt1 : 1 < Real.log (Real.log (N : ℝ)) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
      rw [Real.log_inv] at h; linarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_two]
      linarith
    exact hlog4.trans (Real.log_lt_log (by norm_num) hlogN_gt4)
  have hK_le_2logN : (K : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hkm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((K - 1 : ℕ) : ℝ) ≤ Real.log (convDen α (K - 1) : ℝ) := by
      have h := (le_div_iff₀ hkm1_pos).mp (hk_KL (K - 1) hk_KL_le)
      linarith
    have hq_pos : (0 : ℝ) < (convDen α (K - 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_convDen hα (K - 1))
    have h2 : Real.log (convDen α (K - 1) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hq_pos (Nat.cast_le.mpr hq_le_N)
    have h3 : (K : ℝ) ≤ 2 * ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * (K - 1))
    linarith
  have hlogK_le : Real.log (K : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hsq : (K : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 :=
      hK_le_2logN.trans (by nlinarith : 2 * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2)
    calc Real.log (K : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ 2) := Real.log_le_log hK_pos hsq
      _ = 2 * Real.log (Real.log (N : ℝ)) := by rw [Real.log_pow, Nat.cast_two]
  obtain ⟨K₀, hK₀, _, htrim_eq⟩ :=
    GenContFract.exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α hK1
  have hsum_split : (∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ)) =
      (cfPartQuotNat α K₀ : ℝ) + (GenContFract.trimmedPartQuotSum α K : ℝ) := by
    have hnat := (Finset.sum_erase_add (Finset.Icc 1 K) (cfPartQuotNat α) hK₀).symm
    rw [← htrim_eq] at hnat
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_sum, Nat.cast_add, add_comm] at hcast
    exact hcast
  have hdk := abs_periodicBirkhoffSum_le_mul_sum_cfPartQuotNat hf_per hf_bv hα hN_lt_q (q : ℝ)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hbirk_le : |periodicBirkhoffSum f α (q : ℝ) N| ≤
      V_f * (ψ_tilde K + M_α + (GenContFract.trimmedPartQuotSum α K : ℝ)) := by
    calc |periodicBirkhoffSum f α (q : ℝ) N|
        ≤ V_f * ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
          hdk.trans (mul_le_mul_of_nonneg_right hvar_le_Vf hsum_nn)
      _ = V_f * ((cfPartQuotNat α K₀ : ℝ) + (GenContFract.trimmedPartQuotSum α K : ℝ)) := by
          rw [hsum_split]
      _ ≤ V_f * (ψ_tilde K + M_α + (GenContFract.trimmedPartQuotSum α K : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hmax_le hK1 hK₀]) hVf_pos.le
  have hterm1 : V_f * ψ_tilde K ≤ ψ (Real.log (N : ℝ)) := by
    have h1 : V_f * ψ_tilde K = ψ ((1 / 2 : ℝ) * (K : ℝ)) := by
      dsimp only [ψ_tilde, c₁, c₂]; field_simp [hVf_pos.ne']
    rw [h1]
    exact hψ_mono (by linarith)
  have hterm2 : V_f * M_α < V_f * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
    have hM_lt : M_α < Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
      nlinarith [hM_nn, hlogN_gtM, hllogN_gt1]
    calc V_f * M_α < V_f * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          mul_lt_mul_of_pos_left hM_lt hVf_pos
      _ = V_f * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by ring
  have hterm3 : V_f * (GenContFract.trimmedPartQuotSum α K : ℝ) ≤
      16 * V_f * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hK1)
    have hprod_le : (K : ℝ) * Real.log (K : ℝ) ≤
        4 * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
      have := mul_le_mul hK_le_2logN hlogK_le hlogK_nn (by linarith)
      linarith
    have htrim_le : (GenContFract.trimmedPartQuotSum α K : ℝ) ≤
        16 * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
      calc (GenContFract.trimmedPartQuotSum α K : ℝ)
          ≤ 4 * ((K : ℝ) * Real.log (K : ℝ)) := by
            linarith [hK_DV K hK_DV_le]
        _ ≤ 4 * (4 * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod_le (by norm_num)
        _ = 16 * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by ring
    calc V_f * (GenContFract.trimmedPartQuotSum α K : ℝ)
        ≤ V_f * (16 * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left htrim_le hVf_pos.le
      _ = 16 * V_f * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by ring
  have hstrict : |periodicBirkhoffSum f α (q : ℝ) N| <
      ψ (Real.log (N : ℝ)) + c * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
    dsimp only [c]; linarith
  exact not_le_of_gt hstrict hge

end Theorem1

/-! ### 3. Corollary 2 (`\label{special_fct_dens_1}`) and Kronecker Discrepancy -/

section Corollary2

private lemma boundedVariationOn_zero_Ico :
    BoundedVariationOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ico (0 : ℝ) 1) := by
  refine ne_top_of_le_ne_top ENNReal.zero_ne_top (iSup_le fun _ ↦ ?_)
  simp

private lemma boundedVariationOn_one_Ico :
    BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ico (0 : ℝ) 1) := by
  refine ne_top_of_le_ne_top ENNReal.zero_ne_top (iSup_le fun _ ↦ ?_)
  simp

private lemma strictMono_pair_rat {x₀ x₁ : ℚ} (hlt : x₀ < x₁) :
    StrictMono (![x₀, x₁] : Fin 2 → ℚ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact hlt
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

/-- Explicit `1`-breakpoint `HasRatBreakDecomp` witness for the classical sawtooth observable
`t ↦ Int.fract t - 1 / 2` with breakpoint `![0]` and derivative `1`. -/
theorem hasRatBreakDecomp_sawtooth :
    HasRatBreakDecomp (fun t ↦ Int.fract t - 1 / 2) (![0] : Fin 1 → ℚ) (fun _ ↦ 1) := by
  have hper : Function.Periodic (fun t : ℝ ↦ Int.fract t - 1 / 2) 1 := fun t ↦ by
    simp [Int.fract_add_one]
  have hsmono : StrictMono (![0] : Fin 1 → ℚ) := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  have hmem : ∀ i : Fin 1, (0 : ℝ) ≤ ((![0] : Fin 1 → ℚ) i : ℝ) ∧
      ((![0] : Fin 1 → ℚ) i : ℝ) < 1 := fun i ↦ by
    fin_cases i; norm_num
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 1, t ≠ ((![0] : Fin 1 → ℚ) i : ℝ)) →
      HasDerivAt (fun u : ℝ ↦ Int.fract u - 1 / 2) 1 t := fun t ht hne ↦ by
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by simpa using (hne 0).symm)
    have heq : (fun u : ℝ ↦ Int.fract u - 1 / 2) =ᶠ[𝓝 t] fun u ↦ u - 1 / 2 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht.2) fun u hu ↦ by
        dsimp only; rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
    exact ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).congr_of_eventuallyEq heq
  refine ⟨hper, le_rfl, hsmono, hmem,
    fun t ht hne ↦ (hderiv t ht hne).differentiableAt,
    boundedVariationOn_one_Ico,
    fun t ht hne ↦ (hderiv t ht hne).deriv,
    0, 1 / 2, -1 / 2, ?_, ?_, by norm_num⟩
  · simp only [Matrix.cons_val_zero, Rat.cast_zero]
    have heq : (fun u : ℝ ↦ Int.fract u - 1 / 2) =ᶠ[𝓝[<] (0 : ℝ)] fun u ↦ u + 1 / 2 :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)) fun u hu ↦ by
        dsimp only
        have hfr : Int.fract u = u + 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2], ⟨-1, by push_cast; ring⟩⟩
        rw [hfr]; ring
    have hcont : ContinuousAt (fun u : ℝ ↦ u + 1 / 2) 0 :=
      continuousAt_id.add continuousAt_const
    exact (tendsto_congr' heq).mpr
      (by simpa [one_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
  · simp only [Matrix.cons_val_zero, Rat.cast_zero]
    have heq : (fun u : ℝ ↦ Int.fract u - 1 / 2) =ᶠ[𝓝[>] (0 : ℝ)] fun u ↦ u - 1 / 2 :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun u hu ↦ by
        dsimp only; rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
    have hcont : ContinuousAt (fun u : ℝ ↦ u - 1 / 2) 0 :=
      continuousAt_id.sub continuousAt_const
    have hlim : Tendsto (fun u : ℝ ↦ u - 1 / 2) (𝓝[>] (0 : ℝ)) (𝓝 (-1 / 2)) := by
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
      norm_num
    exact (tendsto_congr' heq).mpr hlim

private lemma hasRatBreakDecomp_indicator_Ico_lt_one {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1) :
    HasRatBreakDecomp
      (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
      (![a, b] : Fin 2 → ℚ) (fun _ ↦ 0) := by
  let f : ℝ → ℝ :=
    fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ))
  have hper : Function.Periodic f 1 := fun t ↦ by dsimp only [f]; rw [Int.fract_add_one]
  have hsmono : StrictMono (![a, b] : Fin 2 → ℚ) := strictMono_pair_rat (Rat.cast_lt.mp hab)
  have hmem : ∀ i : Fin 2, (0 : ℝ) ≤ ((![a, b] : Fin 2 → ℚ) i : ℝ) ∧
      ((![a, b] : Fin 2 → ℚ) i : ℝ) < 1 := fun i ↦ by
    fin_cases i
    · exact ⟨ha, hab.trans hb⟩
    · exact ⟨ha.trans hab.le, hb⟩
  have h_on_ab : ∀ u ∈ Set.Ioo (a : ℝ) (b : ℝ), f u = 1 - ((b : ℝ) - (a : ℝ)) := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨ha.trans hu.1.le, hu.2.trans hb⟩,
      Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hu.1.le, hu.2⟩), Pi.one_apply]
  have h_on_b1 : ∀ u ∈ Set.Ioo (b : ℝ) 1, f u = -((b : ℝ) - (a : ℝ)) := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨(ha.trans hab.le).trans hu.1.le, hu.2⟩,
      Set.indicator_of_notMem (fun h ↦ not_lt_of_ge (Set.mem_Ico.mp h).2.le hu.1), zero_sub]
  have h_on_left : ∀ u ∈ Set.Ioo ((b : ℝ) - 1) (a : ℝ), f u = -((b : ℝ) - (a : ℝ)) :=
    fun u hu ↦ by
      dsimp only [f]
      rcases lt_or_ge u 0 with hun | hu0
      · have hfr : Int.fract u = u + 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hun], ⟨-1, by push_cast; ring⟩⟩
        rw [hfr, Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Ico.mp h).2, hu.1]),
          zero_sub]
      · rw [Int.fract_eq_self.mpr ⟨hu0, (hu.2.trans hab).trans hb⟩,
          Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Ico.mp h).1, hu.2]), zero_sub]
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 2, t ≠ ((![a, b] : Fin 2 → ℚ) i : ℝ)) →
      HasDerivAt f 0 t := fun t ht hne ↦ by
    have hta : t ≠ (a : ℝ) := by simpa using hne 0
    have htb : t ≠ (b : ℝ) := by simpa using hne 1
    rcases lt_or_gt_of_ne hta with hlt_a | hgt_a
    · exact (hasDerivAt_const t (-((b : ℝ) - (a : ℝ)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [ht.1]) hlt_a) h_on_left)
    · rcases lt_or_gt_of_ne htb with hlt_b | hgt_b
      · exact (hasDerivAt_const t (1 - ((b : ℝ) - (a : ℝ)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hgt_a hlt_b) h_on_ab)
      · exact (hasDerivAt_const t (-((b : ℝ) - (a : ℝ)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hgt_b ht.2) h_on_b1)
  refine ⟨hper, by omega, hsmono, hmem,
    fun t ht hne ↦ (hderiv t ht hne).differentiableAt,
    boundedVariationOn_zero_Ico,
    fun t ht hne ↦ (hderiv t ht hne).deriv,
    1, 1 - ((b : ℝ) - (a : ℝ)), -((b : ℝ) - (a : ℝ)), ?_, ?_, by linarith⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun u hu ↦ (h_on_ab u hu).symm)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb) fun u hu ↦ (h_on_b1 u hu).symm)

private lemma hasRatBreakDecomp_indicator_Icc_lt_one {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1) :
    HasRatBreakDecomp
      (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
      (![a, b] : Fin 2 → ℚ) (fun _ ↦ 0) := by
  let f : ℝ → ℝ :=
    fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ))
  have hper : Function.Periodic f 1 := fun t ↦ by dsimp only [f]; rw [Int.fract_add_one]
  have hsmono : StrictMono (![a, b] : Fin 2 → ℚ) := strictMono_pair_rat (Rat.cast_lt.mp hab)
  have hmem : ∀ i : Fin 2, (0 : ℝ) ≤ ((![a, b] : Fin 2 → ℚ) i : ℝ) ∧
      ((![a, b] : Fin 2 → ℚ) i : ℝ) < 1 := fun i ↦ by
    fin_cases i
    · exact ⟨ha, hab.trans hb⟩
    · exact ⟨ha.trans hab.le, hb⟩
  have h_on_ab : ∀ u ∈ Set.Ioo (a : ℝ) (b : ℝ), f u = 1 - ((b : ℝ) - (a : ℝ)) := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨ha.trans hu.1.le, hu.2.trans hb⟩,
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hu.1.le, hu.2.le⟩), Pi.one_apply]
  have h_on_b1 : ∀ u ∈ Set.Ioo (b : ℝ) 1, f u = -((b : ℝ) - (a : ℝ)) := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨(ha.trans hab.le).trans hu.1.le, hu.2⟩,
      Set.indicator_of_notMem (fun h ↦ not_lt_of_ge (Set.mem_Icc.mp h).2 hu.1), zero_sub]
  have h_on_left : ∀ u ∈ Set.Ioo ((b : ℝ) - 1) (a : ℝ), f u = -((b : ℝ) - (a : ℝ)) :=
    fun u hu ↦ by
      dsimp only [f]
      rcases lt_or_ge u 0 with hun | hu0
      · have hfr : Int.fract u = u + 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith [hu.1], by linarith [hun], ⟨-1, by push_cast; ring⟩⟩
        rw [hfr, Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).2, hu.1]),
          zero_sub]
      · rw [Int.fract_eq_self.mpr ⟨hu0, (hu.2.trans hab).trans hb⟩,
          Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).1, hu.2]), zero_sub]
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 2, t ≠ ((![a, b] : Fin 2 → ℚ) i : ℝ)) →
      HasDerivAt f 0 t := fun t ht hne ↦ by
    have hta : t ≠ (a : ℝ) := by simpa using hne 0
    have htb : t ≠ (b : ℝ) := by simpa using hne 1
    rcases lt_or_gt_of_ne hta with hlt_a | hgt_a
    · exact (hasDerivAt_const t (-((b : ℝ) - (a : ℝ)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [ht.1]) hlt_a) h_on_left)
    · rcases lt_or_gt_of_ne htb with hlt_b | hgt_b
      · exact (hasDerivAt_const t (1 - ((b : ℝ) - (a : ℝ)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hgt_a hlt_b) h_on_ab)
      · exact (hasDerivAt_const t (-((b : ℝ) - (a : ℝ)))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds hgt_b ht.2) h_on_b1)
  refine ⟨hper, by omega, hsmono, hmem,
    fun t ht hne ↦ (hderiv t ht hne).differentiableAt,
    boundedVariationOn_zero_Ico,
    fun t ht hne ↦ (hderiv t ht hne).deriv,
    1, 1 - ((b : ℝ) - (a : ℝ)), -((b : ℝ) - (a : ℝ)), ?_, ?_, by linarith⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun u hu ↦ (h_on_ab u hu).symm)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb) fun u hu ↦ (h_on_b1 u hu).symm)

private lemma hasRatBreakDecomp_indicator_eq_one {a : ℚ}
    (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) :
    HasRatBreakDecomp
      (fun t ↦ (Set.Ico (a : ℝ) 1).indicator 1 (Int.fract t) - (1 - (a : ℝ)))
      (![0, a] : Fin 2 → ℚ) (fun _ ↦ 0) := by
  let f : ℝ → ℝ := fun t ↦ (Set.Ico (a : ℝ) 1).indicator 1 (Int.fract t) - (1 - (a : ℝ))
  have hper : Function.Periodic f 1 := fun t ↦ by dsimp only [f]; rw [Int.fract_add_one]
  have hsmono : StrictMono (![0, a] : Fin 2 → ℚ) := strictMono_pair_rat (Rat.cast_pos.mp ha0)
  have hmem : ∀ i : Fin 2, (0 : ℝ) ≤ ((![0, a] : Fin 2 → ℚ) i : ℝ) ∧
      ((![0, a] : Fin 2 → ℚ) i : ℝ) < 1 := fun i ↦ by
    fin_cases i
    · norm_num
    · exact ⟨ha0.le, ha1⟩
  have h_on_0a : ∀ u ∈ Set.Ioo (0 : ℝ) (a : ℝ), f u = -(1 - (a : ℝ)) := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨hu.1.le, hu.2.trans ha1⟩,
      Set.indicator_of_notMem (fun h ↦ not_lt_of_ge (Set.mem_Ico.mp h).1 hu.2), zero_sub]
  have h_on_a1 : ∀ u ∈ Set.Ioo (a : ℝ) 1, f u = (a : ℝ) := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨(ha0.trans hu.1).le, hu.2⟩,
      Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hu.1.le, hu.2⟩), Pi.one_apply]
    ring
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 2, t ≠ ((![0, a] : Fin 2 → ℚ) i : ℝ)) →
      HasDerivAt f 0 t := fun t ht hne ↦ by
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by simpa using (hne 0).symm)
    have hta : t ≠ (a : ℝ) := by simpa using hne 1
    rcases lt_or_gt_of_ne hta with hlt_a | hgt_a
    · exact (hasDerivAt_const t (-(1 - (a : ℝ)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht0 hlt_a) h_on_0a)
    · exact (hasDerivAt_const t (a : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt_a ht.2) h_on_a1)
  refine ⟨hper, by omega, hsmono, hmem,
    fun t ht hne ↦ (hderiv t ht hne).differentiableAt,
    boundedVariationOn_zero_Ico,
    fun t ht hne ↦ (hderiv t ht hne).deriv,
    1, -(1 - (a : ℝ)), (a : ℝ), ?_, ?_, by linarith⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT ha0) fun u hu ↦ (h_on_0a u hu).symm)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT ha1) fun u hu ↦ (h_on_a1 u hu).symm)

/-- Explicit `2`-breakpoint `HasRatBreakDecomp` existence for every non-trivial rational-endpoint
`Set.Ico` local discrepancy observable (`0 ≤ a < b ≤ 1`, `b - a < 1`). -/
theorem exists_hasRatBreakDecomp_localDiscrepancy_Ico {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) :
    ∃ x : Fin 2 → ℚ,
      HasRatBreakDecomp
        (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
        x (fun _ ↦ 0) := by
  rcases lt_or_eq_of_le hb with hblt | hbeq
  · exact ⟨![a, b], hasRatBreakDecomp_indicator_Ico_lt_one ha hab hblt⟩
  · have ha_pos : 0 < (a : ℝ) := by linarith
    have ha_lt1 : (a : ℝ) < 1 := by linarith
    refine ⟨![0, a], ?_⟩
    simpa only [hbeq] using hasRatBreakDecomp_indicator_eq_one ha_pos ha_lt1

/-- Explicit `2`-breakpoint `HasRatBreakDecomp` existence for every non-trivial rational-endpoint
`Set.Icc` local discrepancy observable (`0 ≤ a < b ≤ 1`, `b - a < 1`). -/
theorem exists_hasRatBreakDecomp_localDiscrepancy_Icc {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) :
    ∃ x : Fin 2 → ℚ,
      HasRatBreakDecomp
        (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
        x (fun _ ↦ 0) := by
  rcases lt_or_eq_of_le hb with hblt | hbeq
  · exact ⟨![a, b], hasRatBreakDecomp_indicator_Icc_lt_one ha hab hblt⟩
  · have ha_pos : 0 < (a : ℝ) := by linarith
    have ha_lt1 : (a : ℝ) < 1 := by linarith
    have hfn_eq :
        (fun t ↦ (Set.Icc (a : ℝ) 1).indicator (1 : ℝ → ℝ) (Int.fract t) - (1 - (a : ℝ))) =
          fun t ↦ (Set.Ico (a : ℝ) 1).indicator (1 : ℝ → ℝ) (Int.fract t) - (1 - (a : ℝ)) := by
      ext t
      have hlt1 : Int.fract t < 1 := Int.fract_lt_one t
      have hmem_iff : Int.fract t ∈ Set.Icc (a : ℝ) 1 ↔ Int.fract t ∈ Set.Ico (a : ℝ) 1 :=
        ⟨fun h ↦ ⟨h.1, hlt1⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩
      by_cases hm : Int.fract t ∈ Set.Ico (a : ℝ) 1
      · rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), Set.indicator_of_notMem hm]
    refine ⟨![0, a], ?_⟩
    simpa only [hbeq, hfn_eq] using hasRatBreakDecomp_indicator_eq_one ha_pos ha_lt1

/-- Explicit `2`-breakpoint `HasRatBreakDecomp` witness for Ralston's `1/2`-discrepancy observable
`t ↦ 1_{[0, 1/2)}(Int.fract t) - 1_{[1/2, 1)}(Int.fract t)` on `![0, 1 / 2]`. -/
theorem hasRatBreakDecomp_ralston :
    HasRatBreakDecomp
      (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
        (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t))
      (![0, 1 / 2] : Fin 2 → ℚ) (fun _ ↦ 0) := by
  let f : ℝ → ℝ := fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
    (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t)
  have hper : Function.Periodic f 1 := fun t ↦ by dsimp only [f]; rw [Int.fract_add_one]
  have hsmono : StrictMono (![0, 1 / 2] : Fin 2 → ℚ) := strictMono_pair_rat (by norm_num)
  have hmem : ∀ i : Fin 2, (0 : ℝ) ≤ ((![0, 1 / 2] : Fin 2 → ℚ) i : ℝ) ∧
      ((![0, 1 / 2] : Fin 2 → ℚ) i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> norm_num
  have h_lo : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), f u = 1 := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨hu.1.le, by linarith [hu.2]⟩,
      Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hu.1.le, hu.2⟩),
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Ico.mp h).1, hu.2]),
      Pi.one_apply, sub_zero]
  have h_hi : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1, f u = -1 := fun u hu ↦ by
    dsimp only [f]
    rw [Int.fract_eq_self.mpr ⟨by linarith [hu.1], hu.2⟩,
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Ico.mp h).2, hu.1]),
      Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hu.1.le, hu.2⟩), Pi.one_apply, zero_sub]
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 2, t ≠ ((![0, 1 / 2] : Fin 2 → ℚ) i : ℝ)) →
      HasDerivAt f 0 t := fun t ht hne ↦ by
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by simpa using (hne 0).symm)
    have hth : t ≠ (1 / 2 : ℝ) := by simpa using hne 1
    rcases lt_or_gt_of_ne hth with hlt | hgt
    · exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht0 hlt) h_lo)
    · exact (hasDerivAt_const t (-1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt ht.2) h_hi)
  refine ⟨hper, by omega, hsmono, hmem,
    fun t ht hne ↦ (hderiv t ht hne).differentiableAt,
    boundedVariationOn_zero_Ico,
    fun t ht hne ↦ (hderiv t ht hne).deriv,
    1, 1, -1, ?_, ?_, by norm_num⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2))
        fun u hu ↦ (h_lo u hu).symm)
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))
        fun u hu ↦ (h_hi u hu).symm)

/-- For all `q : ℚ`, when `ψ` is monotone and positive with `∑ 1 / ψ(k + 1) = ∞`, both
`birkhoffPosGeSet` and `birkhoffNegLeSet` of the sawtooth observable `t ↦ Int.fract t - 1 / 2`
have upper natural density `1` for almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_sawtooth_upperNaturalDensity_eq_one (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet (fun t ↦ Int.fract t - 1 / 2) α (q : ℝ)
          (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet (fun t ↦ Int.fract t - 1 / 2) α (q : ℝ)
          (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 :=
  ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two hasRatBreakDecomp_sawtooth
    (by omega) q hψ_mono hψ_pos hψ_div

/-- For all rational endpoints `0 ≤ a < b ≤ 1` with `b - a < 1` and all `q : ℚ`, when `ψ` is
monotone and positive with `∑ 1 / ψ(k + 1) = ∞`, both exceedance sets of
`t ↦ 1_{[a, b]}(Int.fract t) - (b - a)` have upper natural density `1` for almost every
`α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_localDiscrepancy_Icc_upperNaturalDensity_eq_one {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet
          (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet
          (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  obtain ⟨x, hx⟩ := exists_hasRatBreakDecomp_localDiscrepancy_Icc ha hab hb hlen
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two hx le_rfl q
    hψ_mono hψ_pos hψ_div

/-- For all rational endpoints `0 ≤ a < b ≤ 1` with `b - a < 1` and all `q : ℚ`, when `ψ` is
monotone and positive with `∑ 1 / ψ(k + 1) = ∞`, both exceedance sets of
`t ↦ 1_{[a, b)}(Int.fract t) - (b - a)` have upper natural density `1` for almost every
`α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_localDiscrepancy_Ico_upperNaturalDensity_eq_one {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet
          (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet
          (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 := by
  obtain ⟨x, hx⟩ := exists_hasRatBreakDecomp_localDiscrepancy_Ico ha hab hb hlen
  exact ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two hx le_rfl q
    hψ_mono hψ_pos hψ_div

/-- For all `q : ℚ`, when `ψ` is monotone and positive with `∑ 1 / ψ(k + 1) = ∞`, both exceedance
sets of Ralston's `1/2`-discrepancy observable
`t ↦ 1_{[0, 1/2)}(Int.fract t) - 1_{[1/2, 1)}(Int.fract t)` have upper natural density `1` for
almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_ralston_upperNaturalDensity_eq_one (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        (birkhoffPosGeSet
          (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
            (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t))
          α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity
        (birkhoffNegLeSet
          (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
            (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t))
          α (q : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))) = 1 :=
  ae_restrict_Ico_ratDisc_upperNaturalDensity_eq_one_of_le_two hasRatBreakDecomp_ralston le_rfl q
    hψ_mono hψ_pos hψ_div

/-- Normalized discrepancy of the Kronecker sequence `(nα)_{n ∈ ℕ}`:
`D_N((nα)) = sup_{0 ≤ a < b ≤ 1} |#{1 ≤ n ≤ N : {nα} ∈ [a, b)} / N - (b - a)|`. -/
noncomputable def kroneckerDiscrepancy (α : ℝ) (N : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    d = |(((Finset.Icc 1 N).filter fun n : ℕ ↦
      Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) - (b - a)|}

/-- Definitional unfolding of `kroneckerDiscrepancy`. -/
lemma kroneckerDiscrepancy_def (α : ℝ) (N : ℕ) :
    kroneckerDiscrepancy α N =
      sSup {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        d = |(((Finset.Icc 1 N).filter fun n : ℕ ↦
          Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) - (b - a)|} := rfl

/-- For every `α : ℝ` and `1 ≤ N`, the normalized Kronecker discrepancy satisfies
`0 ≤ kroneckerDiscrepancy α N ≤ 1`. -/
theorem kroneckerDiscrepancy_bounds (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ kroneckerDiscrepancy α N ∧ kroneckerDiscrepancy α N ≤ 1 := by
  let S : Set ℝ := {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    d = |(((Finset.Icc 1 N).filter fun n : ℕ ↦
      Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) - (b - a)|}
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmem01 : |(((Finset.Icc 1 N).filter fun n : ℕ ↦
      Int.fract ((n : ℝ) * α) ∈ Set.Ico (0 : ℝ) 1).card : ℝ) / (N : ℝ) - (1 - 0)| ∈ S :=
    ⟨0, 1, le_rfl, zero_lt_one, le_rfl, rfl⟩
  have hle1 : ∀ d ∈ S, d ≤ 1 := by
    rintro d ⟨a, b, ha, hab, hb, rfl⟩
    have hcard_le : ((Finset.Icc 1 N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card ≤ N := by
      calc ((Finset.Icc 1 N).filter _).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by rw [Nat.card_Icc]; omega
    have hdiv_nn : 0 ≤ (((Finset.Icc 1 N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hdiv_le1 : (((Finset.Icc 1 N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr (Nat.cast_le.mpr hcard_le)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbdd : BddAbove S := ⟨1, hle1⟩
  exact ⟨(abs_nonneg _).trans (le_csSup hbdd hmem01), csSup_le ⟨_, hmem01⟩ hle1⟩

/-- For `ψ = id` (monotone, positive on `(0, ∞)`, divergent reciprocal series, and admitting a
super-`K log K` monotone divergent majorant), for every `α : ℝ` the normalized-discrepancy set
`{N ≥ 1 | D_N((nα)) ≥ ψ(log N)}` is finite (`⊆ {1, 2, 3}`) and has upper natural density `0`. -/
theorem upperNaturalDensity_kroneckerDiscrepancy_id_eq_zero :
    Monotone (id : ℝ → ℝ) ∧ (∀ u : ℝ, 0 < u → 0 < (id : ℝ → ℝ) u) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / (id : ℝ → ℝ) ((k : ℝ) + 1)) ∧
      (∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ u, 0 < u → (id : ℝ → ℝ) u ≤ φ u) ∧
        ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
        Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop) ∧
      ∀ α : ℝ,
        {N : ℕ | 1 ≤ N ∧ Real.log (N : ℝ) ≤ kroneckerDiscrepancy α N}.Finite ∧
          upperNaturalDensity
            {N : ℕ | 1 ≤ N ∧ Real.log (N : ℝ) ≤ kroneckerDiscrepancy α N} = 0 := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_super_klogk_majorant_id
  have hdiv : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := fun hs ↦
    h4 (Summable.of_nonneg_of_le
      (fun k ↦ (one_div_pos.mpr (h3 _ (by positivity))).le)
      (fun k ↦ one_div_le_one_div_of_le (by positivity) (h2 _ (by positivity))) hs)
  refine ⟨monotone_id, fun _ hu ↦ hu, hdiv, ⟨φ, h1, h2, h4, h5⟩, fun α ↦ ?_⟩
  have hfin : {N : ℕ | 1 ≤ N ∧ Real.log (N : ℝ) ≤ kroneckerDiscrepancy α N}.Finite := by
    refine (Set.finite_lt_nat 4).subset fun N ⟨hN1, hle⟩ ↦ ?_
    rw [Set.mem_ofPred_eq]
    by_contra hge4
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (not_lt.mp hge4)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
      rw [Real.log_inv] at h; linarith
    have hlog4 : (1 : ℝ) < Real.log (N : ℝ) := by
      calc (1 : ℝ) < 2 * Real.log 2 := by linarith
        _ = Real.log 4 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_two]
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN4
    linarith [(kroneckerDiscrepancy_bounds α hN1).2, hle, hlog4]
  exact ⟨hfin, upperNaturalDensity_eq_zero_of_finite hfin⟩

/-- For monotone positive `ψ` with `∑ 1 / ψ(k + 1) = ∞`, for almost every `α ∈ [0, 1)` the
unnormalized Kronecker discrepancy exceedance set
`{N ≥ 1 | N * kroneckerDiscrepancy α N ≥ ψ(log N)}` has upper natural density `1`. -/
theorem ae_restrict_Ico_natMul_kroneckerDiscrepancy_upperDensity_eq_one
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        {N : ℕ | 1 ≤ N ∧ ψ (Real.log (N : ℝ)) ≤ (N : ℝ) * kroneckerDiscrepancy α N} = 1 := by
  have hae := ae_restrict_Ico_localDiscrepancy_Ico_upperNaturalDensity_eq_one
    (a := 0) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    hψ_mono hψ_pos hψ_div
  filter_upwards [hae] with α ⟨hpos1, _⟩
  let A_loc : Set ℕ := birkhoffPosGeSet
    (fun t ↦ (Set.Ico ((0 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)).indicator 1 (Int.fract t) -
      (((1 / 2 : ℚ) : ℝ) - ((0 : ℚ) : ℝ)))
    α ((0 : ℚ) : ℝ) (fun N ↦ ψ (Real.log (N : ℝ)))
  have hsub : A_loc ⊆
      {N : ℕ | 1 ≤ N ∧ ψ (Real.log (N : ℝ)) ≤ (N : ℝ) * kroneckerDiscrepancy α N} := by
    intro N ⟨hN1, hge⟩
    refine ⟨hN1, hge.trans ?_⟩
    let S : Set ℝ := {d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      d = |(((Finset.Icc 1 N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) - (b - a)|}
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hbdd : BddAbove S := by
      refine ⟨1, ?_⟩
      rintro d ⟨a, b, ha, hab, hb, rfl⟩
      have hcard_le : ((Finset.Icc 1 N).filter fun n : ℕ ↦
          Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card ≤ N :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
      have h0 : 0 ≤ (((Finset.Icc 1 N).filter fun n : ℕ ↦
          Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hN_pos.le
      have h1 : (((Finset.Icc 1 N).filter fun n : ℕ ↦
          Int.fract ((n : ℝ) * α) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr hcard_le)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmem : |(((Finset.Icc 1 N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α) ∈ Set.Ico (0 : ℝ) (1 / 2)).card : ℝ) / (N : ℝ) -
          ((1 / 2 : ℝ) - 0)| ∈ S := ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, rfl⟩
    have hle_sup : |(((Finset.Icc 1 N).filter fun n : ℕ ↦
        Int.fract ((n : ℝ) * α) ∈ Set.Ico (0 : ℝ) (1 / 2)).card : ℝ) / (N : ℝ) -
          ((1 / 2 : ℝ) - 0)| ≤ kroneckerDiscrepancy α N := le_csSup hbdd hmem
    have hmul := mul_le_mul_of_nonneg_left hle_sup hN_pos.le
    have hident : ∀ C : ℝ, (N : ℝ) * |C / (N : ℝ) - ((1 / 2 : ℝ) - 0)| =
        |C - (N : ℝ) * ((1 / 2 : ℝ) - 0)| := fun C ↦ by
      rw [← abs_of_pos hN_pos, ← abs_mul]
      congr 1
      rw [abs_of_pos hN_pos]
      field_simp [hN_pos.ne']
    rw [hident,
      abs_periodicBirkhoffSum_indicator_Ico_eq_kron (by norm_num) (by norm_num) (by norm_num)]
      at hmul
    have hcast_fn : periodicBirkhoffSum
        (fun t ↦ (Set.Ico ((0 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)).indicator 1 (Int.fract t) -
          (((1 / 2 : ℚ) : ℝ) - ((0 : ℚ) : ℝ))) α ((0 : ℚ) : ℝ) N =
        periodicBirkhoffSum
          (fun x ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract x) - ((1 / 2 : ℝ) - 0))
          α 0 N := by norm_num
    rw [hcast_fn]
    exact (le_abs_self _).trans hmul
  exact le_antisymm (upperNaturalDensity_le_one _) (hpos1 ▸ upperNaturalDensity_mono hsub)

/-- Unnormalized Kronecker discrepancy density-`1` specialization when `ψ(K) / (K log K) → ∞`. -/
theorem ae_restrict_Ico_natMul_kroneckerDiscrepancy_upperDensity_eq_one_of_tendsto
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (_hψ_tend : Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        {N : ℕ | 1 ≤ N ∧ ψ (Real.log (N : ℝ)) ≤ (N : ℝ) * kroneckerDiscrepancy α N} = 1 :=
  ae_restrict_Ico_natMul_kroneckerDiscrepancy_upperDensity_eq_one hψ_mono hψ_pos hψ_div

/-- Unnormalized Kronecker discrepancy density-`1` corollary when `ψ` is monotone, positive, and
satisfies `ψ(u) = O(iteratedLogBenchmark u)`. -/
theorem ae_restrict_Ico_natMul_kroneckerDiscrepancy_upperDensity_eq_one_of_eventually_le
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ u, 0 < u → 0 < ψ u)
    (hψ_le : ∃ C > 0, ∀ᶠ u : ℝ in atTop, ψ u ≤ C * iteratedLogBenchmark u) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity
        {N : ℕ | 1 ≤ N ∧ ψ (Real.log (N : ℝ)) ≤ (N : ℝ) * kroneckerDiscrepancy α N} = 1 := by
  obtain ⟨φ, h1, h2, _, h4, h5⟩ := exists_super_klogk_majorant_of_eventually_le hψ_mono hψ_le
  exact ae_restrict_Ico_natMul_kroneckerDiscrepancy_upperDensity_eq_one
    hψ_mono hψ_pos (not_summable_of_super_klogk_majorant hψ_pos ⟨φ, h1, h2, h4, h5⟩)

end Corollary2

/-! ### 4. Theorem 4 (`\label{koks_sharp}`) and Corollary 5 (`\label{koks_dens1}`) -/

section DenjoyKoksmaMain

/-- For every `IsPiecewiseSmoothRatDisc f` and every `q : ℚ`, for almost every `α ∈ [0, 1)` there
exists `C > 0` such that both Denjoy–Koksma exceedance sets
`{N ≥ 1 | S_N(f, α, q) ≥ C ∑_{i=1}^{K(N)} a_i}` and
`{N ≥ 1 | S_N(f, α, q) ≤ -C ∑_{i=1}^{K(N)} a_i}` have strictly positive upper natural density. -/
theorem ae_restrict_Ico_koksma_sharp_piecewiseSmoothRatDisc {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C > (0 : ℝ),
        0 < upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        0 < upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  filter_upwards [ae_restrict_Ico_exists_pos_piecewiseSmoothRatDisc_koksma_ge hf q]
    with α ⟨r₀, hr₀, C, hC, h1, h2⟩
  exact ⟨C, hC, hr₀.trans_le h1, hr₀.trans_le h2⟩

/-- For every `q : ℚ` and `r ∈ (0, 1)`, there exists `C > 0` (independent of `α`) such that both
Denjoy–Koksma exceedance sets of `t ↦ Int.fract t - 1 / 2` have upper natural density at least `r`
almost everywhere on `[0, 1)`. -/
theorem koksma_dens1_sawtooth (q : ℚ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet (fun t ↦ Int.fract t - 1 / 2) α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet (fun t ↦ Int.fract t - 1 / 2) α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) :=
  forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_le_two
    hasRatBreakDecomp_sawtooth (by omega) q

/-- Simultaneous-`α` Denjoy–Koksma lower-density bound for the sawtooth observable. -/
theorem ae_restrict_Ico_koksma_dens1_sawtooth (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet (fun t ↦ Int.fract t - 1 / 2) α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet (fun t ↦ Int.fract t - 1 / 2) α (q : ℝ)
          (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) :=
  ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_le_two
    hasRatBreakDecomp_sawtooth (by omega) q

/-- For all rational endpoints `0 ≤ a < b ≤ 1` with `b - a < 1`, `q : ℚ`, and `r ∈ (0, 1)`, there
exists `C > 0` (independent of `α`) such that both Denjoy–Koksma exceedance sets of
`t ↦ 1_{[a, b]}(Int.fract t) - (b - a)` have upper natural density at least `r` almost everywhere
on `[0, 1)`. -/
theorem koksma_dens1_localDiscrepancy_Icc {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) (q : ℚ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet
          (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet
          (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨x, hx⟩ := exists_hasRatBreakDecomp_localDiscrepancy_Icc ha hab hb hlen
  exact forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_le_two hx le_rfl q

/-- Simultaneous-`α` Denjoy–Koksma lower-density bound for `Set.Icc` local discrepancy
observables. -/
theorem ae_restrict_Ico_koksma_dens1_localDiscrepancy_Icc {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet
          (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet
          (fun t ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨x, hx⟩ := exists_hasRatBreakDecomp_localDiscrepancy_Icc ha hab hb hlen
  exact ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_le_two hx le_rfl q

/-- Uniform-`C(r)` Denjoy–Koksma lower-density bound for `Set.Ico` local discrepancy observables. -/
theorem koksma_dens1_localDiscrepancy_Ico {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) (q : ℚ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet
          (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet
          (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨x, hx⟩ := exists_hasRatBreakDecomp_localDiscrepancy_Ico ha hab hb hlen
  exact forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_le_two hx le_rfl q

/-- Simultaneous-`α` Denjoy–Koksma lower-density bound for `Set.Ico` local discrepancy
observables. -/
theorem ae_restrict_Ico_koksma_dens1_localDiscrepancy_Ico {a b : ℚ}
    (ha : 0 ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) ≤ 1)
    (hlen : (b : ℝ) - (a : ℝ) < 1) (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet
          (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet
          (fun t ↦ (Set.Ico (a : ℝ) (b : ℝ)).indicator 1 (Int.fract t) - ((b : ℝ) - (a : ℝ)))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) := by
  obtain ⟨x, hx⟩ := exists_hasRatBreakDecomp_localDiscrepancy_Ico ha hab hb hlen
  exact ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_le_two hx le_rfl q

/-- Uniform-`C(r)` Denjoy–Koksma lower-density bound for Ralston's `1/2`-discrepancy observable. -/
theorem koksma_dens1_ralston (q : ℚ) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        r ≤ upperNaturalDensity (birkhoffPosGeSet
          (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
            (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet
          (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
            (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) :=
  forall_Ioo_exists_const_ae_restrict_Ico_ratDisc_koksma_ge_of_le_two
    hasRatBreakDecomp_ralston le_rfl q

/-- Simultaneous-`α` Denjoy–Koksma lower-density bound for Ralston's `1/2`-discrepancy
observable. -/
theorem ae_restrict_Ico_koksma_dens1_ralston (q : ℚ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
        r ≤ upperNaturalDensity (birkhoffPosGeSet
          (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
            (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) ∧
        r ≤ upperNaturalDensity (birkhoffNegLeSet
          (fun t ↦ (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 (Int.fract t) -
            (Set.Ico (1 / 2 : ℝ) 1).indicator 1 (Int.fract t))
          α (q : ℝ) (fun N ↦ C * (cfPartQuotPrefixSum α (cfScaleIndex α N) : ℝ))) :=
  ae_restrict_Ico_forall_Ioo_exists_const_ratDisc_koksma_ge_of_le_two
    hasRatBreakDecomp_ralston le_rfl q

end DenjoyKoksmaMain

end Papers.arxiv_2303_15992
