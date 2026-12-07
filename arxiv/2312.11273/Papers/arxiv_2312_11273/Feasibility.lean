module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte van Hezewijk, Nico Dellaert, Willem
   van Jaarsveld, "On non-negative auto-correlated integer demand processes", arXiv:2312.11273
   (v2), https://arxiv.org/abs/2312.11273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DiscreteTwoMoment
public import Papers.arxiv_2312_11273.SES

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Discrete Two-Moment Feasibility Preservation and Smoothing Parameter Counterexamples

Formalizes the two-moment feasibility characterization on `ℕ`, preservation of discrete
two-moment feasibility under simple exponential smoothing (SES) updates with matching smoothing
constants, and counterexamples and sharp parameter boundaries for mismatched smoothing constants
from van Hezewijk, Dellaert, and van Jaarsveld (2023), *On non-negative auto-correlated integer
demand processes* (`arXiv:2312.11273v2`), under standard Lean axioms.

## Main declarations

- **Rewritten dispersion lower bound and `ℕ`-valued random-variable feasibility**:
  `Papers.arxiv_2312_11273.adan_rewritten_lower_bound_eq`,
  `Papers.arxiv_2312_11273.adanDispersion_lower_bound_iff`,
  `Papers.arxiv_2312_11273.adanDispersion_ge_floor_iff`,
  `Papers.arxiv_2312_11273.exists_nat_rv_mean_var_iff`,
  `Papers.arxiv_2312_11273.exists_nat_rv_mean_var_iff_of_pos`,
  `Papers.arxiv_2312_11273.not_exists_nat_rv_zero_one`,
  `Papers.arxiv_2312_11273.lemma_simple_counterexample_zero_one`,
  `Papers.arxiv_2312_11273.not_exists_nat_rv_half_lt_quarter`.
- **Six-subcase algebraic identities and feasibility preservation for `α = β`**:
  `Papers.arxiv_2312_11273.sesMean_below_eq`,
  `Papers.arxiv_2312_11273.sesVar_below_eq`,
  `Papers.arxiv_2312_11273.ses_below_case1b_identity`,
  `Papers.arxiv_2312_11273.ses_below_case1c_identity`,
  `Papers.arxiv_2312_11273.sesMean_above_eq`,
  `Papers.arxiv_2312_11273.sesVar_above_eq`,
  `Papers.arxiv_2312_11273.ses_above_case2b_identity`,
  `Papers.arxiv_2312_11273.ses_above_case2c_identity`,
  `Papers.arxiv_2312_11273.case2c_paper_rhs_ne_example`,
  `Papers.arxiv_2312_11273.ses_step_natMomentLowerBound_le`,
  `Papers.arxiv_2312_11273.ses_natMomentLowerBound_le`,
  `Papers.arxiv_2312_11273.ses_step_isNatMomentFeasible_of_bounds`,
  `Papers.arxiv_2312_11273.ses_isNatMomentFeasible_of_bounds`,
  `Papers.arxiv_2312_11273.ses_step_isNatMomentFeasible`,
  `Papers.arxiv_2312_11273.ses_isNatMomentFeasible`,
  `Papers.arxiv_2312_11273.not_isNatMomentFeasible_ses_step_at_one`,
  `Papers.arxiv_2312_11273.not_exists_sesConsistent_at_alpha_one`.
- **Infeasibility for mismatched smoothing parameters and sharp region characterization**:
  `Papers.arxiv_2312_11273.binomial_zero_draw_moment_gap`,
  `Papers.arxiv_2312_11273.exists_infeasible_ses_step_of_ne`,
  `Papers.arxiv_2312_11273.exists_infeasible_ses_prob_of_ne`,
  `Papers.arxiv_2312_11273.ses_step_isNatMomentFeasible_half_twoFifths`,
  `Papers.arxiv_2312_11273.exists_alpha_gt_beta_always_feasible`,
  `Papers.arxiv_2312_11273.forall_ses_step_isNatMomentFeasible_iff`,
  `Papers.arxiv_2312_11273.forall_ses_isNatMomentFeasible_iff`.

## Source correspondence

- `input/3-DemandModel.tex`:
  - Section 3.3: Lemma 3.1 (`\label{lemma:simple}`,
    `\eqref{eq:lemma-equations}`, `\eqref{eq:rewritten-lemma}`), Theorem 3.2, and Theorem 3.3
    (`\label{theorem:infeasible}`,
    `\eqref{eq:counterexample-mu-updated}`, `\eqref{eq:counterexample-sigma-updated}`,
    `\eqref{eq:counterexample-rewritten}`).
- `input/Proof.tex`:
  - Proof of Theorem 3.2: `\eqref{eq:update-mu-below-average}`,
    `\eqref{eq:update-sigma-below-average}`, `\eqref{eq:case-1b-sigma}`–`\eqref{eq:case-1b}`,
    `\eqref{eq:case-1c-delta}`–`\eqref{eq:case-1c}`, `\eqref{eq:update-above-average-mu}`,
    `\eqref{eq:update-above-average-sigma}`, `\eqref{eq:case-2b-sigma}`–`\eqref{eq:case-2b}`,
    and `\eqref{eq:case-2c-delta}`–`\eqref{eq:case-2c}`.

## Formalization Notes

1. **Lemma 3.1 (`input/3-DemandModel.tex` `\label{lemma:simple}`, `\eqref{eq:lemma-equations}`,
   `arXiv:2312.11273v2`)**: At `μ = 0`, `natMomentLowerBound 0 = 0 ≤ σSq` holds for every
   `σSq > 0` (for example `σSq = 1`), although no `ℕ`-valued random variable has mean `0` and
   positive variance (`not_exists_nat_rv_zero_one`, `lemma_simple_counterexample_zero_one`).
   Adding the zero-mean boundary condition `μ = 0 → σSq = 0` (`IsNatMomentFeasible`) yields exact
   equivalence (`exists_nat_rv_mean_var_iff`), while `\eqref{eq:lemma-equations}` alone is
   necessary and sufficient for `μ > 0` (`exists_nat_rv_mean_var_iff_of_pos`).
2. **Theorem 3.2 (`input/3-DemandModel.tex` `\label{theorem:feasible}` and `input/Proof.tex`
   `\label{proof:feasible}`, `arXiv:2312.11273v2`)**:
   - The variance lower-bound inequality `\eqref{eq:lemma-equations}` is preserved for all
     `α ∈ [0, 1]` (`ses_step_natMomentLowerBound_le`, `ses_natMomentLowerBound_le`), whereas at
     `α = 1` the feasible pair `(1 / 2, 1 / 4)` (`Bin(1, 1 / 2)`) with realization `d = 0` updates
     to `(0, 1 / 4)`, which cannot be fitted by any `ℕ`-valued distribution
     (`not_isNatMomentFeasible_ses_step_at_one`, `not_exists_sesConsistent_at_alpha_one`). Full
     distributional feasibility `IsNatMomentFeasible` holds for all `α ∈ [0, 1)`
     (`ses_step_isNatMomentFeasible`, `ses_isNatMomentFeasible`).
   - In `input/Proof.tex` `\eqref{eq:case-2c-delta-eq}`, `1 - δ_{t+1}` for
     `δ_{t+1} = α n + (1 - α) δ_t - 1` is written `-α n - (1 - α) δ_t` rather than
     `2 - α n - (1 - α) δ_t` (`case2c_paper_rhs_ne_example`); the corrected expansion yields the
     nonnegative expression `α (n - 1)(n - 2) + 2 (1 - α)(1 - δ_t) + α ^ 2 (n - δ_t) ^ 2`
     (`ses_above_case2c_identity`).
3. **Theorem 3.3 (`input/3-DemandModel.tex` `\label{theorem:infeasible}`,
   `\eqref{eq:counterexample-rewritten}`, `arXiv:2312.11273v2`)**: In
   `\eqref{eq:counterexample-rewritten}`, the `Bin(1, p)` zero-draw moment gap
   `(α p) ^ 2 + (α - β) (p - 2 p ^ 2)` becomes negative for some `p ∈ (0, 1)` if and only if
   `α < β` or `β < α (1 - α)`. Whenever `0 ≤ α < 1` and `α (1 - α) ≤ β ≤ α` (for example
   `α = 1 / 2` and `β = 2 / 5` with `α ≠ β`), every feasible `(μ, σSq)` and every `d : ℕ`
   remains feasible (`exists_alpha_gt_beta_always_feasible`, `ses_isNatMomentFeasible_of_bounds`).
   Positive-probability infeasibility holds precisely when `β < α (1 - α) ∨ α < β ∨ α = 1`
   (`exists_infeasible_ses_step_of_ne`, `exists_infeasible_ses_prob_of_ne`,
   `forall_ses_step_isNatMomentFeasible_iff`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2312_11273

public section

/-! ### Discrete two-moment lower bound and rewritten dispersion inequality -/

/-- Algebraic reduction of the floor-dependent squared-coefficient-of-variation lower bound to
`natMomentLowerBound μ / μ ^ 2` for `μ ≠ 0`. -/
theorem adan_rewritten_lower_bound_eq {μ : ℝ} (hμ : μ ≠ 0) :
    (2 * (⌊μ⌋₊ : ℝ) + 1) / μ - (⌊μ⌋₊ : ℝ) * ((⌊μ⌋₊ : ℝ) + 1) / μ ^ 2 - 1 =
      natMomentLowerBound μ / μ ^ 2 := by
  rw [natMomentLowerBound_def]
  field_simp
  ring

/-- For `0 < μ`, the normalized floor lower bound on `σSq / μ ^ 2` is equivalent to
`natMomentLowerBound μ ≤ σSq`. -/
theorem adanDispersion_lower_bound_iff {μ σSq : ℝ} (hμ : 0 < μ) :
    (2 * (⌊μ⌋₊ : ℝ) + 1) / μ - (⌊μ⌋₊ : ℝ) * ((⌊μ⌋₊ : ℝ) + 1) / μ ^ 2 - 1 ≤ σSq / μ ^ 2 ↔
      natMomentLowerBound μ ≤ σSq := by
  rw [adan_rewritten_lower_bound_eq hμ.ne', div_le_div_iff_of_pos_right (sq_pos_of_pos hμ)]

/-- For `0 < μ`, the floor lower bound on `adanDispersion μ σSq` is equivalent to
`natMomentLowerBound μ ≤ σSq`. -/
theorem adanDispersion_ge_floor_iff {μ σSq : ℝ} (hμ : 0 < μ) :
    -1 + 2 * (⌊μ⌋₊ : ℝ) / μ - (⌊μ⌋₊ : ℝ) * ((⌊μ⌋₊ : ℝ) + 1) / μ ^ 2 ≤
      adanDispersion μ σSq ↔ natMomentLowerBound μ ≤ σSq := by
  have hrew : -1 + 2 * (⌊μ⌋₊ : ℝ) / μ - (⌊μ⌋₊ : ℝ) * ((⌊μ⌋₊ : ℝ) + 1) / μ ^ 2 =
      ((2 * (⌊μ⌋₊ : ℝ) + 1) / μ - (⌊μ⌋₊ : ℝ) * ((⌊μ⌋₊ : ℝ) + 1) / μ ^ 2 - 1) - 1 / μ := by
    have hne : μ ≠ 0 := hμ.ne'
    field_simp
    ring
  rw [hrew, adanDispersion_def, sub_le_sub_iff_right, adanDispersion_lower_bound_iff hμ]

/-- Exact characterization of mean–variance pairs `(μ, σSq)` realized by square-integrable
`ℕ`-valued random variables via `IsNatMomentFeasible`. -/
theorem exists_nat_rv_mean_var_iff.{u} (μ σSq : ℝ) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℕ), Measurable X ∧ MemLp (fun ω ↦ (X ω : ℝ)) 2 P ∧
        ∫ ω, (X ω : ℝ) ∂P = μ ∧ Var[fun ω ↦ (X ω : ℝ); P] = σSq) ↔
      IsNatMomentFeasible μ σSq :=
  PaperLib.ProbabilityTheory.exists_rv_nat_mean_var_eq_iff μ σSq

/-- For strictly positive mean `0 < μ`, a square-integrable `ℕ`-valued random variable with mean
`μ` and variance `σSq` exists if and only if `natMomentLowerBound μ ≤ σSq`. -/
theorem exists_nat_rv_mean_var_iff_of_pos.{u} {μ : ℝ} (hμ : 0 < μ) (σSq : ℝ) :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℕ), Measurable X ∧ MemLp (fun ω ↦ (X ω : ℝ)) 2 P ∧
        ∫ ω, (X ω : ℝ) ∂P = μ ∧ Var[fun ω ↦ (X ω : ℝ); P] = σSq) ↔
      natMomentLowerBound μ ≤ σSq := by
  rw [exists_nat_rv_mean_var_iff]
  exact ⟨fun h ↦ h.2.2, IsNatMomentFeasible.of_pos hμ⟩

/-- No square-integrable `ℕ`-valued random variable has mean `0` and variance `1`. -/
theorem not_exists_nat_rv_zero_one.{u} :
    ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℕ), Measurable X ∧ MemLp (fun ω ↦ (X ω : ℝ)) 2 P ∧
        ∫ ω, (X ω : ℝ) ∂P = 0 ∧ Var[fun ω ↦ (X ω : ℝ); P] = 1 :=
  PaperLib.ProbabilityTheory.not_exists_rv_nat_zero_one

/-- Boundary witness `(μ, σSq) = (0, 1)` satisfying nonnegativity and `natMomentLowerBound 0 ≤ 1`
while failing `IsNatMomentFeasible 0 1`. -/
theorem lemma_simple_counterexample_zero_one :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ natMomentLowerBound 0 ≤ 1 ∧ ¬ IsNatMomentFeasible 0 1 := by
  refine ⟨le_rfl, zero_le_one, ?_, not_isNatMomentFeasible_zero_one⟩
  simp

/-- No square-integrable `ℕ`-valued random variable has mean `1 / 2` and variance strictly less
than `1 / 4`. -/
theorem not_exists_nat_rv_half_lt_quarter.{u} {σSq : ℝ} (hσ : σSq < 1 / 4) :
    ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℕ), Measurable X ∧ MemLp (fun ω ↦ (X ω : ℝ)) 2 P ∧
        ∫ ω, (X ω : ℝ) ∂P = 1 / 2 ∧ Var[fun ω ↦ (X ω : ℝ); P] = σSq := by
  rw [exists_nat_rv_mean_var_iff]
  intro hfeas
  have hlb : natMomentLowerBound (1 / 2) = 1 / 4 := by
    rw [natMomentLowerBound_def, Nat.floor_eq_zero.mpr (by norm_num)]
    norm_num
  linarith [hfeas.2.2]

/-! ### Six-subcase algebraic identities and feasibility preservation for `α = β` -/

/-- Updated SES mean rewrite `μ - α * (n + (μ - ⌊μ⌋₊))` when demand is `⌊μ⌋₊ - n` below the floor
of the current mean. -/
theorem sesMean_below_eq (α μ n : ℝ) :
    (1 - α) * μ + α * ((⌊μ⌋₊ : ℝ) - n) = μ - α * (n + (μ - ⌊μ⌋₊)) := by
  ring

/-- Updated SES variance rewrite `(1 - α) * σSq + α * (n + (μ - ⌊μ⌋₊)) ^ 2` when demand is
`⌊μ⌋₊ - n` below the floor of the current mean. -/
theorem sesVar_below_eq (α μ σSq n : ℝ) :
    (1 - α) * σSq + α * (((⌊μ⌋₊ : ℝ) - n) - μ) ^ 2 =
      (1 - α) * σSq + α * (n + (μ - ⌊μ⌋₊)) ^ 2 := by
  ring

/-- Algebraic variance-excess identity for below-average demand when the floor of the mean is
unchanged (`k_{t+1} = k_t`). -/
theorem ses_below_case1b_identity (α δ n : ℝ) :
    (1 - α) * (δ * (1 - δ)) + α * (n + δ) ^ 2 -
        ((1 - α) * δ - α * n) * (1 - ((1 - α) * δ - α * n)) =
      α * n ^ 2 + α ^ 2 * δ ^ 2 + 2 * α ^ 2 * δ * n + α * n + α ^ 2 * n ^ 2 := by
  ring

/-- Algebraic variance-excess identity for below-average demand when the floor of the mean
decreases by one (`k_{t+1} = k_t - 1`). -/
theorem ses_below_case1c_identity (α δ n : ℝ) :
    (1 - α) * (δ * (1 - δ)) + α * (n + δ) ^ 2 -
        ((1 - α) * δ - α * n + 1) * (1 - ((1 - α) * δ - α * n + 1)) =
      2 * (1 - α) * δ + α * n * (n - 1) + 2 * α ^ 2 * δ * n + α ^ 2 * δ ^ 2 + α ^ 2 * n ^ 2 := by
  ring

/-- Updated SES mean rewrite `μ + α * (n - (μ - ⌊μ⌋₊))` when demand is `⌊μ⌋₊ + n` above the floor
of the current mean. -/
theorem sesMean_above_eq (α μ n : ℝ) :
    (1 - α) * μ + α * ((⌊μ⌋₊ : ℝ) + n) = μ + α * (n - (μ - ⌊μ⌋₊)) := by
  ring

/-- Updated SES variance rewrite `(1 - α) * σSq + α * (n - (μ - ⌊μ⌋₊)) ^ 2` when demand is
`⌊μ⌋₊ + n` above the floor of the current mean. -/
theorem sesVar_above_eq (α μ σSq n : ℝ) :
    (1 - α) * σSq + α * (((⌊μ⌋₊ : ℝ) + n) - μ) ^ 2 =
      (1 - α) * σSq + α * (n - (μ - ⌊μ⌋₊)) ^ 2 := by
  ring

/-- Algebraic variance-excess identity for above-average demand when the floor of the mean is
unchanged (`k_{t+1} = k_t`). -/
theorem ses_above_case2b_identity (α δ n : ℝ) :
    (1 - α) * (δ * (1 - δ)) + α * (n - δ) ^ 2 -
        (α * n + (1 - α) * δ) * (1 - (α * n + (1 - α) * δ)) =
      α * n * (n - 1) + α ^ 2 * (n - δ) ^ 2 := by
  ring

/-- Corrected algebraic variance-excess identity for above-average demand when the floor of the
mean increases by one (`k_{t+1} = k_t + 1`). -/
theorem ses_above_case2c_identity (α δ n : ℝ) :
    (1 - α) * (δ * (1 - δ)) + α * (n - δ) ^ 2 -
        (α * n + (1 - α) * δ - 1) * (1 - (α * n + (1 - α) * δ - 1)) =
      α * (n - 1) * (n - 2) + 2 * (1 - α) * (1 - δ) + α ^ 2 * (n - δ) ^ 2 := by
  ring

/-- Concrete witness (`μ = 1 / 2`, `k = ⌊μ⌋₊ = 0`, `δ = 1 / 2`, `d = 2`, `n = 2`, `α = 1 / 2`) for
an above-average demand step increasing the integer floor by one (`⌊(1 - α) * μ + α * d⌋₊ = 1 =
k + 1`), where `δ' * (1 - δ') = 3 / 16` whereas the unparenthesized product
`(α * n + (1 - α) * δ - 1) * (-α * n - (1 - α) * δ)` evaluates to `-5 / 16`. -/
theorem case2c_paper_rhs_ne_example :
    let μ : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let d : ℕ := 2
    let n : ℕ := d - ⌊μ⌋₊
    let δ : ℝ := μ - ⌊μ⌋₊
    let μ' : ℝ := (1 - α) * μ + α * (d : ℝ)
    let δ' : ℝ := μ' - ⌊μ'⌋₊
    ⌊μ'⌋₊ = ⌊μ⌋₊ + 1 ∧
      δ' = α * (n : ℝ) + (1 - α) * δ - 1 ∧
      δ' * (1 - δ') = 3 / 16 ∧
      (α * (n : ℝ) + (1 - α) * δ - 1) * (-α * (n : ℝ) - (1 - α) * δ) ≠ δ' * (1 - δ') := by
  have hfl0 : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have hμ' : (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 5 / 4 := by
    norm_num
  have hfl1 : ⌊(5 / 4 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  dsimp only
  rw [hfl0, hμ', hfl1]
  norm_num

private lemma nat_mul_sub_one_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn1)

private lemma nat_sub_one_mul_sub_two_nonneg (n : ℕ) :
    0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n <;> norm_num
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    exact mul_nonneg (by linarith) (by linarith)

/-- Six-subcase proof that one SES step with identical smoothing constants `α = β ∈ [0, 1]`
preserves mean nonnegativity and the variance lower bound `natMomentLowerBound`. -/
theorem ses_step_natMomentLowerBound_le {μ σSq α : ℝ} (hμ : 0 ≤ μ)
    (hσ : natMomentLowerBound μ ≤ σSq) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (d : ℕ) :
    0 ≤ (1 - α) * μ + α * (d : ℝ) ∧
      natMomentLowerBound ((1 - α) * μ + α * (d : ℝ)) ≤
        (1 - α) * σSq + α * ((d : ℝ) - μ) ^ 2 := by
  set k : ℕ := ⌊μ⌋₊
  set δ : ℝ := μ - k
  have hk_le : (k : ℝ) ≤ μ := Nat.floor_le hμ
  have hμ_lt : μ < (k : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hk_le
  have hδ1 : δ < 1 := by linarith
  have hσ0 : 0 ≤ σSq := (natMomentLowerBound_nonneg hμ).trans hσ
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  set μ' : ℝ := (1 - α) * μ + α * (d : ℝ)
  set σSq' : ℝ := (1 - α) * σSq + α * ((d : ℝ) - μ) ^ 2
  have hμ'0 : 0 ≤ μ' :=
    add_nonneg (mul_nonneg h1α hμ) (mul_nonneg hα0 (Nat.cast_nonneg d))
  refine ⟨hμ'0, ?_⟩
  set k' : ℕ := ⌊μ'⌋₊
  have hk'_le : (k' : ℝ) ≤ μ' := Nat.floor_le hμ'0
  have hμ'_lt : μ' < (k' : ℝ) + 1 := Nat.lt_floor_add_one μ'
  have hσ_base : (1 - α) * (δ * (1 - δ)) ≤ (1 - α) * σSq := by
    have hlb : δ * (1 - δ) = natMomentLowerBound μ := by
      rw [natMomentLowerBound_def]
      ring
    exact mul_le_mul_of_nonneg_left (hlb ▸ hσ) h1α
  rcases le_or_gt d k with hdk | hkd
  · -- Case 1: below-average demand `d = k - n`
    set n : ℕ := k - d
    have hd_eq : (d : ℝ) = (k : ℝ) - (n : ℝ) := by
      have hkn : d + n = k := Nat.add_sub_of_le hdk
      linarith [show (d : ℝ) + (n : ℝ) = (k : ℝ) by exact_mod_cast hkn]
    have hμ'_eq : μ' = μ - α * ((n : ℝ) + δ) := by
      dsimp only [μ', δ, k]
      rw [hd_eq]
      exact sesMean_below_eq α μ n
    have hσ'_eq : σSq' = (1 - α) * σSq + α * ((n : ℝ) + δ) ^ 2 := by
      dsimp only [σSq', δ, k]
      rw [hd_eq]
      exact sesVar_below_eq α μ σSq n
    have hμ'_le_μ : μ' ≤ μ := by
      rw [hμ'_eq]
      have hnd0 : 0 ≤ (n : ℝ) + δ := add_nonneg (Nat.cast_nonneg n) hδ0
      linarith [mul_nonneg hα0 hnd0]
    have hk'_le_k : k' ≤ k := Nat.floor_mono hμ'_le_μ
    rcases le_or_gt (k' + 2) k with hk1a | hk1bc
    · -- Case 1a: `k' ≤ k - 2`
      have hk1a_R : (k' : ℝ) + 2 ≤ k := by exact_mod_cast hk1a
      have hdiff_gt : 1 < α * ((n : ℝ) + δ) := by linarith
      have hnd_gt : 1 < (n : ℝ) + δ := by nlinarith
      have hsq_gt : 1 < α * ((n : ℝ) + δ) ^ 2 := by nlinarith
      have hσ'_gt : 1 < σSq' := by
        rw [hσ'_eq]
        linarith [mul_nonneg h1α hσ0]
      linarith [natMomentLowerBound_le_quarter μ']
    · rcases eq_or_lt_of_le hk'_le_k with hk1b | hk1c
      · -- Case 1b: `k' = k`
        have hδ'_eq : μ' - (k' : ℝ) = (1 - α) * δ - α * (n : ℝ) := by
          rw [hk1b, hμ'_eq]
          dsimp only [δ]
          ring
        have hlb' : natMomentLowerBound μ' =
            ((1 - α) * δ - α * (n : ℝ)) * (1 - ((1 - α) * δ - α * (n : ℝ))) := by
          have hsub : natMomentLowerBound μ' = (μ' - (k' : ℝ)) * (1 - (μ' - (k' : ℝ))) := by
            rw [natMomentLowerBound_def]; ring
          rw [hsub, hδ'_eq]
        have hid := ses_below_case1b_identity α δ n
        have hrhs : 0 ≤ α * (n : ℝ) ^ 2 + α ^ 2 * δ ^ 2 + 2 * α ^ 2 * δ * (n : ℝ) +
            α * (n : ℝ) + α ^ 2 * (n : ℝ) ^ 2 := by positivity
        rw [hlb', hσ'_eq]
        linarith
      · -- Case 1c: `k' = k - 1`
        have hk_eq : k = k' + 1 := by omega
        have hk'_R : (k' : ℝ) = (k : ℝ) - 1 := by
          have : (k : ℝ) = (k' : ℝ) + 1 := by exact_mod_cast hk_eq
          linarith
        have hδ'_eq : μ' - (k' : ℝ) = (1 - α) * δ - α * (n : ℝ) + 1 := by
          rw [hk'_R, hμ'_eq]
          dsimp only [δ]
          ring
        have hlb' : natMomentLowerBound μ' =
            ((1 - α) * δ - α * (n : ℝ) + 1) * (1 - ((1 - α) * δ - α * (n : ℝ) + 1)) := by
          have hsub : natMomentLowerBound μ' = (μ' - (k' : ℝ)) * (1 - (μ' - (k' : ℝ))) := by
            rw [natMomentLowerBound_def]; ring
          rw [hsub, hδ'_eq]
        have hid := ses_below_case1c_identity α δ n
        have hnn_n : 0 ≤ α * (n : ℝ) * ((n : ℝ) - 1) := by
          rw [mul_assoc]
          exact mul_nonneg hα0 (nat_mul_sub_one_nonneg n)
        have hrhs : 0 ≤ 2 * (1 - α) * δ + α * (n : ℝ) * ((n : ℝ) - 1) +
            2 * α ^ 2 * δ * (n : ℝ) + α ^ 2 * δ ^ 2 + α ^ 2 * (n : ℝ) ^ 2 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity) hnn_n) (by positivity))
            (by positivity)) (by positivity)
        rw [hlb', hσ'_eq]
        linarith
  · -- Case 2: above-average demand `d = k + n` with `n ≥ 1`
    set n : ℕ := d - k
    have hn_pos : 1 ≤ n := by omega
    have hd_eq : (d : ℝ) = (k : ℝ) + (n : ℝ) := by
      have hkn : k + n = d := Nat.add_sub_of_le hkd.le
      linarith [show (k : ℝ) + (n : ℝ) = (d : ℝ) by exact_mod_cast hkn]
    have hμ'_eq : μ' = μ + α * ((n : ℝ) - δ) := by
      dsimp only [μ', δ, k]
      rw [hd_eq]
      exact sesMean_above_eq α μ n
    have hσ'_eq : σSq' = (1 - α) * σSq + α * ((n : ℝ) - δ) ^ 2 := by
      dsimp only [σSq', δ, k]
      rw [hd_eq]
      exact sesVar_above_eq α μ σSq n
    have hn1_R : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    have hnd_pos : 0 < (n : ℝ) - δ := by linarith
    have hμ_le_μ' : μ ≤ μ' := by
      rw [hμ'_eq]
      linarith [mul_nonneg hα0 hnd_pos.le]
    have hk_le_k' : k ≤ k' := Nat.floor_mono hμ_le_μ'
    rcases le_or_gt (k + 2) k' with hk2a | hk2bc
    · -- Case 2a: `k' ≥ k + 2`
      have hk2a_R : (k : ℝ) + 2 ≤ k' := by exact_mod_cast hk2a
      have hdiff_gt : 1 < α * ((n : ℝ) - δ) := by linarith
      have hnd_gt : 1 < (n : ℝ) - δ := by nlinarith
      have hsq_gt : 1 < α * ((n : ℝ) - δ) ^ 2 := by nlinarith
      have hσ'_gt : 1 < σSq' := by
        rw [hσ'_eq]
        linarith [mul_nonneg h1α hσ0]
      linarith [natMomentLowerBound_le_quarter μ']
    · rcases eq_or_lt_of_le hk_le_k' with hk2b | hk2c
      · -- Case 2b: `k' = k`
        have hδ'_eq : μ' - (k' : ℝ) = α * (n : ℝ) + (1 - α) * δ := by
          rw [← hk2b, hμ'_eq]
          dsimp only [δ]
          ring
        have hlb' : natMomentLowerBound μ' =
            (α * (n : ℝ) + (1 - α) * δ) * (1 - (α * (n : ℝ) + (1 - α) * δ)) := by
          have hsub : natMomentLowerBound μ' = (μ' - (k' : ℝ)) * (1 - (μ' - (k' : ℝ))) := by
            rw [natMomentLowerBound_def]; ring
          rw [hsub, hδ'_eq]
        have hid := ses_above_case2b_identity α δ n
        have hnn_n : 0 ≤ α * (n : ℝ) * ((n : ℝ) - 1) := by
          rw [mul_assoc]
          exact mul_nonneg hα0 (nat_mul_sub_one_nonneg n)
        have hrhs : 0 ≤ α * (n : ℝ) * ((n : ℝ) - 1) + α ^ 2 * ((n : ℝ) - δ) ^ 2 :=
          add_nonneg hnn_n (by positivity)
        rw [hlb', hσ'_eq]
        linarith
      · -- Case 2c: `k' = k + 1`
        have hk'_eq : k' = k + 1 := by omega
        have hk'_R : (k' : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk'_eq
        have hδ'_eq : μ' - (k' : ℝ) = α * (n : ℝ) + (1 - α) * δ - 1 := by
          rw [hk'_R, hμ'_eq]
          dsimp only [δ]
          ring
        have hlb' : natMomentLowerBound μ' =
            (α * (n : ℝ) + (1 - α) * δ - 1) * (1 - (α * (n : ℝ) + (1 - α) * δ - 1)) := by
          have hsub : natMomentLowerBound μ' = (μ' - (k' : ℝ)) * (1 - (μ' - (k' : ℝ))) := by
            rw [natMomentLowerBound_def]; ring
          rw [hsub, hδ'_eq]
        have hid := ses_above_case2c_identity α δ n
        have hnn_n : 0 ≤ α * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          rw [mul_assoc]
          exact mul_nonneg hα0 (nat_sub_one_mul_sub_two_nonneg n)
        have h1δ : 0 ≤ 1 - δ := by linarith
        have hrhs : 0 ≤ α * ((n : ℝ) - 1) * ((n : ℝ) - 2) + 2 * (1 - α) * (1 - δ) +
            α ^ 2 * ((n : ℝ) - δ) ^ 2 :=
          add_nonneg (add_nonneg hnn_n (by positivity)) (by positivity)
        rw [hlb', hσ'_eq]
        linarith

/-- For every `α ∈ [0, 1]` and trajectory `d : ℕ → ℕ`, SES updates with `β = α` preserve mean
nonnegativity and the floor variance lower bound `natMomentLowerBound` at all times `t : ℕ`. -/
theorem ses_natMomentLowerBound_le {f₁ mse₁ α : ℝ} (hf₁ : 0 ≤ f₁)
    (hmse₁ : natMomentLowerBound f₁ ≤ mse₁) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (d : ℕ → ℕ) (t : ℕ) :
    0 ≤ sesMean α f₁ (fun s ↦ (d s : ℝ)) t ∧
      natMomentLowerBound (sesMean α f₁ (fun s ↦ (d s : ℝ)) t) ≤
        sesVar α α f₁ mse₁ (fun s ↦ (d s : ℝ)) t := by
  induction t with
  | zero => simpa using ⟨hf₁, hmse₁⟩
  | succ t ih =>
    have hstep := ses_step_natMomentLowerBound_le ih.1 ih.2 hα0 hα1 (d t)
    have hm : sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1) =
        (1 - α) * sesMean α f₁ (fun s ↦ (d s : ℝ)) t + α * (d t : ℝ) := by
      rw [sesMean_succ, add_comm]
    have hv : sesVar α α f₁ mse₁ (fun s ↦ (d s : ℝ)) (t + 1) =
        (1 - α) * sesVar α α f₁ mse₁ (fun s ↦ (d s : ℝ)) t +
          α * ((d t : ℝ) - sesMean α f₁ (fun s ↦ (d s : ℝ)) t) ^ 2 := by
      rw [sesVar_succ, add_comm]
    rwa [hm, hv]

private lemma mixture_natMomentLowerBound_le {μ σSq α : ℝ} (h : IsNatMomentFeasible μ σSq)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (d : ℕ) :
    natMomentLowerBound ((1 - α) * μ + α * (d : ℝ)) ≤
      (1 - α) * σSq + α * (1 - α) * ((d : ℝ) - μ) ^ 2 := by
  let P₀ : Measure ℕ := adanTwoMomentMeasure μ σSq
  let _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_adanTwoMomentMeasure μ σSq
  have hP₀_L2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 P₀ := memLp_natCast_adanTwoMomentMeasure μ σSq
  have hP₀_mean : ∫ n : ℕ, (n : ℝ) ∂P₀ = μ := integral_natCast_adanTwoMomentMeasure h
  have hP₀_var : Var[fun n : ℕ ↦ (n : ℝ); P₀] = σSq := variance_natCast_adanTwoMomentMeasure h
  let M : Measure ℕ := ENNReal.ofReal (1 - α) • P₀ + ENNReal.ofReal α • Measure.dirac d
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let _ : IsProbabilityMeasure M := by
    constructor
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h1α hα0,
      sub_add_cancel, ENNReal.ofReal_one]
  have hdir_L2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (Measure.dirac d) := memLp_dirac (by simp)
  have hM_L2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 M :=
    (hP₀_L2.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hdir_L2.smul_measure ENNReal.ofReal_ne_top)
  have hM_mean : ∫ n : ℕ, (n : ℝ) ∂M = (1 - α) * μ + α * (d : ℝ) := by
    rw [integral_add_measure ((hP₀_L2.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top)
      ((hdir_L2.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal h1α,
      ENNReal.toReal_ofReal hα0, smul_eq_mul, smul_eq_mul, hP₀_mean, integral_dirac]
  have hP₀_sq : ∫ n : ℕ, (n : ℝ) ^ 2 ∂P₀ = σSq + μ ^ 2 := by
    have hv := variance_eq_sub hP₀_L2
    simp only [Pi.pow_apply, hP₀_var, hP₀_mean] at hv
    linarith
  have hM_var : Var[fun n : ℕ ↦ (n : ℝ); M] =
      (1 - α) * σSq + α * (1 - α) * ((d : ℝ) - μ) ^ 2 := by
    rw [variance_eq_sub hM_L2]
    simp only [Pi.pow_apply]
    rw [hM_mean, integral_add_measure (hP₀_L2.integrable_sq.smul_measure ENNReal.ofReal_ne_top)
      (hdir_L2.integrable_sq.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal h1α,
      ENNReal.toReal_ofReal hα0, smul_eq_mul, smul_eq_mul, hP₀_sq, integral_dirac]
    ring
  have hfeas := (isNatMomentFeasible_of_measure M hM_L2).2.2
  rwa [hM_mean, hM_var] at hfeas

/-- One-step SES distributional feasibility preservation across the full sharp parameter region
`0 ≤ α < 1` and `α * (1 - α) ≤ β ≤ α`. -/
theorem ses_step_isNatMomentFeasible_of_bounds {μ σSq α β : ℝ}
    (h : IsNatMomentFeasible μ σSq) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ_lo : α * (1 - α) ≤ β) (hβ_hi : β ≤ α) (d : ℕ) :
    IsNatMomentFeasible ((1 - α) * μ + α * (d : ℝ))
      ((1 - β) * σSq + β * ((d : ℝ) - μ) ^ 2) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hμ0 : 0 ≤ μ := h.nonneg_mean
  have hσ0 : 0 ≤ σSq := h.nonneg_var
  refine ⟨add_nonneg (mul_nonneg h1α_pos.le hμ0) (mul_nonneg hα0 (Nat.cast_nonneg d)), ?_, ?_⟩
  · intro hmean0
    have hterm1 : 0 ≤ (1 - α) * μ := mul_nonneg h1α_pos.le hμ0
    have hterm2 : 0 ≤ α * (d : ℝ) := mul_nonneg hα0 (Nat.cast_nonneg d)
    have hμ_eq0 : μ = 0 := by
      have hmul0 : (1 - α) * μ = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left h1α_pos.ne'
    have hσ_eq0 : σSq = 0 := h.2.1 hμ_eq0
    have hαd0 : α * (d : ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp hαd0 with hα_eq0 | hd_eq0
    · have hβ_eq0 : β = 0 := by
        subst hα_eq0
        linarith
      simp [hσ_eq0, hβ_eq0]
    · simp [hμ_eq0, hσ_eq0, hd_eq0]
  · have hmix := mixture_natMomentLowerBound_le h hα0 hα1.le d
    have hdiff : 0 ≤ ((1 - β) * σSq + β * ((d : ℝ) - μ) ^ 2) -
        ((1 - α) * σSq + α * (1 - α) * ((d : ℝ) - μ) ^ 2) := by
      have heq : ((1 - β) * σSq + β * ((d : ℝ) - μ) ^ 2) -
          ((1 - α) * σSq + α * (1 - α) * ((d : ℝ) - μ) ^ 2) =
          (α - β) * σSq + (β - α * (1 - α)) * ((d : ℝ) - μ) ^ 2 := by ring
      rw [heq]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hβ_hi) hσ0)
        (mul_nonneg (sub_nonneg.mpr hβ_lo) (sq_nonneg _))
    linarith

/-- Multi-step SES distributional feasibility preservation across `0 ≤ α < 1` and
`α * (1 - α) ≤ β ≤ α`. -/
theorem ses_isNatMomentFeasible_of_bounds {f₁ mse₁ α β : ℝ}
    (h : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hβ_lo : α * (1 - α) ≤ β) (hβ_hi : β ≤ α) (d : ℕ → ℕ) (t : ℕ) :
    IsNatMomentFeasible (sesMean α f₁ (fun s ↦ (d s : ℝ)) t)
      (sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have hstep := ses_step_isNatMomentFeasible_of_bounds ih hα0 hα1 hβ_lo hβ_hi (d t)
    have hm : sesMean α f₁ (fun s ↦ (d s : ℝ)) (t + 1) =
        (1 - α) * sesMean α f₁ (fun s ↦ (d s : ℝ)) t + α * (d t : ℝ) := by
      rw [sesMean_succ, add_comm]
    have hv : sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) (t + 1) =
        (1 - β) * sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) t +
          β * ((d t : ℝ) - sesMean α f₁ (fun s ↦ (d s : ℝ)) t) ^ 2 := by
      rw [sesVar_succ, add_comm]
    rwa [hm, hv]

/-- One-step SES distributional feasibility preservation for identical smoothing parameters
`α = β ∈ [0, 1)`. -/
theorem ses_step_isNatMomentFeasible {μ σSq α : ℝ}
    (h : IsNatMomentFeasible μ σSq) (hα0 : 0 ≤ α) (hα1 : α < 1) (d : ℕ) :
    IsNatMomentFeasible ((1 - α) * μ + α * (d : ℝ))
      ((1 - α) * σSq + α * ((d : ℝ) - μ) ^ 2) :=
  ses_step_isNatMomentFeasible_of_bounds h hα0 hα1
    (by nlinarith : α * (1 - α) ≤ α) le_rfl d

/-- Multi-step SES distributional feasibility preservation for identical smoothing parameters
`α = β ∈ [0, 1)` along any demand sequence `d : ℕ → ℕ`. -/
theorem ses_isNatMomentFeasible {f₁ mse₁ α : ℝ}
    (h : IsNatMomentFeasible f₁ mse₁) (hα0 : 0 ≤ α) (hα1 : α < 1) (d : ℕ → ℕ) (t : ℕ) :
    IsNatMomentFeasible (sesMean α f₁ (fun s ↦ (d s : ℝ)) t)
      (sesVar α α f₁ mse₁ (fun s ↦ (d s : ℝ)) t) :=
  ses_isNatMomentFeasible_of_bounds h hα0 hα1 (by nlinarith : α * (1 - α) ≤ α) le_rfl d t

/-- Boundary counterexample at `α = 1`: starting from the feasible `Bin(1, 1 / 2)` moments
`(1 / 2, 1 / 4)` and observing `d = 0` yields `(0, 1 / 4)`, which is not `IsNatMomentFeasible`. -/
theorem not_isNatMomentFeasible_ses_step_at_one :
    IsNatMomentFeasible (1 / 2) (1 / 4) ∧
      ¬ IsNatMomentFeasible ((1 - 1) * (1 / 2 : ℝ) + 1 * (0 : ℕ))
          ((1 - 1) * (1 / 4 : ℝ) + 1 * ((0 : ℝ) - 1 / 2) ^ 2) := by
  refine ⟨by
    rw [isNatMomentFeasible_iff, natMomentLowerBound_def, Nat.floor_eq_zero.mpr (by norm_num)]
    norm_num, ?_⟩
  rw [isNatMomentFeasible_iff]
  norm_num

/-- No `ℕ`-valued demand process can be SES-consistent at `α = 1`, `β = 1`, `f₁ = 1 / 2`, and
`mse₁ = 1 / 4`, confirming that `α < 1` is required for distributional feasibility. -/
theorem not_exists_sesConsistent_at_alpha_one.{u} :
    IsNatMomentFeasible (1 / 2) (1 / 4) ∧
      ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (D : ℕ → Ω → ℕ), IsSESConsistent P D 1 1 (1 / 2) (1 / 4) := by
  refine ⟨not_isNatMomentFeasible_ses_step_at_one.1, ?_⟩
  rintro ⟨Ω, _, P, D, h⟩
  let _ := h.isProbabilityMeasure
  set S : Set Ω := {ω | ∀ s ≤ 0, D s ω = 0}
  have hS_ne : P S ≠ 0 := by
    intro hS0
    have h0 : P {ω | D 0 ω = 0} = 0 := by
      have heq : {ω | D 0 ω = 0} = S := by
        ext ω
        simp [S]
      rwa [heq]
    have hae1 : ∀ᵐ ω ∂P, (1 : ℝ) ≤ (D 0 ω : ℝ) := by
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) h0
      have hlt : (D 0 ω : ℝ) < 1 := not_le.mp hω
      have hltN : D 0 ω < 1 := by exact_mod_cast hlt
      exact Nat.lt_one_iff.mp hltN
    have hint1 : (1 : ℝ) ≤ ∫ ω, (D 0 ω : ℝ) ∂P := by
      have hc : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
      rw [← hc]
      exact integral_mono_ae (integrable_const 1)
        ((h.memLp_demand 0).integrable one_le_two) hae1
    linarith [h.integral_demand_zero]
  let _ : IsProbabilityMeasure P[|S] := ProbabilityTheory.cond_isProbabilityMeasure hS_ne
  have hm1 := h.cond_integral_eq 0 (fun _ ↦ 0) hS_ne
  have hv1 := h.cond_sq_sub_integral_eq 0 (fun _ ↦ 0) hS_ne
  have hmean0 : sesMean 1 (1 / 2) (fun _ ↦ ((0 : ℕ) : ℝ)) (0 + 1) = 0 := by
    rw [sesMean_succ, sesMean_zero]
    norm_num
  have hvar14 : sesVar 1 1 (1 / 2) (1 / 4) (fun _ ↦ ((0 : ℕ) : ℝ)) (0 + 1) = 1 / 4 := by
    rw [sesVar_succ, sesMean_zero, sesVar_zero]
    norm_num
  rw [hmean0] at hm1 hv1
  rw [hvar14] at hv1
  have hD1_int : Integrable (fun ω ↦ (D 1 ω : ℝ)) P[|S] := by
    rw [ProbabilityTheory.cond]
    exact ((h.memLp_demand 1).integrable one_le_two).restrict.smul_measure
      (ENNReal.inv_ne_top.mpr hS_ne)
  have hae0 : (fun ω ↦ (D 1 ω : ℝ)) =ᵐ[P[|S]] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ Nat.cast_nonneg (D 1 ω)) hD1_int).1 hm1
  have hsq0 : ∫ ω, ((D 1 ω : ℝ) - 0) ^ 2 ∂P[|S] = 0 := by
    have hae_sq : (fun ω ↦ ((D 1 ω : ℝ) - 0) ^ 2) =ᵐ[P[|S]] 0 := by
      filter_upwards [hae0] with ω hω
      simp [hω]
    rw [integral_congr_ae hae_sq]
    simp
  linarith

/-! ### Infeasibility for mismatched smoothing parameters (`α ≠ β`) and sharp region -/

/-- Exact polynomial identity for the variance minus lower-bound gap after observing `d_t = 0`
from a `Bin(1, p)` distribution under smoothing constants `(α, β)`. -/
theorem binomial_zero_draw_moment_gap (α β p : ℝ) :
    ((1 - β) * (p * (1 - p)) + β * p ^ 2) - ((1 - α) * p) * (1 - (1 - α) * p) =
      (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) := by
  ring

private lemma isNatMomentFeasible_binomial_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsNatMomentFeasible p (p * (1 - p)) := by
  refine IsNatMomentFeasible.of_pos hp0 ?_
  rw [natMomentLowerBound_def, Nat.floor_eq_zero.mpr hp1]
  simp

private lemma not_feasible_binomial_zero_draw_of_gap_neg {α β p : ℝ}
    (hα0 : 0 ≤ α) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap : (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) < 0) :
    ¬ IsNatMomentFeasible ((1 - α) * p + α * ((0 : ℕ) : ℝ))
        ((1 - β) * (p * (1 - p)) + β * (((0 : ℕ) : ℝ) - p) ^ 2) := by
  intro hfeas
  have hμ2_lt : (1 - α) * p < 1 := by nlinarith
  have hlb2 : natMomentLowerBound ((1 - α) * p + α * ((0 : ℕ) : ℝ)) =
      ((1 - α) * p) * (1 - (1 - α) * p) := by
    have heq : (1 - α) * p + α * ((0 : ℕ) : ℝ) = (1 - α) * p := by simp
    rw [heq, natMomentLowerBound_def, Nat.floor_eq_zero.mpr hμ2_lt]
    simp
  have hvar2 : (1 - β) * (p * (1 - p)) + β * (((0 : ℕ) : ℝ) - p) ^ 2 =
      (1 - β) * (p * (1 - p)) + β * p ^ 2 := by
    rw [Nat.cast_zero]
    ring
  have hle := hfeas.2.2
  rw [hlb2, hvar2] at hle
  linarith [binomial_zero_draw_moment_gap α β p]

private lemma exists_binomial_param_infeasible {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h : β < α * (1 - α) ∨ α < β ∨ α = 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ¬ IsNatMomentFeasible ((1 - α) * p + α * ((0 : ℕ) : ℝ))
          ((1 - β) * (p * (1 - p)) + β * (((0 : ℕ) : ℝ) - p) ^ 2) := by
  rcases h with hlo | hhi | rfl
  · set δ : ℝ := α * (1 - α) - β
    have hδ_pos : 0 < δ := sub_pos.mpr hlo
    have hδ_le : δ ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2), hβ.1]
    have hp0 : 0 < 1 - δ / 4 := by linarith
    have hp1 : 1 - δ / 4 < 1 := by linarith
    have hgap : (α * (1 - δ / 4)) ^ 2 + (α - β) * ((1 - δ / 4) - 2 * (1 - δ / 4) ^ 2) < 0 := by
      have hfac : (α * (1 - δ / 4)) ^ 2 + (α - β) * ((1 - δ / 4) - 2 * (1 - δ / 4) ^ 2) =
          (1 - δ / 4) * (-δ + (2 * α - 2 * β - α ^ 2) * (δ / 4)) := by
        dsimp only [δ]
        ring
      have hcoef : 2 * α - 2 * β - α ^ 2 ≤ 2 := by nlinarith [hα.2, hβ.1, sq_nonneg α]
      have hin : -δ + (2 * α - 2 * β - α ^ 2) * (δ / 4) < 0 := by nlinarith
      rw [hfac]
      exact mul_neg_of_pos_of_neg hp0 hin
    exact ⟨1 - δ / 4, hp0, hp1, not_feasible_binomial_zero_draw_of_gap_neg hα.1 hp0 hp1 hgap⟩
  · set p : ℝ := min (1 / 4) ((β - α) / 4)
    have hp_le1 : p ≤ 1 / 4 := min_le_left _ _
    have hp_le2 : p ≤ (β - α) / 4 := min_le_right _ _
    have hp0 : 0 < p := lt_min (by norm_num) (by linarith)
    have hp1 : p < 1 := by linarith
    have hgap : (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) < 0 := by
      have hfac : (α * p) ^ 2 + (α - β) * (p - 2 * p ^ 2) =
          p * (α ^ 2 * p - (β - α) * (1 - 2 * p)) := by ring
      have hα_sq : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
      have h1 : α ^ 2 * p ≤ (β - α) / 4 := by nlinarith
      have h2 : (β - α) / 2 ≤ (β - α) * (1 - 2 * p) := by nlinarith
      rw [hfac]
      exact mul_neg_of_pos_of_neg hp0 (by linarith)
    exact ⟨p, hp0, hp1, not_feasible_binomial_zero_draw_of_gap_neg hα.1 hp0 hp1 hgap⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro hfeas
    have hm0 : (1 - 1) * (1 / 2 : ℝ) + 1 * ((0 : ℕ) : ℝ) = 0 := by norm_num
    have hv14 : (1 - β) * ((1 / 2 : ℝ) * (1 - 1 / 2)) + β * (((0 : ℕ) : ℝ) - 1 / 2) ^ 2 =
        1 / 4 := by
      rw [Nat.cast_zero]
      ring
    have h0 := hfeas.2.1 hm0
    linarith

/-- Whenever `(α, β) ∈ [0, 1] × [0, 1]` lies outside the feasibility-preserving region
`α < 1 ∧ α * (1 - α) ≤ β ∧ β ≤ α` (i.e. `β < α * (1 - α) ∨ α < β ∨ α = 1`), there exist a
feasible initial pair `(μ₁, σSq₁)` and demand `d₀ : ℕ` whose one-step SES update is infeasible. -/
theorem exists_infeasible_ses_step_of_ne {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h : β < α * (1 - α) ∨ α < β ∨ α = 1) :
    ∃ (μ₁ σSq₁ : ℝ) (d₀ : ℕ),
      IsNatMomentFeasible μ₁ σSq₁ ∧
        ¬ IsNatMomentFeasible ((1 - α) * μ₁ + α * (d₀ : ℝ))
            ((1 - β) * σSq₁ + β * ((d₀ : ℝ) - μ₁) ^ 2) := by
  obtain ⟨p, hp0, hp1, hnot⟩ := exists_binomial_param_infeasible hα hβ h
  exact ⟨p, p * (1 - p), 0, isNatMomentFeasible_binomial_one hp0 hp1, hnot⟩

/-- Probabilistic infeasibility statement: whenever `(α, β) ∈ [0, 1] × [0, 1]` satisfies
`β < α * (1 - α) ∨ α < β ∨ α = 1`, there exist a feasible pair `(f₁, mse₁)` and a probability
measure `P` on `ℕ → ℕ` with square-integrable coordinates and time-`0` mean `f₁` and variance
`mse₁` under which the time-`1` SES update fails `IsNatMomentFeasible` with positive
probability. -/
theorem exists_infeasible_ses_prob_of_ne {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h : β < α * (1 - α) ∨ α < β ∨ α = 1) :
    ∃ (f₁ mse₁ : ℝ) (P : Measure (ℕ → ℕ)),
      IsNatMomentFeasible f₁ mse₁ ∧
        IsProbabilityMeasure P ∧
        (∀ t, MemLp (fun d : ℕ → ℕ ↦ (d t : ℝ)) 2 P) ∧
        ∫ d : ℕ → ℕ, (d 0 : ℝ) ∂P = f₁ ∧
        Var[fun d : ℕ → ℕ ↦ (d 0 : ℝ); P] = mse₁ ∧
        0 < P {d : ℕ → ℕ |
          ¬ IsNatMomentFeasible (sesMean α f₁ (fun s ↦ (d s : ℝ)) 1)
              (sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) 1)} := by
  obtain ⟨p, hp0, hp1, hnot⟩ := exists_binomial_param_infeasible hα hβ h
  let pI : unitInterval := ⟨p, ⟨hp0.le, hp1.le⟩⟩
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ binomial 1 pI
  have hbin_L2 : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (binomial 1 pI) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_binomial _)
  have hcoord_L2 : ∀ t, MemLp (fun d : ℕ → ℕ ↦ (d t : ℝ)) 2 P := by
    intro t
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ binomial 1 pI) t
    have hmap : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (P.map (Function.eval t)) := by
      rwa [hmp.map_eq]
    exact (memLp_map_measure_iff (by fun_prop) (measurable_pi_apply t).aemeasurable).1 hmap
  have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ binomial 1 pI) 0
  have hmean0 : ∫ d : ℕ → ℕ, (d 0 : ℝ) ∂P = p := by
    have hmap : ∫ n : ℕ, (n : ℝ) ∂(P.map (Function.eval 0)) = ∫ d : ℕ → ℕ, (d 0 : ℝ) ∂P :=
      integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)
    rw [← hmap, hmp0.map_eq]
    have hlaw := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, 1, pI)))
    rw [integral_map (by fun_prop) (by fun_prop)] at hlaw
    simpa [pI] using hlaw
  have hvar0 : Var[fun d : ℕ → ℕ ↦ (d 0 : ℝ); P] = p * (1 - p) := by
    have hmap : Var[fun n : ℕ ↦ (n : ℝ); P.map (Function.eval 0)] =
        Var[fun d : ℕ → ℕ ↦ (d 0 : ℝ); P] :=
      variance_map (by fun_prop) (measurable_pi_apply 0).aemeasurable
    rw [← hmap, hmp0.map_eq]
    have hlaw := TauCeti.Probability.variance_id_map_cast_binomial 1 pI
    rw [variance_map (by fun_prop) (by fun_prop), Function.id_comp] at hlaw
    simpa [pI] using hlaw
  refine ⟨p, p * (1 - p), P, isNatMomentFeasible_binomial_one hp0 hp1, inferInstance,
    hcoord_L2, hmean0, hvar0, ?_⟩
  have hsub : (Function.eval 0 ⁻¹' ({0} : Set ℕ)) ⊆
      {d : ℕ → ℕ | ¬ IsNatMomentFeasible (sesMean α p (fun s ↦ (d s : ℝ)) 1)
        (sesVar α β p (p * (1 - p)) (fun s ↦ (d s : ℝ)) 1)} := by
    intro d hd
    simp only [mem_preimage, Function.eval, mem_singleton_iff] at hd
    change ¬ IsNatMomentFeasible (sesMean α p (fun s ↦ (d s : ℝ)) 1)
        (sesVar α β p (p * (1 - p)) (fun s ↦ (d s : ℝ)) 1)
    simp only [sesMean_succ, sesMean_zero, sesVar_succ, sesVar_zero, hd]
    have hm : α * ((0 : ℕ) : ℝ) + (1 - α) * p = (1 - α) * p + α * ((0 : ℕ) : ℝ) := by ring
    have hv : β * (((0 : ℕ) : ℝ) - p) ^ 2 + (1 - β) * (p * (1 - p)) =
        (1 - β) * (p * (1 - p)) + β * (((0 : ℕ) : ℝ) - p) ^ 2 := by ring
    rwa [hm, hv]
  have hp0_pos : 0 < P (Function.eval 0 ⁻¹' ({0} : Set ℕ)) := by
    rw [hmp0.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet,
      binomial_singleton 1 0 pI]
    have hval : ((1 : ℕ).choose 0 : ℝ) * (pI : ℝ) ^ 0 * (1 - (pI : ℝ)) ^ (1 - 0) = 1 - p := by
      simp [pI]
    rw [hval]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)
  exact lt_of_lt_of_le hp0_pos (measure_mono hsub)

/-- At `α = 1 / 2` and `β = 2 / 5` (`α ≠ β`), every feasible `(μ, σSq)` and every demand `d : ℕ`
produces a feasible one-step SES update. -/
theorem ses_step_isNatMomentFeasible_half_twoFifths {μ σSq : ℝ}
    (h : IsNatMomentFeasible μ σSq) (d : ℕ) :
    IsNatMomentFeasible ((1 - 1 / 2) * μ + (1 / 2) * (d : ℝ))
      ((1 - 2 / 5) * σSq + (2 / 5) * ((d : ℝ) - μ) ^ 2) :=
  ses_step_isNatMomentFeasible_of_bounds (α := 1 / 2) (β := 2 / 5) h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) d

/-- Counterexample to unconditional one-step infeasibility when `α > β`: at `α = 1 / 2` and
`β = 2 / 5`, every feasible pair `(μ, σSq)` and every `d : ℕ` remains `IsNatMomentFeasible`. -/
theorem exists_alpha_gt_beta_always_feasible :
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (2 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (2 / 5 : ℝ) < 1 / 2 ∧
      ∀ μ σSq : ℝ, ∀ d : ℕ, IsNatMomentFeasible μ σSq →
        IsNatMomentFeasible ((1 - 1 / 2) * μ + (1 / 2) * (d : ℝ))
          ((1 - 2 / 5) * σSq + (2 / 5) * ((d : ℝ) - μ) ^ 2) :=
  ⟨by norm_num, by norm_num, by norm_num,
    fun _ _ d h ↦ ses_step_isNatMomentFeasible_half_twoFifths h d⟩

/-- Exact necessary and sufficient condition on `(α, β) ∈ [0, 1] × [0, 1]` for one-step SES
updates to preserve `IsNatMomentFeasible` across all feasible `(μ, σSq)` and demands `d : ℕ`. -/
theorem forall_ses_step_isNatMomentFeasible_iff {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∀ μ σSq : ℝ, ∀ d : ℕ, IsNatMomentFeasible μ σSq →
      IsNatMomentFeasible ((1 - α) * μ + α * (d : ℝ))
        ((1 - β) * σSq + β * ((d : ℝ) - μ) ^ 2)) ↔
      α < 1 ∧ α * (1 - α) ≤ β ∧ β ≤ α := by
  constructor
  · intro hall
    by_contra hnot
    have hor : β < α * (1 - α) ∨ α < β ∨ α = 1 := by
      rcases lt_or_ge β (α * (1 - α)) with h1 | h1
      · exact Or.inl h1
      · rcases lt_or_ge α β with h2 | h2
        · exact Or.inr (Or.inl h2)
        · rcases lt_or_eq_of_le hα.2 with h3 | h3
          · exact absurd ⟨h3, h1, h2⟩ hnot
          · exact Or.inr (Or.inr h3)
    obtain ⟨μ₁, σSq₁, d₀, hf, hinf⟩ := exists_infeasible_ses_step_of_ne hα hβ hor
    exact hinf (hall μ₁ σSq₁ d₀ hf)
  · rintro ⟨hα1, hlo, hhi⟩ _ _ d hf
    exact ses_step_isNatMomentFeasible_of_bounds hf hα.1 hα1 hlo hhi d

/-- Exact necessary and sufficient condition on `(α, β) ∈ [0, 1] × [0, 1]` for multi-step SES
updates to preserve `IsNatMomentFeasible` along every demand sequence `d : ℕ → ℕ` and time
`t : ℕ`. -/
theorem forall_ses_isNatMomentFeasible_iff {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∀ f₁ mse₁ : ℝ, IsNatMomentFeasible f₁ mse₁ → ∀ (d : ℕ → ℕ) (t : ℕ),
      IsNatMomentFeasible (sesMean α f₁ (fun s ↦ (d s : ℝ)) t)
        (sesVar α β f₁ mse₁ (fun s ↦ (d s : ℝ)) t)) ↔
      α < 1 ∧ α * (1 - α) ≤ β ∧ β ≤ α := by
  rw [← forall_ses_step_isNatMomentFeasible_iff hα hβ]
  constructor
  · intro hall μ σSq d hf
    have h1 := hall μ σSq hf (fun _ ↦ d) 1
    have hm : sesMean α μ (fun _ ↦ (d : ℝ)) 1 = (1 - α) * μ + α * (d : ℝ) := by
      rw [sesMean_succ, sesMean_zero, add_comm]
    have hv : sesVar α β μ σSq (fun _ ↦ (d : ℝ)) 1 =
        (1 - β) * σSq + β * ((d : ℝ) - μ) ^ 2 := by
      rw [sesVar_succ, sesMean_zero, sesVar_zero, add_comm]
    rwa [hm, hv] at h1
  · intro hstep f₁ mse₁ hf d t
    have hbounds := (forall_ses_step_isNatMomentFeasible_iff hα hβ).mp hstep
    exact ses_isNatMomentFeasible_of_bounds hf hα.1 hbounds.1 hbounds.2.1 hbounds.2.2 d t

end

end Papers.arxiv_2312_11273

end
