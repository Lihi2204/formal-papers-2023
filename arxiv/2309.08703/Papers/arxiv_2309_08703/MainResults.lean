module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, Amir Yehudayoff, "The
   discrepancy of greater-than", arXiv:2309.08703 (v1), https://arxiv.org/abs/2309.08703.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08703.Defs
public import Papers.arxiv_2309_08703.LowerBound
public import Papers.arxiv_2309_08703.PreviousDistributions
public import Papers.arxiv_2309_08703.UpperBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Main Asymptotic Theorem for the Discrepancy of Greater-Than

This module combines the upper bound from `UpperBound` and the lower bound from `LowerBound` to
establish the main theorem of Srinivasan and Yehudayoff (`arXiv:2309.08703v1`), showing that
$\mathrm{disc}(G_n) = (1 - o(1)) \frac{\pi}{2 \ln n}$ as $n \to \infty$, together with explicit
non-vacuity witnesses on non-degenerate matrices and distributions.

## Main declarations

- `discrepancy_greaterThan_two_sided_bound`: quantitative two-sided bound
  $\frac{\pi}{2(\ln n + 2\pi)} \leq \mathrm{disc}(G_n) \leq \frac{\pi}{2(\ln n - 3)}$ for all
  $n \geq 21$.
- `discrepancy_greaterThan_asymptotic`: main theorem
  $\lim_{n \to \infty} \frac{\mathrm{disc}(G_n)}{\pi / (2 \ln n)} = 1$.
- `discrepancy_greaterThanToeplitz_asymptotic`: corresponding asymptotic for $G^{\mathrm{toep}}_n$.
- `nonvacuity_greaterThan_twenty_one`, `nonvacuity_bvPMF_four`: explicit non-degenerate
  instantiations verifying joint satisfiability of all main hypotheses.

## Source correspondence

- `discrepancy_greaterThan_asymptotic`: Main Theorem (`greater_than_discrepancy_2.tex`,
  lines 163--165).

## Formalization Notes

None (see `UpperBound.antiDiagonal_double_count_discrepancy` and
`README.md#formalization-notes` for the minor $\ell = 0$ indexing note in the proof of Claim
`clm:Hlarge`).
-/

public section

namespace Papers.arxiv_2309_08703

open Filter Topology

/-- Quantitative two-sided bound on $\mathrm{disc}(G_n)$ for all $n \geq 21$:
$\frac{\pi}{2(\ln n + 2\pi)} \leq \mathrm{disc}(G_n) \leq \frac{\pi}{2(\ln n - 3)}$. -/
theorem discrepancy_greaterThan_two_sided_bound (n : ℕ) (hn : 21 ≤ n) :
    Real.pi / (2 * (Real.log (n : ℝ) + 2 * Real.pi)) ≤ matrixDiscrepancy (greaterThanHankel n) ∧
      matrixDiscrepancy (greaterThanHankel n) ≤ Real.pi / (2 * (Real.log (n : ℝ) - 3)) :=
  ⟨matrixDiscrepancy_greaterThanHankel_ge n (by omega),
    matrixDiscrepancy_greaterThanHankel_le n hn⟩

/-- Main Theorem (`greater_than_discrepancy_2.tex`, lines 163--165): the discrepancy of the
$n \times n$ greater-than matrix satisfies
$\mathrm{disc}(G_n) = (1 - o(1)) \frac{\pi}{2 \ln n}$, i.e.,
$\lim_{n \to \infty} \frac{\mathrm{disc}(G_n)}{\pi / (2 \ln n)} = 1$. -/
theorem discrepancy_greaterThan_asymptotic :
    Tendsto
      (fun n : ℕ ↦ matrixDiscrepancy (greaterThanHankel n) / (Real.pi / (2 * Real.log (n : ℝ))))
      atTop (nhds 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow_lim :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (Real.log (n : ℝ) + 2 * Real.pi))
        atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (2 * Real.pi) / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hden : Tendsto (fun n : ℕ ↦ 1 + (2 * Real.pi) / Real.log (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinv
    have hdiv :
        Tendsto (fun n : ℕ ↦ (1 + (2 * Real.pi) / Real.log (n : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using hden.inv₀ one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 21] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact Real.log_pos this
    have hden_pos : 0 < Real.log (n : ℝ) + 2 * Real.pi := by linarith [Real.pi_pos]
    field_simp [hlog_pos.ne', hden_pos.ne']
  have hlog_gt_three : ∀ n : ℕ, 21 ≤ n → 3 < Real.log (n : ℝ) := by
    intro n hn
    have h1 : (39 / 40 : ℝ) ≤ Real.exp (-(1 / 40 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 40 : ℝ))]
    have h2 : Real.exp (1 / 40 : ℝ) ≤ 40 / 39 := by
      have hmul : Real.exp (1 / 40 : ℝ) * Real.exp (-(1 / 40 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (1 / 40 : ℝ) := Real.exp_pos _
      nlinarith
    have hexp : Real.exp 3 < (n : ℝ) := by
      have h3 : Real.exp 3 = (Real.exp (1 / 40 : ℝ)) ^ 120 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp (1 / 40 : ℝ)) ^ 120 ≤ (40 / 39 : ℝ) ^ 120 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h2 120
      have hnum : (40 / 39 : ℝ) ^ 120 < 21 := by norm_num
      have hn21 : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 3) hexp
  have hhigh_lim :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (Real.log (n : ℝ) - 3)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (3 : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hden : Tendsto (fun n : ℕ ↦ 1 - (3 : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hdiv :
        Tendsto (fun n : ℕ ↦ (1 - (3 : ℝ) / Real.log (n : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using hden.inv₀ one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 21] with n hn
    have hlog_gt : 3 < Real.log (n : ℝ) := hlog_gt_three n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsub_pos : 0 < Real.log (n : ℝ) - 3 := by linarith
    field_simp [hlog_pos.ne', hsub_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 21] with n hn
    obtain ⟨hge, _⟩ := discrepancy_greaterThan_two_sided_bound n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      exact Real.log_pos this
    have hden_pos : 0 < Real.log (n : ℝ) + 2 * Real.pi := by linarith [Real.pi_pos]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [le_div_iff₀ (by positivity)]
    calc
      Real.log (n : ℝ) / (Real.log (n : ℝ) + 2 * Real.pi) * (Real.pi / (2 * Real.log (n : ℝ))) =
          Real.pi / (2 * (Real.log (n : ℝ) + 2 * Real.pi)) := by
        field_simp [hlog_pos.ne', hden_pos.ne', hpi_pos.ne']
      _ ≤ matrixDiscrepancy (greaterThanHankel n) := hge
  · filter_upwards [eventually_ge_atTop 21] with n hn
    obtain ⟨_, hle⟩ := discrepancy_greaterThan_two_sided_bound n hn
    have hlog_gt : 3 < Real.log (n : ℝ) := hlog_gt_three n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsub_pos : 0 < Real.log (n : ℝ) - 3 := by linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    rw [div_le_iff₀ (by positivity)]
    calc
      matrixDiscrepancy (greaterThanHankel n) ≤ Real.pi / (2 * (Real.log (n : ℝ) - 3)) := hle
      _ = Real.log (n : ℝ) / (Real.log (n : ℝ) - 3) * (Real.pi / (2 * Real.log (n : ℝ))) := by
        field_simp [hlog_pos.ne', hsub_pos.ne', hpi_pos.ne']

/-- Main Theorem for the Toeplitz orientation $G^{\mathrm{toep}}_n$:
$\lim_{n \to \infty} \frac{\mathrm{disc}(G^{\mathrm{toep}}_n)}{\pi / (2 \ln n)} = 1$. -/
theorem discrepancy_greaterThanToeplitz_asymptotic :
    Tendsto
      (fun n : ℕ ↦
        matrixDiscrepancy (greaterThanToeplitz n) / (Real.pi / (2 * Real.log (n : ℝ))))
      atTop (nhds 1) := by
  simpa only [matrixDiscrepancy_greaterThanToeplitz_eq] using discrepancy_greaterThan_asymptotic

/-- Concrete non-vacuity check on $n = 21$: the hypotheses of the two-sided bound hold and yield
strictly positive upper and lower bounds on $\mathrm{disc}(G_{21})$. -/
theorem nonvacuity_greaterThan_twenty_one :
    0 < Real.pi / (2 * (Real.log (21 : ℝ) + 2 * Real.pi)) ∧
      Real.pi / (2 * (Real.log (21 : ℝ) + 2 * Real.pi)) ≤
        matrixDiscrepancy (greaterThanHankel 21) ∧
      matrixDiscrepancy (greaterThanHankel 21) ≤ Real.pi / (2 * (Real.log (21 : ℝ) - 3)) := by
  obtain ⟨hge, hle⟩ := discrepancy_greaterThan_two_sided_bound 21 le_rfl
  have hlog_pos : 0 < Real.log (21 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 < Real.pi / (2 * (Real.log (21 : ℝ) + 2 * Real.pi)) := by
    have hpi := Real.pi_pos
    positivity
  exact ⟨hpos, hge, hle⟩

/-- Concrete non-vacuity check on $m = 4$ ($n = 16$): the Braverman--Weinstein witness vectors are
$\ell_\infty$-unit and achieve strictly positive discrepancy against $G^{\mathrm{toep}}_{16}$. -/
theorem nonvacuity_bvPMF_four :
    IsUnitLInf (bvWitnessX 4) ∧ IsUnitLInf (bvWitnessY 4) ∧
      0 < matrixDiscrepancyWrt (greaterThanToeplitz (2 ^ 4)) (bvPMF 4) := by
  refine ⟨isUnitLInf_bvWitnessX le_rfl, isUnitLInf_bvWitnessY 4, ?_⟩
  obtain ⟨c, hc_pos, hbound⟩ := bvPMF_discrepancy_lower_bound
  have hlog_pos : 0 < Real.log ((2 ^ 4 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hdiv_pos : 0 < c / Real.sqrt (Real.log ((2 ^ 4 : ℕ) : ℝ)) := by positivity
  exact lt_of_lt_of_le hdiv_pos (hbound 4 le_rfl)

end Papers.arxiv_2309_08703
