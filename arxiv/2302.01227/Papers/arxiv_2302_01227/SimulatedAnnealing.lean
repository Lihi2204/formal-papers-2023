module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Simulated Annealing Acceptance Probability and Geometric Cooling (Section 4)

Formalizes the acceptance probability, initial temperature calibration threshold, and geometric
cooling schedule of the VIMAX simulated annealing heuristic (`arXiv:2302.01227v1`, Section 4,
, lines 350–361).

## Main declarations

- `saAcceptanceProb`: Metropolis-style acceptance probability for positive temperature `T` (`1` if
  `0 < T` and `emax ≤ e₀`, `exp(-(emax - e₀) / T)` if `0 < T` and `e₀ < emax`, else `0`).
- `saInitTempThreshold`: initial temperature calibration `0.1 * eInit / (-log 0.95)`.
- `saTemperature`: geometric cooling schedule `0.95 ^ n * T₀`.
- `saAcceptanceProb_pos`, `saAcceptanceProb_le_one`, `saAcceptanceProb_ge_95_of_ge_initTemp`,
  `saTemperature_strictAnti`, `tendsto_saAcceptanceProb_zero`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 4, ,
  line 357): `saAcceptanceProb`, `saInitTempThreshold`, `saTemperature`,
  `saAcceptanceProb_ge_95_of_ge_initTemp`, `saTemperature_strictAnti`,
  `tendsto_saAcceptanceProb_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_01227

/-- Acceptance probability of a candidate solution of objective value `e₀` when the incumbent
best value is `emax` at positive temperature `T` (`arXiv:2302.01227v1`, Section 4, line 357):
`1` when `0 < T` and `emax ≤ e₀`, `exp(-(emax - e₀) / T)` when `0 < T` and `e₀ < emax`, and `0`
outside the positive-temperature domain (`T ≤ 0`). -/
noncomputable def saAcceptanceProb (e₀ emax T : ℝ) : ℝ :=
  if 0 < T then if emax ≤ e₀ then 1 else Real.exp (-(emax - e₀) / T) else 0

/-- Initial temperature threshold `T_init = 0.1 * eInit / (-log 0.95)` guaranteeing acceptance
probability at least `0.95` for solutions attaining at least `90%` of `eInit`
(`arXiv:2302.01227v1`, Section 4, line 357). -/
noncomputable def saInitTempThreshold (eInit : ℝ) : ℝ := 0.1 * eInit / (-Real.log 0.95)

/-- Geometric cooling schedule `T_n = 0.95 ^ n * T₀` (`arXiv:2302.01227v1`, Section 4, line 357). -/
noncomputable def saTemperature (T₀ : ℝ) (n : ℕ) : ℝ := (0.95 : ℝ) ^ n * T₀

/-- Simulated annealing acceptance probability is strictly positive for any positive temperature
`0 < T`. -/
theorem saAcceptanceProb_pos (e₀ emax : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < saAcceptanceProb e₀ emax T := by
  unfold saAcceptanceProb; simp only [hT, ↓reduceIte]; split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- Simulated annealing acceptance probability is at most `1` for any positive temperature
`0 < T`. -/
theorem saAcceptanceProb_le_one (e₀ emax : ℝ) {T : ℝ} (hT : 0 < T) :
    saAcceptanceProb e₀ emax T ≤ 1 := by
  unfold saAcceptanceProb; simp only [hT, ↓reduceIte]; split_ifs with hle
  · exact le_rfl
  · push Not at hle; rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le

/-- **Initial Temperature Guarantee (`arXiv:2302.01227v1`, Section 4, line 357)**: if `0 < eInit`
and `saInitTempThreshold eInit ≤ T`, any candidate with `0.9 * eInit ≤ e₀` is accepted with
probability at least `0.95`. -/
theorem saAcceptanceProb_ge_95_of_ge_initTemp {eInit e₀ T : ℝ}
    (heInit : 0 < eInit) (hT : saInitTempThreshold eInit ≤ T) (he₀ : 0.9 * eInit ≤ e₀) :
    0.95 ≤ saAcceptanceProb e₀ eInit T := by
  unfold saAcceptanceProb
  have hDenPos : 0 < -Real.log 0.95 := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hNumPos : 0 < 0.1 * eInit := mul_pos (by norm_num) heInit
  have hThreshPos : 0 < saInitTempThreshold eInit := div_pos hNumPos hDenPos
  have hTPos : 0 < T := hThreshPos.trans_le hT
  simp only [hTPos, ↓reduceIte]; split_ifs with hle
  · norm_num
  · push Not at hle
    have hDiv : (eInit - e₀) / T ≤ -Real.log 0.95 :=
      (div_le_div_of_nonneg_right (by linarith) hTPos.le).trans
        ((div_le_div_of_nonneg_left hNumPos.le hThreshPos hT).trans_eq (by
          unfold saInitTempThreshold; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hNumPos.ne']))
    exact (Real.exp_log (by norm_num)).symm.trans_le
      (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))

/-- For positive initial temperature `0 < T₀`, the cooling schedule `n ↦ 0.95 ^ n * T₀` is
strictly decreasing. -/
theorem saTemperature_strictAnti {T₀ : ℝ} (hT₀ : 0 < T₀) : StrictAnti (saTemperature T₀) :=
  fun _ _ hmn ↦
    mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn) hT₀

/-- For any strictly suboptimal candidate (`e₀ < emax`) and positive initial temperature `0 < T₀`,
the simulated annealing acceptance probability tends to `0` as the iteration count `n → ∞`. -/
theorem tendsto_saAcceptanceProb_zero {e₀ emax T₀ : ℝ} (he : e₀ < emax) (hT₀ : 0 < T₀) :
    Filter.Tendsto (fun n ↦ saAcceptanceProb e₀ emax (saTemperature T₀ n))
      Filter.atTop (nhds 0) := by
  have hEq : (fun n ↦ saAcceptanceProb e₀ emax (saTemperature T₀ n)) =
      Real.exp ∘ fun n ↦ -((emax - e₀) * (saTemperature T₀ n)⁻¹) := by
    ext n
    have hTn : 0 < saTemperature T₀ n := mul_pos (pow_pos (by norm_num) n) hT₀
    simp only [saAcceptanceProb, hTn, ↓reduceIte, not_le.mpr he, Function.comp_apply]
    congr 1; ring
  rw [hEq]
  have hTempZero : Filter.Tendsto (saTemperature T₀) Filter.atTop (nhds 0) := by
    unfold saTemperature
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const T₀
  have hTempNhdsGT : Filter.Tendsto (saTemperature T₀) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTempZero
      (Filter.Eventually.of_forall fun n ↦ mul_pos (pow_pos (by norm_num) n) hT₀)
  exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop (sub_pos.mpr he) (tendsto_inv_nhdsGT_zero.comp hTempNhdsGT)))

end Papers.arxiv_2302_01227
