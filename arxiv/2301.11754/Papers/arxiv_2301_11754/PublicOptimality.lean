module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.PublicWaterFilling

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Benchmark Evaluation and Ternary Optimality of Public Water-Filling

Exact evaluation and LP optimality of the binary water-filling mechanism on the 4-state
public-observation benchmark (`Example 4`, `Eq. (67)`) and exact optimality
together with the $|\mathcal{B}| = 1$ closed-form utility formula for ternary public alphabets
$|\mathcal{Y}| = 3$ (`Theorem 5`) in `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.ex4Joint`, `Papers.arxiv_2301_11754.ex4Channel`,
  `Papers.arxiv_2301_11754.ex4_alg3Channel_eq`, `Papers.arxiv_2301_11754.ex4_privacy`,
  `Papers.arxiv_2301_11754.ex4_utility_eq`, `Papers.arxiv_2301_11754.ex4_utility_bounds`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_ex4Joint_eq`: 4-state public-observation
  benchmark (`Example 4`, `Eq. (67)`), step-by-step coincidence of `alg3Channel` with
  `ex4Channel`, exact symbolic utility, decimal enclosure, and LP optimality
  $g_0(X, Y) = I(Y; U)$.
- `Papers.arxiv_2301_11754.alg3_optimal_of_card_three`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_eq_binEntropy2_of_card_three_eq_one`: exact
  optimality of Algorithm 3 when $|\mathcal{X}| = 2$ and $|\mathcal{Y}| = 3$, and closed-form
  identity $g_0(X, Y) = H_b(p_Y(y_1))$ in the $|\mathcal{B}| = 1$ case (`Theorem 5`).

## Source correspondence

- Section IV (`Example 4`, `Eq. (67)`, `main.tex:1338-1360`): `ex4Joint`, `ex4Channel`,
  `ex4_jointSnd_ne_zero`, `ex4_mutualInfo2_ne_zero`, `ex4_alg3Channel_eq`, `ex4_privacy`,
  `ex4_utility_eq`, `ex4_utility_bounds`, `publicTradeoff_zero_ex4Joint_eq`.
- Section IV (`Theorem 5`, `main.tex:1506-1526`): `alg3_optimal_of_card_three`,
  `publicTradeoff_zero_eq_binEntropy2_of_card_three_eq_one`.

## Formalization Notes

- In `Section IV, Example 4` (`arXiv:2301.11754v1`, `main.tex:1346-1360`), for `Eq. (67)`,
  Algorithm 3 yields
  $I(Y; U) = g_0(X, Y) = \frac{7}{4} - \frac{2}{13} H_b(\frac{3}{16}) -
  \frac{245}{351} H_b(\frac{27}{40}) - \frac{4}{27} H_b(\frac{27}{32}) \approx 0.915258$ bits
  (`ex4_alg3Channel_eq`, `ex4_utility_eq`, `ex4_utility_bounds`,
  `publicTradeoff_zero_ex4Joint_eq`) rather than the printed decimal $0.9063$.
- `alg3_optimal_of_card_three` and `publicTradeoff_zero_eq_binEntropy2_of_card_three_eq_one` state
  explicitly the section's non-independence hypothesis `hI : mutualInfo2 pXY ≠ 0`
  (`main.tex:1294, 1510`) and full-support hypothesis `hY : ∀ y : Y, jointSnd pXY y ≠ 0` needed
  for `alg3Channel` and $p(x_0 \mid y)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-! ### Example 4 (`main.tex:1338-1360`, `Eq. (67)`) -/

section Example4

private def ex4Tbl : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 3 / 20 | 1, 0 => 7 / 20
  | 0, 1 => 1 / 5  | 1, 1 => 1 / 20
  | 0, 2 => 1 / 16 | 1, 2 => 1 / 16
  | 0, 3 => 1 / 20 | 1, 3 => 3 / 40

/-- Benchmark joint distribution $p_{X, Y}$ on `Fin 2 × Fin 4` with marginal
$p_Y = (1/2, 1/4, 1/8, 1/8)$ and conditional column probabilities
$p_{X \mid Y}(0 \mid \cdot) = (3/10, 4/5, 1/2, 2/5)$. -/
@[nolint defsWithUnderscore]
def ex4Joint : PMF (Fin 2 × Fin 4) :=
  PMF.ofFintype (fun p ↦ ENNReal.ofReal (ex4Tbl p.1 p.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ⟨x, y⟩ _ ↦ by
        fin_cases x <;> fin_cases y <;> norm_num [ex4Tbl]),
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [ex4Tbl])

private def ex4ChanTbl : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 3 / 52 | 0, 1 => 49 / 52 | 0, 2 => 0
  | 1, 0 => 0      | 1, 1 => 49 / 54 | 1, 2 => 5 / 54
  | 2, 0 => 1      | 2, 1 => 0       | 2, 2 => 0
  | 3, 0 => 0      | 3, 1 => 0       | 3, 2 => 1

/-- Three-output water-filling channel $p_{U \mid Y} : \mathrm{Fin}\,4 \to \Delta(\mathrm{Fin}\,3)$
associated with `ex4Joint`. -/
@[nolint defsWithUnderscore]
def ex4Channel : Fin 4 → PMF (Fin 3) := fun y ↦
  PMF.ofFintype (fun u ↦ ENNReal.ofReal (ex4ChanTbl y u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ by
        fin_cases y <;> fin_cases u <;> norm_num [ex4ChanTbl]), Fin.sum_univ_three]
    fin_cases y <;> norm_num [ex4ChanTbl])

private lemma pmfReal_ex4Joint (x : Fin 2) (y : Fin 4) :
    pmfReal ex4Joint (x, y) = ex4Tbl x y := by
  rw [pmfReal_def, ex4Joint, PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (by fin_cases x <;> fin_cases y <;> norm_num [ex4Tbl])]

private lemma pmfReal_ex4Channel (y : Fin 4) (u : Fin 3) :
    pmfReal (ex4Channel y) u = ex4ChanTbl y u := by
  rw [pmfReal_def, ex4Channel, PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (by fin_cases y <;> fin_cases u <;> norm_num [ex4ChanTbl])]

private lemma pmfReal_jointSnd_ex4Joint (y : Fin 4) :
    pmfReal (jointSnd ex4Joint) y =
      match y with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 8 | 3 => 1 / 8 := by
  rw [pmfReal_jointSnd, Fin.sum_univ_two, pmfReal_ex4Joint, pmfReal_ex4Joint]
  fin_cases y <;> norm_num [ex4Tbl]

private lemma pmfReal_jointFst_ex4Joint_zero :
    pmfReal (jointFst ex4Joint) 0 = 37 / 80 := by
  rw [pmfReal_jointFst, Fin.sum_univ_four]
  simp_rw [pmfReal_ex4Joint]
  norm_num [ex4Tbl]

/-- Full-support condition $p_Y(y) \ne 0$ for every public realization $y \in \mathrm{Fin}\,4$ of
`ex4Joint`. -/
lemma ex4_jointSnd_ne_zero (y : Fin 4) : jointSnd ex4Joint y ≠ 0 :=
  (pmfReal_pos_iff _ _).1 (by rw [pmfReal_jointSnd_ex4Joint]; fin_cases y <;> norm_num)

private lemma condMatrixXY_ex4Joint_zero (y : Fin 4) :
    condMatrixXY ex4Joint 0 y =
      match y with | 0 => 3 / 10 | 1 => 4 / 5 | 2 => 1 / 2 | 3 => 2 / 5 := by
  have hy := ex4_jointSnd_ne_zero y
  rw [condMatrixXY_apply, dite_eq_left hy, pmfReal_condPMF, pmfReal_ex4Joint,
    pmfReal_jointSnd_ex4Joint]
  fin_cases y <;> norm_num [ex4Tbl]

/-- Non-independence $I(X; Y) \ne 0$ of `ex4Joint`. -/
lemma ex4_mutualInfo2_ne_zero : mutualInfo2 ex4Joint ≠ 0 := by
  rw [ne_eq, mutualInfo2_eq_zero_iff]; push Not
  refine ⟨0, 0, ?_⟩
  rw [pmfReal_ex4Joint, pmfReal_jointFst_ex4Joint_zero, pmfReal_jointSnd_ex4Joint]
  norm_num [ex4Tbl]

private def ex4Levels : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 1 / 2    | 0, 1 => 1 / 4   | 0, 2 => 1 / 8 | 0, 3 => 1 / 8
  | 1, 0 => 49 / 104 | 1, 1 => 1 / 4   | 1, 2 => 0     | 1, 3 => 1 / 8
  | 2, 0 => 0        | 2, 1 => 5 / 216 | 2, 2 => 0     | 2, 3 => 1 / 8
  | 3, _ => 0

/-- Step-by-step verification that Algorithm 3 on `ex4Joint` (with $x_0 = 0$) terminates in
$N = 3$ iterations and outputs `ex4Channel`. -/
theorem ex4_alg3Channel_eq :
    alg3Steps ex4Joint 0 = 3 ∧
      alg3Channel ex4Joint 0 rfl ex4_jointSnd_ne_zero ex4_mutualInfo2_ne_zero = ex4Channel := by
  have hB : alg3EqualSet ex4Joint 0 = ∅ := by
    ext y; simp only [mem_alg3EqualSet, Finset.notMem_empty, iff_false]
    rw [condMatrixXY_ex4Joint_zero, pmfReal_jointFst_ex4Joint_zero]
    fin_cases y <;> norm_num
  have hy₀_val : ∀ k : Fin 3, (![0, 0, 3] : Fin 3 → Fin 4) k ∈ alg3BelowSet ex4Joint 0 := fun k ↦ by
    rw [mem_alg3BelowSet, condMatrixXY_ex4Joint_zero, pmfReal_jointFst_ex4Joint_zero]
    fin_cases k <;> norm_num
  have hy₀'_val : ∀ k : Fin 3,
      (![2, 1, 1] : Fin 3 → Fin 4) k ∈ alg3AboveSet ex4Joint 0 := fun k ↦ by
    rw [mem_alg3AboveSet, condMatrixXY_ex4Joint_zero, pmfReal_jointFst_ex4Joint_zero]
    fin_cases k <;> norm_num
  obtain ⟨hsteps, hchan⟩ := alg3Channel_eq_of_steps (pXY := ex4Joint) (x₀ := 0) rfl
    ex4_jointSnd_ne_zero ex4_mutualInfo2_ne_zero hB ex4Levels ![0, 0, 3] ![2, 1, 1]
    (fun y ↦ by rw [pmfReal_jointSnd_ex4Joint]; fin_cases y <;> norm_num [ex4Levels])
    (fun k ↦ ⟨hy₀_val k, by fin_cases k <;> norm_num [ex4Levels], fun y hy ha hne ↦ by
      rw [mem_alg3BelowSet, condMatrixXY_ex4Joint_zero, pmfReal_jointFst_ex4Joint_zero] at hy
      rw [condMatrixXY_ex4Joint_zero, condMatrixXY_ex4Joint_zero]
      fin_cases k <;> fin_cases y <;> dsimp [ex4Levels] at * <;> norm_num at *⟩)
    (fun k ↦ ⟨hy₀'_val k, by fin_cases k <;> norm_num [ex4Levels], fun y hy ha hne ↦ by
      rw [mem_alg3AboveSet, condMatrixXY_ex4Joint_zero, pmfReal_jointFst_ex4Joint_zero] at hy
      rw [condMatrixXY_ex4Joint_zero, condMatrixXY_ex4Joint_zero]
      fin_cases k <;> fin_cases y <;> dsimp [ex4Levels] at * <;> norm_num at *⟩)
    (fun k y ↦ by
      dsimp only
      rw [alg3PairWeight_def, condMatrixXY_ex4Joint_zero, condMatrixXY_ex4Joint_zero,
        pmfReal_jointFst_ex4Joint_zero]
      fin_cases k <;> fin_cases y <;> norm_num [ex4Levels])
    (fun y ↦ by fin_cases y <;> norm_num [ex4Levels])
  refine ⟨hsteps, funext fun y ↦ pmf_ext_real fun u ↦ ?_⟩
  have hu3 : u.1 < 3 := by have := u.2; simp at this; omega
  rw [hchan y u, dite_eq_left hu3]
  change (ex4Levels (⟨u.1, hu3⟩ : Fin 3).castSucc y -
      ex4Levels (⟨u.1, hu3⟩ : Fin 3).succ y) / pmfReal (jointSnd ex4Joint) y =
    pmfReal (ex4Channel y) ⟨u.1, hu3⟩
  rw [pmfReal_ex4Channel, pmfReal_jointSnd_ex4Joint]
  fin_cases y <;> fin_cases u <;> norm_num [ex4Levels, ex4ChanTbl]

/-- Perfect privacy $I(X; U) = 0$ of `ex4Channel` on `ex4Joint`. -/
theorem ex4_privacy : mutualInfo2 (publicXU ex4Joint ex4Channel) = 0 := by
  rw [← ex4_alg3Channel_eq.2]
  exact mutualInfo2_publicXU_alg3Channel ex4Joint 0 rfl ex4_jointSnd_ne_zero ex4_mutualInfo2_ne_zero

private lemma entropy2_jointSnd_ex4Joint : entropy2 (jointSnd ex4Joint) = 7 / 4 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [entropy2_def, Fin.sum_univ_four]
  simp_rw [pmfReal_jointSnd_ex4Joint]
  rw [Real.negMulLog, Real.negMulLog, Real.negMulLog,
    show (1 / 2 : ℝ) = 2⁻¹ by norm_num, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
    show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_inv]
  simp only [Real.log_zpow]; field_simp [hlog2]; ring

/-- Exact symbolic utility of `ex4Channel` on `ex4Joint`:
$$I(Y; U) = \frac{7}{4} - \left(\frac{2}{13} H_b\!\left(\frac{3}{16}\right) +
\frac{245}{351} H_b\!\left(\frac{27}{40}\right) +
\frac{4}{27} H_b\!\left(\frac{27}{32}\right)\right).$$ -/
theorem ex4_utility_eq :
    mutualInfo2 (publicYU ex4Joint ex4Channel) =
      7 / 4 - ((2 / 13) * binEntropy2 (3 / 16) +
        (245 / 351) * binEntropy2 (27 / 40) + (4 / 27) * binEntropy2 (27 / 32)) := by
  have hpU : ∀ u : Fin 3, pmfReal (publicU ex4Joint ex4Channel) u =
      match u with | 0 => 2 / 13 | 1 => 245 / 351 | 2 => 4 / 27 := fun u ↦ by
    rw [pmfReal_publicU, Fin.sum_univ_four]; simp_rw [pmfReal_jointSnd_ex4Joint, pmfReal_ex4Channel]
    fin_cases u <;> norm_num [ex4ChanTbl]
  have hu0 : publicU ex4Joint ex4Channel 0 ≠ 0 := (pmfReal_pos_iff _ _).1 (by rw [hpU 0]; norm_num)
  have hu1 : publicU ex4Joint ex4Channel 1 ≠ 0 := (pmfReal_pos_iff _ _).1 (by rw [hpU 1]; norm_num)
  have hu2 : publicU ex4Joint ex4Channel 2 ≠ 0 := (pmfReal_pos_iff _ _).1 (by rw [hpU 2]; norm_num)
  have hcp : ∀ (u : Fin 3) (hu : publicU ex4Joint ex4Channel u ≠ 0) (a b : Fin 4) (f : ℝ),
      a ≠ b → pmfReal (jointSnd ex4Joint) a * ex4ChanTbl a u /
        pmfReal (publicU ex4Joint ex4Channel) u = f →
      pmfReal (jointSnd ex4Joint) b * ex4ChanTbl b u /
        pmfReal (publicU ex4Joint ex4Channel) u = 1 - f →
      (∀ y, y ≠ a → y ≠ b → ex4ChanTbl y u = 0) →
      entropy2 (condPMF (publicYU ex4Joint ex4Channel) u
        (by simpa [jointSnd_publicYU] using hu)) = binEntropy2 f :=
    fun u hu a b f hab ha hb ho ↦ entropy2_two_point _ hab
      (by rw [pmfReal_condPMF, jointSnd_publicYU, pmfReal_publicYU, pmfReal_ex4Channel, ha])
      (by rw [pmfReal_condPMF, jointSnd_publicYU, pmfReal_publicYU, pmfReal_ex4Channel, hb])
      (fun y hya hyb ↦ by rw [pmfReal_condPMF, jointSnd_publicYU, pmfReal_publicYU,
        pmfReal_ex4Channel, ho y hya hyb, mul_zero, zero_div])
  have hc0 := hcp 0 hu0 0 2 (3 / 16) (by decide)
    (by rw [pmfReal_jointSnd_ex4Joint 0, hpU 0]; norm_num [ex4ChanTbl])
    (by rw [pmfReal_jointSnd_ex4Joint 2, hpU 0]; norm_num [ex4ChanTbl])
    (fun y hya hyb ↦ by fin_cases y <;> first | exact absurd rfl hya | exact absurd rfl hyb | rfl)
  have hc1 := hcp 1 hu1 0 1 (27 / 40) (by decide)
    (by rw [pmfReal_jointSnd_ex4Joint 0, hpU 1]; norm_num [ex4ChanTbl])
    (by rw [pmfReal_jointSnd_ex4Joint 1, hpU 1]; norm_num [ex4ChanTbl])
    (fun y hya hyb ↦ by fin_cases y <;> first | exact absurd rfl hya | exact absurd rfl hyb | rfl)
  have hc2 := hcp 2 hu2 3 1 (27 / 32) (by decide)
    (by rw [pmfReal_jointSnd_ex4Joint 3, hpU 2]; norm_num [ex4ChanTbl])
    (by rw [pmfReal_jointSnd_ex4Joint 1, hpU 2]; norm_num [ex4ChanTbl])
    (fun y hya hyb ↦ by fin_cases y <;> first | exact absurd rfl hya | exact absurd rfl hyb | rfl)
  rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU, condEntropy2_publicYU_eq,
    Fin.sum_univ_three, dite_eq_left hu0, dite_eq_left hu1, dite_eq_left hu2,
    hpU 0, hpU 1, hpU 2, hc0, hc1, hc2, entropy2_jointSnd_ex4Joint]

private lemma ex4_binEntropy2_logs :
    binEntropy2 (3 / 16) * Real.log 2 =
      4 * Real.log 2 - (3 / 16) * Real.log 3 - (13 / 16) * Real.log 13 ∧
    binEntropy2 (27 / 40) * Real.log 2 =
      3 * Real.log 2 + Real.log 5 - (81 / 40) * Real.log 3 - (13 / 40) * Real.log 13 ∧
    binEntropy2 (27 / 32) * Real.log 2 =
      5 * Real.log 2 - (81 / 32) * Real.log 3 - (5 / 32) * Real.log 5 ∧
    binEntropy2 (3 / 8) * Real.log 2 =
      3 * Real.log 2 - (3 / 8) * Real.log 3 - (5 / 8) * Real.log 5 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binEntropy2_eq_negMulLog, div_mul_cancel₀ _ hlog2,
      show (1 - 3 / 16 : ℝ) = 13 / 16 by norm_num, Real.negMulLog, Real.negMulLog,
      show (3 / 16 : ℝ) = 3 * (2 : ℝ) ^ (-4 : ℤ) by norm_num,
      show (13 / 16 : ℝ) = 13 * (2 : ℝ) ^ (-4 : ℤ) by norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_zpow]; ring
  · rw [binEntropy2_eq_negMulLog, div_mul_cancel₀ _ hlog2,
      show (1 - 27 / 40 : ℝ) = 13 / 40 by norm_num, Real.negMulLog, Real.negMulLog,
      show (27 / 40 : ℝ) = (3 : ℝ) ^ 3 * ((2 : ℝ) ^ (-3 : ℤ) * 5⁻¹) by norm_num,
      show (13 / 40 : ℝ) = 13 * ((2 : ℝ) ^ (-3 : ℤ) * 5⁻¹) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_zpow, Real.log_inv]; push_cast; ring
  · rw [binEntropy2_eq_negMulLog, div_mul_cancel₀ _ hlog2,
      show (1 - 27 / 32 : ℝ) = 5 / 32 by norm_num, Real.negMulLog, Real.negMulLog,
      show (27 / 32 : ℝ) = (3 : ℝ) ^ 3 * (2 : ℝ) ^ (-5 : ℤ) by norm_num,
      show (5 / 32 : ℝ) = 5 * (2 : ℝ) ^ (-5 : ℤ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_zpow]; ring
  · rw [binEntropy2_eq_negMulLog, div_mul_cancel₀ _ hlog2,
      show (1 - 3 / 8 : ℝ) = 5 / 8 by norm_num, Real.negMulLog, Real.negMulLog,
      show (3 / 8 : ℝ) = 3 * (2 : ℝ) ^ (-3 : ℤ) by norm_num,
      show (5 / 8 : ℝ) = 5 * (2 : ℝ) ^ (-3 : ℤ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_zpow]; ring

private lemma ex4_log13_bounds :
    (5 * Real.log 2 + Real.log 5 + 9 / 169) / 2 ≤ Real.log 13 ∧
      Real.log 13 ≤ (5 * Real.log 2 + Real.log 5 + 9 / 160) / 2 := by
  have h13u : Real.log 13 ≤ (5 * Real.log 2 + Real.log 5 + 9 / 160) / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 169 / 160)
    have : Real.log (169 / 160) = 2 * Real.log 13 - (5 * Real.log 2 + Real.log 5) := by
      rw [show (169 / 160 : ℝ) = (13 : ℝ) ^ 2 * ((2 : ℝ) ^ (-5 : ℤ) * 5⁻¹) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_zpow, Real.log_inv]; ring
    linarith
  have h13l : (5 * Real.log 2 + Real.log 5 + 9 / 169) / 2 ≤ Real.log 13 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 160 / 169)
    have : Real.log (160 / 169) = (5 * Real.log 2 + Real.log 5) - 2 * Real.log 13 := by
      rw [show (160 / 169 : ℝ) = ((2 : ℝ) ^ 5 * 5) * (13 : ℝ) ^ (-2 : ℤ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_zpow]; ring
    linarith
  exact ⟨h13l, h13u⟩

/-- Rigorous decimal enclosure $0.914 < I(Y; U) < 0.917$ for `ex4Channel` on `ex4Joint`. -/
theorem ex4_utility_bounds :
    (0.914 : ℝ) < mutualInfo2 (publicYU ex4Joint ex4Channel) ∧
      mutualInfo2 (publicYU ex4Joint ex4Channel) < (0.917 : ℝ) ∧
      (0.9063 : ℝ) < mutualInfo2 (publicYU ex4Joint ex4Channel) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hb1, hb2, hb3, _⟩ := ex4_binEntropy2_logs
  obtain ⟨h13l, h13u⟩ := ex4_log13_bounds
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  have := Real.log_three_gt_d9; have := Real.log_three_lt_d9
  have := Real.log_five_gt_d9; have := Real.log_five_lt_d9
  have hmul : mutualInfo2 (publicYU ex4Joint ex4Channel) * Real.log 2 =
      (7 / 4) * Real.log 2 - ((2 / 13) * (binEntropy2 (3 / 16) * Real.log 2) +
        (245 / 351) * (binEntropy2 (27 / 40) * Real.log 2) +
        (4 / 27) * (binEntropy2 (27 / 32) * Real.log 2)) := by rw [ex4_utility_eq]; ring
  rw [hb1, hb2, hb3] at hmul
  have h1 := lt_of_mul_lt_mul_right (show (0.914 : ℝ) * Real.log 2 <
    mutualInfo2 (publicYU ex4Joint ex4Channel) * Real.log 2 by linarith) hlog2_pos.le
  have h2 := lt_of_mul_lt_mul_right (show mutualInfo2 (publicYU ex4Joint ex4Channel) * Real.log 2 <
    (0.917 : ℝ) * Real.log 2 by linarith) hlog2_pos.le
  exact ⟨h1, h2, by linarith⟩

private lemma entropy2_fin_convex_comb {Y : Type*} [Fintype Y] {m : ℕ}
    (q : PMF Y) (r : Fin m → PMF Y) (α : Fin m → ℝ)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (hmix : ∀ y : Y, pmfReal q y = ∑ i, α i * pmfReal (r i) y) :
    ∑ i, α i * entropy2 (r i) ≤ entropy2 q := by
  simp_rw [entropy2_def, ← mul_div_assoc, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [hmix y]
  simpa [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := α) (p := fun i ↦ pmfReal (r i) y)
    (fun i _ ↦ hα0 i) hα1 (fun i _ ↦ pmfReal_nonneg (r i) y)

private lemma ex4_reduced_cost_le :
    (10 / 13) * binEntropy2 (3 / 16) - (25 / 117) * binEntropy2 (27 / 40) +
      (4 / 9) * binEntropy2 (27 / 32) ≤ binEntropy2 (3 / 8) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := ex4_binEntropy2_logs
  obtain ⟨h13l, h13u⟩ := ex4_log13_bounds
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  have := Real.log_three_gt_d9; have := Real.log_three_lt_d9
  have := Real.log_five_gt_d9; have := Real.log_five_lt_d9
  have hrc_mul : ((10 / 13) * binEntropy2 (3 / 16) - (25 / 117) * binEntropy2 (27 / 40) +
      (4 / 9) * binEntropy2 (27 / 32)) * Real.log 2 ≤ binEntropy2 (3 / 8) * Real.log 2 := by
    calc ((10 / 13) * binEntropy2 (3 / 16) - (25 / 117) * binEntropy2 (27 / 40) +
          (4 / 9) * binEntropy2 (27 / 32)) * Real.log 2
        = (10 / 13) * (binEntropy2 (3 / 16) * Real.log 2) -
            (25 / 117) * (binEntropy2 (27 / 40) * Real.log 2) +
            (4 / 9) * (binEntropy2 (27 / 32) * Real.log 2) := by ring
      _ ≤ binEntropy2 (3 / 8) * Real.log 2 := by rw [hb1, hb2, hb3, hb4]; linarith
  exact le_of_mul_le_mul_right hrc_mul hlog2_pos

/-- Exact LP optimality of `ex4Channel` (the output of Algorithm 3) for `ex4Joint`:
$$g_0(X, Y) = I(Y; U) = \frac{7}{4} - \left(\frac{2}{13} H_b\!\left(\frac{3}{16}\right) +
\frac{245}{351} H_b\!\left(\frac{27}{40}\right) +
\frac{4}{27} H_b\!\left(\frac{27}{32}\right)\right).$$ -/
theorem publicTradeoff_zero_ex4Joint_eq :
    publicTradeoff ex4Joint 0 = mutualInfo2 (publicYU ex4Joint ex4Channel) := by
  refine le_antisymm ?_ (le_publicTradeoff (by rw [ex4_privacy]))
  obtain ⟨K, w, q, hw0, hw1, hq_mem, hq_mix, hval, _⟩ := publicTradeoff_zero_lp ex4Joint
  rw [hval, entropy2_jointSnd_ex4Joint, ex4_utility_eq]
  refine sub_le_sub_left ?_ _
  obtain ⟨r₀, hr0_0, hr0_2, hr0_o, hr0_ent⟩ :=
    two_point_pmf (0 : Fin 4) 2 (by decide) (f := 3 / 16) (by norm_num) (by norm_num)
  obtain ⟨r₁, hr1_0, hr1_1, hr1_o, hr1_ent⟩ :=
    two_point_pmf (0 : Fin 4) 1 (by decide) (f := 27 / 40) (by norm_num) (by norm_num)
  obtain ⟨r₂, hr2_3, hr2_1, hr2_o, hr2_ent⟩ :=
    two_point_pmf (3 : Fin 4) 1 (by decide) (f := 27 / 32) (by norm_num) (by norm_num)
  obtain ⟨r₃, hr3_3, hr3_2, hr3_o, hr3_ent⟩ :=
    two_point_pmf (3 : Fin 4) 2 (by decide) (f := 3 / 8) (by norm_num) (by norm_num)
  let rVec : Fin 4 → PMF (Fin 4) := fun m ↦
    match m with | 0 => r₀ | 1 => r₁ | 2 => r₂ | 3 => r₃
  have hq_lb : ∀ j : Fin K,
      ((16 / 13) * pmfReal (q j) 2) * binEntropy2 (3 / 16) +
        (1 - (16 / 13) * pmfReal (q j) 2 - (32 / 27) * pmfReal (q j) 3) * binEntropy2 (27 / 40) +
        ((32 / 27) * pmfReal (q j) 3) * binEntropy2 (27 / 32) ≤ entropy2 (q j) := fun j ↦ by
    let q₀ := pmfReal (q j) 0; let q₁ := pmfReal (q j) 1
    let q₂ := pmfReal (q j) 2; let q₃ := pmfReal (q j) 3
    have hq0_nn : 0 ≤ q₀ := pmfReal_nonneg _ _; have hq1_nn : 0 ≤ q₁ := pmfReal_nonneg _ _
    have hq2_nn : 0 ≤ q₂ := pmfReal_nonneg _ _; have hq3_nn : 0 ≤ q₃ := pmfReal_nonneg _ _
    have hsum1 : q₀ + q₁ + q₂ + q₃ = 1 := by
      have hs := sum_pmfReal_eq_one (q j)
      rw [Fin.sum_univ_four] at hs; dsimp only [q₀, q₁, q₂, q₃]; linarith
    have hbal := polytope_balance_eq ex4Joint 0 (q j) (hq_mem j)
    rw [Fin.sum_univ_four, pmfReal_jointFst_ex4Joint_zero,
      condMatrixXY_ex4Joint_zero 0, condMatrixXY_ex4Joint_zero 1,
      condMatrixXY_ex4Joint_zero 2, condMatrixXY_ex4Joint_zero 3] at hbal
    have hS_eq : 13 * q₀ + 5 * q₃ = 27 * q₁ + 3 * q₂ := by
      dsimp only [q₀, q₁, q₂, q₃]; linarith
    set S := 13 * q₀ + 5 * q₃ with hS_def
    have hS_pos : 0 < S := by rw [hS_def]; linarith
    have hS_ne : S ≠ 0 := hS_pos.ne'
    let α : Fin 4 → ℝ := fun m ↦
      match m with
      | 0 => 16 * q₀ * q₂ / S | 1 => 40 * q₀ * q₁ / S
      | 2 => 32 * q₁ * q₃ / S | 3 => 8 * q₂ * q₃ / S
    have hα0 : ∀ m : Fin 4, 0 ≤ α m := fun m ↦ by
      fin_cases m <;> dsimp only [α] <;> positivity
    have hα1 : ∑ m : Fin 4, α m = 1 := by
      rw [Fin.sum_univ_four]; dsimp only [α]
      field_simp [hS_ne]; rw [hS_def]
      linear_combination (13 * q₀ + 5 * q₃) * hsum1 - (q₀ + q₃) * hS_eq
    have hmix : ∀ y : Fin 4,
        pmfReal (q j) y = ∑ m : Fin 4, α m * pmfReal (rVec m) y := fun y ↦ by
      rw [Fin.sum_univ_four]; dsimp only [α, rVec]
      fin_cases y
      · change q₀ = α 0 * pmfReal r₀ 0 + α 1 * pmfReal r₁ 0 +
          α 2 * pmfReal r₂ 0 + α 3 * pmfReal r₃ 0
        rw [hr0_0, hr1_0, hr2_o 0 (by decide) (by decide), hr3_o 0 (by decide) (by decide)]
        dsimp only [α]; field_simp [hS_ne]; rw [hS_def]; linear_combination q₀ * hS_eq
      · change q₁ = α 0 * pmfReal r₀ 1 + α 1 * pmfReal r₁ 1 +
          α 2 * pmfReal r₂ 1 + α 3 * pmfReal r₃ 1
        rw [hr0_o 1 (by decide) (by decide), hr1_1, hr2_1, hr3_o 1 (by decide) (by decide)]
        dsimp only [α]; field_simp [hS_ne]; rw [hS_def]; ring
      · change q₂ = α 0 * pmfReal r₀ 2 + α 1 * pmfReal r₁ 2 +
          α 2 * pmfReal r₂ 2 + α 3 * pmfReal r₃ 2
        rw [hr0_2, hr1_o 2 (by decide) (by decide), hr2_o 2 (by decide) (by decide), hr3_2]
        dsimp only [α]; field_simp [hS_ne]; rw [hS_def]; ring
      · change q₃ = α 0 * pmfReal r₀ 3 + α 1 * pmfReal r₁ 3 +
          α 2 * pmfReal r₂ 3 + α 3 * pmfReal r₃ 3
        rw [hr0_o 3 (by decide) (by decide), hr1_o 3 (by decide) (by decide), hr2_3, hr3_3]
        dsimp only [α]; field_simp [hS_ne]; rw [hS_def]; linear_combination q₃ * hS_eq
    have hconc := entropy2_fin_convex_comb (q j) rVec α hα0 hα1 hmix
    rw [Fin.sum_univ_four] at hconc
    dsimp only [rVec] at hconc
    rw [hr0_ent, hr1_ent, hr2_ent, hr3_ent] at hconc
    have hc0 : α 0 = (16 / 13) * q₂ - (10 / 13) * α 3 := by
      dsimp only [α]; field_simp [hS_ne]; rw [hS_def]; ring
    have hc2 : α 2 = (32 / 27) * q₃ - (4 / 9) * α 3 := by
      calc α 2 = (32 * q₁ * q₃) / S := rfl
        _ = ((32 / 27) * q₃ * S - (4 / 9) * (8 * q₂ * q₃)) / S := by
              congr 1; rw [hS_def]; linear_combination - (32 / 27) * q₃ * hS_eq
        _ = (32 / 27) * q₃ - (4 / 9) * α 3 := by dsimp only [α]; field_simp [hS_ne]
    have hc1 : α 1 = 1 - (16 / 13) * q₂ - (32 / 27) * q₃ + (25 / 117) * α 3 := by
      have h1 := hα1; rw [Fin.sum_univ_four, hc0, hc2] at h1; linarith
    have hmul_rc := mul_le_mul_of_nonneg_left ex4_reduced_cost_le (hα0 3)
    rw [hc0, hc1, hc2] at hconc
    dsimp only [q₂, q₃] at hconc
    linarith
  have hm2 : ∑ j : Fin K, w j * pmfReal (q j) 2 = 1 / 8 := by
    rw [hq_mix 2, pmfReal_jointSnd_ex4Joint]
  have hm3 : ∑ j : Fin K, w j * pmfReal (q j) 3 = 1 / 8 := by
    rw [hq_mix 3, pmfReal_jointSnd_ex4Joint]
  calc (2 / 13) * binEntropy2 (3 / 16) + (245 / 351) * binEntropy2 (27 / 40) +
        (4 / 27) * binEntropy2 (27 / 32)
      = ((16 / 13) * (∑ j : Fin K, w j * pmfReal (q j) 2)) * binEntropy2 (3 / 16) +
          ((∑ j : Fin K, w j) - (16 / 13) * (∑ j : Fin K, w j * pmfReal (q j) 2) -
            (32 / 27) * (∑ j : Fin K, w j * pmfReal (q j) 3)) * binEntropy2 (27 / 40) +
          ((32 / 27) * (∑ j : Fin K, w j * pmfReal (q j) 3)) * binEntropy2 (27 / 32) := by
        rw [hw1, hm2, hm3]; ring
    _ = ∑ j : Fin K, w j * (((16 / 13) * pmfReal (q j) 2) * binEntropy2 (3 / 16) +
          (1 - (16 / 13) * pmfReal (q j) 2 - (32 / 27) * pmfReal (q j) 3) * binEntropy2 (27 / 40) +
          ((32 / 27) * pmfReal (q j) 3) * binEntropy2 (27 / 32)) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin K, w j * entropy2 (q j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hq_lb j) (hw0 j)

end Example4

/-! ### Ternary Optimality (`Theorem 5`) -/

section Theorem5

private lemma alg3_ternary_partition {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (hX : Fintype.card X = 2) (hY_card : Fintype.card Y = 3)
    {pXY : PMF (X × Y)} (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0) (x₀ : X) :
    Disjoint (alg3EqualSet pXY x₀) (alg3BelowSet pXY x₀) ∧
      Disjoint (alg3EqualSet pXY x₀ ∪ alg3BelowSet pXY x₀) (alg3AboveSet pXY x₀) ∧
      (alg3EqualSet pXY x₀).card + (alg3BelowSet pXY x₀).card + (alg3AboveSet pXY x₀).card = 3 ∧
      1 ≤ (alg3BelowSet pXY x₀).card ∧ 1 ≤ (alg3AboveSet pXY x₀).card := by
  have hd1 : Disjoint (alg3EqualSet pXY x₀) (alg3BelowSet pXY x₀) :=
    Finset.disjoint_left.2 fun y h1 h2 ↦ by
      rw [mem_alg3EqualSet] at h1; rw [mem_alg3BelowSet] at h2; linarith
  have hd2 : Disjoint (alg3EqualSet pXY x₀ ∪ alg3BelowSet pXY x₀) (alg3AboveSet pXY x₀) :=
    Finset.disjoint_left.2 fun y hy h3 ↦ by
      simp only [Finset.mem_union, mem_alg3EqualSet, mem_alg3BelowSet] at hy
      rw [mem_alg3AboveSet] at h3; rcases hy with h | h <;> linarith
  have huniv : alg3EqualSet pXY x₀ ∪ alg3BelowSet pXY x₀ ∪ alg3AboveSet pXY x₀ = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun y ↦ by
      simp only [Finset.mem_union, mem_alg3EqualSet, mem_alg3BelowSet, mem_alg3AboveSet]
      rcases lt_trichotomy (condMatrixXY pXY x₀ y) (pmfReal (jointFst pXY) x₀) with h | h | h <;>
        tauto
  obtain ⟨⟨y_bel, hy_bel⟩, ⟨y_abv, hy_abv⟩⟩ := alg3_sides_nonempty hX hY hI x₀
  refine ⟨hd1, hd2, ?_, Finset.card_pos.2 ⟨y_bel, hy_bel⟩, Finset.card_pos.2 ⟨y_abv, hy_abv⟩⟩
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, huniv,
    Finset.card_univ, hY_card]

/-- Exact optimality of the greedy water-filling channel `alg3Channel` for binary private alphabets
($|\mathcal{X}| = 2$) and full-support ternary public alphabets ($|\mathcal{Y}| = 3$):
$$I(Y; U) = g_0(X, Y).$$ -/
theorem alg3_optimal_of_card_three {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (hX : Fintype.card X = 2) (hY_card : Fintype.card Y = 3)
    {pXY : PMF (X × Y)} (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0)
    (x₀ : X) :
    mutualInfo2 (publicYU pXY (alg3Channel pXY x₀ hX hY hI)) = publicTradeoff pXY 0 := by
  refine le_antisymm (alg3_mutualInfo2_ge pXY x₀ hX hY hI).2.2 ?_
  obtain ⟨K, w, q, hw0, hw1, hq_mem, hq_mix, hval, _⟩ := publicTradeoff_zero_lp pXY
  rw [hval, mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU]; refine sub_le_sub_left ?_ _
  obtain ⟨hd1, hd2, hsum_card, hbel_pos, habv_pos⟩ := alg3_ternary_partition hX hY_card hY hI x₀
  set B := alg3EqualSet pXY x₀
  set Y₀ := alg3BelowSet pXY x₀
  set Y₀' := alg3AboveSet pXY x₀
  have hB_cases : B.card = 1 ∨ (B.card = 0 ∧ Y₀'.card = 1) ∨ (B.card = 0 ∧ Y₀'.card = 2) := by
    omega
  have hwedge_sum : ∀ (y₂ y₃ : Y) (d₂ d₃ e₂ e₃ : ℝ),
      (∀ j : Fin K, (pmfReal (q j) y₂ / d₂) * e₂ + (pmfReal (q j) y₃ / d₃) * e₃ ≤
        entropy2 (q j)) →
      (pmfReal (jointSnd pXY) y₂ / d₂) * e₂ + (pmfReal (jointSnd pXY) y₃ / d₃) * e₃ ≤
        ∑ j, w j * entropy2 (q j) := fun y₂ y₃ d₂ d₃ e₂ e₃ hj ↦ by
    calc (pmfReal (jointSnd pXY) y₂ / d₂) * e₂ + (pmfReal (jointSnd pXY) y₃ / d₃) * e₃
        = ∑ j, w j * ((pmfReal (q j) y₂ / d₂) * e₂ + (pmfReal (q j) y₃ / d₃) * e₃) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
            mul_div_assoc', ← Finset.sum_div, hq_mix y₂, hq_mix y₃]
      _ ≤ ∑ j, w j * entropy2 (q j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj j) (hw0 j)
  rcases hB_cases with hB1 | ⟨hB0, hA1⟩ | ⟨hB0, hA2⟩
  · obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.1 hB1
    obtain ⟨y₃, y₂, hy13, hy12, hy32, hy₃m, hy₂m, hce_alg3⟩ :=
      condEntropy2_alg3Channel_of_card_three_eq_one hX hY_card hY hI x₀ hy₁
    have hy₁m : y₁ ∈ B := hy₁.symm ▸ Finset.mem_singleton_self y₁
    obtain ⟨hf0, hf1⟩ := alg3PairWeight_bounds hy₃m hy₂m
    let f := alg3PairWeight pXY x₀ y₃ y₂
    obtain ⟨q₂₃, hq23_3, hq23_2, hq23_o, hq23_ent⟩ := two_point_pmf y₃ y₂ hy32 hf0.le hf1.le
    have hj_le : ∀ j : Fin K, (1 - pmfReal (q j) y₁) * binEntropy2 f ≤ entropy2 (q j) := fun j ↦ by
      let t := pmfReal (q j) y₁
      have ht0 : 0 ≤ t := pmfReal_nonneg _ _
      have ht1 : t ≤ 1 := (Finset.single_le_sum (f := fun y ↦ pmfReal (q j) y)
        (fun _ _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y₁)).trans_eq (sum_pmfReal_eq_one (q j))
      have hbal := polytope_balance_eq pXY x₀ (q j) (hq_mem j)
      rw [ternary_univ_eq hY_card hy13 hy12 hy32, Finset.sum_insert (by simp [hy13, hy12]),
        Finset.sum_pair hy32, mem_alg3EqualSet.1 hy₁m, sub_self, zero_mul, zero_add] at hbal
      have hsum1 : pmfReal (q j) y₁ + pmfReal (q j) y₃ + pmfReal (q j) y₂ = 1 := by
        have hs := sum_pmfReal_eq_one (q j)
        rw [ternary_univ_eq hY_card hy13 hy12 hy32, Finset.sum_insert (by simp [hy13, hy12]),
          Finset.sum_pair hy32] at hs; linarith
      have hne : condMatrixXY pXY x₀ y₂ - condMatrixXY pXY x₀ y₃ ≠ 0 := by
        rw [mem_alg3BelowSet] at hy₃m; rw [mem_alg3AboveSet] at hy₂m; linarith
      have hq2_eq : pmfReal (q j) y₂ = 1 - t - pmfReal (q j) y₃ := by dsimp only [t]; linarith
      have hmul3 : pmfReal (q j) y₃ * (condMatrixXY pXY x₀ y₂ - condMatrixXY pXY x₀ y₃) =
          (1 - t) * (condMatrixXY pXY x₀ y₂ - pmfReal (jointFst pXY) x₀) := by
        rw [hq2_eq] at hbal; linear_combination -hbal
      have hq3 : pmfReal (q j) y₃ = (1 - t) * f := by
        dsimp only [f]
        rw [alg3PairWeight_def, ← mul_div_assoc, ← hmul3, mul_div_cancel_right₀ _ hne]
      have hq2 : pmfReal (q j) y₂ = (1 - t) * (1 - f) := by rw [hq2_eq, hq3]; ring
      have hpure : ∀ z, pmfReal (PMF.pure y₁) z = if z = y₁ then 1 else 0 := fun z ↦ by
        rw [pmfReal_def, PMF.pure_apply]; split_ifs <;> simp
      have hmix : ∀ y : Y, pmfReal (q j) y =
          (1 - t) * pmfReal q₂₃ y + t * pmfReal (PMF.pure y₁) y := fun y ↦ by
        rcases Finset.mem_insert.1 (ternary_univ_eq hY_card hy13 hy12 hy32 ▸ Finset.mem_univ y)
          with h_eq1 | hm'
        · rw [h_eq1, hpure, ite_eq_left rfl, hq23_o y₁ hy13 hy12]; dsimp only [t]; ring
        · rcases Finset.mem_insert.1 hm' with h_eq3 | hm''
          · rw [h_eq3, hq3, hq23_3, hpure, ite_eq_right hy13.symm]; ring
          · rw [Finset.mem_singleton.1 hm'', hq2, hq23_2, hpure, ite_eq_right hy12.symm]; ring
      have hc := entropy2_convex_comb (q j) q₂₃ (PMF.pure y₁) ht0 ht1 hmix
      rwa [hq23_ent, entropy2_pure, mul_zero, add_zero] at hc
    rw [hce_alg3]
    calc (1 - pmfReal (jointSnd pXY) y₁) * binEntropy2 f
        = ∑ j, w j * ((1 - pmfReal (q j) y₁) * binEntropy2 f) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hw1,
            hq_mix y₁]
      _ ≤ ∑ j, w j * entropy2 (q j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj_le j) (hw0 j)
  · have hBe : B = ∅ := Finset.card_eq_zero.1 hB0
    obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.1 hA1
    obtain ⟨y₂, y₃, hy23, hy23_eq⟩ := Finset.card_eq_two.1 (show Y₀.card = 2 by omega)
    have hy₂m : y₂ ∈ Y₀ := hy23_eq.symm ▸ Finset.mem_insert_self y₂ {y₃}
    have hy₃m : y₃ ∈ Y₀ := hy23_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃)
    have hy₁m : y₁ ∈ Y₀' := hy₁.symm ▸ Finset.mem_singleton_self y₁
    have hy12 : y₁ ≠ y₂ := fun h ↦ Finset.disjoint_left.1 hd2
      (Finset.mem_union_right _ hy₂m) (h ▸ hy₁m)
    have hy13 : y₁ ≠ y₃ := fun h ↦ Finset.disjoint_left.1 hd2
      (Finset.mem_union_right _ hy₃m) (h ▸ hy₁m)
    obtain ⟨hf₂0, hf₂1⟩ := alg3PairWeight_bounds hy₂m hy₁m
    obtain ⟨hf₃0, hf₃1⟩ := alg3PairWeight_bounds hy₃m hy₁m
    rw [condEntropy2_alg3Channel_of_empty_singleton_above hX hY hI x₀ hBe hy23 hy23_eq hy₁]
    refine hwedge_sum y₂ y₃ (alg3PairWeight pXY x₀ y₂ y₁) (alg3PairWeight pXY x₀ y₃ y₁) _ _
      fun j ↦ ?_
    have hbal := polytope_balance_eq pXY x₀ (q j) (hq_mem j)
    rw [ternary_univ_eq hY_card hy12 hy13 hy23, Finset.sum_insert (by simp [hy12, hy13]),
      Finset.sum_pair hy23, ← add_assoc] at hbal
    rw [mem_alg3BelowSet] at hy₂m hy₃m; rw [mem_alg3AboveSet] at hy₁m
    simp_rw [alg3PairWeight_def] at hf₂0 hf₂1 hf₃0 hf₃1 ⊢
    exact ternary_wedge_entropy_le hY_card hy12 hy13 hy23
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (sum_pmfReal_eq_one (q j)) hbal hf₂0.le hf₂1.le hf₃0.le hf₃1.le
  · have hBe : B = ∅ := Finset.card_eq_zero.1 hB0
    obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.1 (show Y₀.card = 1 by omega)
    obtain ⟨y₂, y₃, hy23, hy23_eq⟩ := Finset.card_eq_two.1 hA2
    have hy₁m : y₁ ∈ Y₀ := hy₁.symm ▸ Finset.mem_singleton_self y₁
    have hy₂m : y₂ ∈ Y₀' := hy23_eq.symm ▸ Finset.mem_insert_self y₂ {y₃}
    have hy₃m : y₃ ∈ Y₀' := hy23_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃)
    have hy12 : y₁ ≠ y₂ := fun h ↦ Finset.disjoint_left.1 hd2
      (Finset.mem_union_right _ hy₁m) (h ▸ hy₂m)
    have hy13 : y₁ ≠ y₃ := fun h ↦ Finset.disjoint_left.1 hd2
      (Finset.mem_union_right _ hy₁m) (h ▸ hy₃m)
    obtain ⟨hf₂0, hf₂1⟩ := alg3PairWeight_bounds hy₁m hy₂m
    obtain ⟨hf₃0, hf₃1⟩ := alg3PairWeight_bounds hy₁m hy₃m
    let f₂ := alg3PairWeight pXY x₀ y₁ y₂; let f₃ := alg3PairWeight pXY x₀ y₁ y₃
    have hg₂ : 0 < 1 - f₂ := sub_pos.mpr hf₂1; have hg₃ : 0 < 1 - f₃ := sub_pos.mpr hf₃1
    rw [condEntropy2_alg3Channel_of_empty_singleton_below hX hY hI x₀ hBe hy23 hy₁ hy23_eq]
    refine hwedge_sum y₂ y₃ (1 - f₂) (1 - f₃) _ _ fun j ↦ ?_
    have hbal := polytope_balance_eq pXY x₀ (q j) (hq_mem j)
    rw [ternary_univ_eq hY_card hy12 hy13 hy23, Finset.sum_insert (by simp [hy12, hy13]),
      Finset.sum_pair hy23, ← add_assoc] at hbal
    rw [mem_alg3BelowSet] at hy₁m; rw [mem_alg3AboveSet] at hy₂m hy₃m
    have h1f₂ : 1 - f₂ = (condMatrixXY pXY x₀ y₁ - pmfReal (jointFst pXY) x₀) /
        (condMatrixXY pXY x₀ y₁ - condMatrixXY pXY x₀ y₂) := by
      dsimp only [f₂]; rw [alg3PairWeight_def, one_sub_div (by linarith),
        div_eq_div_iff (by linarith) (by linarith)]; ring
    have h1f₃ : 1 - f₃ = (condMatrixXY pXY x₀ y₁ - pmfReal (jointFst pXY) x₀) /
        (condMatrixXY pXY x₀ y₁ - condMatrixXY pXY x₀ y₃) := by
      dsimp only [f₃]; rw [alg3PairWeight_def, one_sub_div (by linarith),
        div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [(binEntropy2_one_sub f₂).symm, (binEntropy2_one_sub f₃).symm, h1f₂, h1f₃]
    exact ternary_wedge_entropy_le hY_card hy12 hy13 hy23
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (sum_pmfReal_eq_one (q j)) hbal
      (h1f₂ ▸ hg₂.le) (h1f₂ ▸ sub_le_self 1 hf₂0.le)
      (h1f₃ ▸ hg₃.le) (h1f₃ ▸ sub_le_self 1 hf₃0.le)

/-- Closed-form perfect-privacy utility for binary private data ($|\mathcal{X}| = 2$) and
full-support ternary public data ($|\mathcal{Y}| = 3$) when a unique realization
$y_1 \in \mathcal{Y}$ satisfies $\mathbf{P}_{X \mid Y}(x_0, y_1) = p_X(x_0)$:
$$g_0(X, Y) = H_b(p_Y(y_1)).$$ -/
theorem publicTradeoff_zero_eq_binEntropy2_of_card_three_eq_one {X Y : Type*}
    [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 2) (hY_card : Fintype.card Y = 3)
    {pXY : PMF (X × Y)} (hY : ∀ y : Y, jointSnd pXY y ≠ 0) (hI : mutualInfo2 pXY ≠ 0)
    (x₀ : X) {y₁ : Y} (hB : alg3EqualSet pXY x₀ = {y₁}) :
    publicTradeoff pXY 0 = binEntropy2 (pmfReal (jointSnd pXY) y₁) := by
  classical
  rw [← alg3_optimal_of_card_three hX hY_card hY hI x₀, mutualInfo2_eq_entropy_sub_condEntropy,
    jointFst_publicYU]
  obtain ⟨y₃, y₂, hy13, hy12, hy32, hy₃m, hy₂m, hce_alg3⟩ :=
    condEntropy2_alg3Channel_of_card_three_eq_one hX hY_card hY hI x₀ hB
  have hy₁m : y₁ ∈ alg3EqualSet pXY x₀ := by simp [hB]
  obtain ⟨hf0, hf1⟩ := alg3PairWeight_bounds hy₃m hy₂m
  let f := alg3PairWeight pXY x₀ y₃ y₂
  let p₁ := pmfReal (jointSnd pXY) y₁
  let p₂ := pmfReal (jointSnd pXY) y₂
  let p₃ := pmfReal (jointSnd pXY) y₃
  have hsum1 : p₁ + p₃ + p₂ = 1 := by
    have hs := sum_pmfReal_eq_one (jointSnd pXY)
    rw [ternary_univ_eq hY_card hy13 hy12 hy32, Finset.sum_insert (by simp [hy13, hy12]),
      Finset.sum_pair hy32] at hs
    dsimp only [p₁, p₂, p₃]; linarith
  have hbal : ∑ y : Y, (condMatrixXY pXY x₀ y - pmfReal (jointFst pXY) x₀) *
      pmfReal (jointSnd pXY) y = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_condMatrixXY_mul_jointSnd,
      sum_pmfReal_eq_one, mul_one, sub_self]
  rw [ternary_univ_eq hY_card hy13 hy12 hy32, Finset.sum_insert (by simp [hy13, hy12]),
    Finset.sum_pair hy32, mem_alg3EqualSet.1 hy₁m, sub_self, zero_mul, zero_add] at hbal
  have hne : condMatrixXY pXY x₀ y₂ - condMatrixXY pXY x₀ y₃ ≠ 0 := by
    rw [mem_alg3BelowSet] at hy₃m; rw [mem_alg3AboveSet] at hy₂m; linarith
  have hp2_sub : p₂ = 1 - p₁ - p₃ := by linarith
  have hmul3 : p₃ * (condMatrixXY pXY x₀ y₂ - condMatrixXY pXY x₀ y₃) =
      (1 - p₁) * (condMatrixXY pXY x₀ y₂ - pmfReal (jointFst pXY) x₀) := by
    dsimp only [p₁, p₂, p₃] at hp2_sub ⊢; rw [hp2_sub] at hbal; linear_combination -hbal
  have hp3 : p₃ = (1 - p₁) * f := by
    dsimp only [f]; rw [alg3PairWeight_def, ← mul_div_assoc, ← hmul3, mul_div_cancel_right₀ _ hne]
  have hp2 : p₂ = (1 - p₁) * (1 - f) := by rw [hp2_sub, hp3]; ring
  have ha_pos : 0 < 1 - p₁ := by
    linarith [(pmfReal_pos_iff (jointSnd pXY) y₃).2 (hY y₃),
      (pmfReal_pos_iff (jointSnd pXY) y₂).2 (hY y₂)]
  have hneg_mul : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := fun ha hb ↦ by
    simp only [Real.negMulLog, Real.log_mul ha.ne' hb.ne']; ring
  have hentY : entropy2 (jointSnd pXY) = binEntropy2 p₁ + (1 - p₁) * binEntropy2 f := by
    rw [entropy2_def, ternary_univ_eq hY_card hy13 hy12 hy32,
      Finset.sum_insert (by simp [hy13, hy12]), Finset.sum_pair hy32]
    change (Real.negMulLog p₁ + (Real.negMulLog p₃ + Real.negMulLog p₂)) / Real.log 2 = _
    rw [hp3, hp2, hneg_mul ha_pos hf0, hneg_mul ha_pos (sub_pos.mpr hf1),
      binEntropy2_eq_negMulLog, binEntropy2_eq_negMulLog, ← mul_div_assoc, ← add_div]
    congr 1; ring
  rw [hce_alg3, hentY]; dsimp only [p₁]; ring

end Theorem5

end Papers.arxiv_2301_11754
