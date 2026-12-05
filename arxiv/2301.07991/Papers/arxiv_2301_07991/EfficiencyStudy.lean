module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Eva G. Villalba, Juan R.
   Torregrosa, Paula Triguero-Navarro, "Introducing memory to a family of multi-step
   multidimensional iterative methods with weight function", arXiv:2301.07991,
   https://arxiv.org/abs/2301.07991, DOI: https://doi.org/10.1016/j.exmath.2023.04.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Efficiency Index Study for Multi-Step Derivative-Free Iterative Methods

This module formalizes the efficiency analysis of the `m`-step derivative-free iterative family
`SW_m` on `n × n` nonlinear systems (`n ≥ 1`, convergence order `2m`), covering Traub's general
efficiency index `p^(1 / d)`, evaluation counts, the scalar optimality of `m = 1, 2` when `n = 1`,
the continuous real-variable critical equation and unimodality around the unique optimal step count
`m* > 2` when `n ≥ 2`, the discrete integer maximizer `M ∈ {⌊m*⌋, ⌊m*⌋ + 1}` with `M ≥ 3` and
`I_1 < I_M`, and concrete bounds for `n = 2` and `n = 100`. All results are proved under standard
Lean axioms.

## Main declarations

- **Traub efficiency index, evaluation count, and family efficiency index**:
  `Papers.arxiv_2301_07991.traubEfficiencyIndex`,
  `Papers.arxiv_2301_07991.traubEfficiencyIndex_def`,
  `Papers.arxiv_2301_07991.evalCount`, `Papers.arxiv_2301_07991.evalCount_def`,
  `Papers.arxiv_2301_07991.evalCount_one`, `Papers.arxiv_2301_07991.evalCount_two`,
  `Papers.arxiv_2301_07991.evalCount_of_two_le`, `Papers.arxiv_2301_07991.evalCount_pos`,
  `Papers.arxiv_2301_07991.efficiencyIndex`, `Papers.arxiv_2301_07991.efficiencyIndex_def`,
  `Papers.arxiv_2301_07991.efficiencyIndex_eq_traubEfficiencyIndex`,
  `Papers.arxiv_2301_07991.efficiencyIndex_one`, `Papers.arxiv_2301_07991.efficiencyIndex_two`,
  `Papers.arxiv_2301_07991.efficiencyIndex_one_eq_two`,
  `Papers.arxiv_2301_07991.efficiencyIndex_pos`,
  `Papers.arxiv_2301_07991.efficiencyIndexReal`,
  `Papers.arxiv_2301_07991.efficiencyIndex_eq_efficiencyIndexReal`.
- **Scalar case (`n = 1`)**:
  `Papers.arxiv_2301_07991.efficiencyIndex_one_dim_one`,
  `Papers.arxiv_2301_07991.efficiencyIndex_one_dim_two`,
  `Papers.arxiv_2301_07991.two_mul_lt_two_pow_real`,
  `Papers.arxiv_2301_07991.efficiencyIndexReal_one_lt_two`,
  `Papers.arxiv_2301_07991.efficiencyIndex_one_lt_two`.
- **Multidimensional continuous optimization (`n ≥ 2`)**:
  `Papers.arxiv_2301_07991.criticalFun`, `Papers.arxiv_2301_07991.criticalFun_def`,
  `Papers.arxiv_2301_07991.criticalEq_iff`,
  `Papers.arxiv_2301_07991.hasDerivAt_efficiencyIndexReal`,
  `Papers.arxiv_2301_07991.deriv_efficiencyIndexReal_pos_iff`,
  `Papers.arxiv_2301_07991.deriv_efficiencyIndexReal_neg_iff`,
  `Papers.arxiv_2301_07991.criticalFun_two_pos`,
  `Papers.arxiv_2301_07991.hasDerivAt_criticalFun`,
  `Papers.arxiv_2301_07991.strictAntiOn_criticalFun`,
  `Papers.arxiv_2301_07991.tendsto_criticalFun_atTop`,
  `Papers.arxiv_2301_07991.existsUnique_optimalStepsReal`,
  `Papers.arxiv_2301_07991.mStar`, `Papers.arxiv_2301_07991.two_lt_mStar`,
  `Papers.arxiv_2301_07991.criticalFun_mStar`,
  `Papers.arxiv_2301_07991.mStar_eq_of_criticalFun`,
  `Papers.arxiv_2301_07991.deriv_efficiencyIndexReal_add_neg_iff`,
  `Papers.arxiv_2301_07991.mStar_log_ratio_lt`,
  `Papers.arxiv_2301_07991.deriv_efficiencyIndexReal_add_neg`,
  `Papers.arxiv_2301_07991.strictMonoOn_efficiencyIndexReal_Icc`,
  `Papers.arxiv_2301_07991.strictAntiOn_efficiencyIndexReal_Ici`,
  `Papers.arxiv_2301_07991.isStrictMaxOn_efficiencyIndexReal_mStar`.
- **Discrete integer maximizer and concrete witnesses**:
  `Papers.arxiv_2301_07991.optimalStepsNat`,
  `Papers.arxiv_2301_07991.efficiencyIndex_le_optimalStepsNat`,
  `Papers.arxiv_2301_07991.efficiencyIndex_two_lt_three`,
  `Papers.arxiv_2301_07991.three_le_optimalStepsNat`,
  `Papers.arxiv_2301_07991.efficiencyIndex_one_lt_optimalStepsNat`,
  `Papers.arxiv_2301_07991.optimalStepsNat_two`,
  `Papers.arxiv_2301_07991.mStar_hundred_bounds`.

## Source correspondence

Formalizes Section 4 (`Efficiency study`, lines 336–414) of
`Articulo_sinformato.tex` (`arXiv:2301.07991`, `arXiv:2301.07991v1`,
under standard Lean axioms):
- Traub efficiency index `I = p^(1 / d)`, functional evaluations, and efficiency indices `I_m`
  (lines 338–366): `traubEfficiencyIndex`, `evalCount`, `efficiencyIndex`, `efficiencyIndexReal`,
  and `efficiencyIndex_one_eq_two`.
- Scalar case `n = 1` (lines 370–372): `efficiencyIndex_one_dim_one`,
  `efficiencyIndex_one_dim_two`, `two_mul_lt_two_pow_real`, `efficiencyIndex_one_lt_two`.
- Multidimensional derivative and critical equation `\label{mast}` (lines 374–387):
  `hasDerivAt_efficiencyIndexReal`, `criticalFun`, `criticalEq_iff`, `criticalFun_two_pos`,
  `existsUnique_optimalStepsReal`, `mStar`.
- Decay past `m*` and inequality `\label{desig}` (lines 389–407):
  `deriv_efficiencyIndexReal_add_neg_iff`, `mStar_log_ratio_lt`,
  `deriv_efficiencyIndexReal_add_neg`, `strictMonoOn_efficiencyIndexReal_Icc`,
  `strictAntiOn_efficiencyIndexReal_Ici`, `isStrictMaxOn_efficiencyIndexReal_mStar`.
- Integer maximizer `M` (lines 409–413): `optimalStepsNat`,
  `efficiencyIndex_le_optimalStepsNat`, `efficiencyIndex_two_lt_three`, `three_le_optimalStepsNat`,
  `efficiencyIndex_one_lt_optimalStepsNat`, `optimalStepsNat_two`, `mStar_hundred_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_07991

open Filter Set

/-! ### 1. Functional Evaluation Count and Efficiency Index -/

/-- Traub's efficiency index `I = p ^ (1 / d)` relating convergence order `p` to the number of
scalar functional evaluations `d` per iteration. -/
noncomputable def traubEfficiencyIndex (p d : ℝ) : ℝ :=
  p ^ (1 / d)

/-- Definitional unfolding of `traubEfficiencyIndex`. -/
theorem traubEfficiencyIndex_def (p d : ℝ) : traubEfficiencyIndex p d = p ^ (1 / d) := rfl

/-- Number of scalar functional evaluations per iteration of the `m`-step method on an `n × n`
system: `n^2` for `m ≤ 1` and `2 * n^2 + (m - 2) * n` for `m ≥ 2`. -/
def evalCount (n m : ℕ) : ℕ :=
  if m ≤ 1 then n ^ 2 else 2 * n ^ 2 + (m - 2) * n

/-- Definitional unfolding of `evalCount`. -/
theorem evalCount_def (n m : ℕ) :
    evalCount n m = if m ≤ 1 then n ^ 2 else 2 * n ^ 2 + (m - 2) * n := rfl

@[simp]
theorem evalCount_one (n : ℕ) : evalCount n 1 = n ^ 2 := by
  simp [evalCount]

@[simp]
theorem evalCount_two (n : ℕ) : evalCount n 2 = 2 * n ^ 2 := by
  simp [evalCount]

/-- Evaluation count for `m ≥ 2` steps on an `n × n` system. -/
theorem evalCount_of_two_le {n m : ℕ} (hm : 2 ≤ m) :
    evalCount n m = 2 * n ^ 2 + (m - 2) * n := by
  rw [evalCount]
  split_ifs with h
  · omega
  · rfl

/-- For any positive system dimension `n ≥ 1`, the evaluation count is strictly positive. -/
theorem evalCount_pos {n m : ℕ} (hn : 1 ≤ n) : 0 < evalCount n m := by
  rw [evalCount_def]
  split_ifs <;> positivity

/-- Efficiency index `I_m = (2m)^(1 / evalCount n m)` of the `m`-step method on an `n × n`
system, combining convergence order `2m` with per-iteration evaluation cost `evalCount n m`. -/
noncomputable def efficiencyIndex (n m : ℕ) : ℝ :=
  (2 * (m : ℝ)) ^ (1 / (evalCount n m : ℝ))

/-- Definitional unfolding of `efficiencyIndex`. -/
theorem efficiencyIndex_def (n m : ℕ) :
    efficiencyIndex n m = (2 * (m : ℝ)) ^ (1 / (evalCount n m : ℝ)) := rfl

/-- `efficiencyIndex n m` is Traub's efficiency index for order `2m` and evaluation count
`evalCount n m`. -/
theorem efficiencyIndex_eq_traubEfficiencyIndex (n m : ℕ) :
    efficiencyIndex n m = traubEfficiencyIndex (2 * (m : ℝ)) (evalCount n m) := rfl

@[simp]
theorem efficiencyIndex_one (n : ℕ) :
    efficiencyIndex n 1 = (2 : ℝ) ^ (1 / (n : ℝ) ^ 2) := by
  simp [efficiencyIndex]

@[simp]
theorem efficiencyIndex_two (n : ℕ) :
    efficiencyIndex n 2 = (4 : ℝ) ^ (1 / (2 * (n : ℝ) ^ 2)) := by
  simp [efficiencyIndex]
  norm_num

/-- The one-step and two-step methods have identical efficiency index `2^(1 / n^2)`. -/
theorem efficiencyIndex_one_eq_two (n : ℕ) :
    efficiencyIndex n 1 = efficiencyIndex n 2 := by
  rw [efficiencyIndex_one, efficiencyIndex_two,
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  congr 1
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp

/-- For `m ≥ 1`, the efficiency index `I_m` is strictly positive. -/
theorem efficiencyIndex_pos {n m : ℕ} (hm : 1 ≤ m) : 0 < efficiencyIndex n m := by
  rw [efficiencyIndex]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Continuous real-variable extension `I(m) = (2m)^(1 / (2n^2 + (m - 2)n))` of the efficiency
index used to analyze monotonicity and locate the optimal step count for `m ≥ 2`. -/
noncomputable def efficiencyIndexReal (n : ℕ) (m : ℝ) : ℝ :=
  (2 * m) ^ (1 / (2 * (n : ℝ) ^ 2 + (m - 2) * n))

/-- For integer `m ≥ 2`, `efficiencyIndex n m` agrees with `efficiencyIndexReal n m`. -/
theorem efficiencyIndex_eq_efficiencyIndexReal {n m : ℕ} (hm : 2 ≤ m) :
    efficiencyIndex n m = efficiencyIndexReal n m := by
  rw [efficiencyIndex, efficiencyIndexReal, evalCount_of_two_le hm]
  push_cast [Nat.cast_sub hm]
  rfl

/-! ### 2. Scalar Case (`n = 1`) -/

/-- For scalar equations (`n = 1`), the one-step efficiency index equals `2`. -/
theorem efficiencyIndex_one_dim_one : efficiencyIndex 1 1 = 2 := by
  simp

/-- For scalar equations (`n = 1`), the two-step efficiency index equals `2`. -/
theorem efficiencyIndex_one_dim_two : efficiencyIndex 1 2 = 2 := by
  rw [← efficiencyIndex_one_eq_two, efficiencyIndex_one_dim_one]

/-- Exponential domination `2m < 2^m` for all real `m > 2`. -/
theorem two_mul_lt_two_pow_real {m : ℝ} (hm : 2 < m) : 2 * m < (2 : ℝ) ^ m := by
  let f : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ x - 2 * x
  have hcont : ContinuousOn f (Ici 2) :=
    (Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl (by norm_num)).continuousOn.sub
      (continuous_const.mul continuous_id).continuousOn
  have hmono : StrictMonoOn f (Ici 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 2) hcont fun x hx ↦ ?_
    have hx2 : 2 < x := by simpa using hx
    have hlog2 : 1 / 2 < Real.log 2 := by
      have hexp4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
      have hlog4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith
    have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ x := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx2.le
    have hrpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ t)
        (0 * x * (2 : ℝ) ^ (x - 1) + 1 * (2 : ℝ) ^ x * Real.log 2) x :=
      (hasDerivAt_const x (2 : ℝ)).rpow (hasDerivAt_id x) (by norm_num)
    have hd : HasDerivAt f ((2 : ℝ) ^ x * Real.log 2 - 2) x :=
      (hrpow.sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv]
    nlinarith
  have hf2 : f 2 = 0 := by simp only [f]; norm_num
  have hlt := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hm.le) hm
  rw [hf2] at hlt
  simpa [f, sub_pos] using hlt

/-- For `n = 1` and real `m > 2`, the continuous efficiency index is strictly below `2`. -/
theorem efficiencyIndexReal_one_lt_two {m : ℝ} (hm : 2 < m) :
    efficiencyIndexReal 1 m < 2 := by
  have hm0 : 0 < m := by linarith
  have hden : 2 * (1 : ℝ) ^ 2 + (m - 2) * 1 = m := by ring
  rw [efficiencyIndexReal, Nat.cast_one, hden]
  calc
    (2 * m) ^ (1 / m) < ((2 : ℝ) ^ m) ^ (1 / m) :=
      Real.rpow_lt_rpow (by positivity) (two_mul_lt_two_pow_real hm) (by positivity)
    _ = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      simp [hm0.ne']

/-- For scalar equations (`n = 1`), any `m > 2` steps yields efficiency index strictly below `2`,
so `m = 1, 2` maximize the efficiency index at `2`. -/
theorem efficiencyIndex_one_lt_two {m : ℕ} (hm : 2 < m) : efficiencyIndex 1 m < 2 := by
  rw [efficiencyIndex_eq_efficiencyIndexReal (by omega)]
  exact efficiencyIndexReal_one_lt_two (by exact_mod_cast hm)

/-! ### 3. Multidimensional Case (`n ≥ 2`) -/

/-- Critical numerator `2n + m - 2 - m ln(2m)` governing the sign of `(I_m)'` for `m > 0`. -/
noncomputable def criticalFun (n : ℕ) (m : ℝ) : ℝ :=
  2 * n + m - 2 - m * Real.log (2 * m)

/-- Definitional unfolding of `criticalFun`. -/
theorem criticalFun_def (n : ℕ) (m : ℝ) :
    criticalFun n m = 2 * n + m - 2 - m * Real.log (2 * m) := rfl

/-- Equivalence between `criticalFun n m = 0` and `(1 - ln(2m)) m = 2 - 2n`. -/
theorem criticalEq_iff (n : ℕ) (m : ℝ) :
    criticalFun n m = 0 ↔ (1 - Real.log (2 * m)) * m = 2 - 2 * n := by
  rw [criticalFun]
  constructor <;> intro h <;> linarith

private lemma denom_pos {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    0 < 2 * (n : ℝ) ^ 2 + (m - 2) * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 2 * (n : ℝ) ^ 2 + (m - 2) * n = n * (2 * (n - 1) + m) := by ring
  rw [h]
  positivity

/-- Exact derivative formula for `efficiencyIndexReal n` at any `m > 0` when `n ≥ 1`. -/
theorem hasDerivAt_efficiencyIndexReal {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (efficiencyIndexReal n)
      (efficiencyIndexReal n m *
        ((2 * (n : ℝ) ^ 2 + (m - 2) * n - m * n * Real.log (2 * m)) /
          (m * (2 * (n : ℝ) ^ 2 + (m - 2) * n) ^ 2))) m := by
  have hD : 0 < 2 * (n : ℝ) ^ 2 + (m - 2) * n := denom_pos hn hm
  have hf : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 m := by
    simpa using (hasDerivAt_id m).const_mul 2
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * (n : ℝ) ^ 2 + (x - 2) * (n : ℝ)) (n : ℝ) m := by
    refine ((hasDerivAt_const m (2 * (n : ℝ) ^ 2)).add
      (((hasDerivAt_id m).sub_const 2).mul_const (n : ℝ))).congr_deriv ?_
    ring
  have hg : HasDerivAt (fun x : ℝ ↦ (2 * (n : ℝ) ^ 2 + (x - 2) * n)⁻¹)
      (-n / (2 * (n : ℝ) ^ 2 + (m - 2) * n) ^ 2) m :=
    hd.inv hD.ne'
  have hrpow := hf.rpow hg (by positivity : 0 < 2 * m)
  have heq : (fun x : ℝ ↦ (2 * x) ^ (2 * (n : ℝ) ^ 2 + (x - 2) * n)⁻¹) = efficiencyIndexReal n := by
    funext x
    rw [efficiencyIndexReal, one_div]
  rw [heq] at hrpow
  refine hrpow.congr_deriv ?_
  have hsub : (2 * m) ^ ((2 * (n : ℝ) ^ 2 + (m - 2) * n)⁻¹ - 1) =
      efficiencyIndexReal n m / (2 * m) := by
    rw [efficiencyIndexReal, one_div, Real.rpow_sub (by positivity), Real.rpow_one]
  have hpow : (2 * m) ^ (2 * (n : ℝ) ^ 2 + (m - 2) * n)⁻¹ = efficiencyIndexReal n m := by
    rw [efficiencyIndexReal, one_div]
  rw [hsub, hpow]
  field_simp [hm.ne', hD.ne']
  ring

private lemma deriv_efficiencyIndexReal_factor {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ deriv (efficiencyIndexReal n) m = c * criticalFun n m := by
  have hI : 0 < efficiencyIndexReal n m := Real.rpow_pos_of_pos (by positivity) _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < m * (2 * (n : ℝ) ^ 2 + (m - 2) * n) ^ 2 :=
    mul_pos hm (pow_pos (denom_pos hn hm) 2)
  refine ⟨efficiencyIndexReal n m * n / (m * (2 * (n : ℝ) ^ 2 + (m - 2) * n) ^ 2),
    by positivity, ?_⟩
  rw [(hasDerivAt_efficiencyIndexReal hn hm).deriv, criticalFun]
  ring

/-- For `n ≥ 1` and `m > 0`, `0 < deriv (efficiencyIndexReal n) m` iff `0 < criticalFun n m`. -/
theorem deriv_efficiencyIndexReal_pos_iff {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    0 < deriv (efficiencyIndexReal n) m ↔ 0 < criticalFun n m := by
  obtain ⟨c, hc, hderiv⟩ := deriv_efficiencyIndexReal_factor hn hm
  rw [hderiv, mul_pos_iff_of_pos_left hc]

/-- For `n ≥ 1` and `m > 0`, `deriv (efficiencyIndexReal n) m < 0` iff `criticalFun n m < 0`. -/
theorem deriv_efficiencyIndexReal_neg_iff {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m) :
    deriv (efficiencyIndexReal n) m < 0 ↔ criticalFun n m < 0 := by
  obtain ⟨c, hc, hderiv⟩ := deriv_efficiencyIndexReal_factor hn hm
  rw [hderiv, mul_neg_iff]
  exact ⟨fun h ↦ h.elim And.right fun h2 ↦ absurd h2.1 (not_lt_of_gt hc), fun h ↦ Or.inl ⟨hc, h⟩⟩

/-- For `n ≥ 2`, `criticalFun n 2 = 2n - 2 ln 4 > 0`. -/
theorem criticalFun_two_pos {n : ℕ} (hn : 2 ≤ n) : 0 < criticalFun n 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : (4 : ℝ) < Real.exp 2 := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ < (Real.exp 1) ^ (2 : ℕ) := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog4 : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hc : criticalFun n 2 = 2 * (n : ℝ) - 2 * Real.log 4 := by rw [criticalFun]; norm_num
  rw [hc]
  linarith

/-- Derivative of `criticalFun n` at `m > 0` equals `-ln(2m)`. -/
theorem hasDerivAt_criticalFun (n : ℕ) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (criticalFun n) (-Real.log (2 * m)) m := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * n + x - 2) 1 m := by
    simpa using ((hasDerivAt_const m (2 * (n : ℝ))).add (hasDerivAt_id m)).sub_const 2
  have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * x)) ((2 * 1) / (2 * m)) m := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_id m).const_mul 2).log (mul_pos two_pos hm).ne'
  have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log (2 * x))
      (1 * Real.log (2 * m) + m * ((2 * 1) / (2 * m))) m :=
    (hasDerivAt_id m).mul hlog2
  refine (hlin.sub hmul).congr_deriv ?_
  field_simp [hm.ne']
  ring

/-- `criticalFun n` is strictly antitone on `[1/2, ∞)`. -/
theorem strictAntiOn_criticalFun (n : ℕ) :
    StrictAntiOn (criticalFun n) (Ici (1 / 2 : ℝ)) := by
  have hcont : ContinuousOn (criticalFun n) (Ici (1 / 2 : ℝ)) := fun x hx ↦
    (hasDerivAt_criticalFun n (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici (1 / 2 : ℝ)) hcont fun x hx ↦ ?_
  have hx0 : 0 < x := by linarith [show 1 / 2 < x by simpa using hx]
  have hx1 : 1 < 2 * x := by linarith [show 1 / 2 < x by simpa using hx]
  rw [(hasDerivAt_criticalFun n hx0).deriv]
  exact neg_lt_zero.mpr (Real.log_pos hx1)

/-- `criticalFun n m → -∞` as `m → +∞`. -/
theorem tendsto_criticalFun_atTop (n : ℕ) :
    Tendsto (criticalFun n) atTop atBot := by
  rw [tendsto_atBot]
  intro b
  have hexp2 : Real.exp 2 < 9 := by
    calc
      Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 2 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
      _ = 9 := by norm_num
  refine eventually_atTop.mpr ⟨max 5 (2 * (n : ℝ) - b), fun m hm ↦ ?_⟩
  have hm5 : 5 ≤ m := (le_max_left _ _).trans hm
  have hmb : 2 * (n : ℝ) - b ≤ m := (le_max_right _ _).trans hm
  have hlog2 : 2 < Real.log (2 * m) := (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
  have hmul : m ≤ m * (Real.log (2 * m) - 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  rw [criticalFun]
  linarith

/-- For every `n ≥ 2`, there exists a unique real number `mStar > 2` solving
`criticalFun n mStar = 0` (equivalently `(1 - ln(2 mStar)) mStar = 2 - 2n`). -/
theorem existsUnique_optimalStepsReal {n : ℕ} (hn : 2 ≤ n) :
    ∃! mStar : ℝ, 2 < mStar ∧ criticalFun n mStar = 0 := by
  have hbot := (tendsto_criticalFun_atTop n).eventually_lt_atBot 0
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hbot.and (eventually_ge_atTop (3 : ℝ)))
  obtain ⟨hb_neg, hb_ge⟩ := hB B le_rfl
  have hcont : ContinuousOn (criticalFun n) (Icc 2 B) := fun x hx ↦
    (hasDerivAt_criticalFun n (by linarith [hx.1])).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (criticalFun n B) (criticalFun n 2) :=
    ⟨hb_neg.le, (criticalFun_two_pos hn).le⟩
  obtain ⟨m, hmIcc, hm0⟩ := intermediate_value_Icc' (by linarith : (2 : ℝ) ≤ B) hcont h0_mem
  have hm_gt : 2 < m := lt_of_le_of_ne hmIcc.1 fun h ↦ by linarith [h ▸ criticalFun_two_pos hn]
  refine ⟨m, ⟨hm_gt, hm0⟩, fun y ⟨hy_gt, hy0⟩ ↦ ?_⟩
  exact (strictAntiOn_criticalFun n).injOn (by linarith : (1 / 2 : ℝ) ≤ y)
    (by linarith : (1 / 2 : ℝ) ≤ m) (hy0.trans hm0.symm)

/-- Unique continuous optimal step count `m*(n) > 2` for `n ≥ 2`, defined via
`existsUnique_optimalStepsReal`. Defaults to `0` for `n < 2`. -/
noncomputable def mStar (n : ℕ) : ℝ :=
  if h : 2 ≤ n then (existsUnique_optimalStepsReal h).exists.choose else 0

/-- For `n ≥ 2`, `2 < mStar n`. -/
theorem two_lt_mStar {n : ℕ} (hn : 2 ≤ n) : 2 < mStar n := by
  simp only [mStar, hn, dite_true]
  exact (existsUnique_optimalStepsReal hn).exists.choose_spec.1

/-- For `n ≥ 2`, `mStar n` satisfies `criticalFun n (mStar n) = 0`. -/
theorem criticalFun_mStar {n : ℕ} (hn : 2 ≤ n) : criticalFun n (mStar n) = 0 := by
  simp only [mStar, hn, dite_true]
  exact (existsUnique_optimalStepsReal hn).exists.choose_spec.2

/-- Uniqueness characterization of `mStar n`: any `m > 2` with `criticalFun n m = 0` equals
`mStar n`. -/
theorem mStar_eq_of_criticalFun {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm : 2 < m)
    (hcrit : criticalFun n m = 0) : m = mStar n :=
  (existsUnique_optimalStepsReal hn).unique ⟨hm, hcrit⟩ ⟨two_lt_mStar hn, criticalFun_mStar hn⟩

/-- Equivalence rewriting `I'_{m* + ε} < 0` in terms of `m* ln(m*/(m* + ε))` and
`ε (ln(2(m* + ε)) - 1)`. -/
theorem deriv_efficiencyIndexReal_add_neg_iff {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    deriv (efficiencyIndexReal n) (mStar n + ε) < 0 ↔
      mStar n * Real.log (mStar n / (mStar n + ε)) <
        ε * (Real.log (2 * (mStar n + ε)) - 1) := by
  have hm : 2 < mStar n := two_lt_mStar hn
  have hsum_pos : 0 < mStar n + ε := by linarith
  rw [deriv_efficiencyIndexReal_neg_iff (by omega) hsum_pos]
  have hmast : (1 - Real.log (2 * mStar n)) * mStar n = 2 - 2 * n :=
    (criticalEq_iff n (mStar n)).mp (criticalFun_mStar hn)
  have hlog_div : Real.log (mStar n / (mStar n + ε)) =
      Real.log (2 * mStar n) - Real.log (2 * (mStar n + ε)) := by
    rw [show mStar n / (mStar n + ε) = (2 * mStar n) / (2 * (mStar n + ε)) by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have hcrit_eq : criticalFun n (mStar n + ε) =
      mStar n * Real.log (mStar n / (mStar n + ε)) -
        ε * (Real.log (2 * (mStar n + ε)) - 1) := by
    rw [criticalFun, hlog_div]
    linarith [hmast]
  rw [hcrit_eq, sub_lt_zero]

/-- For `n ≥ 2` and `ε > 0`, `m* ln(m*/(m* + ε)) < ε (ln(2(m* + ε)) - 1)`. -/
theorem mStar_log_ratio_lt {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    mStar n * Real.log (mStar n / (mStar n + ε)) <
      ε * (Real.log (2 * (mStar n + ε)) - 1) := by
  have hm : 2 < mStar n := two_lt_mStar hn
  have hm_pos : 0 < mStar n := by linarith
  have hsum_pos : 0 < mStar n + ε := by linarith
  have hlhs : mStar n * Real.log (mStar n / (mStar n + ε)) < 0 :=
    mul_neg_of_pos_of_neg hm_pos
      (Real.log_neg (div_pos hm_pos hsum_pos) ((div_lt_one hsum_pos).mpr (by linarith)))
  have hexp_lt : Real.exp 1 < 2 * (mStar n + ε) := lt_trans Real.exp_one_lt_three (by linarith)
  have hrhs : 0 < ε * (Real.log (2 * (mStar n + ε)) - 1) :=
    mul_pos hε (sub_pos.mpr ((Real.lt_log_iff_exp_lt (by linarith)).mpr hexp_lt))
  exact hlhs.trans hrhs

/-- For `n ≥ 2` and `ε > 0`, the derivative of `efficiencyIndexReal n` at `mStar n + ε` is
strictly negative. -/
theorem deriv_efficiencyIndexReal_add_neg {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    deriv (efficiencyIndexReal n) (mStar n + ε) < 0 :=
  (deriv_efficiencyIndexReal_add_neg_iff hn hε).mpr (mStar_log_ratio_lt hn hε)

private lemma continuousOn_efficiencyIndexReal_Ici {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (efficiencyIndexReal n) (Ici 2) := fun x hx ↦
  (hasDerivAt_efficiencyIndexReal hn (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt

/-- For `n ≥ 2`, `efficiencyIndexReal n` is strictly increasing on `[2, mStar n]`. -/
theorem strictMonoOn_efficiencyIndexReal_Icc {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (efficiencyIndexReal n) (Icc 2 (mStar n)) := by
  have hcont : ContinuousOn (efficiencyIndexReal n) (Icc 2 (mStar n)) :=
    (continuousOn_efficiencyIndexReal_Ici (by omega)).mono fun _ hx ↦ hx.1
  refine strictMonoOn_of_deriv_pos (convex_Icc 2 (mStar n)) hcont fun x hx ↦ ?_
  have hxIoo : x ∈ Ioo 2 (mStar n) := by simpa [interior_Icc] using hx
  rw [deriv_efficiencyIndexReal_pos_iff (by omega) (by linarith [hxIoo.1])]
  have hlt := (strictAntiOn_criticalFun n) (by linarith [hxIoo.1] : (1 / 2 : ℝ) ≤ x)
    (by linarith [two_lt_mStar hn] : (1 / 2 : ℝ) ≤ mStar n) hxIoo.2
  rwa [criticalFun_mStar hn] at hlt

/-- For `n ≥ 2`, `efficiencyIndexReal n` is strictly decreasing on `[mStar n, ∞)`. -/
theorem strictAntiOn_efficiencyIndexReal_Ici {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (efficiencyIndexReal n) (Ici (mStar n)) := by
  have hm : 2 < mStar n := two_lt_mStar hn
  have hcont : ContinuousOn (efficiencyIndexReal n) (Ici (mStar n)) :=
    (continuousOn_efficiencyIndexReal_Ici (by omega)).mono fun x hx ↦
      mem_Ici.mpr (le_trans hm.le (mem_Ici.mp hx))
  refine strictAntiOn_of_deriv_neg (convex_Ici (mStar n)) hcont fun x hx ↦ ?_
  have hx_gt : mStar n < x := by simpa using hx
  simpa [add_sub_cancel] using deriv_efficiencyIndexReal_add_neg hn (sub_pos.mpr hx_gt)

/-- For `n ≥ 2`, `mStar n` is the strict global maximizer of `efficiencyIndexReal n` on `[2, ∞)`. -/
theorem isStrictMaxOn_efficiencyIndexReal_mStar {n : ℕ} (hn : 2 ≤ n) :
    ∀ m ∈ Ici (2 : ℝ), m ≠ mStar n →
      efficiencyIndexReal n m < efficiencyIndexReal n (mStar n) := by
  intro m hm hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictMonoOn_efficiencyIndexReal_Icc hn)
      ⟨mem_Ici.mp hm, hlt.le⟩ ⟨(two_lt_mStar hn).le, le_rfl⟩ hlt
  · exact (strictAntiOn_efficiencyIndexReal_Ici hn)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-! ### 4. Discrete Integer Maximizer `M` and Concrete Witnesses -/

/-- Optimal integer step count `M ∈ {⌊m*⌋, ⌊m*⌋ + 1}` maximizing `efficiencyIndex n m` over all
integer step counts `m ≥ 1` for an `n × n` system (`n ≥ 2`). -/
noncomputable def optimalStepsNat (n : ℕ) : ℕ :=
  let mBar := Nat.floor (mStar n)
  if efficiencyIndex n mBar < efficiencyIndex n (mBar + 1) then mBar + 1 else mBar

/-- For every `n ≥ 2`, `optimalStepsNat n` maximizes `efficiencyIndex n m` over all `m ≥ 1`. -/
theorem efficiencyIndex_le_optimalStepsNat {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    efficiencyIndex n m ≤ efficiencyIndex n (optimalStepsNat n) := by
  let mBar := Nat.floor (mStar n)
  have hm2 : 2 < mStar n := two_lt_mStar hn
  have hmBar_ge2 : 2 ≤ mBar := Nat.le_floor (by norm_num; exact hm2.le)
  have hmBar_le : (mBar : ℝ) ≤ mStar n := Nat.floor_le (by linarith)
  have hmStar_lt : mStar n < ((mBar + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (mStar n)
  have hge2 : ∀ k : ℕ, 2 ≤ k →
      efficiencyIndex n k ≤ max (efficiencyIndex n mBar) (efficiencyIndex n (mBar + 1)) := by
    intro k hk
    rcases le_or_gt k mBar with hle | hgt
    · refine le_max_of_le_left ?_
      rw [efficiencyIndex_eq_efficiencyIndexReal hk,
        efficiencyIndex_eq_efficiencyIndexReal hmBar_ge2]
      exact (strictMonoOn_efficiencyIndexReal_Icc hn).monotoneOn
        ⟨by exact_mod_cast hk, le_trans (by exact_mod_cast hle) hmBar_le⟩
        ⟨by exact_mod_cast hmBar_ge2, hmBar_le⟩ (by exact_mod_cast hle)
    · refine le_max_of_le_right ?_
      have hk1 : mBar + 1 ≤ k := hgt
      rw [efficiencyIndex_eq_efficiencyIndexReal hk,
        efficiencyIndex_eq_efficiencyIndexReal (by omega)]
      exact (strictAntiOn_efficiencyIndexReal_Ici hn).antitoneOn
        hmStar_lt.le (le_trans hmStar_lt.le (by exact_mod_cast hk1)) (by exact_mod_cast hk1)
  have hmax : max (efficiencyIndex n mBar) (efficiencyIndex n (mBar + 1)) =
      efficiencyIndex n (optimalStepsNat n) := by
    dsimp [optimalStepsNat]
    split_ifs with hlt
    · exact max_eq_right hlt.le
    · exact max_eq_left (not_lt.mp hlt)
  rw [← hmax]
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · rw [efficiencyIndex_one_eq_two]
    exact hge2 2 le_rfl
  · exact hge2 m hm_gt

/-- For every `n ≥ 2`, the three-step method strictly beats the two-step method in efficiency
index: `I_2 < I_3`. -/
theorem efficiencyIndex_two_lt_three {n : ℕ} (hn : 2 ≤ n) :
    efficiencyIndex n 2 < efficiencyIndex n 3 := by
  have hden1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 + n := by positivity
  have hprod_pos : (0 : ℝ) < (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 + n) := mul_pos hden1 hden2
  have hnat_ineq : 2 ^ (2 * n ^ 2 + n) < 6 ^ (n ^ 2) := by
    have h2n : 2 * n ≤ n ^ 2 := by nlinarith
    have hsplit : n ^ 2 = (n ^ 2 - 2 * n) + 2 * n := (Nat.sub_add_cancel h2n).symm
    have hpow1 : 2 ^ (n ^ 2 - 2 * n) ≤ 3 ^ (n ^ 2 - 2 * n) := Nat.pow_le_pow_left (by norm_num) _
    have hpow2 : 8 ^ n < 9 ^ n := Nat.pow_lt_pow_left (by norm_num) (by omega)
    calc
      2 ^ (2 * n ^ 2 + n) = 2 ^ (n ^ 2) * (2 ^ (n ^ 2 - 2 * n) * 8 ^ n) := by
        rw [show 2 * n ^ 2 + n = n ^ 2 + ((n ^ 2 - 2 * n) + 3 * n) by omega, pow_add, pow_add,
          show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      _ < 2 ^ (n ^ 2) * (3 ^ (n ^ 2 - 2 * n) * 9 ^ n) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hpow1 hpow2 (by positivity))
          (by positivity)
      _ = 6 ^ (n ^ 2) := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← hsplit, ← mul_pow]
        norm_num
  have hreal_ineq : (2 : ℝ) ^ (2 * (n : ℝ) ^ 2 + n) < (6 : ℝ) ^ ((n : ℝ) ^ 2) := by
    have hcast : ((2 ^ (2 * n ^ 2 + n) : ℕ) : ℝ) < ((6 ^ (n ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    push_cast at hcast
    exact_mod_cast hcast
  have hI2 : efficiencyIndex n 2 = ((2 : ℝ) ^ (2 * (n : ℝ) ^ 2 + n)) ^
      (1 / ((n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 + n))) := by
    rw [← efficiencyIndex_one_eq_two, efficiencyIndex_one, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp [hden1.ne', hden2.ne']
  have hI3 : efficiencyIndex n 3 = ((6 : ℝ) ^ ((n : ℝ) ^ 2)) ^
      (1 / ((n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 + n))) := by
    rw [efficiencyIndex, evalCount_of_two_le (by omega), ← Real.rpow_mul (by norm_num)]
    push_cast
    congr 1
    · norm_num
    · field_simp [hden1.ne', hden2.ne']
  rw [hI2, hI3]
  exact Real.rpow_lt_rpow (by positivity) hreal_ineq (one_div_pos.mpr hprod_pos)

/-- For every `n ≥ 2`, the optimal integer step count satisfies `3 ≤ optimalStepsNat n`. -/
theorem three_le_optimalStepsNat {n : ℕ} (hn : 2 ≤ n) : 3 ≤ optimalStepsNat n := by
  let mBar := Nat.floor (mStar n)
  have hmBar_ge2 : 2 ≤ mBar := Nat.le_floor (by norm_num; exact (two_lt_mStar hn).le)
  dsimp [optimalStepsNat]
  split_ifs with hlt
  · omega
  · rcases eq_or_lt_of_le hmBar_ge2 with hmBar2 | hmBar3
    · have h23 : efficiencyIndex n mBar < efficiencyIndex n (mBar + 1) := by
        rw [← hmBar2]
        exact efficiencyIndex_two_lt_three hn
      exact absurd h23 hlt
    · exact hmBar3

/-- For every `n ≥ 2`, the optimal `M`-step method strictly outperforms the one-step method:
`I_1 < I_M`. -/
theorem efficiencyIndex_one_lt_optimalStepsNat {n : ℕ} (hn : 2 ≤ n) :
    efficiencyIndex n 1 < efficiencyIndex n (optimalStepsNat n) := by
  calc
    efficiencyIndex n 1 = efficiencyIndex n 2 := efficiencyIndex_one_eq_two n
    _ < efficiencyIndex n 3 := efficiencyIndex_two_lt_three hn
    _ ≤ efficiencyIndex n (optimalStepsNat n) :=
      efficiencyIndex_le_optimalStepsNat hn (by omega)

private lemma lt_mStar_of_criticalFun_pos {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 ≤ b)
    (hcrit : 0 < criticalFun n b) : b < mStar n := by
  by_contra hle
  have hanti := (strictAntiOn_criticalFun n).antitoneOn
    (mem_Ici.mpr (by linarith [two_lt_mStar hn])) (mem_Ici.mpr (by linarith)) (not_lt.mp hle)
  rw [criticalFun_mStar hn] at hanti
  linarith

private lemma mStar_lt_of_criticalFun_neg {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 ≤ b)
    (hcrit : criticalFun n b < 0) : mStar n < b := by
  by_contra hle
  have hanti := (strictAntiOn_criticalFun n).antitoneOn
    (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith [two_lt_mStar hn])) (not_lt.mp hle)
  rw [criticalFun_mStar hn] at hanti
  linarith

/-- For dimension `n = 2`, the unique continuous critical point lies in `(2, 3)` and `I_2 < I_3`,
so the discrete optimal step count is `optimalStepsNat 2 = 3`. -/
theorem optimalStepsNat_two : optimalStepsNat 2 = 3 := by
  have hexp5 : Real.exp 5 < 6 ^ 3 := by
    have hlt : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc
      Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.8 : ℝ) ^ 5 := pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)
      _ < (6 : ℝ) ^ 3 := by norm_num
  have hlog6 : (5 : ℝ) / 3 < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.exp_nat_mul, show (3 : ℕ) * ((5 : ℝ) / 3) = 5 by norm_num]
    exact hexp5
  have hcrit3 : criticalFun 2 3 < 0 := by rw [criticalFun]; norm_num; linarith
  have hmStar_lt3 : mStar 2 < 3 := mStar_lt_of_criticalFun_neg (by omega) (by norm_num) hcrit3
  have hfloor2 : Nat.floor (mStar 2) = 2 := by
    rw [Nat.floor_eq_iff (by linarith [two_lt_mStar (n := 2) (by omega)])]
    exact ⟨by norm_num; exact (two_lt_mStar (n := 2) (by omega)).le, by norm_num; exact hmStar_lt3⟩
  dsimp [optimalStepsNat]
  rw [hfloor2]
  split_ifs with hlt
  · rfl
  · exact absurd (efficiencyIndex_two_lt_three (n := 2) (by omega)) hlt

/-- For system dimension `n = 100`, the continuous optimal step count satisfies
`53 < mStar 100 ∧ mStar 100 < 54` (`mStar 100 ≈ 53.82`). -/
theorem mStar_hundred_bounds : 53 < mStar 100 ∧ mStar 100 < 54 := by
  have hexp14_gt : (106 : ℝ) ^ 3 < Real.exp 14 := by
    have hgt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc
      (106 : ℝ) ^ 3 < (2.718 : ℝ) ^ 14 := by norm_num
      _ < (Real.exp 1) ^ 14 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp14_lt : Real.exp 14 < (108 : ℝ) ^ 3 := by
    have hlt : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc
      Real.exp 14 = (Real.exp 1) ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.7183 : ℝ) ^ 14 := pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by norm_num)
      _ < (108 : ℝ) ^ 3 := by norm_num
  have hlog106 : Real.log 106 < 14 / 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 3 (Real.exp_pos _).le ?_
    rw [← Real.exp_nat_mul, show (3 : ℕ) * ((14 : ℝ) / 3) = 14 by norm_num]
    exact hexp14_gt
  have hlog108 : (14 : ℝ) / 3 < Real.log 108 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.exp_nat_mul, show (3 : ℕ) * ((14 : ℝ) / 3) = 14 by norm_num]
    exact hexp14_lt
  have hcrit53 : 0 < criticalFun 100 53 := by rw [criticalFun]; norm_num; linarith
  have hcrit54 : criticalFun 100 54 < 0 := by rw [criticalFun]; norm_num; linarith
  exact ⟨lt_mStar_of_criticalFun_pos (by omega) (by norm_num) hcrit53,
    mStar_lt_of_criticalFun_neg (by omega) (by norm_num) hcrit54⟩

end Papers.arxiv_2301_07991
