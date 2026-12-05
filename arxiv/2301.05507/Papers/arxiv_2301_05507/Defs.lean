module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, Vladik Kreinovich, Olga Kosheleva, "Correlation-Based And-Operations
   Can Be Copulas: A Proof", arXiv:2301.05507 (v1), https://arxiv.org/abs/2301.05507v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.TwoIncreasing

import Mathlib.Analysis.Real.Sqrt

/-!
# Correlation-Based And-Operations: Definitions, Fréchet Clamping, and Boundary Values

This module formalizes the correlation-based and-operation `f_ρ(a, b)` of Miralles-Dolz, Gray,
Patelli, Ferson, Kreinovich, and Kosheleva (`arXiv:2301.05507v1`) on `[0, 1]²`: the raw
correlation formula, the Fréchet truncation operator `T_{a,b}`, and the resulting clamped operation
`corrAnd ρ a b`. It verifies symmetry, Fréchet bounds, continuity on `[0, 1]²`, groundedness,
uniform margins, exact recovery of `Copula.indep` (`ρ = 0`), `Copula.frechetUpper` (`ρ = 1`),
and `Copula.frechetLower` (`ρ = -1`), and the negative counterexample showing that the untruncated
formula fails to be a copula.

## Main declarations

* `Papers.arxiv_2301_05507.rawCorrAnd`: raw correlation formula
  `a * b + ρ * √(a * (1 - a) * b * (1 - b))`.
* `Papers.arxiv_2301_05507.frechetLowerBound`,
  `Papers.arxiv_2301_05507.frechetUpperBound`: Fréchet lower and upper bounds
  `max (a + b - 1) 0` and `min a b`.
* `Papers.arxiv_2301_05507.truncOp`, `Papers.arxiv_2301_05507.corrAnd`: three-branch
  Fréchet truncation operator `T_{a,b}` and correlation-based and-operation `f_ρ(a, b)`.
* `Papers.arxiv_2301_05507.corrAnd_zero_right`,
  `Papers.arxiv_2301_05507.corrAnd_zero_left`,
  `Papers.arxiv_2301_05507.corrAnd_one_right`,
  `Papers.arxiv_2301_05507.corrAnd_one_left`,
  `Papers.arxiv_2301_05507.continuousOn_corrAnd`: groundedness, uniform margins, and
  joint continuity on `[0, 1]²`.
* `Papers.arxiv_2301_05507.corrAnd_eq_indep`,
  `Papers.arxiv_2301_05507.corrAnd_eq_frechetUpper`,
  `Papers.arxiv_2301_05507.corrAnd_eq_frechetLower`: exact boundary-parameter formulas at
  `ρ = 0`, `ρ = 1`, and `ρ = -1`.

## Source correspondence

* Section 1 (`main.tex:21-52`, `arXiv:2301.05507v1`): formulas (1)–(4), groundedness and
  uniform-margins checks, and the `a = b = 0.1, ρ = -1` untruncated counterexample.
* Section 2, Parts 2° and 6.5° (`main.tex:121-125,294`): coordinate symmetry and the
  `ρ = 0`, `ρ = 1`, and `ρ = -1` specializations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2301_05507

open ProbabilityTheory

/-! ### 1. Raw Correlation Formula and Fréchet Truncation -/

/-- The untruncated correlation-based estimate
`a * b + ρ * √(a * (1 - a) * b * (1 - b))` for event probabilities `a, b` and correlation
`ρ`. -/
def rawCorrAnd (ρ a b : ℝ) : ℝ :=
  a * b + ρ * Real.sqrt (a * (1 - a) * b * (1 - b))

/-- Definitional unfolding of `rawCorrAnd`. -/
theorem rawCorrAnd_def (ρ a b : ℝ) :
    rawCorrAnd ρ a b = a * b + ρ * Real.sqrt (a * (1 - a) * b * (1 - b)) := (rfl)

/-- Fréchet lower bound `max (a + b - 1) 0` for joint probabilities. -/
def frechetLowerBound (a b : ℝ) : ℝ := max (a + b - 1) 0

/-- Definitional unfolding of `frechetLowerBound`. -/
theorem frechetLowerBound_def (a b : ℝ) :
    frechetLowerBound a b = max (a + b - 1) 0 := (rfl)

/-- Fréchet upper bound `min a b` for joint probabilities. -/
def frechetUpperBound (a b : ℝ) : ℝ := min a b

/-- Definitional unfolding of `frechetUpperBound`. -/
theorem frechetUpperBound_def (a b : ℝ) :
    frechetUpperBound a b = min a b := (rfl)

/-- The three-branch Fréchet truncation operator `T_{a,b}(c)` clamping `c` onto the
interval `[max (a + b - 1) 0, min a b]`. -/
def truncOp (a b c : ℝ) : ℝ :=
  if c < max (a + b - 1) 0 then max (a + b - 1) 0
  else if min a b < c then min a b else c

/-- Definitional unfolding of `truncOp`. -/
theorem truncOp_def (a b c : ℝ) :
    truncOp a b c =
      if c < max (a + b - 1) 0 then max (a + b - 1) 0
      else if min a b < c then min a b else c := (rfl)

/-- The correlation-based and-operation `f_ρ(a, b) = T_{a,b}(rawCorrAnd ρ a b)`. -/
def corrAnd (ρ a b : ℝ) : ℝ := truncOp a b (rawCorrAnd ρ a b)

/-- Definitional unfolding of `corrAnd`. -/
theorem corrAnd_def (ρ a b : ℝ) :
    corrAnd ρ a b = truncOp a b (rawCorrAnd ρ a b) := (rfl)

/-! ### 2. Basic Properties of `rawCorrAnd` and `truncOp` -/

/-- Coordinate symmetry of `rawCorrAnd`. -/
theorem rawCorrAnd_comm (ρ a b : ℝ) : rawCorrAnd ρ a b = rawCorrAnd ρ b a := by
  simp only [rawCorrAnd_def]
  have hprod : a * (1 - a) * b * (1 - b) = b * (1 - b) * a * (1 - a) := by ring
  rw [mul_comm a b, hprod]

/-- Coordinate symmetry of `truncOp`. -/
theorem truncOp_comm (a b c : ℝ) : truncOp a b c = truncOp b a c := by
  simp only [truncOp_def, add_comm a b, min_comm a b]

/-- Coordinate symmetry of `corrAnd`. -/
theorem corrAnd_comm (ρ a b : ℝ) : corrAnd ρ a b = corrAnd ρ b a := by
  rw [corrAnd_def, corrAnd_def, rawCorrAnd_comm, truncOp_comm]

/-- For `a, b ∈ [0, 1]`, the Fréchet lower bound does not exceed the product `a * b`. -/
theorem frechetLower_le_mul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    max (a + b - 1) 0 ≤ a * b := by
  refine max_le ?_ (mul_nonneg ha.1 hb.1)
  have h : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  linarith

/-- For `a, b ∈ [0, 1]`, the product `a * b` does not exceed the Fréchet upper bound. -/
theorem mul_le_frechetUpper {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    a * b ≤ min a b :=
  le_min (mul_le_of_le_one_right ha.1 hb.2) (mul_le_of_le_one_left hb.1 ha.2)

/-- For `a, b ∈ [0, 1]`, the Fréchet lower bound does not exceed the Fréchet upper bound. -/
theorem frechetLower_le_frechetUpper {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    max (a + b - 1) 0 ≤ min a b :=
  (frechetLower_le_mul ha hb).trans (mul_le_frechetUpper ha hb)

/-- Whenever `max (a + b - 1) 0 ≤ min a b`, the three-branch truncation `truncOp a b c`
equals the clamped min-max formula `min (max c (max (a + b - 1) 0)) (min a b)`. -/
theorem truncOp_eq_min_max {a b c : ℝ} (h : max (a + b - 1) 0 ≤ min a b) :
    truncOp a b c = min (max c (max (a + b - 1) 0)) (min a b) := by
  rw [truncOp_def]
  split_ifs with hlt hgt
  · rw [max_eq_right hlt.le, min_eq_left h]
  · rw [max_eq_left (not_lt.mp hlt), min_eq_right hgt.le]
  · rw [max_eq_left (not_lt.mp hlt), min_eq_left (not_lt.mp hgt)]

/-- Branch 1 of `truncOp`: when `c ≤ max (a + b - 1) 0` and `max (a + b - 1) 0 ≤ min a b`,
`truncOp a b c = max (a + b - 1) 0`. -/
theorem truncOp_of_le_lower {a b c : ℝ} (h : max (a + b - 1) 0 ≤ min a b)
    (hc : c ≤ max (a + b - 1) 0) :
    truncOp a b c = max (a + b - 1) 0 := by
  rw [truncOp_eq_min_max h, max_eq_right hc, min_eq_left h]

/-- Branch 2 of `truncOp`: when `max (a + b - 1) 0 ≤ c ≤ min a b`, `truncOp a b c = c`. -/
theorem truncOp_of_mem {a b c : ℝ} (hc_lo : max (a + b - 1) 0 ≤ c) (hc_hi : c ≤ min a b) :
    truncOp a b c = c := by
  rw [truncOp_eq_min_max (hc_lo.trans hc_hi), max_eq_left hc_lo, min_eq_left hc_hi]

/-- Branch 3 of `truncOp`: when `min a b ≤ c` and `max (a + b - 1) 0 ≤ min a b`,
`truncOp a b c = min a b`. -/
theorem truncOp_of_upper_le {a b c : ℝ} (h : max (a + b - 1) 0 ≤ min a b) (hc : min a b ≤ c) :
    truncOp a b c = min a b := by
  rw [truncOp_eq_min_max h, max_eq_left (h.trans hc), min_eq_right hc]

/-- When `a, b ∈ [0, 1]`, `corrAnd ρ a b` lies in `[max (a + b - 1) 0, min a b]`. -/
theorem corrAnd_mem_Icc_frechet (ρ : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    corrAnd ρ a b ∈ Icc (max (a + b - 1) 0) (min a b) := by
  have h := frechetLower_le_frechetUpper ha hb
  rw [corrAnd_def, truncOp_eq_min_max h]
  exact ⟨le_min (le_max_right _ _) h, min_le_right _ _⟩

/-- When `a, b ∈ [0, 1]`, `corrAnd ρ a b ∈ [0, 1]`. -/
theorem corrAnd_mem_Icc (ρ : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    corrAnd ρ a b ∈ Icc 0 1 := by
  have h := corrAnd_mem_Icc_frechet ρ ha hb
  exact ⟨le_trans (le_max_right _ _) h.1, h.2.trans ((min_le_left _ _).trans ha.2)⟩

/-! ### 3. Groundedness, Uniform Margins, and Continuity -/

/-- Evaluation of `rawCorrAnd` along `b = 0`. -/
@[simp] theorem rawCorrAnd_zero_right (ρ a : ℝ) : rawCorrAnd ρ a 0 = 0 := by
  simp [rawCorrAnd_def]

/-- Evaluation of `rawCorrAnd` along `a = 0`. -/
@[simp] theorem rawCorrAnd_zero_left (ρ b : ℝ) : rawCorrAnd ρ 0 b = 0 := by
  simp [rawCorrAnd_def]

/-- Evaluation of `rawCorrAnd` along `b = 1`. -/
@[simp] theorem rawCorrAnd_one_right (ρ a : ℝ) : rawCorrAnd ρ a 1 = a := by
  simp [rawCorrAnd_def]

/-- Evaluation of `rawCorrAnd` along `a = 1`. -/
@[simp] theorem rawCorrAnd_one_left (ρ b : ℝ) : rawCorrAnd ρ 1 b = b := by
  simp [rawCorrAnd_def]

/-- Groundedness of `corrAnd ρ` along `b = 0` for `a ∈ [0, 1]`. -/
theorem corrAnd_zero_right (ρ : ℝ) {a : ℝ} (ha : a ∈ Icc 0 1) : corrAnd ρ a 0 = 0 := by
  have h := corrAnd_mem_Icc_frechet ρ ha unitInterval.zero_mem
  have hlo : max (a + 0 - 1) 0 = 0 := max_eq_right (by linarith [ha.2])
  have hhi : min a 0 = 0 := min_eq_right ha.1
  rw [hlo, hhi] at h
  exact le_antisymm h.2 h.1

/-- Groundedness of `corrAnd ρ` along `a = 0` for `b ∈ [0, 1]`. -/
theorem corrAnd_zero_left (ρ : ℝ) {b : ℝ} (hb : b ∈ Icc 0 1) : corrAnd ρ 0 b = 0 := by
  rw [corrAnd_comm]; exact corrAnd_zero_right ρ hb

/-- Uniform marginal of `corrAnd ρ` along `b = 1` for `a ∈ [0, 1]`. -/
theorem corrAnd_one_right (ρ : ℝ) {a : ℝ} (ha : a ∈ Icc 0 1) : corrAnd ρ a 1 = a := by
  have h := corrAnd_mem_Icc_frechet ρ ha unitInterval.one_mem
  have hlo : max (a + 1 - 1) 0 = a := by rw [add_sub_cancel_right, max_eq_left ha.1]
  have hhi : min a 1 = a := min_eq_left ha.2
  rw [hlo, hhi] at h
  exact le_antisymm h.2 h.1

/-- Uniform marginal of `corrAnd ρ` along `a = 1` for `b ∈ [0, 1]`. -/
theorem corrAnd_one_left (ρ : ℝ) {b : ℝ} (hb : b ∈ Icc 0 1) : corrAnd ρ 1 b = b := by
  rw [corrAnd_comm]; exact corrAnd_one_right ρ hb

/-- Joint continuity of `rawCorrAnd ρ` on `ℝ × ℝ`. -/
theorem continuous_rawCorrAnd (ρ : ℝ) : Continuous (Function.uncurry (rawCorrAnd ρ)) := by
  have heq : Function.uncurry (rawCorrAnd ρ) =
      fun p : ℝ × ℝ ↦ p.1 * p.2 + ρ * Real.sqrt (p.1 * (1 - p.1) * p.2 * (1 - p.2)) := by
    ext ⟨a, b⟩; rfl
  rw [heq]
  fun_prop

/-- Joint continuity of `corrAnd ρ` on `[0, 1]²`. -/
theorem continuousOn_corrAnd (ρ : ℝ) :
    ContinuousOn (Function.uncurry (corrAnd ρ)) (Icc 0 1 ×ˢ Icc 0 1) := by
  let clamped : ℝ × ℝ → ℝ := fun p ↦
    min (max (rawCorrAnd ρ p.1 p.2) (max (p.1 + p.2 - 1) 0)) (min p.1 p.2)
  have hcont : Continuous clamped := by
    have hr : Continuous (fun p : ℝ × ℝ ↦ rawCorrAnd ρ p.1 p.2) := continuous_rawCorrAnd ρ
    have hlo : Continuous (fun p : ℝ × ℝ ↦ max (p.1 + p.2 - 1) 0) :=
      ((continuous_fst.add continuous_snd).sub continuous_const).max continuous_const
    have hhi : Continuous (fun p : ℝ × ℝ ↦ min p.1 p.2) := continuous_fst.min continuous_snd
    exact (hr.max hlo).min hhi
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  rw [Function.uncurry, corrAnd_def,
    truncOp_eq_min_max (frechetLower_le_frechetUpper hp.1 hp.2)]

/-! ### 4. Special Values `ρ = 0`, `ρ = 1`, `ρ = -1` and Raw Counterexample -/

/-- At `ρ = 0`, `corrAnd 0 a b = a * b` on `[0, 1]²` (the independence copula). -/
theorem corrAnd_eq_indep {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    corrAnd 0 a b = a * b := by
  rw [corrAnd_def, rawCorrAnd_def]
  simp only [zero_mul, add_zero]
  exact truncOp_of_mem (frechetLower_le_mul ha hb) (mul_le_frechetUpper ha hb)

/-- At `ρ = 1`, `corrAnd 1 a b = min a b` on `[0, 1]²` (the Fréchet upper-bound copula). -/
theorem corrAnd_eq_frechetUpper {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    corrAnd 1 a b = min a b := by
  have hsym : ∀ {x y : ℝ}, x ∈ Icc 0 1 → y ∈ Icc 0 1 → x ≤ y → min x y ≤ rawCorrAnd 1 x y := by
    intro x y hx hy hxy
    rw [min_eq_left hxy, rawCorrAnd_def, one_mul]
    have hnonneg : 0 ≤ x * (1 - y) := mul_nonneg hx.1 (sub_nonneg.mpr hy.2)
    have hsq : (x * (1 - y)) ^ 2 ≤ x * (1 - x) * y * (1 - y) := by
      have hdiff : x * (1 - x) * y * (1 - y) - (x * (1 - y)) ^ 2 = x * (1 - y) * (y - x) := by
        ring
      linarith [mul_nonneg hnonneg (sub_nonneg.mpr hxy)]
    have hsqrt : x * (1 - y) ≤ Real.sqrt (x * (1 - x) * y * (1 - y)) :=
      (Real.le_sqrt_of_sq_le hsq)
    linarith
  rw [corrAnd_def]
  refine truncOp_of_upper_le (frechetLower_le_frechetUpper ha hb) ?_
  rcases le_total a b with hab | hba
  · exact hsym ha hb hab
  · rw [min_comm, rawCorrAnd_comm]; exact hsym hb ha hba

/-- At `ρ = -1`, `corrAnd (-1) a b = max (a + b - 1) 0` on `[0, 1]²` (the Fréchet lower-bound
copula). -/
theorem corrAnd_eq_frechetLower {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    corrAnd (-1) a b = max (a + b - 1) 0 := by
  rw [corrAnd_def]
  refine truncOp_of_le_lower (frechetLower_le_frechetUpper ha hb) ?_
  rw [rawCorrAnd_def, neg_one_mul, ← sub_eq_add_neg]
  rcases le_total (a + b) 1 with hle | hge
  · rw [max_eq_right (by linarith), sub_nonpos]
    have hsq : (a * b) ^ 2 ≤ a * (1 - a) * b * (1 - b) := by
      have hdiff : a * (1 - a) * b * (1 - b) - (a * b) ^ 2 = a * b * (1 - a - b) := by ring
      linarith [mul_nonneg (mul_nonneg ha.1 hb.1) (show 0 ≤ 1 - a - b by linarith)]
    exact (abs_le.mp (Real.abs_le_sqrt hsq)).2
  · rw [max_eq_left (by linarith), sub_le_iff_le_add]
    have hdiff_le : a * b - (a + b - 1) ≤ Real.sqrt (a * (1 - a) * b * (1 - b)) := by
      have hid : a * b - (a + b - 1) = (1 - a) * (1 - b) := by ring
      rw [hid]
      have hsq : ((1 - a) * (1 - b)) ^ 2 ≤ a * (1 - a) * b * (1 - b) := by
        have hdiff : a * (1 - a) * b * (1 - b) - ((1 - a) * (1 - b)) ^ 2 =
            (1 - a) * (1 - b) * (a + b - 1) := by ring
        linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
          (show 0 ≤ a + b - 1 by linarith)]
      exact Real.le_sqrt_of_sq_le hsq
    linarith

/-- Explicit numerical motivation from the source: at `a = b = 1 / 10` and `ρ = -1`, the
untruncated correlation formula gives `-0.08 < 0`, violating the Fréchet lower bound. -/
theorem rawCorrAnd_counterexample_neg_one :
    rawCorrAnd (-1) (1 / 10) (1 / 10) = -(2 / 25) := by
  rw [rawCorrAnd_def]
  have hsq : (1 / 10 : ℝ) * (1 - 1 / 10) * (1 / 10) * (1 - 1 / 10) = (9 / 100 : ℝ) ^ 2 := by
    norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Consequently, the untruncated formula `rawCorrAnd (-1)` is not a copula on `unitInterval`. -/
theorem not_isCopula_rawCorrAnd_neg_one :
    ¬ IsCopula (fun u v : unitInterval ↦ rawCorrAnd (-1) u v) := by
  intro hC
  let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  have hnonneg : 0 ≤ rawCorrAnd (-1) p p := by
    simpa only [Copula.ofIsCopula_apply] using (Copula.ofIsCopula _ hC).nonneg p p
  have hval : rawCorrAnd (-1) p p = -(2 / 25) := rawCorrAnd_counterexample_neg_one
  linarith

end Papers.arxiv_2301_05507
