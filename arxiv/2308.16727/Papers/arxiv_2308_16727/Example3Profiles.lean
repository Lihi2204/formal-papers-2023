module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Toshiro Watanabe, "On
   convolution closure properties of subexponentiality approaching from densities",
   arXiv:2308.16727, https://arxiv.org/abs/2308.16727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs
public import Papers.arxiv_2308_16727.PiecewiseLinearHelpers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Example 3 Grid, Piecewise-Linear Profiles, and Densities for `arXiv:2308.16727`

Constructs the grid sequences, vertex heights, raw piecewise-linear profiles
(`ex3BlockRaw`, `ex3RawFPlus`, `ex3RawG`, `ex3RawH`), and normalized positive-half probability
densities (`ex3FPlus`, `ex3G`, `ex3H`) for Section 3 (Example 3) of Muneya Matsui and Toshiro
Watanabe, *On convolution closure properties of subexponentiality approaching from densities*
(`arXiv:2308.16727`).

## Main declarations

* **Grid sequences & vertex heights**: `ex3A`, `ex3A1`, `ex3A2`, `ex3V`, `ex3W`, `ex3U` together
  with ordering, monotonicity, and height bounds.
* **Raw piecewise-linear profiles & normalized densities**: `ex3BlockRaw`, `ex3RawFPlus`, `ex3RawG`,
  `ex3RawH`, `ex3FPlus`, `ex3G`, `ex3H`, subinterval characterizations, pointwise average identity
  `ex3RawFPlus_add_ex3RawG_div_two`, measurability, integrability, positivity, and
  `isPosProbDensity_ex3FPlus`, `isPosProbDensity_ex3G`, `isPosProbDensity_ex3H`.

## Source correspondence

Corresponds to the definition, slope, and integrability portions of Section 3, Example 3
(`main.tex`, lines 1134–1205, 1246–1293, 1329–1340) of `main.tex`
(`arXiv:2308.16727`).

## Formalization Notes

* At `main.tex` line 1181, $f_+(a_{n,2})$ is printed as $e^{-2} n^{-2}$ instead of
  $e^{-n} n^{-2}$.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Grid Sequences, Vertex Heights, and Raw Piecewise-Linear Functions -/

section Definitions

/-- Block left endpoint `a_n = exp n`. -/
noncomputable def ex3A (n : ℕ) : ℝ := Real.exp (n : ℝ)

theorem ex3A_def (n : ℕ) : ex3A n = Real.exp (n : ℝ) := by rfl

/-- First interior knot `a_{n,1} = exp n + exp n / log n`. -/
noncomputable def ex3A1 (n : ℕ) : ℝ := Real.exp (n : ℝ) + Real.exp (n : ℝ) / Real.log (n : ℝ)

theorem ex3A1_def (n : ℕ) : ex3A1 n = Real.exp (n : ℝ) + Real.exp (n : ℝ) / Real.log (n : ℝ) :=
  by rfl

/-- Second interior knot `a_{n,2} = (exp n + exp (n + 1)) / 2`. -/
noncomputable def ex3A2 (n : ℕ) : ℝ := (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ)) / 2

theorem ex3A2_def (n : ℕ) : ex3A2 n = (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ)) / 2 :=
  by rfl

/-- Base grid value `v_n = exp (-n) * (n^2)⁻¹`. -/
noncomputable def ex3V (n : ℕ) : ℝ := Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹

theorem ex3V_def (n : ℕ) : ex3V n = Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by rfl

/-- Valley height sequence `w_n(ε) = exp (-n) * n^{-(2 + ε)}`. -/
noncomputable def ex3W (ε : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ)) * (n : ℝ) ^ (-(2 + ε))

theorem ex3W_def (ε : ℝ) (n : ℕ) : ex3W ε n = Real.exp (-(n : ℝ)) * (n : ℝ) ^ (-(2 + ε)) :=
  by rfl

/-- Peak height sequence `u_n(ε) = v_n * (2 - n^{-ε})`. -/
noncomputable def ex3U (ε : ℝ) (n : ℕ) : ℝ := ex3V n * (2 - (n : ℝ) ^ (-ε))

theorem ex3U_def (ε : ℝ) (n : ℕ) : ex3U ε n = ex3V n * (2 - (n : ℝ) ^ (-ε)) := by rfl

private lemma exp_succ_eq (n : ℕ) :
    Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (n : ℝ) := by
  rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma rpow_neg_nat_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ k)⁻¹ = x ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

/-- `ex3A n` is strictly positive for every `n`. -/
theorem ex3A_pos (n : ℕ) : 0 < ex3A n := by rw [ex3A_def]; exact Real.exp_pos _

/-- `ex3A` is strictly increasing on `ℕ`. -/
theorem strictMono_ex3A : StrictMono ex3A := fun _ _ h ↦ by
  rw [ex3A_def, ex3A_def]; exact Real.exp_lt_exp.mpr (Nat.cast_lt.mpr h)

/-- `ex3A n → ∞` as `n → ∞`. -/
theorem tendsto_ex3A_atTop : Tendsto ex3A atTop atTop :=
  Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop

private lemma log_nat_ge_eleven_eighths {n : ℕ} (hn : 4 ≤ n) :
    (11 / 8 : ℝ) < Real.log (n : ℝ) :=
  (by linarith [Real.log_four_eq, Real.log_two_gt_d9] : (11 / 8 : ℝ) < Real.log 4).trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-- Length `ex3A1 n - ex3A n = exp n / log n` of the first interior sub-interval. -/
theorem ex3A1_sub_ex3A (n : ℕ) :
    ex3A1 n - ex3A n = Real.exp (n : ℝ) / Real.log (n : ℝ) := by
  rw [ex3A1_def, ex3A_def]; ring

/-- `ex3A n < ex3A1 n` for all `n ≥ 4`. -/
theorem ex3A_lt_ex3A1 {n : ℕ} (hn : 4 ≤ n) : ex3A n < ex3A1 n := by
  have hlog : 0 < Real.log (n : ℝ) := by linarith [log_nat_ge_eleven_eighths hn]
  rw [ex3A_def, ex3A1_def]; linarith [div_pos (Real.exp_pos (n : ℝ)) hlog]

/-- Lower width bound `(1 / 8) * exp n ≤ ex3A2 n - ex3A1 n` for `n ≥ 4`. -/
theorem ex3A2_sub_ex3A1_lb {n : ℕ} (hn : 4 ≤ n) :
    (1 / 8 : ℝ) * Real.exp (n : ℝ) ≤ ex3A2 n - ex3A1 n := by
  have hinv : (Real.log (n : ℝ))⁻¹ ≤ 8 / 11 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 11 / 8) (log_nat_ge_eleven_eighths hn).le).trans_eq
      (by norm_num)
  have hdiv : Real.exp (n : ℝ) / Real.log (n : ℝ) ≤ (8 / 11 : ℝ) * Real.exp (n : ℝ) := by
    rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
  rw [ex3A2_def, ex3A1_def, exp_succ_eq]; nlinarith [Real.exp_one_gt_d9, Real.exp_pos (n : ℝ)]

/-- `ex3A1 n < ex3A2 n` for all `n ≥ 4`. -/
theorem ex3A1_lt_ex3A2 {n : ℕ} (hn : 4 ≤ n) : ex3A1 n < ex3A2 n :=
  lt_of_sub_pos ((mul_pos (by norm_num) (Real.exp_pos _)).trans_le (ex3A2_sub_ex3A1_lb hn))

/-- Length `ex3A (n + 1) - ex3A2 n = ((exp 1 - 1) / 2) * exp n` of the third sub-interval. -/
theorem ex3A_succ_sub_ex3A2 (n : ℕ) :
    ex3A (n + 1) - ex3A2 n = ((Real.exp 1 - 1) / 2) * Real.exp (n : ℝ) := by
  rw [ex3A_def, ex3A2_def, exp_succ_eq]; ring

/-- `ex3A2 n < ex3A (n + 1)` for every `n`. -/
theorem ex3A2_lt_ex3A_succ (n : ℕ) : ex3A2 n < ex3A (n + 1) :=
  lt_of_sub_pos ((mul_pos (by linarith [Real.exp_one_gt_two]) (Real.exp_pos _)).trans_eq
    (ex3A_succ_sub_ex3A2 n).symm)

/-- `ex3A n < ex3A2 n` for all `n ≥ 4`. -/
theorem ex3A_lt_ex3A2 {n : ℕ} (hn : 4 ≤ n) : ex3A n < ex3A2 n :=
  (ex3A_lt_ex3A1 hn).trans (ex3A1_lt_ex3A2 hn)

/-- `ex3A1 n < ex3A (n + 1)` for all `n ≥ 4`. -/
theorem ex3A1_lt_ex3A_succ {n : ℕ} (hn : 4 ≤ n) : ex3A1 n < ex3A (n + 1) :=
  (ex3A1_lt_ex3A2 hn).trans (ex3A2_lt_ex3A_succ n)

/-- `ex3V n` is strictly positive for `n ≥ 1`. -/
theorem ex3V_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ex3V n := by
  rw [ex3V_def]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity

/-- `ex3V n` is nonnegative for every `n`. -/
theorem ex3V_nonneg (n : ℕ) : 0 ≤ ex3V n := by rw [ex3V_def]; positivity

/-- `ex3V` is antitone on `n ≥ 1`. -/
theorem ex3V_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : ex3V n ≤ ex3V m := by
  rw [ex3V_def, ex3V_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
    (inv_anti₀ (pow_pos hm_pos 2) (pow_le_pow_left₀ hm_pos.le (Nat.cast_le.mpr hmn) 2))
    (by positivity) (Real.exp_pos _).le

/-- `ex3W ε n` is strictly positive for `n ≥ 1`. -/
theorem ex3W_pos (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < ex3W ε n := by
  rw [ex3W_def]; exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)

/-- `ex3W ε n` is nonnegative for every `n`. -/
theorem ex3W_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ ex3W ε n := by
  rw [ex3W_def]; exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- `ex3W ε` is antitone on `n ≥ 1` when `-2 ≤ ε`. -/
theorem ex3W_anti {ε : ℝ} (hε : -2 ≤ ε) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ex3W ε n ≤ ex3W ε m := by
  rw [ex3W_def, ex3W_def]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
    (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn) (by linarith))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_pos _).le

/-- `ex3W ε n ≤ ex3V n` for `n ≥ 1` and `0 ≤ ε`. -/
theorem ex3W_le_ex3V {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) : ex3W ε n ≤ ex3V n := by
  rw [ex3W_def, ex3V_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [rpow_neg_nat_eq (zero_lt_one.trans_le hn1).le 2, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    (Real.exp_pos _).le

/-- Strict inequality `ex3W ε n < ex3V n` for `n ≥ 2` and `0 < ε`. -/
theorem ex3W_lt_ex3V {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 2 ≤ n) : ex3W ε n < ex3V n := by
  rw [ex3W_def, ex3V_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [rpow_neg_nat_eq (zero_lt_one.trans hn1).le 2, Nat.cast_ofNat]
  exact mul_lt_mul_of_pos_left ((Real.rpow_lt_rpow_left_iff hn1).mpr (by linarith))
    (Real.exp_pos _)

/-- `ex3V n ≤ ex3U ε n` for `n ≥ 1` and `0 ≤ ε`. -/
theorem ex3V_le_ex3U {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 1 ≤ n) : ex3V n ≤ ex3U ε n := by
  rw [ex3U_def]
  have hr : (n : ℝ) ^ (-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by linarith)
  nlinarith [ex3V_nonneg n]

/-- `ex3U ε n ≤ 2 * ex3V n` for every `n`. -/
theorem ex3U_le_two_mul_ex3V (ε : ℝ) (n : ℕ) : ex3U ε n ≤ 2 * ex3V n := by
  rw [ex3U_def]; nlinarith [ex3V_nonneg n, Real.rpow_nonneg (Nat.cast_nonneg n) (-ε)]

/-- Exact vertex average identity `ex3W ε n + ex3U ε n = 2 * ex3V n` for `n ≥ 1`. -/
theorem ex3W_add_ex3U (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) : ex3W ε n + ex3U ε n = 2 * ex3V n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : (n : ℝ) ^ (-(2 + ε)) = ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ (-ε) := by
    rw [show -(2 + ε) = -((2 : ℕ) : ℝ) + -ε by push_cast; ring, Real.rpow_add hn_pos,
      ← rpow_neg_nat_eq hn_pos.le 2]
  rw [ex3W_def, ex3U_def, ex3V_def, hprod]; ring

/-- Unified piecewise-linear positive-half block template parameterized by the interior knot
height sequence `midVal : ℕ → ℝ` at `a_{n,1}`: equal to `0` on `(-∞, 0)`, `ex3V 4` on
`[0, ex3A 4]`, and on each block `(ex3A n, ex3A (n + 1)]` (`n ≥ 4`) linearly connecting
`(ex3A n, ex3V n) → (ex3A1 n, midVal n) → (ex3A2 n, ex3V n) → (ex3A (n + 1), ex3V (n + 1))`. -/
noncomputable def ex3BlockRaw (midVal : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
    let n := Nat.floor (Real.log x)
    if x ≤ ex3A1 n then segLerp (ex3A n) (ex3A1 n) (ex3V n) (midVal n) x
    else if x ≤ ex3A2 n then segLerp (ex3A1 n) (ex3A2 n) (midVal n) (ex3V n) x
    else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x

theorem ex3BlockRaw_def (midVal : ℕ → ℝ) (x : ℝ) :
    ex3BlockRaw midVal x =
      if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
        let n := Nat.floor (Real.log x)
        if x ≤ ex3A1 n then segLerp (ex3A n) (ex3A1 n) (ex3V n) (midVal n) x
        else if x ≤ ex3A2 n then segLerp (ex3A1 n) (ex3A2 n) (midVal n) (ex3V n) x
        else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x := by rfl

/-- Unnormalized positive-half piecewise-linear function `f_+` (`ex3RawFPlus ε`) vanishing on
`(-∞, 0)`, equal to `v_4 = e^{-4} / 16` on `[0, e^4]`, and on each block `(a_n, a_{n+1}]`
(`n ≥ 4`) linearly connecting `(a_n, v_n) → (a_{n,1}, w_n(ε)) → (a_{n,2}, v_n) →
(a_{n+1}, v_{n+1})`. -/
noncomputable def ex3RawFPlus (ε : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
    let n := Nat.floor (Real.log x)
    if x ≤ ex3A1 n then segLerp (ex3A n) (ex3A1 n) (ex3V n) (ex3W ε n) x
    else if x ≤ ex3A2 n then segLerp (ex3A1 n) (ex3A2 n) (ex3W ε n) (ex3V n) x
    else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x

theorem ex3RawFPlus_def (ε : ℝ) (x : ℝ) :
    ex3RawFPlus ε x =
      if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
        let n := Nat.floor (Real.log x)
        if x ≤ ex3A1 n then segLerp (ex3A n) (ex3A1 n) (ex3V n) (ex3W ε n) x
        else if x ≤ ex3A2 n then segLerp (ex3A1 n) (ex3A2 n) (ex3W ε n) (ex3V n) x
        else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x := by rfl

/-- Unnormalized positive-half piecewise-linear function `g` (`ex3RawG ε`) with vertex values
`(v_n, u_n(ε), v_n, v_{n+1})` on `(a_n, a_{n+1}]` (`n ≥ 4`). -/
noncomputable def ex3RawG (ε : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
    let n := Nat.floor (Real.log x)
    if x ≤ ex3A1 n then segLerp (ex3A n) (ex3A1 n) (ex3V n) (ex3U ε n) x
    else if x ≤ ex3A2 n then segLerp (ex3A1 n) (ex3A2 n) (ex3U ε n) (ex3V n) x
    else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x

theorem ex3RawG_def (ε : ℝ) (x : ℝ) :
    ex3RawG ε x =
      if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
        let n := Nat.floor (Real.log x)
        if x ≤ ex3A1 n then segLerp (ex3A n) (ex3A1 n) (ex3V n) (ex3U ε n) x
        else if x ≤ ex3A2 n then segLerp (ex3A1 n) (ex3A2 n) (ex3U ε n) (ex3V n) x
        else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x := by rfl

/-- Unnormalized positive-half piecewise-linear midpoint profile `ex3RawH`, constant `ex3V n` on
`(a_n, a_{n,2}]` and linearly interpolating from `ex3V n` to `ex3V (n + 1)` on
`(a_{n,2}, a_{n+1}]` (`n ≥ 4`). -/
noncomputable def ex3RawH (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
    let n := Nat.floor (Real.log x)
    if x ≤ ex3A2 n then ex3V n
    else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x

theorem ex3RawH_def (x : ℝ) :
    ex3RawH x =
      if x < 0 then 0 else if x ≤ ex3A 4 then ex3V 4 else
        let n := Nat.floor (Real.log x)
        if x ≤ ex3A2 n then ex3V n
        else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x := by rfl

/-- Normalized positive-half probability density
`ex3FPlus ε := normalizeDensity (ex3RawFPlus ε)`. -/
noncomputable def ex3FPlus (ε : ℝ) (x : ℝ) : ℝ := normalizeDensity (ex3RawFPlus ε) x

theorem ex3FPlus_def (ε : ℝ) (x : ℝ) : ex3FPlus ε x = normalizeDensity (ex3RawFPlus ε) x := by rfl

/-- Normalized positive-half probability density `ex3G ε := normalizeDensity (ex3RawG ε)`. -/
noncomputable def ex3G (ε : ℝ) (x : ℝ) : ℝ := normalizeDensity (ex3RawG ε) x

theorem ex3G_def (ε : ℝ) (x : ℝ) : ex3G ε x = normalizeDensity (ex3RawG ε) x := by rfl

/-- Normalized positive-half probability density `ex3H := normalizeDensity ex3RawH`. -/
noncomputable def ex3H (x : ℝ) : ℝ := normalizeDensity ex3RawH x

theorem ex3H_def (x : ℝ) : ex3H x = normalizeDensity ex3RawH x := by rfl

/-- `ex3RawFPlus ε` coincides with the block template `ex3BlockRaw (ex3W ε)`. -/
theorem ex3RawFPlus_eq_block (ε : ℝ) : ex3RawFPlus ε = ex3BlockRaw (ex3W ε) := by
  ext x; rw [ex3RawFPlus_def, ex3BlockRaw_def]

/-- `ex3RawG ε` coincides with the block template `ex3BlockRaw (ex3U ε)`. -/
theorem ex3RawG_eq_block (ε : ℝ) : ex3RawG ε = ex3BlockRaw (ex3U ε) := by
  ext x; rw [ex3RawG_def, ex3BlockRaw_def]

/-- `ex3RawH` coincides with the block template `ex3BlockRaw ex3V`. -/
theorem ex3RawH_eq_block : ex3RawH = ex3BlockRaw ex3V := by
  ext x; rw [ex3RawH_def, ex3BlockRaw_def]
  by_cases h0 : x < 0
  · simp [h0]
  · by_cases h4 : x ≤ ex3A 4
    · simp [h0, h4]
    · simp only [h0, h4, ↓reduceIte]
      by_cases h1 : x ≤ ex3A1 (Nat.floor (Real.log x))
      · have hn4 : 4 ≤ Nat.floor (Real.log x) := Nat.le_floor
          ((Real.le_log_iff_exp_le ((ex3A_pos 4).trans (not_le.mp h4))).mpr
            (by rw [← ex3A_def]; exact (not_le.mp h4).le))
        have h2 : x ≤ ex3A2 (Nat.floor (Real.log x)) := h1.trans (ex3A1_lt_ex3A2 hn4).le
        simp [h1, h2, segLerp_const]
      · by_cases h2 : x ≤ ex3A2 (Nat.floor (Real.log x)) <;> simp [h1, h2, segLerp_const]

private lemma floor_log_eq_of_mem_Ico {n : ℕ} {x : ℝ} (hx : x ∈ Ico (ex3A n) (ex3A (n + 1))) :
    Nat.floor (Real.log x) = n := by
  have hx_pos : 0 < x := (ex3A_pos n).trans_le hx.1
  have hlog_ge : (n : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (by simpa only [ex3A_def] using hx.1)
  have hlog_lt : Real.log x < ((n + 1 : ℕ) : ℝ) :=
    (Real.log_lt_iff_lt_exp hx_pos).mpr (by simpa only [ex3A_def] using hx.2)
  rw [Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hlog_ge)]
  exact ⟨hlog_ge, by simpa only [Nat.cast_add, Nat.cast_one] using hlog_lt⟩

/-- `ex3BlockRaw midVal x = 0` for `x < 0`. -/
theorem ex3BlockRaw_of_neg (midVal : ℕ → ℝ) {x : ℝ} (hx : x < 0) :
    ex3BlockRaw midVal x = 0 := by
  rw [ex3BlockRaw_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- `ex3BlockRaw midVal x = ex3V 4` for `x ∈ [0, ex3A 4]`. -/
theorem ex3BlockRaw_of_mem_Icc_init (midVal : ℕ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 (ex3A 4)) :
    ex3BlockRaw midVal x = ex3V 4 := by
  rw [ex3BlockRaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1),
    ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]

private lemma ex3BlockRaw_Ico (midVal : ℕ → ℝ) {n : ℕ} {x : ℝ} (h4 : ex3A 4 < x)
    (hx : x ∈ Ico (ex3A n) (ex3A (n + 1))) :
    ex3BlockRaw midVal x =
      if x ≤ ex3A1 n then segLerp (ex3A n) (ex3A1 n) (ex3V n) (midVal n) x
      else if x ≤ ex3A2 n then segLerp (ex3A1 n) (ex3A2 n) (midVal n) (ex3V n) x
      else segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x := by
  rw [ex3BlockRaw_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ((ex3A_pos 4).trans h4).le),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h4)]
  dsimp only; rw [floor_log_eq_of_mem_Ico hx]

/-- On `[ex3A n, ex3A1 n]` (`n ≥ 4`), `ex3BlockRaw midVal` linearly interpolates between `ex3V n`
and `midVal n`. -/
theorem ex3BlockRaw_of_mem_Icc_1 (midVal : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex3A n) (ex3A1 n)) :
    ex3BlockRaw midVal x = segLerp (ex3A n) (ex3A1 n) (ex3V n) (midVal n) x := by
  by_cases hle : x ≤ ex3A 4
  · have hn4 : n = 4 :=
      strictMono_ex3A.injective (le_antisymm (hx.1.trans hle) (strictMono_ex3A.monotone hn))
    have hxa : x = ex3A 4 := le_antisymm hle (hn4 ▸ hx.1)
    rw [ex3BlockRaw_of_mem_Icc_init midVal ⟨((ex3A_pos n).trans_le hx.1).le, hle⟩, hxa, hn4,
      segLerp_left]
  · rw [ex3BlockRaw_Ico midVal (not_le.mp hle) ⟨hx.1, hx.2.trans_lt (ex3A1_lt_ex3A_succ hn)⟩,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]

/-- On `[ex3A1 n, ex3A2 n]` (`n ≥ 4`), `ex3BlockRaw midVal` linearly interpolates between `midVal n`
and `ex3V n`. -/
theorem ex3BlockRaw_of_mem_Icc_2 (midVal : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex3A1 n) (ex3A2 n)) :
    ex3BlockRaw midVal x = segLerp (ex3A1 n) (ex3A2 n) (midVal n) (ex3V n) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ex3BlockRaw_of_mem_Icc_1 midVal hn ⟨(ex3A_lt_ex3A1 hn).le, le_rfl⟩,
      segLerp_right (ex3A_lt_ex3A1 hn).ne, segLerp_left]
  · have h4 : ex3A 4 < x := (strictMono_ex3A.monotone hn).trans_lt ((ex3A_lt_ex3A1 hn).trans hgt)
    rw [ex3BlockRaw_Ico midVal h4 ⟨(ex3A_lt_ex3A1 hn).le.trans hgt.le,
        hx.2.trans_lt (ex3A2_lt_ex3A_succ n)⟩,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
      ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]

/-- On `[ex3A2 n, ex3A (n + 1)]` (`n ≥ 4`), `ex3BlockRaw midVal` linearly interpolates between
`ex3V n` and `ex3V (n + 1)`. -/
theorem ex3BlockRaw_of_mem_Icc_3 (midVal : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex3A2 n) (ex3A (n + 1))) :
    ex3BlockRaw midVal x = segLerp (ex3A2 n) (ex3A (n + 1)) (ex3V n) (ex3V (n + 1)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ex3BlockRaw_of_mem_Icc_2 midVal hn ⟨(ex3A1_lt_ex3A2 hn).le, le_rfl⟩,
      segLerp_right (ex3A1_lt_ex3A2 hn).ne, segLerp_left]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [ex3BlockRaw_of_mem_Icc_1 midVal (by omega : 4 ≤ n + 1) ⟨le_rfl,
        (ex3A_lt_ex3A1 (by omega)).le⟩, segLerp_left, segLerp_right (ex3A2_lt_ex3A_succ n).ne]
    · have ha1 : ex3A1 n < x := (ex3A1_lt_ex3A2 hn).trans hgt
      have h4 : ex3A 4 < x :=
        (strictMono_ex3A.monotone hn).trans_lt ((ex3A_lt_ex3A1 hn).trans ha1)
      rw [ex3BlockRaw_Ico midVal h4 ⟨(ex3A_lt_ex3A1 hn).le.trans ha1.le, hlt⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha1),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

/-- Exact pointwise average identity `(ex3RawFPlus ε x + ex3RawG ε x) / 2 = ex3RawH x`. -/
theorem ex3RawFPlus_add_ex3RawG_div_two (ε x : ℝ) :
    (ex3RawFPlus ε x + ex3RawG ε x) / 2 = ex3RawH x := by
  rw [ex3RawFPlus_eq_block, ex3RawG_eq_block, ex3RawH_eq_block]
  by_cases hx0 : x < 0
  · simp only [ex3BlockRaw_of_neg _ hx0]; ring
  · by_cases h4 : x ≤ ex3A 4
    · simp only [ex3BlockRaw_of_mem_Icc_init _ ⟨not_lt.mp hx0, h4⟩]; ring
    · obtain ⟨n, hn, hxn⟩ :=
        exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop 4 (not_le.mp h4)
      have hn1 : 1 ≤ n := by omega
      rcases le_total x (ex3A1 n) with h1 | h1
      · simp only [ex3BlockRaw_of_mem_Icc_1 _ hn ⟨hxn.1.le, h1⟩, segLerp_add_half,
          ex3W_add_ex3U ε hn1]
        congr 1 <;> ring
      · rcases le_total x (ex3A2 n) with h2 | h2
        · simp only [ex3BlockRaw_of_mem_Icc_2 _ hn ⟨h1, h2⟩, segLerp_add_half, ex3W_add_ex3U ε hn1]
          congr 1 <;> ring
        · simp only [ex3BlockRaw_of_mem_Icc_3 _ hn ⟨h2, hxn.2⟩, segLerp_add_half]
          congr 1 <;> ring

end Definitions

/-! ### 2. Measurability, Block Bounds, Integrability, and Probability Densities -/

section IntegralsAndDensities

private lemma continuousOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn f (Icc a b)) (h2 : ContinuousOn f (Icc b c)) : ContinuousOn f (Icc a c) :=
  Icc_union_Icc_eq_Icc hab hbc ▸ h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private lemma continuousOn_ex3BlockRaw_block (midVal : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ContinuousOn (ex3BlockRaw midVal) (Icc (ex3A n) (ex3A (n + 1))) :=
  continuousOn_Icc_union (ex3A_lt_ex3A2 hn).le (ex3A2_lt_ex3A_succ n).le
    (continuousOn_Icc_union (ex3A_lt_ex3A1 hn).le (ex3A1_lt_ex3A2 hn).le
      ((continuous_segLerp _ _ _ _).continuousOn.congr fun _ hx ↦
        ex3BlockRaw_of_mem_Icc_1 midVal hn hx)
      ((continuous_segLerp _ _ _ _).continuousOn.congr fun _ hx ↦
        ex3BlockRaw_of_mem_Icc_2 midVal hn hx))
    ((continuous_segLerp _ _ _ _).continuousOn.congr fun _ hx ↦
      ex3BlockRaw_of_mem_Icc_3 midVal hn hx)

private lemma continuousOn_ex3BlockRaw_Icc_zero (midVal : ℕ → ℝ) :
    ∀ k : ℕ, ContinuousOn (ex3BlockRaw midVal) (Icc 0 (ex3A (k + 4)))
  | 0 => continuousOn_const.congr fun _ hx ↦ ex3BlockRaw_of_mem_Icc_init midVal hx
  | k + 1 => show ContinuousOn _ (Icc 0 (ex3A ((k + 4) + 1))) from
      continuousOn_Icc_union (ex3A_pos (k + 4)).le (strictMono_ex3A.monotone (Nat.le_succ _))
        (continuousOn_ex3BlockRaw_Icc_zero midVal k)
        (continuousOn_ex3BlockRaw_block midVal (by omega))

/-- `ex3BlockRaw midVal` is Borel measurable on `ℝ`. -/
theorem measurable_ex3BlockRaw (midVal : ℕ → ℝ) : Measurable (ex3BlockRaw midVal) := by
  have hcont : ContinuousOn (ex3BlockRaw midVal) (Ici 0) := fun x hx ↦ by
    obtain ⟨k, hk⟩ :=
      (tendsto_atTop.mp (tendsto_ex3A_atTop.comp (tendsto_add_atTop_nat 4)) (x + 1)).exists
    have hlt : x < ex3A (k + 4) := by dsimp only [Function.comp_apply] at hk; linarith
    exact (continuousOn_ex3BlockRaw_Icc_zero midVal k x ⟨hx, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (ex3A (k + 4)), isOpen_Iio, hlt, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  have heq : ex3BlockRaw midVal = fun x ↦ if x < 0 then 0 else ex3BlockRaw midVal (max 0 x) := by
    ext x; split_ifs with hx
    · exact ex3BlockRaw_of_neg _ hx
    · rw [max_eq_right (not_lt.mp hx)]
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (hcont.comp_continuous (continuous_const.max continuous_id)
      (fun _ ↦ le_max_left 0 _)).measurable

/-- Strict positivity of `ex3BlockRaw midVal x` for `x ≥ 0` when `midVal n > 0` for `n ≥ 4`. -/
theorem ex3BlockRaw_pos {midVal : ℕ → ℝ} (hmid_pos : ∀ n ≥ 4, 0 < midVal n)
    {x : ℝ} (hx : 0 ≤ x) : 0 < ex3BlockRaw midVal x := by
  by_cases h4 : x ≤ ex3A 4
  · rw [ex3BlockRaw_of_mem_Icc_init midVal ⟨hx, h4⟩]; exact ex3V_pos (by omega)
  · obtain ⟨n, hn, hxn⟩ :=
      exists_block_mem_Ioc strictMono_ex3A tendsto_ex3A_atTop 4 (not_le.mp h4)
    have hxm := Ioc_subset_Icc_self hxn
    rcases le_total x (ex3A1 n) with h1 | h1
    · rw [ex3BlockRaw_of_mem_Icc_1 midVal hn ⟨hxm.1, h1⟩]
      exact segLerp_pos (ex3A_lt_ex3A1 hn) (ex3V_pos (by omega)) (hmid_pos n hn) ⟨hxm.1, h1⟩
    · rcases le_total x (ex3A2 n) with h2 | h2
      · rw [ex3BlockRaw_of_mem_Icc_2 midVal hn ⟨h1, h2⟩]
        exact segLerp_pos (ex3A1_lt_ex3A2 hn) (hmid_pos n hn) (ex3V_pos (by omega)) ⟨h1, h2⟩
      · rw [ex3BlockRaw_of_mem_Icc_3 midVal hn ⟨h2, hxm.2⟩]
        exact segLerp_pos (ex3A2_lt_ex3A_succ n) (ex3V_pos (by omega)) (ex3V_pos (by omega))
          ⟨h2, hxm.2⟩

/-- Pointwise nonnegativity of `ex3BlockRaw midVal` on `ℝ` when `midVal n > 0` for `n ≥ 4`. -/
theorem ex3BlockRaw_nonneg {midVal : ℕ → ℝ} (hmid_pos : ∀ n ≥ 4, 0 < midVal n)
    (x : ℝ) : 0 ≤ ex3BlockRaw midVal x :=
  if hx : x < 0 then (ex3BlockRaw_of_neg midVal hx).ge
  else (ex3BlockRaw_pos hmid_pos (not_lt.mp hx)).le

/-- Upper bound `ex3BlockRaw midVal x ≤ 2 * ex3V n` on `[ex3A n, ex3A (n + 1)]` (`n ≥ 4`). -/
theorem ex3BlockRaw_le_on_block {midVal : ℕ → ℝ} (hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n)
    {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Icc (ex3A n) (ex3A (n + 1))) :
    ex3BlockRaw midVal x ≤ 2 * ex3V n := by
  have hv1 : ex3V (n + 1) ≤ ex3V n := ex3V_anti (by omega) (Nat.le_succ n)
  have hvn_2v : ex3V n ≤ 2 * ex3V n := by linarith [ex3V_nonneg n]
  rcases le_total x (ex3A1 n) with h1 | h1
  · rw [ex3BlockRaw_of_mem_Icc_1 midVal hn ⟨hx.1, h1⟩]
    exact (segLerp_le_max (ex3A_lt_ex3A1 hn) ⟨hx.1, h1⟩).trans (max_le hvn_2v (hmid_ub n hn))
  · rcases le_total x (ex3A2 n) with h2 | h2
    · rw [ex3BlockRaw_of_mem_Icc_2 midVal hn ⟨h1, h2⟩]
      exact (segLerp_le_max (ex3A1_lt_ex3A2 hn) ⟨h1, h2⟩).trans (max_le (hmid_ub n hn) hvn_2v)
    · rw [ex3BlockRaw_of_mem_Icc_3 midVal hn ⟨h2, hx.2⟩]
      exact (segLerp_le_max (ex3A2_lt_ex3A_succ n) ⟨h2, hx.2⟩).trans
        (max_le hvn_2v (hv1.trans hvn_2v))

/-- Lower bound `ex3W ε_lb (n + 1) ≤ ex3BlockRaw midVal x` on `[ex3A n, ex3A (n + 1)]` (`n ≥ 4`)
whenever `0 ≤ ε_lb` and `ex3W ε_lb n ≤ midVal n`. -/
theorem ex3BlockRaw_ge_on_block {midVal : ℕ → ℝ} {ε_lb : ℝ} (hε : 0 ≤ ε_lb)
    (hmid_lb : ∀ n ≥ 4, ex3W ε_lb n ≤ midVal n) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex3A n) (ex3A (n + 1))) : ex3W ε_lb (n + 1) ≤ ex3BlockRaw midVal x := by
  have hwn1 : ex3W ε_lb (n + 1) ≤ ex3W ε_lb n := ex3W_anti (by linarith) (by omega) (Nat.le_succ n)
  have hwv1 : ex3W ε_lb (n + 1) ≤ ex3V (n + 1) := ex3W_le_ex3V hε (by omega)
  have hv1 : ex3V (n + 1) ≤ ex3V n := ex3V_anti (by omega) (Nat.le_succ n)
  rcases le_total x (ex3A1 n) with h1 | h1
  · rw [ex3BlockRaw_of_mem_Icc_1 midVal hn ⟨hx.1, h1⟩]
    exact (le_min (hwv1.trans hv1) (hwn1.trans (hmid_lb n hn))).trans
      (segLerp_ge_min (ex3A_lt_ex3A1 hn) ⟨hx.1, h1⟩)
  · rcases le_total x (ex3A2 n) with h2 | h2
    · rw [ex3BlockRaw_of_mem_Icc_2 midVal hn ⟨h1, h2⟩]
      exact (le_min (hwn1.trans (hmid_lb n hn)) (hwv1.trans hv1)).trans
        (segLerp_ge_min (ex3A1_lt_ex3A2 hn) ⟨h1, h2⟩)
    · rw [ex3BlockRaw_of_mem_Icc_3 midVal hn ⟨h2, hx.2⟩]
      exact (le_min (hwv1.trans hv1) hwv1).trans
        (segLerp_ge_min (ex3A2_lt_ex3A_succ n) ⟨h2, hx.2⟩)

private lemma integrableOn_ex3BlockRaw_Ioc (midVal : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn (ex3BlockRaw midVal) (Ioc (ex3A n) (ex3A (n + 1))) volume :=
  (continuousOn_ex3BlockRaw_block midVal hn).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma setIntegral_ex3BlockRaw_Ioc_le {midVal : ℕ → ℝ}
    (hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n) {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex3A n) (ex3A (n + 1)), ex3BlockRaw midVal x ≤
      2 * (Real.exp 1 - 1) * ((n : ℝ) ^ 2)⁻¹ := by
  refine (setIntegral_mono_on (integrableOn_ex3BlockRaw_Ioc midVal hn)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
    fun _ hx ↦ ex3BlockRaw_le_on_block hmid_ub hn (Ioc_subset_Icc_self hx)).trans_eq ?_
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (strictMono_ex3A.monotone (Nat.le_succ n))),
    smul_eq_mul, ex3A_def, ex3A_def, exp_succ_eq, ex3V_def]
  linear_combination (2 * (Real.exp 1 - 1) * ((n : ℝ) ^ 2)⁻¹) * exp_neg_mul_exp (n : ℝ)

private lemma summable_ex3BlockRaw_blocks {midVal : ℕ → ℝ}
    (hmid_pos : ∀ n ≥ 4, 0 < midVal n) (hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n) :
    Summable (fun k : ℕ ↦ ∫ x in Ioc (ex3A (k + 4)) (ex3A (k + 4 + 1)), ex3BlockRaw midVal x) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ ex3BlockRaw_nonneg hmid_pos _)
    (fun k ↦ setIntegral_ex3BlockRaw_Ioc_le hmid_ub (by omega))
    (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 4)).mul_left (2 * (Real.exp 1 - 1)))

private lemma setIntegral_ex3BlockRaw_init (midVal : ℕ → ℝ) :
    ∫ x in Icc 0 (ex3A 4), ex3BlockRaw midVal x = 1 / 16 := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun _ hx ↦ ex3BlockRaw_of_mem_Icc_init midVal hx),
    setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (ex3A_pos 4).le, smul_eq_mul, ex3A_def, ex3V_def]
  norm_num; linear_combination (1 / 16 : ℝ) * exp_neg_mul_exp (4 : ℝ)

private lemma integrable_ex3BlockRaw {midVal : ℕ → ℝ}
    (hmid_pos : ∀ n ≥ 4, 0 < midVal n) (hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n) :
    Integrable (ex3BlockRaw midVal) volume :=
  integrable_of_block_sum (measurable_ex3BlockRaw midVal) (ex3BlockRaw_nonneg hmid_pos)
    (fun _ hx ↦ ex3BlockRaw_of_neg midVal hx) strictMono_ex3A tendsto_ex3A_atTop (ex3A_pos 4).le
    (continuousOn_ex3BlockRaw_Icc_zero midVal 0).integrableOn_Icc
    (fun _ hn ↦ integrableOn_ex3BlockRaw_Ioc midVal hn)
    (summable_ex3BlockRaw_blocks hmid_pos hmid_ub)

/-- Strictly positive total integral of `ex3BlockRaw midVal` when `0 < midVal n ≤ 2 * ex3V n`
for `n ≥ 4`. -/
theorem integral_ex3BlockRaw_pos {midVal : ℕ → ℝ}
    (hmid_pos : ∀ n ≥ 4, 0 < midVal n) (hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n) :
    0 < ∫ t, ex3BlockRaw midVal t := by
  have h16 : (1 / 16 : ℝ) ≤ ∫ t, ex3BlockRaw midVal t := by
    rw [← setIntegral_ex3BlockRaw_init midVal]
    exact setIntegral_le_integral (integrable_ex3BlockRaw hmid_pos hmid_ub)
      (Eventually.of_forall (ex3BlockRaw_nonneg hmid_pos))
  linarith

/-- Normalized `ex3BlockRaw midVal` is a positive-half probability density when
`0 < midVal n ≤ 2 * ex3V n` for `n ≥ 4`. -/
theorem isPosProbDensity_ex3BlockRaw {midVal : ℕ → ℝ}
    (hmid_pos : ∀ n ≥ 4, 0 < midVal n) (hmid_ub : ∀ n ≥ 4, midVal n ≤ 2 * ex3V n) :
    IsPosProbDensity (normalizeDensity (ex3BlockRaw midVal)) :=
  isPosProbDensity_normalizeDensity (measurable_ex3BlockRaw midVal)
    (ex3BlockRaw_nonneg hmid_pos) (fun _ ↦ ex3BlockRaw_of_neg midVal)
    (integrable_ex3BlockRaw hmid_pos hmid_ub) (integral_ex3BlockRaw_pos hmid_pos hmid_ub)

private lemma ex3W_ub_two_mul_ex3V {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ n ≥ 4, ex3W ε n ≤ 2 * ex3V n := fun n hn ↦
  (ex3W_le_ex3V hε (by omega)).trans (by linarith [ex3V_nonneg n])

private lemma ex3U_mid_pos {ε : ℝ} (hε : 0 ≤ ε) : ∀ n ≥ 4, 0 < ex3U ε n := fun _ hn ↦
  (ex3V_pos (by omega)).trans_le (ex3V_le_ex3U hε (by omega))

/-- `ex3RawFPlus ε` is Borel measurable on `ℝ`. -/
theorem measurable_ex3RawFPlus (ε : ℝ) : Measurable (ex3RawFPlus ε) :=
  ex3RawFPlus_eq_block ε ▸ measurable_ex3BlockRaw _

/-- `ex3RawG ε` is Borel measurable on `ℝ`. -/
theorem measurable_ex3RawG (ε : ℝ) : Measurable (ex3RawG ε) :=
  ex3RawG_eq_block ε ▸ measurable_ex3BlockRaw _

/-- `ex3RawH` is Borel measurable on `ℝ`. -/
theorem measurable_ex3RawH : Measurable ex3RawH := ex3RawH_eq_block ▸ measurable_ex3BlockRaw _

/-- `ex3RawFPlus ε x` is strictly positive for `x ≥ 0`. -/
theorem ex3RawFPlus_pos (ε : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 < ex3RawFPlus ε x := by
  rw [ex3RawFPlus_eq_block]
  exact ex3BlockRaw_pos (fun n hn ↦ ex3W_pos ε (by omega)) hx

/-- `ex3RawFPlus ε` is nonnegative on `ℝ`. -/
theorem ex3RawFPlus_nonneg (ε : ℝ) (x : ℝ) : 0 ≤ ex3RawFPlus ε x := by
  rw [ex3RawFPlus_eq_block]
  exact ex3BlockRaw_nonneg (fun n hn ↦ ex3W_pos ε (by omega)) x

/-- `ex3RawG ε x` is strictly positive for `x ≥ 0` when `0 ≤ ε`. -/
theorem ex3RawG_pos {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex3RawG ε x := by
  rw [ex3RawG_eq_block]
  exact ex3BlockRaw_pos (ex3U_mid_pos hε) hx

/-- `ex3RawG ε` is nonnegative on `ℝ` when `0 ≤ ε`. -/
theorem ex3RawG_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : 0 ≤ ex3RawG ε x := by
  rw [ex3RawG_eq_block]
  exact ex3BlockRaw_nonneg (ex3U_mid_pos hε) x

/-- `ex3RawH x` is strictly positive for `x ≥ 0`. -/
theorem ex3RawH_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ex3RawH x :=
  ex3RawH_eq_block ▸ ex3BlockRaw_pos (fun _ hn ↦ ex3V_pos (by omega)) hx

/-- `ex3RawH` is nonnegative on `ℝ`. -/
theorem ex3RawH_nonneg (x : ℝ) : 0 ≤ ex3RawH x :=
  ex3RawH_eq_block ▸ ex3BlockRaw_nonneg (fun _ hn ↦ ex3V_pos (by omega)) x

/-- `ex3RawFPlus ε` is Lebesgue integrable on `ℝ` when `0 ≤ ε`. -/
theorem integrable_ex3RawFPlus {ε : ℝ} (hε : 0 ≤ ε) : Integrable (ex3RawFPlus ε) volume := by
  rw [ex3RawFPlus_eq_block]
  exact integrable_ex3BlockRaw (fun n hn ↦ ex3W_pos ε (by omega)) (ex3W_ub_two_mul_ex3V hε)

/-- `ex3RawG ε` is Lebesgue integrable on `ℝ` when `0 ≤ ε`. -/
theorem integrable_ex3RawG {ε : ℝ} (hε : 0 ≤ ε) : Integrable (ex3RawG ε) volume := by
  rw [ex3RawG_eq_block]
  exact integrable_ex3BlockRaw (ex3U_mid_pos hε) (fun n _ ↦ ex3U_le_two_mul_ex3V ε n)

/-- `ex3RawH` is Lebesgue integrable on `ℝ`. -/
theorem integrable_ex3RawH : Integrable ex3RawH volume :=
  ex3RawH_eq_block ▸ integrable_ex3BlockRaw (fun _ hn ↦ ex3V_pos (by omega))
    (fun n _ ↦ by linarith [ex3V_nonneg n])

/-- Total integral `∫ t, ex3RawFPlus ε t` is strictly positive when `0 ≤ ε`. -/
theorem integral_ex3RawFPlus_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < ∫ t, ex3RawFPlus ε t := by
  rw [ex3RawFPlus_eq_block]
  exact integral_ex3BlockRaw_pos (fun n hn ↦ ex3W_pos ε (by omega)) (ex3W_ub_two_mul_ex3V hε)

/-- Total integral `∫ t, ex3RawG ε t` is strictly positive when `0 ≤ ε`. -/
theorem integral_ex3RawG_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < ∫ t, ex3RawG ε t := by
  rw [ex3RawG_eq_block]
  exact integral_ex3BlockRaw_pos (ex3U_mid_pos hε) (fun n _ ↦ ex3U_le_two_mul_ex3V ε n)

/-- Total integral `∫ t, ex3RawH t` is strictly positive. -/
theorem integral_ex3RawH_pos : 0 < ∫ t, ex3RawH t :=
  ex3RawH_eq_block ▸ integral_ex3BlockRaw_pos (fun _ hn ↦ ex3V_pos (by omega))
    (fun n _ ↦ by linarith [ex3V_nonneg n])

/-- `ex3FPlus ε` is a positive-half probability density when `0 ≤ ε`. -/
theorem isPosProbDensity_ex3FPlus {ε : ℝ} (hε : 0 ≤ ε) : IsPosProbDensity (ex3FPlus ε) := by
  rw [show ex3FPlus ε = normalizeDensity (ex3RawFPlus ε) from funext (ex3FPlus_def ε),
    ex3RawFPlus_eq_block]
  exact isPosProbDensity_ex3BlockRaw (fun n hn ↦ ex3W_pos ε (by omega)) (ex3W_ub_two_mul_ex3V hε)

/-- `ex3G ε` is a positive-half probability density when `0 ≤ ε`. -/
theorem isPosProbDensity_ex3G {ε : ℝ} (hε : 0 ≤ ε) : IsPosProbDensity (ex3G ε) := by
  rw [show ex3G ε = normalizeDensity (ex3RawG ε) from funext (ex3G_def ε),
    ex3RawG_eq_block]
  exact isPosProbDensity_ex3BlockRaw (ex3U_mid_pos hε) (fun n _ ↦ ex3U_le_two_mul_ex3V ε n)

/-- `ex3H` is a positive-half probability density. -/
theorem isPosProbDensity_ex3H : IsPosProbDensity ex3H :=
  (funext ex3H_def : ex3H = _).symm ▸ ex3RawH_eq_block ▸ isPosProbDensity_ex3BlockRaw
    (fun _ hn ↦ ex3V_pos (by omega)) (fun n _ ↦ by linarith [ex3V_nonneg n])

/-- Exact total-integral identity
`∫ t, ex3RawH t = ((∫ t, ex3RawFPlus ε t) + ∫ t, ex3RawG ε t) / 2` when `0 ≤ ε`. -/
theorem integral_ex3RawH_eq {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ t, ex3RawH t = ((∫ t, ex3RawFPlus ε t) + ∫ t, ex3RawG ε t) / 2 := by
  have heq : ex3RawH = fun t ↦ (1 / 2 : ℝ) * (ex3RawFPlus ε t + ex3RawG ε t) := by
    ext t; rw [← ex3RawFPlus_add_ex3RawG_div_two ε t]; ring
  rw [heq, integral_const_mul, integral_add (integrable_ex3RawFPlus hε) (integrable_ex3RawG hε)]
  ring

/-- Value `ex3RawFPlus ε (ex3A n) = ex3V n` for `n ≥ 4`. -/
theorem ex3RawFPlus_ex3A (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ex3RawFPlus ε (ex3A n) = ex3V n := by
  rw [ex3RawFPlus_eq_block, ex3BlockRaw_of_mem_Icc_1 _ hn ⟨le_rfl, (ex3A_lt_ex3A1 hn).le⟩,
    segLerp_left]

/-- Value `ex3RawFPlus ε (ex3A1 n) = ex3W ε n` for `n ≥ 4`. -/
theorem ex3RawFPlus_ex3A1 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ex3RawFPlus ε (ex3A1 n) = ex3W ε n := by
  rw [ex3RawFPlus_eq_block, ex3BlockRaw_of_mem_Icc_1 _ hn ⟨(ex3A_lt_ex3A1 hn).le, le_rfl⟩,
    segLerp_right (ex3A_lt_ex3A1 hn).ne]

/-- Value `ex3RawFPlus ε (ex3A2 n) = ex3V n` for `n ≥ 4`. -/
theorem ex3RawFPlus_ex3A2 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ex3RawFPlus ε (ex3A2 n) = ex3V n := by
  rw [ex3RawFPlus_eq_block, ex3BlockRaw_of_mem_Icc_2 _ hn ⟨(ex3A1_lt_ex3A2 hn).le, le_rfl⟩,
    segLerp_right (ex3A1_lt_ex3A2 hn).ne]

/-- Value `ex3RawG ε (ex3A n) = ex3V n` for `n ≥ 4`. -/
theorem ex3RawG_ex3A (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) : ex3RawG ε (ex3A n) = ex3V n := by
  rw [ex3RawG_eq_block, ex3BlockRaw_of_mem_Icc_1 _ hn ⟨le_rfl, (ex3A_lt_ex3A1 hn).le⟩,
    segLerp_left]

/-- `ex3FPlus ε x` is strictly positive for `x ≥ 0` when `0 ≤ ε`. -/
theorem ex3FPlus_pos {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex3FPlus ε x :=
  ex3FPlus_def ε x ▸ normalizeDensity_pos (integral_ex3RawFPlus_pos hε) (ex3RawFPlus_pos ε hx)

/-- `ex3G ε x` is strictly positive for `x ≥ 0` when `0 ≤ ε`. -/
theorem ex3G_pos {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex3G ε x :=
  ex3G_def ε x ▸ normalizeDensity_pos (integral_ex3RawG_pos hε) (ex3RawG_pos hε hx)

/-- `ex3H x` is strictly positive for `x ≥ 0`. -/
theorem ex3H_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ex3H x :=
  ex3H_def x ▸ normalizeDensity_pos integral_ex3RawH_pos (ex3RawH_pos hx)

end IntegralsAndDensities

end Papers.arxiv_2308_16727
