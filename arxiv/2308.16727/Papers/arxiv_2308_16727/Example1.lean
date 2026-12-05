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
public import Papers.arxiv_2308_16727.PositiveHalfClosure

import PaperLib.Probability.ExtremeValue.Subexponential.LongTailed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Example 1 ($f, g \in \mathcal{L} \cap \mathcal{S}^c$, $f \ast g \in \mathcal{S}$)

Constructs the positive-half probability densities $f_\varepsilon, g_\varepsilon \in \mathcal{L}
\cap \mathcal{S}^c$ ($\varepsilon \in (0, 1)$) from Section 3 (Example 1) of Muneya Matsui and
Toshiro Watanabe, *On convolution closure properties of subexponentiality approaching from
densities* (`arXiv:2308.16727`), whose midpoint mixture $h = \frac{1}{2}(f_\varepsilon +
g_\varepsilon)$ and convolution $f_\varepsilon \ast g_\varepsilon$ belong to $\mathcal{S}$ and
whose tails do not dominate each other.

## Source correspondence

Corresponds to Section 3, Example 1 (, , ,
, lines 684–916) of `main.tex`
(`arXiv:2308.16727`).

## Formalization Notes

In Section 3, Example 1 (`main.tex`, lines 702 and 852,
`arXiv:2308.16727`), the initial constant interval preceding $\mathrm{I}_4 = (e^4, e^5]$ is printed
as $[0, e^{-4}]$; this is a typographical slip for $[0, e^4] = [0, a_4]$, which connects
continuously to $(e^4, e^5]$ at height $e^{-4} / 16$ and gives initial integral $1 / 16$.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Grid Sequences, Sub-Intervals, and Vertex Heights -/

section GridAndHeights

/-- Exponential block endpoint sequence `a_n = exp n`. -/
noncomputable def ex1A (n : ℕ) : ℝ := Real.exp (n : ℝ)
theorem ex1A_def (n : ℕ) : ex1A n = Real.exp (n : ℝ) := by rfl

/-- Block midpoint sequence `a_{n,5} = (exp n + exp (n + 1)) / 2`. -/
noncomputable def ex1Mid (n : ℕ) : ℝ := (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ)) / 2
theorem ex1Mid_def (n : ℕ) :
    ex1Mid n = (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ)) / 2 := by rfl

/-- Transition endpoint sequence `b_n = a_{n,6} = a_{n,5} + exp (sqrt n)`. -/
noncomputable def ex1B (n : ℕ) : ℝ := ex1Mid n + Real.exp (Real.sqrt (n : ℝ))
theorem ex1B_def (n : ℕ) : ex1B n = ex1Mid n + Real.exp (Real.sqrt (n : ℝ)) := by rfl

/-- Sub-interval knot sequence `a_{n,0}, ..., a_{n,6}, a_{n+1}` within `[a_n, a_{n+1}]`. -/
noncomputable def ex1Sub (n i : ℕ) : ℝ :=
  match i with
  | 0 => ex1A n
  | 1 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (3 + Real.exp 1)
  | 2 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (2 + Real.exp 1)
  | 3 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (1 + Real.exp 1)
  | 4 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ))
  | 5 => ex1Mid n
  | 6 => ex1B n
  | _ => ex1A (n + 1)

theorem ex1Sub_def (n i : ℕ) :
    ex1Sub n i = match i with
      | 0 => ex1A n | 1 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (3 + Real.exp 1)
      | 2 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (2 + Real.exp 1)
      | 3 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (1 + Real.exp 1)
      | 4 => ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) | 5 => ex1Mid n
      | 6 => ex1B n | _ => ex1A (n + 1) := by rfl

@[simp] theorem ex1Sub_zero (n : ℕ) : ex1Sub n 0 = ex1A n := by rfl
@[simp] theorem ex1Sub_one (n : ℕ) :
    ex1Sub n 1 = ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (3 + Real.exp 1) := by rfl
@[simp] theorem ex1Sub_two (n : ℕ) :
    ex1Sub n 2 = ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (2 + Real.exp 1) := by rfl
@[simp] theorem ex1Sub_three (n : ℕ) :
    ex1Sub n 3 = ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) * (1 + Real.exp 1) := by rfl
@[simp] theorem ex1Sub_four (n : ℕ) :
    ex1Sub n 4 = ex1Mid n - Real.exp (Real.sqrt (n : ℝ)) := by rfl
@[simp] theorem ex1Sub_five (n : ℕ) : ex1Sub n 5 = ex1Mid n := by rfl
@[simp] theorem ex1Sub_six (n : ℕ) : ex1Sub n 6 = ex1B n := by rfl
@[simp] theorem ex1Sub_seven (n : ℕ) : ex1Sub n 7 = ex1A (n + 1) := by rfl

private lemma exp_nat_succ (n : ℕ) :
    Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (n : ℝ) := by
  rw [← Real.exp_add]; congr 1; push_cast; ring

theorem ex1A_pos (n : ℕ) : 0 < ex1A n := by rw [ex1A_def]; exact Real.exp_pos _

theorem strictMono_ex1A : StrictMono ex1A := fun _ _ h ↦ by
  rw [ex1A_def, ex1A_def]; exact Real.exp_lt_exp.mpr (Nat.cast_lt.mpr h)

theorem tendsto_ex1A_atTop : Tendsto ex1A atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by rw [ex1A_def]; linarith [Real.add_one_le_exp (n : ℝ)])
    tendsto_natCast_atTop_atTop

theorem tendsto_ex1A_gap : Tendsto (fun n ↦ ex1A (n + 1) - ex1A n) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_ex1A_atTop
  rw [ex1A_def, ex1A_def, exp_nat_succ]; nlinarith [Real.exp_one_gt_d9, Real.exp_pos (n : ℝ)]

private lemma six_mul_exp_sqrt_le {n : ℕ} (hn : 4 ≤ n) :
    63 / 10 * Real.exp (Real.sqrt (n : ℝ)) ≤ (Real.exp 1 - 1) / 2 * Real.exp (n : ℝ) := by
  have ht : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hexp : Real.exp 2 * Real.exp (Real.sqrt (n : ℝ)) ≤ Real.exp (n : ℝ) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hexp
    (by linarith [Real.exp_one_gt_d9] : 0 ≤ (Real.exp 1 - 1) / 2)
  have hcoef : 63 / 10 ≤ (Real.exp 1 - 1) / 2 * Real.exp 2 := by nlinarith [Real.exp_one_gt_d9]
  nlinarith [Real.exp_pos (Real.sqrt (n : ℝ))]

private lemma ex1Sub_one_sub_zero_lb {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) * Real.exp (Real.sqrt (n : ℝ)) ≤ ex1Sub n 1 - ex1Sub n 0 := by
  have hmid : ex1Mid n - ex1A n = (Real.exp 1 - 1) / 2 * Real.exp (n : ℝ) := by
    rw [ex1Mid_def, ex1A_def, exp_nat_succ]; ring
  rw [ex1Sub_one, ex1Sub_zero, sub_right_comm, hmid]
  nlinarith [six_mul_exp_sqrt_le hn, Real.exp_pos (Real.sqrt (n : ℝ)), Real.exp_one_lt_d9]

private lemma ex1A_succ_sub_ex1B_lb {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) * ex1A n ≤ ex1A (n + 1) - ex1B n := by
  have hmid : ex1A (n + 1) - ex1Mid n = (Real.exp 1 - 1) / 2 * Real.exp (n : ℝ) := by
    rw [ex1Mid_def, ex1A_def, exp_nat_succ]; ring
  rw [ex1B_def, ex1A_def, ← sub_sub, hmid]
  nlinarith [six_mul_exp_sqrt_le hn, Real.exp_pos (Real.sqrt (n : ℝ)), Real.exp_one_gt_d9]

private lemma exp_sqrt_le_ex1A_succ_sub_ex1B {n : ℕ} (hn : 4 ≤ n) :
    Real.exp (Real.sqrt (n : ℝ)) ≤ ex1A (n + 1) - ex1B n := by
  rw [ex1B_def, ← sub_sub, show ex1A (n + 1) - ex1Mid n = (Real.exp 1 - 1) / 2 * Real.exp (n : ℝ)
    by rw [ex1Mid_def, ex1A_def, exp_nat_succ]; ring]
  linarith [six_mul_exp_sqrt_le hn, Real.exp_pos (Real.sqrt (n : ℝ))]

/-- `ex1B n < ex1A (n + 1)` for every `n ≥ 4`. -/
theorem ex1B_lt_ex1A_succ {n : ℕ} (hn : 4 ≤ n) : ex1B n < ex1A (n + 1) := by
  linarith [ex1A_succ_sub_ex1B_lb hn, ex1A_pos n]

/-- Strict ordering `ex1Sub n i < ex1Sub n (i + 1)` of consecutive sub-knots for `n ≥ 4` and
`i < 7`. -/
theorem ex1Sub_lt_succ {n i : ℕ} (hn : 4 ≤ n) (hi : i < 7) :
    ex1Sub n i < ex1Sub n (i + 1) := by
  have h01 := ex1Sub_one_sub_zero_lb hn; have h67 := ex1B_lt_ex1A_succ hn
  interval_cases i <;>
    simp only [Nat.reduceAdd, ex1Sub_zero, ex1Sub_one, ex1Sub_two, ex1Sub_three, ex1Sub_four,
      ex1Sub_five, ex1Sub_six, ex1Sub_seven, ex1B_def] at h01 h67 ⊢ <;>
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (Real.sqrt (n : ℝ))]

/-- Strict monotonicity of `ex1Sub n` across `0, ..., 7` for `n ≥ 4`. -/
theorem ex1Sub_strictMono {n i j : ℕ} (hn : 4 ≤ n) (hij : i < j) (hj : j ≤ 7) :
    ex1Sub n i < ex1Sub n j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact ex1Sub_lt_succ hn (by omega)
    · exact (ih hlt (by omega)).trans (ex1Sub_lt_succ hn (by omega))

theorem ex1Sub_mono {n i j : ℕ} (hn : 4 ≤ n) (hij : i ≤ j) (hj : j ≤ 7) :
    ex1Sub n i ≤ ex1Sub n j :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (ex1Sub_strictMono hn h hj).le

theorem ex1A_lt_ex1B {n : ℕ} (hn : 4 ≤ n) : ex1A n < ex1B n :=
  ex1Sub_zero n ▸ ex1Sub_six n ▸ ex1Sub_strictMono hn (by omega) (by omega)

/-- Base height sequence `v_n = exp (-n) * (n^2)⁻¹`. -/
noncomputable def ex1V (n : ℕ) : ℝ := Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹
theorem ex1V_def (n : ℕ) : ex1V n = Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by rfl

/-- Dip height sequence `d_n(ε) = exp (-n) * n^{-(3 + ε)}`. -/
noncomputable def ex1D (ε : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ)) * (n : ℝ) ^ (-(3 + ε))
theorem ex1D_def (ε : ℝ) (n : ℕ) : ex1D ε n = Real.exp (-(n : ℝ)) * (n : ℝ) ^ (-(3 + ε)) := by rfl

/-- Peak height sequence `u_n(ε) = 2 * v_n - d_n(ε)`. -/
noncomputable def ex1U (ε : ℝ) (n : ℕ) : ℝ := 2 * ex1V n - ex1D ε n
theorem ex1U_def (ε : ℝ) (n : ℕ) : ex1U ε n = 2 * ex1V n - ex1D ε n := by rfl

/-- Vertex heights of `ex1RawP ε` at `ex1Sub n 0, ..., ex1Sub n 7`. -/
noncomputable def ex1PVert (ε : ℝ) (n i : ℕ) : ℝ :=
  match i with
  | 0 => ex1V n | 1 => ex1V n | 2 => ex1U ε n | 3 => ex1V n
  | 4 => ex1V n | 5 => ex1D ε n | 6 => ex1V n | _ => ex1V (n + 1)
theorem ex1PVert_def (ε : ℝ) (n i : ℕ) : ex1PVert ε n i = match i with
    | 0 => ex1V n | 1 => ex1V n | 2 => ex1U ε n | 3 => ex1V n
    | 4 => ex1V n | 5 => ex1D ε n | 6 => ex1V n | _ => ex1V (n + 1) := by rfl

@[simp] theorem ex1PVert_zero (ε : ℝ) (n : ℕ) : ex1PVert ε n 0 = ex1V n := by rfl
@[simp] theorem ex1PVert_one (ε : ℝ) (n : ℕ) : ex1PVert ε n 1 = ex1V n := by rfl
@[simp] theorem ex1PVert_two (ε : ℝ) (n : ℕ) : ex1PVert ε n 2 = ex1U ε n := by rfl
@[simp] theorem ex1PVert_three (ε : ℝ) (n : ℕ) : ex1PVert ε n 3 = ex1V n := by rfl
@[simp] theorem ex1PVert_four (ε : ℝ) (n : ℕ) : ex1PVert ε n 4 = ex1V n := by rfl
@[simp] theorem ex1PVert_five (ε : ℝ) (n : ℕ) : ex1PVert ε n 5 = ex1D ε n := by rfl
@[simp] theorem ex1PVert_six (ε : ℝ) (n : ℕ) : ex1PVert ε n 6 = ex1V n := by rfl
@[simp] theorem ex1PVert_seven (ε : ℝ) (n : ℕ) : ex1PVert ε n 7 = ex1V (n + 1) := by rfl

theorem ex1V_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ex1V n := by
  rw [ex1V_def]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
theorem ex1V_nonneg (n : ℕ) : 0 ≤ ex1V n := by rw [ex1V_def]; positivity
theorem ex1V_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : ex1V n ≤ ex1V m := by
  rw [ex1V_def, ex1V_def]; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
    (inv_anti₀ (pow_pos hm_pos 2) (pow_le_pow_left₀ hm_pos.le (Nat.cast_le.mpr hmn) 2))
    (by positivity) (Real.exp_pos _).le
theorem ex1D_pos (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < ex1D ε n :=
  ex1D_def ε n ▸ mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
theorem ex1D_anti {ε : ℝ} (hε0 : 0 < ε) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ex1D ε n ≤ ex1D ε m := by
  rw [ex1D_def, ex1D_def]; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hm_pos.le]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
    (inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
      (Real.rpow_le_rpow hm_pos.le (Nat.cast_le.mpr hmn) (by linarith)))
    (inv_nonneg.mpr (Real.rpow_pos_of_pos hn_pos _).le) (Real.exp_pos _).le
theorem ex1D_lt_ex1V {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn : 2 ≤ n) : ex1D ε n < ex1V n := by
  rw [ex1D_def, ex1V_def, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt
    (by exact_mod_cast (by omega : 1 < n)) (by push_cast; linarith)) (Real.exp_pos _)
theorem ex1V_lt_ex1U {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn : 2 ≤ n) : ex1V n < ex1U ε n := by
  rw [ex1U_def]; linarith [ex1D_lt_ex1V hε0 hn]

private lemma ex1PVert_bounds {ε : ℝ} (hε0 : 0 < ε) {n i : ℕ} (hn : 4 ≤ n) (hi : i ≤ 7) :
    ex1D ε (n + 1) ≤ ex1PVert ε n i ∧ ex1PVert ε n i ≤ ex1U ε n := by
  have hd : ex1D ε (n + 1) ≤ ex1D ε n := ex1D_anti hε0 (by omega) (Nat.le_succ n)
  have hdv : ex1D ε n < ex1V n := ex1D_lt_ex1V hε0 (by omega)
  have hdv' : ex1D ε (n + 1) < ex1V (n + 1) := ex1D_lt_ex1V hε0 (by omega)
  have hvu : ex1V n < ex1U ε n := ex1V_lt_ex1U hε0 (by omega)
  have hva : ex1V (n + 1) ≤ ex1V n := ex1V_anti (by omega) (Nat.le_succ n)
  interval_cases i <;> simp only [ex1PVert_zero, ex1PVert_one, ex1PVert_two, ex1PVert_three,
    ex1PVert_four, ex1PVert_five, ex1PVert_six, ex1PVert_seven] <;>
    exact ⟨by linarith, by linarith⟩

end GridAndHeights

/-! ### 2. Raw Piecewise-Linear Functions and Pointwise Identities -/

section RawDefinitions

/-- Unnormalized midpoint function `ex1RawH` on `[0, ∞)`. -/
noncomputable def ex1RawH (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex1A 4 then ex1V 4
  else let n := Nat.floor (Real.log x)
    if x ≤ ex1B n then ex1V n else segLerp (ex1B n) (ex1A (n + 1)) (ex1V n) (ex1V (n + 1)) x
theorem ex1RawH_def (x : ℝ) :
    ex1RawH x = if x < 0 then 0 else if x ≤ ex1A 4 then ex1V 4 else let n := Nat.floor (Real.log x)
      if x ≤ ex1B n then ex1V n else segLerp (ex1B n) (ex1A (n + 1)) (ex1V n) (ex1V (n + 1)) x :=
  by rfl

/-- Piecewise-linear block profile `p` on `[a_n, a_{n+1}]`. -/
noncomputable def ex1BlockP (ε : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ ex1Sub n 1 then segLerp (ex1Sub n 0) (ex1Sub n 1) (ex1PVert ε n 0) (ex1PVert ε n 1) x
  else if x ≤ ex1Sub n 2 then segLerp (ex1Sub n 1) (ex1Sub n 2) (ex1PVert ε n 1) (ex1PVert ε n 2) x
  else if x ≤ ex1Sub n 3 then segLerp (ex1Sub n 2) (ex1Sub n 3) (ex1PVert ε n 2) (ex1PVert ε n 3) x
  else if x ≤ ex1Sub n 4 then segLerp (ex1Sub n 3) (ex1Sub n 4) (ex1PVert ε n 3) (ex1PVert ε n 4) x
  else if x ≤ ex1Sub n 5 then segLerp (ex1Sub n 4) (ex1Sub n 5) (ex1PVert ε n 4) (ex1PVert ε n 5) x
  else if x ≤ ex1Sub n 6 then segLerp (ex1Sub n 5) (ex1Sub n 6) (ex1PVert ε n 5) (ex1PVert ε n 6) x
  else segLerp (ex1Sub n 6) (ex1Sub n 7) (ex1PVert ε n 6) (ex1PVert ε n 7) x
theorem ex1BlockP_def (ε : ℝ) (n : ℕ) (x : ℝ) : ex1BlockP ε n x =
  if x ≤ ex1Sub n 1 then segLerp (ex1Sub n 0) (ex1Sub n 1) (ex1PVert ε n 0) (ex1PVert ε n 1) x
  else if x ≤ ex1Sub n 2 then segLerp (ex1Sub n 1) (ex1Sub n 2) (ex1PVert ε n 1) (ex1PVert ε n 2) x
  else if x ≤ ex1Sub n 3 then segLerp (ex1Sub n 2) (ex1Sub n 3) (ex1PVert ε n 2) (ex1PVert ε n 3) x
  else if x ≤ ex1Sub n 4 then segLerp (ex1Sub n 3) (ex1Sub n 4) (ex1PVert ε n 3) (ex1PVert ε n 4) x
  else if x ≤ ex1Sub n 5 then segLerp (ex1Sub n 4) (ex1Sub n 5) (ex1PVert ε n 4) (ex1PVert ε n 5) x
  else if x ≤ ex1Sub n 6 then segLerp (ex1Sub n 5) (ex1Sub n 6) (ex1PVert ε n 5) (ex1PVert ε n 6) x
  else segLerp (ex1Sub n 6) (ex1Sub n 7) (ex1PVert ε n 6) (ex1PVert ε n 7) x := by rfl

/-- Unnormalized mountain-then-valley function `p_ε` across all blocks `n ≥ 4`. -/
noncomputable def ex1RawP (ε : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex1A 4 then ex1V 4 else ex1BlockP ε (Nat.floor (Real.log x)) x
theorem ex1RawP_def (ε : ℝ) (x : ℝ) : ex1RawP ε x = if x < 0 then 0 else
    if x ≤ ex1A 4 then ex1V 4 else ex1BlockP ε (Nat.floor (Real.log x)) x := by rfl

/-- Unnormalized reflected valley-then-mountain function `q_ε = 2 h - p_ε`. -/
noncomputable def ex1RawQ (ε : ℝ) (x : ℝ) : ℝ := 2 * ex1RawH x - ex1RawP ε x
theorem ex1RawQ_def (ε : ℝ) (x : ℝ) : ex1RawQ ε x = 2 * ex1RawH x - ex1RawP ε x := by rfl

private noncomputable def ex1Alt (p : ℕ → Prop) [DecidablePred p] (ε x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex1A 4 then ex1V 4
  else if p (Nat.floor (Real.log x)) then ex1RawP ε x else ex1RawQ ε x

/-- Unnormalized alternating function `f_ε` using `p_ε` on even blocks and `q_ε` on odd blocks. -/
noncomputable def ex1RawF (ε : ℝ) (x : ℝ) : ℝ := ex1Alt (fun n ↦ n % 2 = 0) ε x
theorem ex1RawF_def (ε : ℝ) (x : ℝ) : ex1RawF ε x = if x < 0 then 0 else if x ≤ ex1A 4 then ex1V 4
    else if Nat.floor (Real.log x) % 2 = 0 then ex1RawP ε x else ex1RawQ ε x := by rfl

/-- Unnormalized alternating function `g_ε` using `q_ε` on even blocks and `p_ε` on odd blocks. -/
noncomputable def ex1RawG (ε : ℝ) (x : ℝ) : ℝ := ex1Alt (fun n ↦ n % 2 ≠ 0) ε x
theorem ex1RawG_def (ε : ℝ) (x : ℝ) : ex1RawG ε x = if x < 0 then 0 else if x ≤ ex1A 4 then ex1V 4
    else if Nat.floor (Real.log x) % 2 ≠ 0 then ex1RawP ε x else ex1RawQ ε x := by rfl

/-- Normalized midpoint density `ex1H := normalizeDensity ex1RawH`. -/
noncomputable def ex1H (x : ℝ) : ℝ := normalizeDensity ex1RawH x
theorem ex1H_def (x : ℝ) : ex1H x = normalizeDensity ex1RawH x := by rfl

/-- Normalized first oscillating density `ex1F ε := normalizeDensity (ex1RawF ε)`. -/
noncomputable def ex1F (ε : ℝ) (x : ℝ) : ℝ := normalizeDensity (ex1RawF ε) x
theorem ex1F_def (ε : ℝ) (x : ℝ) : ex1F ε x = normalizeDensity (ex1RawF ε) x := by rfl

/-- Normalized second oscillating density `ex1G ε := normalizeDensity (ex1RawG ε)`. -/
noncomputable def ex1G (ε : ℝ) (x : ℝ) : ℝ := normalizeDensity (ex1RawG ε) x
theorem ex1G_def (ε : ℝ) (x : ℝ) : ex1G ε x = normalizeDensity (ex1RawG ε) x := by rfl

private lemma floor_log_eq_of_mem_Ico {n : ℕ} {x : ℝ} (hx : x ∈ Ico (ex1A n) (ex1A (n + 1))) :
    Nat.floor (Real.log x) = n := by
  have hx_pos : 0 < x := (ex1A_pos n).trans_le hx.1
  have hge : (n : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr (ex1A_def n ▸ hx.1)
  have hlt : Real.log x < (n : ℝ) + 1 := by
    rw [Real.log_lt_iff_lt_exp hx_pos]; have h2 := hx.2; rw [ex1A_def] at h2; push_cast at h2
    exact h2
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hge)).mpr ⟨hge, hlt⟩

theorem ex1RawH_of_neg {x : ℝ} (hx : x < 0) : ex1RawH x = 0 := by rw [ex1RawH_def, ite_eq_left hx]
theorem ex1RawH_of_mem_Icc_init {x : ℝ} (hx : x ∈ Icc 0 (ex1A 4)) : ex1RawH x = ex1V 4 := by
  rw [ex1RawH_def, ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
theorem ex1RawH_of_mem_Icc_AB {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Icc (ex1A n) (ex1B n)) :
    ex1RawH x = ex1V n := by
  rw [ex1RawH_def, ite_eq_right (not_lt.mpr ((ex1A_pos n).trans_le hx.1).le)]
  by_cases hle : x ≤ ex1A 4
  · rw [ite_eq_left hle,
      strictMono_ex1A.injective (le_antisymm (hx.1.trans hle) (strictMono_ex1A.monotone hn))]
  · rw [ite_eq_right hle]; dsimp only
    rw [floor_log_eq_of_mem_Ico ⟨hx.1, hx.2.trans_lt (ex1B_lt_ex1A_succ hn)⟩, ite_eq_left hx.2]
theorem ex1RawH_ex1A {n : ℕ} (hn : 4 ≤ n) : ex1RawH (ex1A n) = ex1V n :=
  ex1RawH_of_mem_Icc_AB hn ⟨le_rfl, (ex1A_lt_ex1B hn).le⟩
theorem ex1RawH_of_mem_Icc_BA {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex1B n) (ex1A (n + 1))) :
    ex1RawH x = segLerp (ex1B n) (ex1A (n + 1)) (ex1V n) (ex1V (n + 1)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hbx
  · rw [ex1RawH_of_mem_Icc_AB hn ⟨(ex1A_lt_ex1B hn).le, le_rfl⟩, segLerp_left]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxa
    · rw [ex1RawH_ex1A (by omega : 4 ≤ n + 1), segLerp_right (ex1B_lt_ex1A_succ hn).ne]
    · have ha4_lt : ex1A 4 < x :=
        (strictMono_ex1A.monotone hn).trans_lt ((ex1A_lt_ex1B hn).trans hbx)
      rw [ex1RawH_def, ite_eq_right (not_lt.mpr ((ex1A_pos 4).trans ha4_lt).le),
        ite_eq_right (not_le.mpr ha4_lt)]; dsimp only
      rw [floor_log_eq_of_mem_Ico ⟨(ex1A_lt_ex1B hn).le.trans hbx.le, hxa⟩,
        ite_eq_right (not_le.mpr hbx)]

private lemma ex1RawH_bounds_on_block {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) :
    ex1V (n + 1) ≤ ex1RawH x ∧ ex1RawH x ≤ ex1V n := by
  rcases le_total x (ex1B n) with hle | hge
  · rw [ex1RawH_of_mem_Icc_AB hn ⟨hx.1, hle⟩]
    exact ⟨ex1V_anti (by omega : 1 ≤ n) (Nat.le_succ n), le_rfl⟩
  · rw [ex1RawH_of_mem_Icc_BA hn ⟨hge, hx.2⟩]
    have hanti := ex1V_anti (by omega : 1 ≤ n) (Nat.le_succ n)
    exact ⟨(min_eq_right hanti).symm.trans_le (segLerp_ge_min (ex1B_lt_ex1A_succ hn) ⟨hge, hx.2⟩),
      (segLerp_le_max (ex1B_lt_ex1A_succ hn) ⟨hge, hx.2⟩).trans_eq (max_eq_left hanti)⟩

theorem ex1RawH_pos {x : ℝ} (hx : 0 ≤ x) : 0 < ex1RawH x := by
  by_cases hle : x ≤ ex1A 4
  · rw [ex1RawH_of_mem_Icc_init ⟨hx, hle⟩]; exact ex1V_pos (by omega)
  · obtain ⟨n, hn, hxn⟩ := exists_block_mem_Ioc strictMono_ex1A tendsto_ex1A_atTop 4 (not_le.mp hle)
    exact (ex1V_pos (by omega)).trans_le (ex1RawH_bounds_on_block hn (Ioc_subset_Icc_self hxn)).1

theorem ex1RawH_nonneg (x : ℝ) : 0 ≤ ex1RawH x :=
  if hx : x < 0 then (ex1RawH_of_neg hx).ge else (ex1RawH_pos (not_lt.mp hx)).le

private lemma ex1BlockP_ex1Sub (ε : ℝ) {n i : ℕ} (hn : 4 ≤ n) (hi : i ≤ 7) :
    ex1BlockP ε n (ex1Sub n i) = ex1PVert ε n i := by
  have hlt : ∀ a : ℕ, a < i → ¬ ex1Sub n i ≤ ex1Sub n a := fun a ha ↦
    not_le.mpr (ex1Sub_strictMono hn ha (by omega))
  rw [ex1BlockP_def]; interval_cases i <;>
    (repeat rw [ite_eq_right (hlt _ (by omega))]) <;>
    first
    | rw [ite_eq_left le_rfl, segLerp_right (ex1Sub_lt_succ hn (by omega)).ne]
    | rw [ite_eq_left (ex1Sub_lt_succ hn (by omega)).le, segLerp_left]
    | rw [segLerp_right (ex1Sub_lt_succ hn (by omega)).ne]

private lemma ex1BlockP_of_mem_Icc_sub (ε : ℝ) {n i : ℕ} (hn : 4 ≤ n) (hi : i < 7) {x : ℝ}
    (hx : x ∈ Icc (ex1Sub n i) (ex1Sub n (i + 1))) :
    ex1BlockP ε n x =
      segLerp (ex1Sub n i) (ex1Sub n (i + 1)) (ex1PVert ε n i) (ex1PVert ε n (i + 1)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · exact (ex1BlockP_ex1Sub ε hn hi.le).trans (segLerp_left _ _ _ _).symm
  · have hle : ∀ a : ℕ, a ≤ i → ¬ x ≤ ex1Sub n a := fun a ha ↦
      not_le.mpr ((ex1Sub_mono hn ha (by omega)).trans_lt hgt)
    rw [ex1BlockP_def]; interval_cases i <;> simp only [Nat.reduceAdd] at hx ⊢ <;>
      (repeat rw [ite_eq_right (hle _ (by omega))]) <;>
      rw [ite_eq_left hx.2]

private lemma ex1RawP_eq_ex1Alt (ε : ℝ) : ex1RawP ε = ex1Alt (fun _ ↦ True) ε := by
  ext x; dsimp only [ex1RawP, ex1Alt]; split_ifs <;> rfl

private lemma ex1Alt_of_neg (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {x : ℝ} (hx : x < 0) :
    ex1Alt p ε x = 0 := by dsimp only [ex1Alt]; rw [ite_eq_left hx]

private lemma ex1Alt_of_mem_Icc_init (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 (ex1A 4)) : ex1Alt p ε x = ex1V 4 := by
  dsimp only [ex1Alt]; rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

private lemma ex1Alt_ex1A (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ex1Alt p ε (ex1A n) = ex1V n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact ex1Alt_of_mem_Icc_init p ε ⟨(ex1A_pos 4).le, le_rfl⟩
  · have hpv : ex1RawP ε (ex1A n) = ex1V n := by
      rw [ex1RawP_def, ite_eq_right (not_lt.mpr (ex1A_pos n).le),
        ite_eq_right (not_le.mpr (strictMono_ex1A hlt)),
        floor_log_eq_of_mem_Ico ⟨le_rfl, strictMono_ex1A (Nat.lt_succ_self n)⟩,
        ← ex1Sub_zero n, ex1BlockP_ex1Sub ε hn (by omega), ex1PVert_zero]
    dsimp only [ex1Alt]
    rw [ite_eq_right (not_lt.mpr (ex1A_pos n).le), ite_eq_right (not_le.mpr (strictMono_ex1A hlt)),
      floor_log_eq_of_mem_Ico ⟨le_rfl, strictMono_ex1A (Nat.lt_succ_self n)⟩]
    split_ifs
    · exact hpv
    · rw [ex1RawQ_def, ex1RawH_ex1A hn, hpv]; ring

theorem ex1RawP_ex1A (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) : ex1RawP ε (ex1A n) = ex1V n :=
  ex1RawP_eq_ex1Alt ε ▸ ex1Alt_ex1A _ ε hn
theorem ex1RawP_eq_ex1BlockP (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) : ex1RawP ε x = ex1BlockP ε n x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ex1RawP_ex1A ε hn, ← ex1Sub_zero n, ex1BlockP_ex1Sub ε hn (by omega), ex1PVert_zero]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [ex1RawP_ex1A ε (by omega : 4 ≤ n + 1), ← ex1Sub_seven n,
        ex1BlockP_ex1Sub ε hn (by omega), ex1PVert_seven]
    · have ha4_lt : ex1A 4 < x := (strictMono_ex1A.monotone hn).trans_lt hgt
      rw [ex1RawP_def, ite_eq_right (not_lt.mpr ((ex1A_pos 4).trans ha4_lt).le),
        ite_eq_right (not_le.mpr ha4_lt), floor_log_eq_of_mem_Ico ⟨hgt.le, hlt⟩]
theorem ex1RawP_of_mem_Icc_sub (ε : ℝ) {n i : ℕ} (hn : 4 ≤ n) (hi : i < 7) {x : ℝ}
    (hx : x ∈ Icc (ex1Sub n i) (ex1Sub n (i + 1))) :
    ex1RawP ε x =
      segLerp (ex1Sub n i) (ex1Sub n (i + 1)) (ex1PVert ε n i) (ex1PVert ε n (i + 1)) x :=
  (ex1RawP_eq_ex1BlockP ε hn ⟨ex1Sub_zero n ▸ (ex1Sub_mono hn (Nat.zero_le i) (by omega)).trans
    hx.1, hx.2.trans (ex1Sub_seven n ▸ ex1Sub_mono hn (by omega) le_rfl)⟩).trans
    (ex1BlockP_of_mem_Icc_sub ε hn hi hx)
theorem ex1RawP_ex1Sub (ε : ℝ) {n i : ℕ} (hn : 4 ≤ n) (hi : i ≤ 7) :
    ex1RawP ε (ex1Sub n i) = ex1PVert ε n i :=
  (ex1RawP_eq_ex1BlockP ε hn ⟨ex1Sub_zero n ▸ ex1Sub_mono hn (Nat.zero_le i) hi,
    ex1Sub_seven n ▸ ex1Sub_mono hn hi le_rfl⟩).trans (ex1BlockP_ex1Sub ε hn hi)

private lemma ex1RawP_eq_ex1RawH_of_mem_Icc_BA (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex1B n) (ex1A (n + 1))) : ex1RawP ε x = ex1RawH x := by
  rw [ex1RawP_of_mem_Icc_sub ε hn (by omega : 6 < 7) hx, ex1RawH_of_mem_Icc_BA hn hx,
    ex1Sub_six, ex1Sub_seven, ex1PVert_six, ex1PVert_seven]
private lemma ex1Alt_eq_ite (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) :
    ex1Alt p ε x = if p n then ex1RawP ε x else ex1RawQ ε x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · by_cases hp : p n <;>
      simp [hp, ex1Alt_ex1A p ε hn, ex1RawP_ex1A ε hn, ex1RawQ_def, ex1RawH_ex1A hn]
    ring
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · by_cases hp : p n <;> simp [hp, ex1Alt_ex1A p ε (by omega : 4 ≤ n + 1),
        ex1RawP_ex1A ε (by omega : 4 ≤ n + 1), ex1RawQ_def,
        ex1RawH_ex1A (by omega : 4 ≤ n + 1)]
      ring
    · have ha4_lt : ex1A 4 < x := (strictMono_ex1A.monotone hn).trans_lt hgt
      dsimp only [ex1Alt]; rw [ite_eq_right (not_lt.mpr ((ex1A_pos 4).trans ha4_lt).le),
        ite_eq_right (not_le.mpr ha4_lt), floor_log_eq_of_mem_Ico ⟨hgt.le, hlt⟩]
private lemma ex1Alt_eq_ex1RawP (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {n : ℕ} (hn : 4 ≤ n)
    (hp : p n) {x : ℝ} (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) : ex1Alt p ε x = ex1RawP ε x :=
  (ex1Alt_eq_ite p ε hn hx).trans (ite_eq_left hp)
private lemma ex1Alt_eq_ex1RawQ (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {n : ℕ} (hn : 4 ≤ n)
    (hp : ¬ p n) {x : ℝ} (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) : ex1Alt p ε x = ex1RawQ ε x :=
  (ex1Alt_eq_ite p ε hn hx).trans (ite_eq_right hp)

theorem ex1RawF_ex1A (ε) {n : ℕ} (hn : 4 ≤ n) : ex1RawF ε (ex1A n) = ex1V n := ex1Alt_ex1A _ ε hn
theorem ex1RawG_ex1A (ε) {n : ℕ} (hn : 4 ≤ n) : ex1RawG ε (ex1A n) = ex1V n := ex1Alt_ex1A _ ε hn

/-- On `[a_n, a_{n+1}]` with `n ≥ 4` even, `ex1RawF ε` agrees with `ex1RawP ε`. -/
theorem ex1RawF_eq_ex1RawP_of_even (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) : ex1RawF ε x = ex1RawP ε x :=
  ex1Alt_eq_ex1RawP _ ε hn (Nat.even_iff.mp heven) hx

/-- On `[a_n, a_{n+1}]` with `n ≥ 4` odd, `ex1RawF ε` agrees with `ex1RawQ ε`. -/
theorem ex1RawF_eq_ex1RawQ_of_odd (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) : ex1RawF ε x = ex1RawQ ε x :=
  ex1Alt_eq_ex1RawQ _ ε hn (by have := Nat.odd_iff.mp hodd; omega) hx

/-- On `[a_n, a_{n+1}]` with `n ≥ 4` even, `ex1RawG ε` agrees with `ex1RawQ ε`. -/
theorem ex1RawG_eq_ex1RawQ_of_even (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) : ex1RawG ε x = ex1RawQ ε x :=
  ex1Alt_eq_ex1RawQ _ ε hn (by have := Nat.even_iff.mp heven; omega) hx

/-- On `[a_n, a_{n+1}]` with `n ≥ 4` odd, `ex1RawG ε` agrees with `ex1RawP ε`. -/
theorem ex1RawG_eq_ex1RawP_of_odd (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) : ex1RawG ε x = ex1RawP ε x :=
  ex1Alt_eq_ex1RawP _ ε hn (by have := Nat.odd_iff.mp hodd; omega) hx

/-- Exact pointwise midpoint identity `(ex1RawF ε x + ex1RawG ε x) / 2 = ex1RawH x`. -/
theorem ex1RawF_add_ex1RawG_div_two (ε : ℝ) (x : ℝ) :
    (ex1RawF ε x + ex1RawG ε x) / 2 = ex1RawH x := by
  by_cases hx : x < 0
  · rw [ex1RawF_def, ex1RawG_def, ite_eq_left hx, ite_eq_left hx, ex1RawH_of_neg hx]; ring
  · by_cases hle : x ≤ ex1A 4
    · rw [ex1RawF_def, ex1RawG_def, ite_eq_right hx, ite_eq_right hx, ite_eq_left hle,
        ite_eq_left hle, ex1RawH_of_mem_Icc_init ⟨not_lt.mp hx, hle⟩]; ring
    · rw [ex1RawF_def, ex1RawG_def, ite_eq_right hx, ite_eq_right hx, ite_eq_right hle,
        ite_eq_right hle]
      by_cases hp : Nat.floor (Real.log x) % 2 = 0 <;> simp [hp, ex1RawQ_def]

private lemma mem_sub_interval_of_mem_block {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) :
    ∃ i < 7, x ∈ Icc (ex1Sub n i) (ex1Sub n (i + 1)) := by
  by_cases h1 : x ≤ ex1Sub n 1; · exact ⟨0, by omega, hx.1, h1⟩
  by_cases h2 : x ≤ ex1Sub n 2; · exact ⟨1, by omega, le_of_not_ge h1, h2⟩
  by_cases h3 : x ≤ ex1Sub n 3; · exact ⟨2, by omega, le_of_not_ge h2, h3⟩
  by_cases h4 : x ≤ ex1Sub n 4; · exact ⟨3, by omega, le_of_not_ge h3, h4⟩
  by_cases h5 : x ≤ ex1Sub n 5; · exact ⟨4, by omega, le_of_not_ge h4, h5⟩
  by_cases h6 : x ≤ ex1Sub n 6; · exact ⟨5, by omega, le_of_not_ge h5, h6⟩
  exact ⟨6, by omega, le_of_not_ge h6, hx.2⟩
private lemma ex1RawP_bounds_on_block {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) :
    ex1D ε (n + 1) ≤ ex1RawP ε x ∧ ex1RawP ε x ≤ ex1U ε n := by
  obtain ⟨i, hi7, hxi⟩ := mem_sub_interval_of_mem_block hx
  rw [ex1RawP_of_mem_Icc_sub ε hn hi7 hxi]
  have hvi := ex1PVert_bounds hε0 hn (by omega : i ≤ 7)
  have hvj := ex1PVert_bounds hε0 hn (by omega : i + 1 ≤ 7)
  exact ⟨(le_min hvi.1 hvj.1).trans (segLerp_ge_min (ex1Sub_lt_succ hn hi7) hxi),
    (segLerp_le_max (ex1Sub_lt_succ hn hi7) hxi).trans (max_le hvi.2 hvj.2)⟩
private lemma ex1Alt_ge_ex1D_succ (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε0 : 0 < ε)
    {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x ∈ Icc (ex1A n) (ex1A (n + 1))) :
    ex1D ε (n + 1) ≤ ex1Alt p ε x := by
  by_cases hp : p n
  · exact ex1Alt_eq_ex1RawP p ε hn hp hx ▸ (ex1RawP_bounds_on_block hε0 hn hx).1
  · rw [ex1Alt_eq_ex1RawQ p ε hn hp hx, ex1RawQ_def]
    rcases le_total x (ex1B n) with hxb | hbx
    · rw [ex1RawH_of_mem_Icc_AB hn ⟨hx.1, hxb⟩]
      have hp_ub := ex1U_def ε n ▸ (ex1RawP_bounds_on_block hε0 hn hx).2
      linarith [ex1D_anti hε0 (by omega : 1 ≤ n) (Nat.le_succ n)]
    · rw [ex1RawP_eq_ex1RawH_of_mem_Icc_BA ε hn ⟨hbx, hx.2⟩,
        show 2 * ex1RawH x - ex1RawH x = ex1RawH x by ring]
      exact (ex1D_lt_ex1V hε0 (by omega)).le.trans (ex1RawH_bounds_on_block hn hx).1
private lemma ex1Alt_pos (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε0 : 0 < ε) {x : ℝ}
    (hx : 0 ≤ x) : 0 < ex1Alt p ε x := by
  by_cases hle : x ≤ ex1A 4
  · rw [ex1Alt_of_mem_Icc_init p ε ⟨hx, hle⟩]; exact ex1V_pos (by omega)
  · obtain ⟨n, hn, hxn⟩ := exists_block_mem_Ioc strictMono_ex1A tendsto_ex1A_atTop 4 (not_le.mp hle)
    exact (ex1D_pos ε (by omega)).trans_le (ex1Alt_ge_ex1D_succ p hε0 hn (Ioc_subset_Icc_self hxn))
private lemma ex1Alt_nonneg (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε0 : 0 < ε) (x : ℝ) :
    0 ≤ ex1Alt p ε x :=
  if hx : x < 0 then (ex1Alt_of_neg p ε hx).ge else (ex1Alt_pos p hε0 (not_lt.mp hx)).le

theorem ex1RawP_pos {ε} (hε0 : 0 < ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex1RawP ε x :=
  ex1RawP_eq_ex1Alt ε ▸ ex1Alt_pos _ hε0 hx
theorem ex1RawP_nonneg {ε} (hε0 : 0 < ε) (x : ℝ) : 0 ≤ ex1RawP ε x :=
  ex1RawP_eq_ex1Alt ε ▸ ex1Alt_nonneg _ hε0 x
theorem ex1RawF_pos {ε} (hε0 : 0 < ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex1RawF ε x := ex1Alt_pos _ hε0 hx
theorem ex1RawG_pos {ε} (hε0 : 0 < ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex1RawG ε x := ex1Alt_pos _ hε0 hx
theorem ex1RawF_nonneg {ε} (hε0 : 0 < ε) (x : ℝ) : 0 ≤ ex1RawF ε x := ex1Alt_nonneg _ hε0 x
theorem ex1RawG_nonneg {ε} (hε0 : 0 < ε) (x : ℝ) : 0 ≤ ex1RawG ε x := ex1Alt_nonneg _ hε0 x

end RawDefinitions

/-! ### 3. Block Lipschitz Bounds and Measurability -/

section LipschitzAndMeasurability

private lemma abs_sub_le_of_nat_chain {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (pts : ℕ → ℝ) :
    ∀ k : ℕ, (∀ i < k, pts i ≤ pts (i + 1)) →
      (∀ i < k, ∀ u ∈ Icc (pts i) (pts (i + 1)),
        ∀ v ∈ Icc (pts i) (pts (i + 1)), |f u - f v| ≤ L * |u - v|) →
      pts 0 ≤ pts k ∧
        ∀ u ∈ Icc (pts 0) (pts k), ∀ v ∈ Icc (pts 0) (pts k), |f u - f v| ≤ L * |u - v|
  | 0, _, _ => ⟨le_rfl, fun _ hu _ hv ↦ by simp [le_antisymm hu.2 hu.1, le_antisymm hv.2 hv.1]⟩
  | k + 1, hmono, hseg =>
    have ih := abs_sub_le_of_nat_chain hL pts k (fun i hi ↦ hmono i (by omega))
      (fun i hi ↦ hseg i (by omega))
    ⟨ih.1.trans (hmono k (Nat.lt_succ_self k)),
      abs_sub_le_of_Icc_union ih.1 (hmono k (Nat.lt_succ_self k)) ih.2
        (hseg k (Nat.lt_succ_self k))⟩

private lemma lipschitz_window_of_blocks {f : ℝ → ℝ} {L : ℕ → ℝ} {n : ℕ} (hn : 5 ≤ n)
    (hanti : ∀ m k, 4 ≤ m → m ≤ k → L k ≤ L m)
    (hblk : ∀ m ≥ 4, ∀ u ∈ Icc (ex1A m) (ex1A (m + 1)),
      ∀ v ∈ Icc (ex1A m) (ex1A (m + 1)), |f u - f v| ≤ L m * |u - v|) :
    ∀ u ∈ Icc (ex1A (n - 1)) (ex1A (n + 2)), ∀ v ∈ Icc (ex1A (n - 1)) (ex1A (n + 2)),
      |f u - f v| ≤ L (n - 1) * |u - v| :=
  abs_sub_le_of_Icc_union (strictMono_ex1A.monotone (by omega : n - 1 ≤ n + 1))
    (strictMono_ex1A.monotone (by omega : n + 1 ≤ n + 2))
    (abs_sub_le_of_Icc_union (strictMono_ex1A.monotone (by omega : n - 1 ≤ n))
      (strictMono_ex1A.monotone (by omega : n ≤ n + 1))
      (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hblk (n - 1) (by omega))
      fun u hu v hv ↦ (hblk n (by omega) u hu v hv).trans
        (mul_le_mul_of_nonneg_right (hanti (n - 1) n (by omega) (by omega)) (abs_nonneg _)))
    fun u hu v hv ↦ (hblk (n + 1) (by omega) u hu v hv).trans
      (mul_le_mul_of_nonneg_right (hanti (n - 1) (n + 1) (by omega) (by omega)) (abs_nonneg _))

private noncomputable def ex1LipH (n : ℕ) : ℝ := 2 * Real.exp (-2 * (n : ℝ)) * ((n : ℝ) ^ 2)⁻¹
private lemma ex1LipH_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : ex1LipH n ≤ ex1LipH m := by
  dsimp only [ex1LipH]; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have := (Nat.cast_le (α := ℝ)).mpr hmn; linarith)) (by norm_num))
    (inv_anti₀ (pow_pos hm_pos 2) (pow_le_pow_left₀ hm_pos.le (Nat.cast_le.mpr hmn) 2))
    (by positivity) (by positivity)
private lemma ex1RawH_lipschitz_block {n : ℕ} (hn : 4 ≤ n) :
    ∀ u ∈ Icc (ex1A n) (ex1A (n + 1)), ∀ v ∈ Icc (ex1A n) (ex1A (n + 1)),
      |ex1RawH u - ex1RawH v| ≤ ex1LipH n * |u - v| :=
  abs_sub_le_of_Icc_union (ex1A_lt_ex1B hn).le (ex1B_lt_ex1A_succ hn).le
    (fun u hu v hv ↦ by
      rw [ex1RawH_of_mem_Icc_AB hn hu, ex1RawH_of_mem_Icc_AB hn hv, sub_self, abs_zero]
      exact mul_nonneg (by dsimp only [ex1LipH]; positivity) (abs_nonneg _))
    fun u hu v hv ↦ by
      rw [ex1RawH_of_mem_Icc_BA hn hu, ex1RawH_of_mem_Icc_BA hn hv]
      refine (abs_segLerp_sub_le _ _ _ _ u v).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have hgap_pos : 0 < ex1A (n + 1) - ex1B n := sub_pos.mpr (ex1B_lt_ex1A_succ hn)
      rw [abs_div, abs_of_pos hgap_pos,
        abs_of_nonpos (sub_nonpos.mpr (ex1V_anti (by omega) (Nat.le_succ n))), neg_sub]
      refine ((div_le_div_of_nonneg_right (by linarith [ex1V_nonneg (n + 1)]) hgap_pos.le).trans
        (div_le_div_of_nonneg_left (ex1V_nonneg n) (mul_pos (by norm_num) (ex1A_pos n))
          (ex1A_succ_sub_ex1B_lb hn))).trans_eq ?_
      dsimp only [ex1LipH]; rw [ex1V_def, ex1A_def, div_eq_mul_inv, mul_inv, ← Real.exp_neg]
      linear_combination (2 * ((n : ℝ) ^ 2)⁻¹) *
        (by rw [← Real.exp_add]; congr 1; ring :
          Real.exp (-(n : ℝ)) * Real.exp (-(n : ℝ)) = Real.exp (-2 * (n : ℝ)))

private noncomputable def ex1LipFG (n : ℕ) : ℝ := ex1V n * Real.exp (-Real.sqrt (n : ℝ))
private lemma ex1LipFG_nonneg (n : ℕ) : 0 ≤ ex1LipFG n :=
  mul_nonneg (ex1V_nonneg n) (Real.exp_pos _).le
private lemma ex1LipFG_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : ex1LipFG n ≤ ex1LipFG m :=
  mul_le_mul (ex1V_anti hm hmn)
    (Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn))))
    (Real.exp_pos _).le (ex1V_nonneg m)
private lemma ex1LipH_le_ex1LipFG {n : ℕ} (hn : 4 ≤ n) : ex1LipH n ≤ ex1LipFG n := by
  dsimp only [ex1LipH, ex1LipFG]; rw [ex1V_def]
  have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hmul : 2 * Real.exp (-2 * (n : ℝ)) ≤ Real.exp (-(n : ℝ)) * Real.exp (-Real.sqrt (n : ℝ)) :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((n : ℝ) - Real.sqrt (n : ℝ))] :
        (2 : ℝ) ≤ Real.exp ((n : ℝ) - Real.sqrt (n : ℝ))) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  nlinarith [mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)]
private lemma exp_sqrt_le_ex1Sub_succ_sub {n i : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    Real.exp (Real.sqrt (n : ℝ)) ≤ ex1Sub n (i + 1) - ex1Sub n i := by
  interval_cases i <;> simp only [Nat.reduceAdd, ex1Sub_one, ex1Sub_two, ex1Sub_three, ex1Sub_four,
    ex1Sub_five, ex1Sub_six, ex1B_def] <;>
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos (Real.sqrt (n : ℝ))]
private lemma abs_ex1PVert_succ_sub_le {ε : ℝ} (hε0 : 0 < ε) {n i : ℕ} (hn : 4 ≤ n)
    (hi1 : 1 ≤ i) (hi5 : i ≤ 5) : |ex1PVert ε n (i + 1) - ex1PVert ε n i| ≤ ex1V n := by
  have hd_pos := ex1D_pos ε (by omega : 1 ≤ n)
  have hd_lt_v := ex1D_lt_ex1V hε0 (by omega : 2 ≤ n)
  interval_cases i <;> simp only [Nat.reduceAdd, ex1PVert_one, ex1PVert_two, ex1PVert_three,
    ex1PVert_four, ex1PVert_five, ex1PVert_six, ex1U_def, sub_self, abs_zero] <;>
    (try rw [abs_le]; constructor) <;> linarith
private lemma ex1RawP_lipschitz_block {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn : 4 ≤ n) :
    ∀ u ∈ Icc (ex1A n) (ex1A (n + 1)), ∀ v ∈ Icc (ex1A n) (ex1A (n + 1)),
      |ex1RawP ε u - ex1RawP ε v| ≤ ex1LipFG n * |u - v| := by
  simpa only [ex1Sub_zero, ex1Sub_seven] using
    (abs_sub_le_of_nat_chain (f := ex1RawP ε) (ex1LipFG_nonneg n) (ex1Sub n) 7
      (fun i hi ↦ (ex1Sub_lt_succ hn hi).le) fun i hi u hu v hv ↦ by
    rw [ex1RawP_of_mem_Icc_sub ε hn hi hu, ex1RawP_of_mem_Icc_sub ε hn hi hv]
    refine (abs_segLerp_sub_le _ _ _ _ u v).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have hgap_pos : 0 < ex1Sub n (i + 1) - ex1Sub n i := sub_pos.mpr (ex1Sub_lt_succ hn hi)
    rw [abs_div, abs_of_pos hgap_pos]; dsimp only [ex1LipFG]
    rcases eq_or_ne i 0 with rfl | hi0
    · change |ex1PVert ε n 1 - ex1PVert ε n 0| / _ ≤ _
      simp [mul_nonneg (ex1V_nonneg n) (Real.exp_pos _).le]
    · rcases eq_or_ne i 6 with rfl | hi6
      · change |ex1PVert ε n 7 - ex1PVert ε n 6| / (ex1Sub n 7 - ex1Sub n 6) ≤ _
        rw [ex1PVert_seven, ex1PVert_six, ex1Sub_seven, ex1Sub_six,
          abs_of_nonpos (sub_nonpos.mpr (ex1V_anti (by omega) (Nat.le_succ n))), neg_sub]
        refine ((div_le_div_of_nonneg_right (by linarith [ex1V_nonneg (n + 1)]) hgap_pos.le).trans
          (div_le_div_of_nonneg_left (ex1V_nonneg n) (Real.exp_pos _)
            (exp_sqrt_le_ex1A_succ_sub_ex1B hn))).trans_eq (by rw [div_eq_mul_inv, ← Real.exp_neg])
      · refine ((div_le_div_of_nonneg_right
            (abs_ex1PVert_succ_sub_le hε0 hn (by omega) (by omega)) hgap_pos.le).trans
          (div_le_div_of_nonneg_left (ex1V_nonneg n) (Real.exp_pos _)
            (exp_sqrt_le_ex1Sub_succ_sub (by omega) (by omega)))).trans_eq
          (by rw [div_eq_mul_inv, ← Real.exp_neg])).2
private lemma ex1RawQ_lipschitz_block {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn : 4 ≤ n) :
    ∀ u ∈ Icc (ex1A n) (ex1A (n + 1)), ∀ v ∈ Icc (ex1A n) (ex1A (n + 1)),
      |ex1RawQ ε u - ex1RawQ ε v| ≤ ex1LipFG n * |u - v| :=
  abs_sub_le_of_Icc_union (ex1A_lt_ex1B hn).le (ex1B_lt_ex1A_succ hn).le
    (fun u hu v hv ↦ by
      rw [ex1RawQ_def, ex1RawQ_def, ex1RawH_of_mem_Icc_AB hn hu, ex1RawH_of_mem_Icc_AB hn hv,
        show 2 * ex1V n - ex1RawP ε u - (2 * ex1V n - ex1RawP ε v) =
          -(ex1RawP ε u - ex1RawP ε v) by ring, abs_neg]
      exact ex1RawP_lipschitz_block hε0 hn u ⟨hu.1, hu.2.trans (ex1B_lt_ex1A_succ hn).le⟩
        v ⟨hv.1, hv.2.trans (ex1B_lt_ex1A_succ hn).le⟩)
    fun u hu v hv ↦ by
      rw [ex1RawQ_def, ex1RawQ_def, ex1RawP_eq_ex1RawH_of_mem_Icc_BA ε hn hu,
        ex1RawP_eq_ex1RawH_of_mem_Icc_BA ε hn hv,
        show 2 * ex1RawH u - ex1RawH u - (2 * ex1RawH v - ex1RawH v) =
          ex1RawH u - ex1RawH v by ring]
      exact (ex1RawH_lipschitz_block hn u ⟨(ex1A_lt_ex1B hn).le.trans hu.1, hu.2⟩
        v ⟨(ex1A_lt_ex1B hn).le.trans hv.1, hv.2⟩).trans
        (mul_le_mul_of_nonneg_right (ex1LipH_le_ex1LipFG hn) (abs_nonneg _))
private lemma ex1Alt_lipschitz_block (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε0 : 0 < ε)
    {n : ℕ} (hn : 4 ≤ n) :
    ∀ u ∈ Icc (ex1A n) (ex1A (n + 1)), ∀ v ∈ Icc (ex1A n) (ex1A (n + 1)),
      |ex1Alt p ε u - ex1Alt p ε v| ≤ ex1LipFG n * |u - v| := fun u hu v hv ↦ by
  by_cases hp : p n
  · exact ex1Alt_eq_ex1RawP p ε hn hp hu ▸ ex1Alt_eq_ex1RawP p ε hn hp hv ▸
      ex1RawP_lipschitz_block hε0 hn u hu v hv
  · exact ex1Alt_eq_ex1RawQ p ε hn hp hu ▸ ex1Alt_eq_ex1RawQ p ε hn hp hv ▸
      ex1RawQ_lipschitz_block hε0 hn u hu v hv

private lemma measurable_of_block_lipschitz {f : ℝ → ℝ}
    (hneg : ∀ x < 0, f x = 0) (hinit : ∀ x ∈ Icc 0 (ex1A 4), f x = ex1V 4)
    (hblk : ∀ n ≥ 4, ∀ u ∈ Icc (ex1A n) (ex1A (n + 1)),
      ∀ v ∈ Icc (ex1A n) (ex1A (n + 1)), |f u - f v| ≤ ex1LipFG 4 * |u - v|) :
    Measurable f := by
  let L : ℝ := ex1LipFG 4; have hL : 0 ≤ L := ex1LipFG_nonneg 4
  let pts : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ex1A (k + 3)
  have hIci : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → |f u - f v| ≤ L * |u - v| := fun {u v} hu hv ↦ by
    obtain ⟨m, hm⟩ := (tendsto_ex1A_atTop.eventually (eventually_ge_atTop (max u v))).exists
    have hbd : ∀ {z : ℝ}, z ≤ max u v → z ≤ pts (m + 1) := fun hz ↦ by
      dsimp only [pts]; rw [ite_eq_right (Nat.succ_ne_zero m)]
      exact hz.trans (hm.trans (strictMono_ex1A.monotone (by omega)))
    exact (abs_sub_le_of_nat_chain hL pts (m + 1)
      (fun i _ ↦ by rcases i with _ | i <;>
        simp [pts, (ex1A_pos 4).le, strictMono_ex1A.monotone (Nat.le_succ _)])
      (fun i _ u hu v hv ↦ by
        rcases i with _ | i
        · simp only [pts, ↓reduceIte] at hu hv; rw [hinit u hu, hinit v hv, sub_self, abs_zero]
          exact mul_nonneg hL (abs_nonneg _)
        · simp only [pts, Nat.succ_ne_zero, ↓reduceIte, Nat.add_assoc] at hu hv
          exact hblk (i + 4) (by omega) u hu v hv)).2
      u ⟨by simpa [pts] using hu, hbd (le_max_left u v)⟩
      v ⟨by simpa [pts] using hv, hbd (le_max_right u v)⟩
  have hlip : LipschitzWith (Real.toNNReal L) (fun x : ℝ ↦ f (max 0 x)) :=
    LipschitzWith.of_dist_le' fun x y ↦ by
      have hm : |max 0 x - max 0 y| ≤ |x - y| := abs_le.mpr
        ⟨neg_le_sub_iff_le_add.mpr (max_le
            (by linarith [le_max_left 0 x, abs_nonneg (x - y)])
            (by linarith [le_max_right 0 x, le_abs_self (y - x), abs_sub_comm y x])),
         sub_le_iff_le_add.mpr (max_le
            (by linarith [le_max_left 0 y, abs_nonneg (x - y)])
            (by linarith [le_max_right 0 y, le_abs_self (x - y)]))⟩
      rw [Real.dist_eq, Real.dist_eq]
      exact (hIci (le_max_left 0 x) (le_max_left 0 y)).trans
        (mul_le_mul_of_nonneg_left hm hL)
  have hcont : Continuous (fun x : ℝ ↦ f (max 0 x)) := hlip.continuous
  exact (show f = fun x ↦ if x < 0 then 0 else f (max 0 x) from funext fun x ↦ by
    split_ifs with hx <;> [exact hneg x hx; rw [max_eq_right (not_lt.mp hx)]]) ▸
    Measurable.ite measurableSet_Iio measurable_const hcont.measurable

theorem measurable_ex1RawH : Measurable ex1RawH :=
  measurable_of_block_lipschitz (fun _ ↦ ex1RawH_of_neg) (fun _ ↦ ex1RawH_of_mem_Icc_init)
    fun n hn u hu v hv ↦ (ex1RawH_lipschitz_block hn u hu v hv).trans
      (mul_le_mul_of_nonneg_right ((ex1LipH_le_ex1LipFG hn).trans (ex1LipFG_anti (by omega) hn))
        (abs_nonneg _))

private lemma measurable_ex1Alt (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε0 : 0 < ε) :
    Measurable (ex1Alt p ε) :=
  measurable_of_block_lipschitz (fun _ ↦ ex1Alt_of_neg p ε) (fun _ ↦ ex1Alt_of_mem_Icc_init p ε)
    fun n hn u hu v hv ↦ (ex1Alt_lipschitz_block p hε0 hn u hu v hv).trans
      (mul_le_mul_of_nonneg_right (ex1LipFG_anti (by omega) hn) (abs_nonneg _))

theorem measurable_ex1RawF {ε} (hε0 : 0 < ε) : Measurable (ex1RawF ε) := measurable_ex1Alt _ hε0
theorem measurable_ex1RawG {ε} (hε0 : 0 < ε) : Measurable (ex1RawG ε) := measurable_ex1Alt _ hε0

end LipschitzAndMeasurability

/-! ### 4. Block Integrals, Symmetry Identities, and Midpoint Mixture -/

section IntegralsAndMixture

private lemma integrableOn_ex1RawH_Icc_init : IntegrableOn ex1RawH (Icc 0 (ex1A 4)) volume :=
  (integrableOn_const (C := ex1V 4) (hs := measure_Icc_lt_top.ne)).congr_fun
    (fun _ hx ↦ (ex1RawH_of_mem_Icc_init hx).symm) measurableSet_Icc

/-- Exact initial integral `∫ x in Icc 0 (e^4), ex1RawH x = 1 / 16`. -/
theorem setIntegral_ex1RawH_Icc_init : ∫ x in Icc 0 (ex1A 4), ex1RawH x = 1 / 16 := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun _ hx ↦ ex1RawH_of_mem_Icc_init hx),
    setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (ex1A_pos 4).le, smul_eq_mul, ex1A_def, ex1V_def, ← mul_assoc,
    ← Real.exp_add]; norm_num

private lemma integrableOn_ex1RawH_Ioc_AB {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn ex1RawH (Ioc (ex1A n) (ex1B n)) volume :=
  (integrableOn_const (C := ex1V n) (hs := measure_Ioc_lt_top.ne)).congr_fun
    (fun _ hx ↦ (ex1RawH_of_mem_Icc_AB hn (Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc
private lemma integrableOn_ex1RawH_Ioc_BA {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn ex1RawH (Ioc (ex1B n) (ex1A (n + 1))) volume :=
  (integrableOn_segLerp_Ioc (ex1B n) (ex1A (n + 1)) (ex1V n) (ex1V (n + 1))).congr_fun
    (fun _ hx ↦ (ex1RawH_of_mem_Icc_BA hn (Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc
private lemma integrableOn_ex1RawH_Ioc {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn ex1RawH (Ioc (ex1A n) (ex1A (n + 1))) volume :=
  Ioc_union_Ioc_eq_Ioc (ex1A_lt_ex1B hn).le (ex1B_lt_ex1A_succ hn).le ▸
    (integrableOn_ex1RawH_Ioc_AB hn).union (integrableOn_ex1RawH_Ioc_BA hn)
private lemma setIntegral_ex1RawH_Ioc_AB {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex1A n) (ex1B n), ex1RawH x = ex1V n * (ex1B n - ex1A n) := by
  rw [setIntegral_congr_fun measurableSet_Ioc
      (fun _ hx ↦ ex1RawH_of_mem_Icc_AB hn (Ioc_subset_Icc_self hx)), setIntegral_const,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (ex1A_lt_ex1B hn).le),
    smul_eq_mul, mul_comm]
private lemma setIntegral_ex1RawH_Ioc_le {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawH x ≤ (Real.exp 1 - 1) * ((n : ℝ) ^ 2)⁻¹ :=
  (setIntegral_mono_on (integrableOn_ex1RawH_Ioc hn)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun _ hx ↦ (ex1RawH_bounds_on_block hn (Ioc_subset_Icc_self hx)).2).trans_eq (by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (strictMono_ex1A (Nat.lt_succ_self n)).le),
      smul_eq_mul, ex1A_def, ex1A_def, exp_nat_succ, ex1V_def]
    calc (Real.exp 1 * Real.exp (n : ℝ) - Real.exp (n : ℝ)) *
            (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹) =
          (Real.exp 1 - 1) * ((Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) * ((n : ℝ) ^ 2)⁻¹) := by
          ring
      _ = (Real.exp 1 - 1) * ((n : ℝ) ^ 2)⁻¹ := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
private lemma setIntegral_ex1RawH_Ioc_lb {n : ℕ} (hn : 4 ≤ n) :
    (Real.exp 1 - 1) / 2 * ((n : ℝ) ^ 2)⁻¹ ≤ ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawH x := by
  rw [← Ioc_union_Ioc_eq_Ioc (ex1A_lt_ex1B hn).le (ex1B_lt_ex1A_succ hn).le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_ex1RawH_Ioc_AB hn) (integrableOn_ex1RawH_Ioc_BA hn),
    setIntegral_ex1RawH_Ioc_AB hn]
  have hwidth : (Real.exp 1 - 1) / 2 * Real.exp (n : ℝ) ≤ ex1B n - ex1A n := by
    rw [ex1B_def, ex1Mid_def, ex1A_def, exp_nat_succ]; linarith [Real.exp_pos (Real.sqrt (n : ℝ))]
  have heq : (Real.exp 1 - 1) / 2 * ((n : ℝ) ^ 2)⁻¹ =
      ex1V n * ((Real.exp 1 - 1) / 2 * Real.exp (n : ℝ)) := by
    calc (Real.exp 1 - 1) / 2 * ((n : ℝ) ^ 2)⁻¹ =
          ((Real.exp 1 - 1) / 2 * ((n : ℝ) ^ 2)⁻¹) * (Real.exp (-(n : ℝ)) * Real.exp (n : ℝ)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = ex1V n * ((Real.exp 1 - 1) / 2 * Real.exp (n : ℝ)) := by rw [ex1V_def]; ring
  have htail_nn : 0 ≤ ∫ x in Ioc (ex1B n) (ex1A (n + 1)), ex1RawH x :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ ex1RawH_nonneg _
  linarith [heq.le.trans (mul_le_mul_of_nonneg_left hwidth (ex1V_nonneg n)), htail_nn]
private lemma summable_ex1RawH_blocks :
    Summable (fun k : ℕ ↦ ∫ x in Ioc (ex1A (k + 4)) (ex1A (k + 4 + 1)), ex1RawH x) :=
  Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun x _ ↦ ex1RawH_nonneg x)
    (fun k ↦ setIntegral_ex1RawH_Ioc_le (by omega))
    (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 4)).mul_left (Real.exp 1 - 1))
private lemma integral_ex1RawH_pos : 0 < ∫ t, ex1RawH t := by
  have hint := integrable_of_block_sum measurable_ex1RawH ex1RawH_nonneg
    (fun _ h ↦ ex1RawH_of_neg h) strictMono_ex1A tendsto_ex1A_atTop (ex1A_pos 4).le
    integrableOn_ex1RawH_Icc_init (fun _ hn ↦ integrableOn_ex1RawH_Ioc hn) summable_ex1RawH_blocks
  linarith [show (1 / 16 : ℝ) ≤ ∫ t, ex1RawH t from setIntegral_ex1RawH_Icc_init ▸
    setIntegral_le_integral hint (Eventually.of_forall ex1RawH_nonneg)]

/-- The normalized midpoint function `ex1H` is a positive-half probability density on `[0, ∞)`. -/
theorem isPosProbDensity_ex1H : IsPosProbDensity ex1H :=
  isProbDensity_of_block_sum measurable_ex1RawH ex1RawH_nonneg (fun _ h ↦ ex1RawH_of_neg h)
    strictMono_ex1A tendsto_ex1A_atTop (ex1A_pos 4).le integrableOn_ex1RawH_Icc_init
    (by rw [setIntegral_ex1RawH_Icc_init]; norm_num)
    (fun _ hn ↦ integrableOn_ex1RawH_Ioc hn) summable_ex1RawH_blocks

private lemma integrableOn_ex1RawP_Ioc_sub (ε : ℝ) {n i : ℕ} (hn : 4 ≤ n) (hi : i < 7) :
    IntegrableOn (ex1RawP ε) (Ioc (ex1Sub n i) (ex1Sub n (i + 1))) volume :=
  (integrableOn_segLerp_Ioc (ex1Sub n i) (ex1Sub n (i + 1)) (ex1PVert ε n i)
    (ex1PVert ε n (i + 1))).congr_fun
    (fun _ hx ↦ (ex1RawP_of_mem_Icc_sub ε hn hi (Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc

private lemma integrableOn_ex1RawP_Ioc_upto (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∀ k ≤ 7, IntegrableOn (ex1RawP ε) (Ioc (ex1Sub n 0) (ex1Sub n k)) volume
  | 0, _ => by simp
  | k + 1, hk => Ioc_union_Ioc_eq_Ioc (ex1Sub_mono hn (Nat.zero_le k) (by omega))
      (ex1Sub_lt_succ hn (by omega)).le ▸ (integrableOn_ex1RawP_Ioc_upto ε hn k (by omega)).union
        (integrableOn_ex1RawP_Ioc_sub ε hn (by omega))

private lemma setIntegral_ex1RawP_Ioc_AB (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex1A n) (ex1B n), ex1RawP ε x = ex1V n * (ex1B n - ex1A n) := by
  have hsplit : ∀ k < 6, ∫ x in Ioc (ex1Sub n 0) (ex1Sub n (k + 1)), ex1RawP ε x =
      (∫ x in Ioc (ex1Sub n 0) (ex1Sub n k), ex1RawP ε x) +
        (ex1PVert ε n k + ex1PVert ε n (k + 1)) * (ex1Sub n (k + 1) - ex1Sub n k) / 2 :=
    fun k hk ↦ by
      rw [← Ioc_union_Ioc_eq_Ioc (ex1Sub_mono hn (Nat.zero_le k) (by omega))
          (ex1Sub_lt_succ hn (by omega)).le, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc (integrableOn_ex1RawP_Ioc_upto ε hn k (by omega))
          (integrableOn_ex1RawP_Ioc_sub ε hn (by omega)),
        setIntegral_congr_fun measurableSet_Ioc
          (fun _ hx ↦ ex1RawP_of_mem_Icc_sub ε hn (by omega) (Ioc_subset_Icc_self hx)),
        setIntegral_Ioc_segLerp (ex1Sub_lt_succ hn (by omega))]
  rw [← ex1Sub_zero n, ← ex1Sub_six n, hsplit 5 (by omega), hsplit 4 (by omega),
    hsplit 3 (by omega), hsplit 2 (by omega), hsplit 1 (by omega), hsplit 0 (by omega)]
  simp only [Nat.reduceAdd, Ioc_self, setIntegral_empty, zero_add, ex1PVert_zero, ex1PVert_one,
    ex1PVert_two, ex1PVert_three, ex1PVert_four, ex1PVert_five, ex1PVert_six, ex1U_def,
    ex1Sub_zero, ex1Sub_one, ex1Sub_two, ex1Sub_three, ex1Sub_four, ex1Sub_five, ex1Sub_six,
    ex1B_def]; ring

/-- Exact block-integral symmetry: the mountain excess and valley deficit of `ex1RawP ε` on
`(a_n, a_{n+1}]` cancel, giving the same block integral as `ex1RawH`. -/
theorem setIntegral_ex1RawP_Ioc_eq (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawP ε x =
      ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawH x := by
  rw [← Ioc_union_Ioc_eq_Ioc (ex1A_lt_ex1B hn).le (ex1B_lt_ex1A_succ hn).le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (ex1Sub_zero n ▸ ex1Sub_six n ▸ integrableOn_ex1RawP_Ioc_upto ε hn 6 (by omega))
      ((integrableOn_ex1RawH_Ioc_BA hn).congr_fun (fun _ hx ↦
        (ex1RawP_eq_ex1RawH_of_mem_Icc_BA ε hn (Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_ex1RawH_Ioc_AB hn) (integrableOn_ex1RawH_Ioc_BA hn),
    setIntegral_ex1RawP_Ioc_AB ε hn, setIntegral_ex1RawH_Ioc_AB hn,
    setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
      ex1RawP_eq_ex1RawH_of_mem_Icc_BA ε hn (Ioc_subset_Icc_self hx)]

private lemma integrableOn_ex1Alt_Ioc (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {n : ℕ}
    (hn : 4 ≤ n) : IntegrableOn (ex1Alt p ε) (Ioc (ex1A n) (ex1A (n + 1))) volume := by
  have hp_int := ex1Sub_zero n ▸ ex1Sub_seven n ▸ integrableOn_ex1RawP_Ioc_upto ε hn 7 le_rfl
  by_cases hp : p n
  · exact hp_int.congr_fun (fun _ hx ↦ (ex1Alt_eq_ex1RawP p ε hn hp (Ioc_subset_Icc_self hx)).symm)
      measurableSet_Ioc
  · exact IntegrableOn.congr_fun (((integrableOn_ex1RawH_Ioc hn).const_mul 2).sub hp_int)
      (fun _ hx ↦ (ex1Alt_eq_ex1RawQ p ε hn hp (Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc

private lemma setIntegral_ex1Alt_Ioc_eq (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) {n : ℕ}
    (hn : 4 ≤ n) :
    ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1Alt p ε x =
      ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawH x := by
  by_cases hp : p n
  · rw [setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
        ex1Alt_eq_ex1RawP p ε hn hp (Ioc_subset_Icc_self hx), setIntegral_ex1RawP_Ioc_eq ε hn]
  · rw [setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
        ex1Alt_eq_ex1RawQ p ε hn hp (Ioc_subset_Icc_self hx),
      show ex1RawQ ε = fun x ↦ 2 * ex1RawH x - ex1RawP ε x from funext (ex1RawQ_def ε),
      integral_sub ((integrableOn_ex1RawH_Ioc hn).const_mul 2)
        (ex1Sub_zero n ▸ ex1Sub_seven n ▸ integrableOn_ex1RawP_Ioc_upto ε hn 7 le_rfl),
      integral_const_mul, setIntegral_ex1RawP_Ioc_eq ε hn]; ring

/-- On every block `(a_n, a_{n+1}]` (`n ≥ 4`), `ex1RawF ε` has the same integral as `ex1RawH`. -/
theorem setIntegral_ex1RawF_Ioc_eq (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawF ε x =
      ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawH x := setIntegral_ex1Alt_Ioc_eq _ ε hn

/-- On every block `(a_n, a_{n+1}]` (`n ≥ 4`), `ex1RawG ε` has the same integral as `ex1RawH`. -/
theorem setIntegral_ex1RawG_Ioc_eq (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawG ε x =
      ∫ x in Ioc (ex1A n) (ex1A (n + 1)), ex1RawH x := setIntegral_ex1Alt_Ioc_eq _ ε hn

private lemma integrableOn_ex1Alt_Icc_init (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) :
    IntegrableOn (ex1Alt p ε) (Icc 0 (ex1A 4)) volume :=
  integrableOn_ex1RawH_Icc_init.congr_fun
    (fun _ hx ↦ by rw [ex1Alt_of_mem_Icc_init p ε hx, ex1RawH_of_mem_Icc_init hx]) measurableSet_Icc
private lemma setIntegral_ex1Alt_Icc_init (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) :
    ∫ x in Icc 0 (ex1A 4), ex1Alt p ε x = 1 / 16 := by
  rw [setIntegral_congr_fun measurableSet_Icc fun _ hx ↦
    (ex1Alt_of_mem_Icc_init p ε hx).trans (ex1RawH_of_mem_Icc_init hx).symm,
    setIntegral_ex1RawH_Icc_init]
private lemma summable_ex1Alt_blocks (p : ℕ → Prop) [DecidablePred p] (ε : ℝ) :
    Summable (fun k : ℕ ↦ ∫ x in Ioc (ex1A (k + 4)) (ex1A (k + 4 + 1)), ex1Alt p ε x) :=
  summable_ex1RawH_blocks.congr fun k ↦ (setIntegral_ex1Alt_Ioc_eq p ε (by omega : 4 ≤ k + 4)).symm
private lemma integral_ex1Alt_eq (p : ℕ → Prop) [DecidablePred p] {ε : ℝ} (hε0 : 0 < ε) :
    ∫ x, ex1Alt p ε x = ∫ x, ex1RawH x := by
  rw [integral_eq_init_add_tsum (measurable_ex1Alt p hε0) (ex1Alt_nonneg p hε0)
      (fun _ h ↦ ex1Alt_of_neg p ε h) strictMono_ex1A tendsto_ex1A_atTop (ex1A_pos 4).le
      (integrableOn_ex1Alt_Icc_init p ε) (fun _ hn ↦ integrableOn_ex1Alt_Ioc p ε hn)
      (summable_ex1Alt_blocks p ε),
    integral_eq_init_add_tsum measurable_ex1RawH ex1RawH_nonneg (fun _ h ↦ ex1RawH_of_neg h)
      strictMono_ex1A tendsto_ex1A_atTop (ex1A_pos 4).le integrableOn_ex1RawH_Icc_init
      (fun _ hn ↦ integrableOn_ex1RawH_Ioc hn) summable_ex1RawH_blocks,
    setIntegral_ex1Alt_Icc_init, setIntegral_ex1RawH_Icc_init]
  congr 1; exact tsum_congr fun k ↦ setIntegral_ex1Alt_Ioc_eq p ε (by omega : 4 ≤ k + 4)

/-- Total Lebesgue integral equality `∫ x, ex1RawF ε x = ∫ x, ex1RawH x` for `0 < ε`. -/
theorem integral_ex1RawF_eq {ε : ℝ} (hε0 : 0 < ε) : ∫ x, ex1RawF ε x = ∫ x, ex1RawH x :=
  integral_ex1Alt_eq _ hε0

/-- Total Lebesgue integral equality `∫ x, ex1RawG ε x = ∫ x, ex1RawH x` for `0 < ε`. -/
theorem integral_ex1RawG_eq {ε : ℝ} (hε0 : 0 < ε) : ∫ x, ex1RawG ε x = ∫ x, ex1RawH x :=
  integral_ex1Alt_eq _ hε0

private lemma isPosProbDensity_normalize_ex1Alt (p : ℕ → Prop) [DecidablePred p] {ε : ℝ}
    (hε0 : 0 < ε) : IsPosProbDensity (normalizeDensity (ex1Alt p ε)) :=
  isProbDensity_of_block_sum (measurable_ex1Alt p hε0) (ex1Alt_nonneg p hε0)
    (fun _ h ↦ ex1Alt_of_neg p ε h) strictMono_ex1A tendsto_ex1A_atTop (ex1A_pos 4).le
    (integrableOn_ex1Alt_Icc_init p ε) (by rw [setIntegral_ex1Alt_Icc_init]; norm_num)
    (fun _ hn ↦ integrableOn_ex1Alt_Ioc p ε hn) (summable_ex1Alt_blocks p ε)

/-- For `0 < ε`, `ex1F ε` is a positive-half probability density on `[0, ∞)`. -/
theorem isPosProbDensity_ex1F {ε : ℝ} (hε0 : 0 < ε) : IsPosProbDensity (ex1F ε) :=
  isPosProbDensity_normalize_ex1Alt (fun n ↦ n % 2 = 0) hε0

/-- For `0 < ε`, `ex1G ε` is a positive-half probability density on `[0, ∞)`. -/
theorem isPosProbDensity_ex1G {ε : ℝ} (hε0 : 0 < ε) : IsPosProbDensity (ex1G ε) :=
  isPosProbDensity_normalize_ex1Alt (fun n ↦ n % 2 ≠ 0) hε0

/-- Exact midpoint-mixture identity `(1 / 2) * ex1F ε x + (1 / 2) * ex1G ε x = ex1H x` for `0 < ε`
and all `x : ℝ`. -/
theorem ex1H_eq_midpoint {ε : ℝ} (hε0 : 0 < ε) (x : ℝ) :
    (1 / 2 : ℝ) * ex1F ε x + (1 / 2 : ℝ) * ex1G ε x = ex1H x := by
  rw [ex1F_def, ex1G_def, ex1H_def, normalizeDensity_def, normalizeDensity_def,
    normalizeDensity_def, integral_ex1RawF_eq hε0, integral_ex1RawG_eq hε0,
    ← ex1RawF_add_ex1RawG_div_two ε x]; ring

end IntegralsAndMixture

/-! ### 5. Long-Tailedness and Subexponentiality of the Midpoint Density `ex1H` -/

section MidpointSubexponential

private noncomputable def ex1AlphaSeq (n : ℕ) : ℝ := Real.exp (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹

private noncomputable def ex1Alpha (x : ℝ) : ℝ :=
  if x ≤ ex1A 4 then 1 else ex1AlphaSeq (Nat.floor (Real.log x))

private lemma ex1AlphaSeq_le_succ {n : ℕ} (hn : 1 ≤ n) :
    ex1AlphaSeq n ≤ ex1AlphaSeq (n + 1) := by
  dsimp only [ex1AlphaSeq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hexp_sq : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
  have hsqrt : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
      (by rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hn_pos.le]; push_cast; nlinarith)
  have hinv : (Real.exp 1)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ :=
    (mul_inv _ _).symm.trans_le (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt)
  exact (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le).trans_eq'
    (by rw [exp_nat_succ]; field_simp [(Real.exp_pos 1).ne'])
private lemma exp_half_le_ex1AlphaSeq {n : ℕ} (hn : 1 ≤ n) :
    Real.exp ((n : ℝ) / 2) ≤ ex1AlphaSeq n := by
  dsimp only [ex1AlphaSeq]; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.exp ((n : ℝ) / 2) :=
    (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
      (by rw [Real.sq_sqrt hn_pos.le]; nlinarith)).trans (Real.add_one_le_exp ((n : ℝ) / 2))
  exact (by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring :
      Real.exp ((n : ℝ) / 2) = Real.exp (n : ℝ) * (Real.exp ((n : ℝ) / 2))⁻¹).le.trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr hn_pos) hsqrt_le) (Real.exp_pos _).le)
private lemma floor_log_mem_pair {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (ex1A n) (ex1A (n + 1))) :
    (Nat.floor (Real.log x) = n ∧ ex1A n ≤ x) ∨
      (Nat.floor (Real.log x) = n + 1 ∧ ex1A (n + 1) ≤ x) :=
  (eq_or_lt_of_le hx.2).elim
    (fun h ↦ Or.inr ⟨h ▸ floor_log_eq_of_mem_Ico ⟨le_rfl, strictMono_ex1A (Nat.lt_succ_self _)⟩,
      h.ge⟩)
    (fun h ↦ Or.inl ⟨floor_log_eq_of_mem_Ico ⟨hx.1.le, h⟩, hx.1.le⟩)
private lemma ex1Alpha_bounds_on_block {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Ioc (ex1A n) (ex1A (n + 1))) :
    ex1AlphaSeq n ≤ ex1Alpha x ∧ ex1Alpha x ≤ ex1AlphaSeq (n + 1) := by
  dsimp only [ex1Alpha]
  rw [ite_eq_right (not_le.mpr ((strictMono_ex1A.monotone hn).trans_lt hx.1))]
  rcases floor_log_mem_pair hx with ⟨hfl, _⟩ | ⟨hfl, _⟩ <;> rw [hfl]
  · exact ⟨le_rfl, ex1AlphaSeq_le_succ (by omega)⟩
  · exact ⟨ex1AlphaSeq_le_succ (by omega), le_rfl⟩
private lemma tendsto_ex1Alpha_atTop : Tendsto ex1Alpha atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨N, hN⟩ := (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * b))).exists
  refine ⟨ex1A (max 4 N) + 1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnM, hxn⟩ :=
    exists_block_mem_Ioc strictMono_ex1A tendsto_ex1A_atTop (max 4 N) (by linarith)
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right 4 N).trans hnM)
  exact ((by linarith [Real.add_one_le_exp ((n : ℝ) / 2), hN] : b ≤ Real.exp ((n : ℝ) / 2)).trans
    (exp_half_le_ex1AlphaSeq (by omega))).trans
    (ex1Alpha_bounds_on_block ((le_max_left 4 N).trans hnM) hxn).1
private lemma eventually_ex1Alpha_lt_half : ∀ᶠ x in atTop, ex1Alpha x < x / 2 := by
  filter_upwards [eventually_gt_atTop (ex1A 9)] with x hx
  obtain ⟨n, hn9, hxn⟩ := exists_block_mem_Ioc strictMono_ex1A tendsto_ex1A_atTop 9 hx
  have hbd : ∀ m, 9 ≤ m → ex1A m ≤ x → ex1AlphaSeq m < x / 2 := by
    intro m hm hxm; dsimp only [ex1AlphaSeq]; rw [← ex1A_def]
    have hsqrt3 : (3 : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 3 ^ 2 ≤ m))
    have hinv : (Real.sqrt (m : ℝ))⁻¹ ≤ 1 / 3 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) hsqrt3
    linarith [ex1A_pos m, mul_le_mul_of_nonneg_left hinv (ex1A_pos m).le]
  dsimp only [ex1Alpha]
  rw [ite_eq_right (not_le.mpr ((strictMono_ex1A.monotone (by omega : 4 ≤ 9)).trans_lt hx))]
  rcases floor_log_mem_pair hxn with ⟨hfl, hle⟩ | ⟨hfl, hle⟩ <;> rw [hfl]
  · exact hbd n hn9 hle
  · exact hbd (n + 1) (by omega) hle
private lemma tendsto_ex1H_insens_ratio :
    Tendsto (fun n : ℕ ↦ ex1LipH (n - 1) * ex1AlphaSeq (n + 1) / ex1V (n + 1)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
    (mul_nonneg (by dsimp only [ex1LipH]; positivity) (by dsimp only [ex1AlphaSeq]; positivity))
    (ex1V_nonneg _)) ?_ (by simpa only [Function.comp_def, mul_zero] using
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul (8 * Real.exp 4))
  filter_upwards [eventually_ge_atTop 5] with n hn
  dsimp only [ex1LipH, ex1AlphaSeq]; rw [ex1V_def]
  have hfrac : (((n + 1 : ℕ) : ℝ) ^ 2) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv, ← div_pow]
    have hle2 : ((n + 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega)), Nat.cast_sub (by omega : 1 ≤ n)]
      have : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast; linarith
    exact (pow_le_pow_left₀ (by positivity) hle2 2).trans_eq (by norm_num)
  have hexp : Real.exp (-2 * ((n - 1 : ℕ) : ℝ)) * Real.exp ((n + 1 : ℕ) : ℝ) /
      Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp 4 := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
    ring
  have hrew : 2 * Real.exp (-2 * ((n - 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (Real.exp ((n + 1 : ℕ) : ℝ) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) /
      (Real.exp (-((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
    2 * (Real.exp (-2 * ((n - 1 : ℕ) : ℝ)) * Real.exp ((n + 1 : ℕ) : ℝ) /
      Real.exp (-((n + 1 : ℕ) : ℝ))) *
      ((((n + 1 : ℕ) : ℝ) ^ 2) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
    field_simp [(Real.exp_pos _).ne', (pow_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) 2).ne']
  have hbd8 : 2 * Real.exp 4 * ((((n + 1 : ℕ) : ℝ) ^ 2) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
      8 * Real.exp 4 :=
    (mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 2 * Real.exp 4)).trans_eq (by ring)
  rw [hrew, hexp]
  exact (mul_le_mul_of_nonneg_right hbd8
    (inv_nonneg.mpr (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)))).trans_eq (by ring)
private lemma isInsensitive_ex1RawH : IsInsensitive ex1RawH ex1Alpha := by
  have hα_ub : ∀ n ≥ 36, ex1AlphaSeq (n + 1) ≤ (Real.exp 1 / 6) * Real.exp (n : ℝ) := by
    intro n hn; dsimp only [ex1AlphaSeq]; rw [exp_nat_succ]
    have hsqrt6 : (6 : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 6 ^ 2 ≤ n + 1))
    have hinv : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 6 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 6) hsqrt6
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
  refine isInsensitive_of_block_lipschitz
    (a := ex1A) (B := fun n ↦ ex1AlphaSeq (n + 1)) (L := fun n ↦ ex1LipH (n - 1))
    (m := fun n ↦ ex1V (n + 1)) strictMono_ex1A tendsto_ex1A_atTop tendsto_ex1Alpha_atTop
    eventually_ex1Alpha_lt_half
    (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦ (ex1Alpha_bounds_on_block hn hx).2⟩) ?_ ?_
    (Eventually.of_forall fun n ↦ ex1V_pos (Nat.succ_le_succ (Nat.zero_le n)))
    (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦
      (ex1RawH_bounds_on_block hn (Ioc_subset_Icc_self hx)).1⟩)
    (eventually_atTop.mpr ⟨5, fun _ hn ↦
      lipschitz_window_of_blocks hn (fun _ _ hm hmk ↦ ex1LipH_anti (by omega) hmk)
        (fun _ hm ↦ ex1RawH_lipschitz_block hm)⟩) tendsto_ex1H_insens_ratio
  · filter_upwards [eventually_ge_atTop 36] with n hn
    have hexp_inv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
      linarith [Real.exp_one_gt_d9]
    have hpred : ex1A (n - 1) = (Real.exp 1)⁻¹ * Real.exp (n : ℝ) := by
      rw [ex1A_def, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_eq_neg_add, Real.exp_add,
        Real.exp_neg]
    rw [ex1A_def, hpred]; nlinarith [hα_ub n hn, Real.exp_one_lt_d9, Real.exp_pos (n : ℝ)]
  · filter_upwards [eventually_ge_atTop 36] with n hn
    rw [ex1A_def, ex1A_def, exp_nat_succ (n + 1), exp_nat_succ]
    have h2 : (Real.exp 1 / 6) * Real.exp (n : ℝ) ≤
        Real.exp 1 * (Real.exp 1 * Real.exp (n : ℝ)) - Real.exp 1 * Real.exp (n : ℝ) := by
      have hsq : Real.exp 1 / 6 ≤ Real.exp 1 * Real.exp 1 - Real.exp 1 := by
        nlinarith [Real.exp_one_gt_d9]
      nlinarith [mul_le_mul_of_nonneg_right hsq (Real.exp_pos (n : ℝ)).le]
    linarith [hα_ub n hn, h2]

/-- The normalized midpoint density `ex1H` belongs to the long-tailed class `ℒ`. -/
theorem isLongTailedFn_ex1H : IsLongTailedFn ex1H := by
  have hraw : IsLongTailedFn ex1RawH := by
    rw [isLongTailedFn_iff]
    refine ⟨measurable_ex1RawH, ex1RawH_nonneg, fun y ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
    filter_upwards [tendsto_ex1Alpha_atTop.eventually (eventually_ge_atTop |y|),
      isInsensitive_ex1RawH.eventually_abs_sub_le (half_pos hδ)] with x hα hx
    rw [Real.dist_eq]; linarith [hx y hα]
  exact (funext ex1H_def : ex1H = _).symm ▸
    (isLongTailedFn_normalizeDensity_iff integral_ex1RawH_pos).mpr hraw

private lemma ex1RawH_le_ellFn : ∀ x ≥ ex1A 4, ex1RawH x ≤ ellFn 6 x := by
  intro x hx; rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [ex1RawH_ex1A (le_rfl : 4 ≤ 4), ex1A_def, ellFn_exp, ex1V_def, inv_pow]
    nlinarith [show (0 : ℝ) < Real.exp (-(4 : ℕ)) * (((4 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]
  · obtain ⟨n, hn, hxn⟩ := exists_block_mem_Ioc strictMono_ex1A tendsto_ex1A_atTop 4 hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_le : ex1V n ≤ ellFn 6 (ex1A (n + 1)) := by
      rw [ex1A_def, ellFn_exp, ex1V_def, inv_pow,
        show Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp (-1) * Real.exp (-(n : ℝ)) by
          rw [← Real.exp_add]; congr 1; push_cast; ring]
      have hsq : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ 2 := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast; nlinarith
      have hinv : ((n : ℝ) ^ 2)⁻¹ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
          div_le_iff₀ (pow_pos hn_pos 2)]; linarith
      have hcoef : (2 : ℝ) ≤ 6 * Real.exp (-1) := by
        rw [show (6 : ℝ) * Real.exp (-1) = 6 / Real.exp 1 by rw [div_eq_mul_inv, ← Real.exp_neg],
          le_div_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
      nlinarith [mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-(n : ℝ))).le,
        show (0 : ℝ) < Real.exp (-(n : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]
    have hx1 : 1 < x := (ex1A_def 4 ▸ Real.one_lt_exp_iff.mpr (by norm_num)).trans hgt
    exact ((ex1RawH_bounds_on_block hn (Ioc_subset_Icc_self hxn)).2.trans hv_le).trans
      (antitoneOn_ellFn_Ioi_one (by norm_num) hx1 (hx1.trans_le hxn.2) hxn.2)

private lemma ellFn_ex1AlphaSeq_le {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 4 ≤ n) :
    ellFn C (ex1AlphaSeq n) ≤
      4 * C * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (n : ℝ) / 2 ≤ Real.log (ex1AlphaSeq n) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (exp_half_le_ex1AlphaSeq (by omega)))).mpr
      (exp_half_le_ex1AlphaSeq (by omega))
  rw [ellFn_def]; dsimp only [ex1AlphaSeq] at hlog ⊢
  have hinv_l : (Real.log (Real.exp (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹))⁻¹ ≤ 2 * (n : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) hlog)]
    have h1 : (1 : ℝ) = 2 * (n : ℝ)⁻¹ * ((n : ℝ) / 2) := by field_simp [hn_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)]
  rw [show (Real.exp (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹)⁻¹ = Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))
    by rw [mul_inv, inv_inv, ← Real.exp_neg, mul_comm]]
  have hsq : (Real.log (Real.exp (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹))⁻¹ ^ 2 ≤ 4 * ((n : ℝ) ^ 2)⁻¹ :=
    (pow_le_pow_left₀ (inv_nonneg.mpr ((by positivity : 0 ≤ (n : ℝ) / 2).trans hlog))
      hinv_l 2).trans_eq (by rw [mul_pow, inv_pow]; ring)
  nlinarith [mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ C * (Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))))]

private lemma tendsto_middle_ex1RawH :
    Tendsto
      (fun x ↦ (∫ y in Icc (ex1Alpha x) (x - ex1Alpha x), ex1RawH (x - y) * ex1RawH y) / ex1RawH x)
      atTop (𝓝 0) := by
  have ha4_gt1 : 1 < ex1A 4 := ex1A_def 4 ▸ Real.one_lt_exp_iff.mpr (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun x ↦ div_nonneg (setIntegral_nonneg
      measurableSet_Icc fun _ _ ↦ mul_nonneg (ex1RawH_nonneg _) (ex1RawH_nonneg _))
    (ex1RawH_nonneg x)) ?_ (by simpa only [Function.comp_def, mul_zero] using
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (4608 * Real.exp 2))
  filter_upwards [eventually_upperEnvelope_bound_middle_integral measurable_ex1RawH
    ex1RawH_nonneg (by norm_num : (0 : ℝ) ≤ 6) ha4_gt1 ex1RawH_le_ellFn tendsto_ex1Alpha_atTop,
    eventually_gt_atTop (ex1A 8)] with x hmid hx
  obtain ⟨n, hn8, hxn⟩ := exists_block_mem_Ioc strictMono_ex1A tendsto_ex1A_atTop 8 hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < x := (ex1A_pos 8).trans hx
  have hexp_gt1 : 1 < Real.exp ((n : ℝ) / 2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hα_ge : Real.exp ((n : ℝ) / 2) ≤ ex1Alpha x :=
    (exp_half_le_ex1AlphaSeq (by omega)).trans (ex1Alpha_bounds_on_block (by omega) hxn).1
  have hell_sq : ellFn 6 (ex1Alpha x) ^ 2 ≤ 576 * Real.exp (-2 * (n : ℝ)) * ((n : ℝ) ^ 3)⁻¹ :=
    (pow_le_pow_left₀ (ellFn_nonneg (by norm_num) (zero_le_one.trans (hexp_gt1.trans_le hα_ge).le))
      ((antitoneOn_ellFn_Ioi_one (by norm_num)
        (hexp_gt1.trans_le (exp_half_le_ex1AlphaSeq (by omega)))
        (hexp_gt1.trans_le hα_ge) (ex1Alpha_bounds_on_block (by omega) hxn).1).trans
        (ellFn_ex1AlphaSeq_le (by norm_num) (by omega))) 2).trans_eq (by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, sq (Real.exp _),
        ← Real.exp_add, show -(n : ℝ) + -(n : ℝ) = -2 * (n : ℝ) by ring]
      norm_num; field_simp [hn_pos.ne'])
  have hnum_le : ellFn 6 (ex1Alpha x) ^ 2 * x ≤
      576 * Real.exp 1 * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 3)⁻¹ :=
    (mul_le_mul hell_sq (hxn.2.trans_eq (by rw [ex1A_def, exp_nat_succ])) hx_pos.le
      (by positivity)).trans_eq (by
      calc 576 * Real.exp (-2 * (n : ℝ)) * ((n : ℝ) ^ 3)⁻¹ * (Real.exp 1 * Real.exp (n : ℝ)) =
            576 * Real.exp 1 * (Real.exp (-2 * (n : ℝ)) * Real.exp (n : ℝ)) * ((n : ℝ) ^ 3)⁻¹ := by
            ring
        _ = 576 * Real.exp 1 * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 3)⁻¹ := by
            rw [← Real.exp_add]; congr 3; ring)
  have hn_inv_le : (n : ℝ)⁻¹ ≤ 2 * (Real.log x)⁻¹ := by
    have hx_gt1 : 1 < x := ha4_gt1.trans ((strictMono_ex1A (by omega : 4 < 8)).trans hx)
    have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have hlogx : Real.log x ≤ 2 * (n : ℝ) := by
      have h1 := (Real.log_le_iff_le_exp hx_pos).mpr (by rw [← ex1A_def]; exact hxn.2)
      have h8 : (8 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn8; push_cast at h1; linarith
    rw [inv_le_iff_one_le_mul₀ hn_pos]
    have h1 : (1 : ℝ) = 2 * (Real.log x)⁻¹ * (Real.log x / 2) := by field_simp [hlog_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : Real.log x / 2 ≤ (n : ℝ))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr hlog_pos.le))]
  have hratio : (576 * Real.exp 1 * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 3)⁻¹) /
      ex1V (n + 1) ≤ 2304 * Real.exp 2 * (n : ℝ)⁻¹ := by
    rw [ex1V_def]
    have hsq : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 2 := by
      have h8 : (8 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn8; push_cast; nlinarith
    have hrew : (576 * Real.exp 1 * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 3)⁻¹) /
        (Real.exp (-((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
      576 * Real.exp 2 * (((n + 1 : ℕ) : ℝ) ^ 2) * ((n : ℝ) ^ 3)⁻¹ := by
      rw [← (by rw [← Real.exp_add, ← Real.exp_sub]; congr 1; push_cast; ring :
        Real.exp 1 * Real.exp (-(n : ℝ)) / Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp 2)]
      field_simp [(Real.exp_pos _).ne',
        (pow_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) 2).ne']
    rw [hrew]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
      (by positivity)).trans_eq (by field_simp [hn_pos.ne']; ring)
  have hdiv1 := (div_le_div₀ (mul_nonneg (sq_nonneg _) hx_pos.le) hmid (ex1V_pos (by omega))
      (ex1RawH_bounds_on_block (by omega) (Ioc_subset_Icc_self hxn)).1).trans
    (div_le_div_of_nonneg_right hnum_le (ex1V_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hn_inv_le (by positivity : 0 ≤ 2304 * Real.exp 2)]

/-- The normalized midpoint density `ex1H` is subexponential (`ex1H ∈ 𝒮`). -/
theorem isSubexpDensity_ex1H : IsSubexpDensity ex1H := by
  have heq : ex1H = normalizeDensity ex1RawH := funext ex1H_def
  exact isSubexpDensity_of_insensitive_and_middle isPosProbDensity_ex1H isLongTailedFn_ex1H
    (heq ▸ (isInsensitive_normalizeDensity_iff integral_ex1RawH_pos).mpr isInsensitive_ex1RawH)
    (heq ▸ tendsto_middle_normalizeDensity integral_ex1RawH_pos tendsto_middle_ex1RawH)

end MidpointSubexponential

/-! ### 6. Long-Tailedness, Non-Subexponentiality, and Non-Domination of `ex1F` and `ex1G` -/

section OscillatingTails

private lemma tendsto_ex1FG_slope_ratio {ε : ℝ} (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ ex1LipFG (n - 1) / ex1D ε (n + 1)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (ex1LipFG_nonneg _)
    (by rw [ex1D_def]; exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)))
    ?_ (by simpa only [Function.comp_def, mul_zero] using
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)))).const_mul (16 * Real.exp 2))
  filter_upwards [eventually_ge_atTop 5] with n hn
  dsimp only [ex1LipFG]; rw [ex1V_def, ex1D_def]
  have hm1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hn1_le_s : ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ n)]
    have : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; push_cast; linarith
  have hrew : (Real.exp (-((n - 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      Real.exp (-Real.sqrt ((n - 1 : ℕ) : ℝ))) /
      (Real.exp (-((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(3 + ε))) =
    Real.exp 2 * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (3 + ε) *
      Real.exp (-Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
    rw [← (by rw [← Real.exp_sub]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring :
      Real.exp (-((n - 1 : ℕ) : ℝ)) / Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp 2),
      Real.rpow_neg (by positivity), div_eq_mul_inv, mul_inv, inv_inv]; ring
  have h4 : ((n + 1 : ℕ) : ℝ) ^ (3 + ε) ≤ ((n + 1 : ℕ) : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have hpow4 : ((n + 1 : ℕ) : ℝ) ^ (3 + ε) ≤ 16 * (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 8 :=
    h4.trans ((pow_le_pow_left₀ (by positivity) hn1_le_s 4).trans_eq (by ring))
  rw [hrew, mul_assoc (Real.exp 2)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (inv_le_one_of_one_le₀ (a := ((n - 1 : ℕ) : ℝ) ^ 2) (by nlinarith)) hpow4
      (by positivity) zero_le_one) (Real.exp_pos 2).le) (Real.exp_pos _).le).trans_eq (by ring)

private lemma isLongTailedFn_normalize_ex1Alt (p : ℕ → Prop) [DecidablePred p] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : IsLongTailedFn (normalizeDensity (ex1Alt p ε)) :=
  (isLongTailedFn_normalizeDensity_iff (integral_ex1Alt_eq p hε0 ▸ integral_ex1RawH_pos)).mpr
    (isLongTailedFn_of_block_lipschitz
      (a := ex1A) (L := fun n ↦ ex1LipFG (n - 1)) (m := fun n ↦ ex1D ε (n + 1))
      (measurable_ex1Alt p hε0) (ex1Alt_nonneg p hε0) strictMono_ex1A tendsto_ex1A_atTop
      tendsto_ex1A_gap
      (Eventually.of_forall fun n ↦ ex1D_pos ε (Nat.succ_le_succ (Nat.zero_le n)))
      (tendsto_ex1FG_slope_ratio hε1)
      (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦
        ex1Alt_ge_ex1D_succ p hε0 hn (Ioc_subset_Icc_self hx)⟩)
      (eventually_atTop.mpr ⟨5, fun _ hn ↦
        lipschitz_window_of_blocks hn (fun _ _ hm hmk ↦ ex1LipFG_anti (by omega) hmk)
          (fun _ hm ↦ ex1Alt_lipschitz_block p hε0 hm)⟩))

/-- For `ε ∈ (0, 1)`, `ex1F ε` belongs to the long-tailed class `ℒ`. -/
theorem isLongTailedFn_ex1F {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : IsLongTailedFn (ex1F ε) :=
  (funext (ex1F_def ε) : ex1F ε = _).symm ▸
    isLongTailedFn_normalize_ex1Alt (fun n ↦ n % 2 = 0) hε0 hε1

/-- For `ε ∈ (0, 1)`, `ex1G ε` belongs to the long-tailed class `ℒ`. -/
theorem isLongTailedFn_ex1G {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : IsLongTailedFn (ex1G ε) :=
  (funext (ex1G_def ε) : ex1G ε = _).symm ▸
    isLongTailedFn_normalize_ex1Alt (fun n ↦ n % 2 ≠ 0) hε0 hε1

private lemma not_isSubexpDensity_of_parity_seq {ε : ℝ} (hε0 : 0 < ε) (p : ℕ → Prop)
    [DecidablePred p] {r : ℕ → ℕ} (hr_ge : ∀ k ≥ 2, 4 ≤ r k ∧ k ≤ r k)
    (hpar : ∀ k ≥ 2, p (r k ^ 2)) :
    ¬ IsSubexpDensity (normalizeDensity (ex1Alt p ε)) := by
  let x : ℕ → ℝ := fun k ↦ ex1Sub (r k ^ 2) 5
  let c : ℕ → ℝ := fun k ↦ (((r k : ℝ) ^ 2)) ^ (1 + ε)
  have hsq4 : ∀ k ≥ 2, 4 ≤ r k ^ 2 := fun k hk ↦ by have := (hr_ge k hk).1; nlinarith
  have hsq_pos : ∀ k ≥ 2, (0 : ℝ) < (r k : ℝ) ^ 2 := fun k hk ↦
    pow_pos (Nat.cast_pos.mpr (by have := (hr_ge k hk).1; omega)) 2
  have hsqrt_sq : ∀ k : ℕ, Real.sqrt (((r k ^ 2 : ℕ) : ℝ)) = (r k : ℝ) := fun k ↦ by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hsq_top : Tendsto (fun k : ℕ ↦ r k ^ 2) atTop atTop := tendsto_atTop_atTop.mpr fun N ↦
    ⟨max 2 N, fun k hk ↦ ((le_max_right 2 N).trans (hk.trans
      (hr_ge k ((le_max_left 2 N).trans hk)).2)).trans (by rw [sq]; exact Nat.le_mul_self _)⟩
  have hint_pos : 0 < ∫ t, ex1Alt p ε t := integral_ex1Alt_eq p hε0 ▸ integral_ex1RawH_pos
  have hx_mem : ∀ k ≥ 2, x k ∈ Icc (ex1A (r k ^ 2)) (ex1A (r k ^ 2 + 1)) := fun k hk ↦
    ⟨ex1Sub_zero (r k ^ 2) ▸ ex1Sub_mono (hsq4 k hk) (by omega) (by omega),
      ex1Sub_seven (r k ^ 2) ▸ ex1Sub_mono (hsq4 k hk) (by omega) (by omega)⟩
  let κ : ℝ := (∫ t, ex1RawH t)⁻¹ * ((Real.exp 1 - 1) / 2)
  refine not_isSubexpDensity_of_subinterval_lb (u := fun k ↦ ex1A (r k))
    (v := fun k ↦ ex1A (r k + 1)) (c := c) (isPosProbDensity_normalize_ex1Alt p hε0)
    (tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨2, fun k hk ↦ (ex1Sub_zero (r k ^ 2)).ge.trans
      (ex1Sub_mono (i := 0) (j := 5) (hsq4 k hk) (by omega) (by omega))⟩)
      (tendsto_ex1A_atTop.comp hsq_top)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hgap : ex1Sub (r k ^ 2) 5 - ex1Sub (r k ^ 2) 3 = ex1A (r k) + ex1A (r k + 1) := by
      rw [ex1Sub_five, ex1Sub_three, hsqrt_sq, ex1A_def, ex1A_def, exp_nat_succ]; ring
    have hs3_nn : 0 ≤ ex1Sub (r k ^ 2) 3 := (ex1A_pos _).le.trans
      (ex1Sub_zero (r k ^ 2) ▸ ex1Sub_mono (i := 0) (j := 3) (hsq4 k hk) (by omega) (by omega))
    exact ⟨(ex1A_pos _).le, strictMono_ex1A.monotone (Nat.le_succ _),
      by linarith [(ex1A_pos (r k)).le]⟩
  · filter_upwards [eventually_ge_atTop 2] with k hk
    refine normalizeDensity_pos hint_pos ?_
    rw [ex1Alt_eq_ex1RawP p ε (hsq4 k hk) (hpar k hk) (hx_mem k hk),
      ex1RawP_ex1Sub ε (hsq4 k hk) (by omega), ex1PVert_five]
    exact ex1D_pos ε (by have := hsq4 k hk; omega)
  · filter_upwards [eventually_ge_atTop 2] with k hk y hy
    have hshift_mem : x k - y ∈ Icc (ex1Sub (r k ^ 2) 3) (ex1Sub (r k ^ 2) 4) := by
      dsimp only [x]; rw [ex1Sub_five, ex1Sub_three, ex1Sub_four, hsqrt_sq]
      constructor <;> linarith [ex1A_def (r k) ▸ hy.1,
        (by simpa only [ex1A_def, exp_nat_succ] using hy.2 : y ≤ Real.exp 1 * Real.exp (r k : ℝ)),
        Real.exp_pos (r k : ℝ)]
    have hshift_blk : x k - y ∈ Icc (ex1A (r k ^ 2)) (ex1A (r k ^ 2 + 1)) :=
      ⟨ex1Sub_zero (r k ^ 2) ▸ (ex1Sub_mono (i := 0) (j := 3) (hsq4 k hk) (by omega)
        (by omega)).trans hshift_mem.1, hshift_mem.2.trans (ex1Sub_seven (r k ^ 2) ▸
        ex1Sub_mono (i := 4) (j := 7) (hsq4 k hk) (by omega) (by omega))⟩
    rw [normalizeDensity_def, normalizeDensity_def,
      show ex1Alt p ε (x k - y) = ex1V (r k ^ 2) by
        rw [ex1Alt_eq_ex1RawP p ε (hsq4 k hk) (hpar k hk) hshift_blk,
          ex1RawP_of_mem_Icc_sub ε (hsq4 k hk) (by omega : 3 < 7) hshift_mem,
          ex1PVert_three, ex1PVert_four, segLerp_const],
      show ex1Alt p ε (x k) = ex1D ε (r k ^ 2) by
        rw [ex1Alt_eq_ex1RawP p ε (hsq4 k hk) (hpar k hk) (hx_mem k hk),
          ex1RawP_ex1Sub ε (hsq4 k hk) (by omega), ex1PVert_five], mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (inv_nonneg.mpr hint_pos.le)
    dsimp only [c]; rw [ex1D_def, ex1V_def, Nat.cast_pow]
    calc ((r k : ℝ) ^ 2) ^ (1 + ε) *
          (Real.exp (-((r k : ℝ) ^ 2)) * ((r k : ℝ) ^ 2) ^ (-(3 + ε))) =
        Real.exp (-((r k : ℝ) ^ 2)) *
          (((r k : ℝ) ^ 2) ^ (1 + ε) * ((r k : ℝ) ^ 2) ^ (-(3 + ε))) := by ring
      _ = Real.exp (-((r k : ℝ) ^ 2)) * ((r k : ℝ) ^ 2) ^ ((1 + ε) + -(3 + ε)) := by
        rw [← Real.rpow_add (hsq_pos k hk)]
      _ = Real.exp (-((r k : ℝ) ^ 2)) * ((r k : ℝ) ^ 2) ^ (-((2 : ℕ) : ℝ)) := by
        congr 2; push_cast; ring
      _ = Real.exp (-((r k : ℝ) ^ 2)) * (((r k : ℝ) ^ 2) ^ (2 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (hsq_pos k hk).le, Real.rpow_natCast]
  · have hbase : Tendsto (fun k : ℕ ↦ (r k : ℝ) ^ 2) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_pow] using tendsto_natCast_atTop_atTop.comp hsq_top
    refine tendsto_atTop_mono' atTop ?_ (Filter.Tendsto.const_mul_atTop
      (mul_pos (inv_pos.mpr integral_ex1RawH_pos)
        (by linarith [Real.exp_one_gt_d9] : (0 : ℝ) < (Real.exp 1 - 1) / 2))
      ((tendsto_rpow_atTop hε0).comp hbase))
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hint_lb : κ * ((r k : ℝ) ^ 2)⁻¹ ≤
        ∫ y in Icc (ex1A (r k)) (ex1A (r k + 1)), normalizeDensity (ex1Alt p ε) y := by
      rw [integral_Icc_eq_integral_Ioc]; simp_rw [normalizeDensity_def]
      rw [integral_const_mul, integral_ex1Alt_eq p hε0,
        setIntegral_ex1Alt_Ioc_eq p ε (hr_ge k hk).1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (setIntegral_ex1RawH_Ioc_lb (hr_ge k hk).1)
        (inv_nonneg.mpr integral_ex1RawH_pos.le)
    refine (mul_le_mul_of_nonneg_left hint_lb (Real.rpow_nonneg (hsq_pos k hk).le _)).trans_eq' ?_
    dsimp only [Function.comp_def, κ]
    rw [Real.rpow_add (hsq_pos k hk), Real.rpow_one]
    field_simp [(hsq_pos k hk).ne', integral_ex1RawH_pos.ne']
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by have := (hr_ge k hk).1; omega))

/-- For `0 < ε`, `ex1F ε` is not subexponential (`ex1F ε ∉ 𝒮`). -/
theorem not_isSubexpDensity_ex1F {ε : ℝ} (hε0 : 0 < ε) : ¬ IsSubexpDensity (ex1F ε) :=
  (funext (ex1F_def ε) : ex1F ε = _).symm ▸
    not_isSubexpDensity_of_parity_seq hε0 (fun n ↦ n % 2 = 0)
      (r := fun k ↦ 2 * k) (fun _ _ ↦ ⟨by omega, by omega⟩) (fun k _ ↦ by simp [sq, mul_assoc])
/-- For `0 < ε`, `ex1G ε` is not subexponential (`ex1G ε ∉ 𝒮`). -/
theorem not_isSubexpDensity_ex1G {ε : ℝ} (hε0 : 0 < ε) : ¬ IsSubexpDensity (ex1G ε) :=
  (funext (ex1G_def ε) : ex1G ε = _).symm ▸
    not_isSubexpDensity_of_parity_seq hε0 (fun n ↦ n % 2 ≠ 0)
      (r := fun k ↦ 2 * k + 1) (fun _ _ ↦ ⟨by omega, by omega⟩)
      (fun k _ ↦ by
        have h : (2 * k + 1) ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by ring
        omega)
private lemma not_little_o_of_ex1A_eq {φ ψ : ℝ → ℝ}
    (heq : ∀ n ≥ 4, φ (ex1A n) = ψ (ex1A n) ∧ 0 < ψ (ex1A n)) :
    ¬ Tendsto (fun x ↦ φ x / ψ x) atTop (𝓝 0) := fun h0 ↦
  zero_ne_one (tendsto_nhds_unique (h0.comp (tendsto_ex1A_atTop.comp (tendsto_add_atTop_nat 4)))
    (tendsto_const_nhds.congr fun n ↦ by
      dsimp only [Function.comp_def]; obtain ⟨h1, h2⟩ := heq (n + 4) (by omega)
      rw [h1, div_self h2.ne']))
private lemma ex1FG_at_ex1A {ε : ℝ} (hε0 : 0 < ε) {n : ℕ} (hn : 4 ≤ n) :
    ex1F ε (ex1A n) = ex1G ε (ex1A n) ∧ 0 < ex1G ε (ex1A n) :=
  ⟨by rw [ex1F_def, ex1G_def, normalizeDensity_def, normalizeDensity_def, integral_ex1RawF_eq hε0,
      integral_ex1RawG_eq hε0, ex1RawF_ex1A ε hn, ex1RawG_ex1A ε hn],
   by rw [ex1G_def, normalizeDensity_def, integral_ex1RawG_eq hε0, ex1RawG_ex1A ε hn]
      exact mul_pos (inv_pos.mpr integral_ex1RawH_pos) (ex1V_pos (by omega))⟩
/-- Tail non-domination: `ex1F ε` is not `o(ex1G ε)` as `x → ∞`. -/
theorem ex1F_not_little_o_ex1G {ε : ℝ} (hε0 : 0 < ε) :
    ¬ Tendsto (fun x ↦ ex1F ε x / ex1G ε x) atTop (𝓝 0) :=
  not_little_o_of_ex1A_eq fun _ hn ↦ ex1FG_at_ex1A hε0 hn
/-- Tail non-domination: `ex1G ε` is not `o(ex1F ε)` as `x → ∞`. -/
theorem ex1G_not_little_o_ex1F {ε : ℝ} (hε0 : 0 < ε) :
    ¬ Tendsto (fun x ↦ ex1G ε x / ex1F ε x) atTop (𝓝 0) :=
  not_little_o_of_ex1A_eq fun _ hn ↦
    ⟨(ex1FG_at_ex1A hε0 hn).1.symm, (ex1FG_at_ex1A hε0 hn).1 ▸ (ex1FG_at_ex1A hε0 hn).2⟩
/-- Combined Example 1 core theorem (`ε ∈ (0, 1)`): `ex1F ε` and `ex1G ε` are positive-half
probability densities in `ℒ ∩ 𝒮^c` whose tails do not dominate each other and whose midpoint
mixture `ex1H = (1 / 2) * ex1F ε + (1 / 2) * ex1G ε` belongs to `𝒮`. -/
theorem example1_midpoint_and_components {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPosProbDensity ex1H ∧ IsPosProbDensity (ex1F ε) ∧ IsPosProbDensity (ex1G ε) ∧
      (∀ x, (1 / 2 : ℝ) * ex1F ε x + (1 / 2 : ℝ) * ex1G ε x = ex1H x) ∧
      IsLongTailedFn ex1H ∧ IsSubexpDensity ex1H ∧
      IsLongTailedFn (ex1F ε) ∧ IsLongTailedFn (ex1G ε) ∧
      ¬ IsSubexpDensity (ex1F ε) ∧ ¬ IsSubexpDensity (ex1G ε) ∧
      ¬ Tendsto (fun x ↦ ex1F ε x / ex1G ε x) atTop (𝓝 0) ∧
      ¬ Tendsto (fun x ↦ ex1G ε x / ex1F ε x) atTop (𝓝 0) :=
  ⟨isPosProbDensity_ex1H, isPosProbDensity_ex1F hε0, isPosProbDensity_ex1G hε0,
    ex1H_eq_midpoint hε0, isLongTailedFn_ex1H, isSubexpDensity_ex1H,
    isLongTailedFn_ex1F hε0 hε1, isLongTailedFn_ex1G hε0 hε1,
    not_isSubexpDensity_ex1F hε0, not_isSubexpDensity_ex1G hε0,
    ex1F_not_little_o_ex1G hε0, ex1G_not_little_o_ex1F hε0⟩
/-- Combined Example 1 convolution theorem (`ε ∈ (0, 1)`): `ex1F ε, ex1G ε ∈ ℒ ∩ 𝒮^c` have
incomparable tails, while `ex1F ε ⋆ ex1G ε ∈ 𝒮` and
`(ex1F ε ⋆ ex1G ε) x / (ex1F ε x + ex1G ε x) → 1`. -/
theorem example1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPosProbDensity (ex1F ε) ∧ IsPosProbDensity (ex1G ε) ∧
      IsLongTailedFn (ex1F ε) ∧ IsLongTailedFn (ex1G ε) ∧
      ¬ IsSubexpDensity (ex1F ε) ∧ ¬ IsSubexpDensity (ex1G ε) ∧
      ¬ Tendsto (fun x ↦ ex1F ε x / ex1G ε x) atTop (𝓝 0) ∧
      ¬ Tendsto (fun x ↦ ex1G ε x / ex1F ε x) atTop (𝓝 0) ∧
      IsPosProbDensity (ex1F ε ⋆ ex1G ε) ∧ IsLongTailedFn (ex1F ε ⋆ ex1G ε) ∧
      IsSubexpDensity (ex1F ε ⋆ ex1G ε) ∧
      Tendsto (fun x ↦ (ex1F ε ⋆ ex1G ε) x / (ex1F ε x + ex1G ε x)) atTop (𝓝 1) := by
  have hf := isPosProbDensity_ex1F hε0
  have hg := isPosProbDensity_ex1G hε0
  have hfl := isLongTailedFn_ex1F hε0 hε1
  have hgl := isLongTailedFn_ex1G hε0 hε1
  have hm : IsSubexpDensity (fun x ↦ (1 / 2 : ℝ) * ex1F ε x + (1 - 1 / 2 : ℝ) * ex1G ε x) := by
    have hfun : (fun x ↦ (1 / 2 : ℝ) * ex1F ε x + (1 - 1 / 2 : ℝ) * ex1G ε x) = ex1H := by
      ext x; rw [← ex1H_eq_midpoint hε0]; ring
    exact hfun ▸ isSubexpDensity_ex1H
  have hconv := (lem_conv_sum_i hf hg hfl hgl).1.mpr ⟨1 / 2, by norm_num, hm⟩
  exact ⟨hf, hg, hfl, hgl, not_isSubexpDensity_ex1F hε0, not_isSubexpDensity_ex1G hε0,
    ex1F_not_little_o_ex1G hε0, ex1G_not_little_o_ex1F hε0,
    isPosProbDensity_convolution hf hg, hfl.convolution hgl hf.isProbDensity hg.isProbDensity,
    hconv, (lem_conv_sum_i hf hg hfl hgl).2 hconv⟩
end OscillatingTails
end Papers.arxiv_2308_16727
