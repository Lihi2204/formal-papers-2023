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
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 2 ($\mathcal{L} \cap \mathcal{S}^c \cap \mathcal{D}^c$, $\mathcal{S}$, and Mixture) for
  `arXiv:2308.16727`

Constructs the positive-half piecewise-linear probability densities $f = \mathrm{ex2F}\,\varepsilon$
and $g = \mathrm{ex2G}\,\varepsilon$ ($\varepsilon \in (0, 1)$) and their convex mixture
$h_0 = \mathrm{ex2Mix}\,\varepsilon$ from Section 3 (Example 2) of Muneya Matsui and Toshiro
Watanabe, *On convolution closure properties of subexponentiality approaching from densities*
(`arXiv:2308.16727`), proving $f \in \mathcal{L} \cap \mathcal{S}^c \cap \mathcal{D}^c$,
$g \in \mathcal{S} \cap \mathcal{A}$ (`antitoneOn_ex2G`, `isAsymptoticNonIncreasing_ex2G`,
`isAlmostDecreasing_ex2G`), incomparable tails ($f \neq o(g)$, $g \neq o(f)$),
$h_0 = p f + (1 - p) g \in \mathcal{L} \cap \mathcal{S}^c$ ($p \in (0, 1)$),
$f \ast g \in \mathcal{L} \cap \mathcal{S}^c$ (`example2_convolution`), and the explicit lower
envelope $\mathrm{ex2RawF}\,\varepsilon\,x \ge x^{-1} (\log x)^{-(3+\varepsilon)}$ for
$x \ge e^4$ (`ex2RawF_ge_lowerEnvelope`, `ex2F_ge_lowerEnvelope`, `ex2RawF_lipschitz_on_window`).

## Source correspondence & errata

Formalizes Section 3, Example 2 (, , `main.tex`
lines 918–1129) and the lower-envelope / Lipschitz estimates in Example 4 (lines 1356–1404) of
`arXiv:2308.16727`. Section 3 introductory prose (`main.tex` line 656) remarks that Example 2
recovers $\mathcal{S} \cap \mathcal{D}^c$ via $g$, whereas the constructed $g$ (`main.tex`
lines 942–948, 973–985) is constant on $(a_n, a_{n,3}]$ and linearly decreasing from $w_n$ to
$w_{n+1} < w_n$ on $(a_{n,3}, a_{n+1}]$, hence antitone on $[0, \infty)$ and in
$\mathcal{A} \subseteq \mathcal{D}$ (all Example 2 theorems hold as stated). Also `main.tex`
line 1115 has a minor typo writing $[0, e^{-4}]$ for $[0, e^4]$.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set Asymptotics
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Grid Sequences, Values, and Piecewise-Linear Raw Functions -/

section Definitions

/-- Block left endpoint `a_n = a_{n,0} = exp n`. -/
noncomputable def ex2A (n : ℕ) : ℝ := Real.exp (n : ℝ)
theorem ex2A_def (n : ℕ) : ex2A n = Real.exp (n : ℝ) := by rfl

/-- First interior knot `a_{n,1} = (3 / 2) * exp n`. -/
noncomputable def ex2A1 (n : ℕ) : ℝ := (3 / 2 : ℝ) * Real.exp (n : ℝ)
theorem ex2A1_def (n : ℕ) : ex2A1 n = (3 / 2 : ℝ) * Real.exp (n : ℝ) := by rfl

/-- Mountain-peak knot `a_{n,2} = (1 / 2) * (exp n + exp (n + 1)) - exp (√n)`. -/
noncomputable def ex2A2 (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ)) - Real.exp (Real.sqrt (n : ℝ))
theorem ex2A2_def (n : ℕ) : ex2A2 n =
    (1 / 2 : ℝ) * (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ)) -
      Real.exp (Real.sqrt (n : ℝ)) := by rfl

/-- Third interior knot `a_{n,3} = (1 / 2) * (exp n + exp (n + 1))`. -/
noncomputable def ex2A3 (n : ℕ) : ℝ := (1 / 2 : ℝ) * (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ))
theorem ex2A3_def (n : ℕ) :
    ex2A3 n = (1 / 2 : ℝ) * (Real.exp (n : ℝ) + Real.exp ((n + 1 : ℕ) : ℝ)) := by rfl

/-- Base grid value `w_n = exp (-n) * n^{-(3 + ε)}`. -/
noncomputable def ex2W (ε : ℝ) (n : ℕ) : ℝ := Real.exp (-(n : ℝ)) * (n : ℝ) ^ (-(3 + ε))
theorem ex2W_def (ε : ℝ) (n : ℕ) : ex2W ε n = Real.exp (-(n : ℝ)) * (n : ℝ) ^ (-(3 + ε)) := by rfl

/-- Mountain peak value `v_n = exp (-n) * (n^2)⁻¹`. -/
noncomputable def ex2V (n : ℕ) : ℝ := Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹
theorem ex2V_def (n : ℕ) : ex2V n = Real.exp (-(n : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by rfl

/-- `ex2A n` is strictly positive for every `n`. -/
theorem ex2A_pos (n : ℕ) : 0 < ex2A n := by rw [ex2A_def]; exact Real.exp_pos _

/-- `ex2A` is strictly increasing on `ℕ`. -/
theorem strictMono_ex2A : StrictMono ex2A := fun _ _ h ↦ by
  rw [ex2A_def, ex2A_def]; exact Real.exp_lt_exp.mpr (Nat.cast_lt.mpr h)

/-- `ex2A n → ∞` as `n → ∞`. -/
theorem tendsto_ex2A_atTop : Tendsto ex2A atTop atTop :=
  Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop

private lemma exp_succ_eq (n : ℕ) : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (n : ℝ) := by
  rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma rpow_neg_nat_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ k)⁻¹ = x ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

/-- `a_n < a_{n,1}` for every `n`. -/
theorem ex2A_lt_ex2A1 (n : ℕ) : ex2A n < ex2A1 n := by
  rw [ex2A_def, ex2A1_def]; linarith [Real.exp_pos (n : ℝ)]

private lemma sqrt_le_half_of_ge_four {n : ℕ} (hn : 4 ≤ n) : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma ex2A2_sub_ex2A1_lb {n : ℕ} (hn : 4 ≤ n) :
    ((Real.exp 1 - 2) / 4) * Real.exp (n : ℝ) ≤ ex2A2 n - ex2A1 n := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hdiff : (2 : ℝ) ≤ (n : ℝ) - Real.sqrt (n : ℝ) := by linarith [sqrt_le_half_of_ge_four hn]
  have hexp2 : (7 : ℝ) ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have h1 : (1 : ℝ) ≤ ((Real.exp 1 - 2) / 4) * Real.exp ((n : ℝ) - Real.sqrt (n : ℝ)) :=
    (by nlinarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ ((Real.exp 1 - 2) / 4) * Real.exp 2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiff) (by linarith [Real.exp_one_gt_two]))
  have h2 : Real.exp (Real.sqrt (n : ℝ)) ≤ ((Real.exp 1 - 2) / 4) * Real.exp (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (Real.sqrt (n : ℝ))).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, sub_add_cancel] at hmul
  rw [ex2A2_def, ex2A1_def, exp_succ_eq]; linarith

private lemma ex2A2_sub_ex2A1_ge_eighth {n : ℕ} (hn : 4 ≤ n) :
    (1 / 8 : ℝ) * Real.exp (n : ℝ) ≤ ex2A2 n - ex2A1 n :=
  (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le).trans
    (ex2A2_sub_ex2A1_lb hn)

/-- `a_{n,1} < a_{n,2}` for all `n ≥ 4`. -/
theorem ex2A1_lt_ex2A2 {n : ℕ} (hn : 4 ≤ n) : ex2A1 n < ex2A2 n :=
  lt_of_sub_pos ((mul_pos (by linarith [Real.exp_one_gt_two]) (Real.exp_pos _)).trans_le
    (ex2A2_sub_ex2A1_lb hn))

private lemma ex2A3_sub_ex2A2 (n : ℕ) : ex2A3 n - ex2A2 n = Real.exp (Real.sqrt (n : ℝ)) := by
  rw [ex2A3_def, ex2A2_def]; ring

/-- `a_{n,2} < a_{n,3}` for every `n`. -/
theorem ex2A2_lt_ex2A3 (n : ℕ) : ex2A2 n < ex2A3 n := by
  linarith [ex2A3_sub_ex2A2 n, Real.exp_pos (Real.sqrt (n : ℝ))]

private lemma ex2A_succ_sub_ex2A3 (n : ℕ) :
    ex2A (n + 1) - ex2A3 n = ((Real.exp 1 - 1) / 2) * Real.exp (n : ℝ) := by
  rw [ex2A_def, ex2A3_def, exp_succ_eq]; ring

/-- `a_{n,3} < a_{n+1}` for every `n`. -/
theorem ex2A3_lt_ex2A_succ (n : ℕ) : ex2A3 n < ex2A (n + 1) :=
  lt_of_sub_pos ((mul_pos (by linarith [Real.exp_one_gt_two]) (Real.exp_pos _)).trans_eq
    (ex2A_succ_sub_ex2A3 n).symm)

private lemma ex2A_lt_ex2A3 {n : ℕ} (hn : 4 ≤ n) : ex2A n < ex2A3 n :=
  (ex2A_lt_ex2A1 n).trans ((ex2A1_lt_ex2A2 hn).trans (ex2A2_lt_ex2A3 n))

private lemma ex2A1_lt_ex2A_succ {n : ℕ} (hn : 4 ≤ n) : ex2A1 n < ex2A (n + 1) :=
  (ex2A1_lt_ex2A2 hn).trans ((ex2A2_lt_ex2A3 n).trans (ex2A3_lt_ex2A_succ n))

/-- `ex2W ε n` is strictly positive for `n ≥ 1`. -/
theorem ex2W_pos (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < ex2W ε n := by
  rw [ex2W_def]
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)

/-- `ex2W ε n` is nonnegative for every `n`. -/
theorem ex2W_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ ex2W ε n := by
  rw [ex2W_def]; exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- `ex2V n` is strictly positive for `n ≥ 1`. -/
theorem ex2V_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ex2V n := by
  rw [ex2V_def]; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity

private lemma ex2W_anti {ε : ℝ} (hε : -3 ≤ ε) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ex2W ε n ≤ ex2W ε m := by
  rw [ex2W_def, ex2W_def]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
    (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmn) (by linarith))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.exp_pos _).le

/-- Strict peak inequality `ex2W ε n < ex2V n` for `n ≥ 2` and `0 ≤ ε`. -/
theorem ex2W_lt_ex2V {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 2 ≤ n) : ex2W ε n < ex2V n := by
  rw [ex2W_def, ex2V_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [rpow_neg_nat_eq (zero_lt_one.trans hn1).le 2, Nat.cast_ofNat]
  exact mul_lt_mul_of_pos_left ((Real.rpow_lt_rpow_left_iff hn1).mpr (by linarith)) (Real.exp_pos _)

/-- Unnormalized piecewise-linear function vanishing on `(-∞, 0)`, constant `ex2W ε 4` on
`[0, e^4]`, and on each block `(a_n, a_{n+1}]` (`n ≥ 4`) connecting `(a_n, w_n) → (a_{n,1}, w_n) →
(a_{n,2}, v_n) → (a_{n,3}, w_n) → (a_{n+1}, w_{n+1})`. -/
noncomputable def ex2RawF (ε : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex2A 4 then ex2W ε 4 else
    let n := Nat.floor (Real.log x)
    if x ≤ ex2A1 n then ex2W ε n
    else if x ≤ ex2A2 n then segLerp (ex2A1 n) (ex2A2 n) (ex2W ε n) (ex2V n) x
    else if x ≤ ex2A3 n then segLerp (ex2A2 n) (ex2A3 n) (ex2V n) (ex2W ε n) x
    else segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x
theorem ex2RawF_def (ε : ℝ) (x : ℝ) :
    ex2RawF ε x = if x < 0 then 0 else if x ≤ ex2A 4 then ex2W ε 4 else
      let n := Nat.floor (Real.log x)
      if x ≤ ex2A1 n then ex2W ε n
      else if x ≤ ex2A2 n then segLerp (ex2A1 n) (ex2A2 n) (ex2W ε n) (ex2V n) x
      else if x ≤ ex2A3 n then segLerp (ex2A2 n) (ex2A3 n) (ex2V n) (ex2W ε n) x
      else segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x := by rfl

/-- Unnormalized piecewise-linear function vanishing on `(-∞, 0)`, constant `ex2W ε 4` on
`[0, e^4]`, and on each block `(a_n, a_{n+1}]` (`n ≥ 4`) equal to `w_n` on `(a_n, a_{n,3}]` and
linearly interpolating from `w_n` to `w_{n+1}` on `(a_{n,3}, a_{n+1}]`. -/
noncomputable def ex2RawG (ε : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ ex2A 4 then ex2W ε 4 else
    let n := Nat.floor (Real.log x)
    if x ≤ ex2A3 n then ex2W ε n
    else segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x
theorem ex2RawG_def (ε : ℝ) (x : ℝ) :
    ex2RawG ε x = if x < 0 then 0 else if x ≤ ex2A 4 then ex2W ε 4 else
      let n := Nat.floor (Real.log x)
      if x ≤ ex2A3 n then ex2W ε n
      else segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x := by rfl

/-- Pointwise average `h(x) = (ex2RawF ε x + ex2RawG ε x) / 2` of the raw functions. -/
noncomputable def ex2RawH (ε : ℝ) (x : ℝ) : ℝ := (ex2RawF ε x + ex2RawG ε x) / 2
theorem ex2RawH_def (ε : ℝ) (x : ℝ) : ex2RawH ε x = (ex2RawF ε x + ex2RawG ε x) / 2 := by rfl

/-- Normalized probability density `normalizeDensity (ex2RawF ε)` on `[0, ∞)`. -/
noncomputable def ex2F (ε : ℝ) (x : ℝ) : ℝ := normalizeDensity (ex2RawF ε) x
theorem ex2F_def (ε : ℝ) (x : ℝ) : ex2F ε x = normalizeDensity (ex2RawF ε) x := by rfl

/-- Normalized probability density `normalizeDensity (ex2RawG ε)` on `[0, ∞)`. -/
noncomputable def ex2G (ε : ℝ) (x : ℝ) : ℝ := normalizeDensity (ex2RawG ε) x
theorem ex2G_def (ε : ℝ) (x : ℝ) : ex2G ε x = normalizeDensity (ex2RawG ε) x := by rfl

/-- Convex mixture weight `(∫ ex2RawF ε) / ((∫ ex2RawF ε) + (∫ ex2RawG ε))`. -/
noncomputable def ex2MixP (ε : ℝ) : ℝ :=
  (∫ t, ex2RawF ε t) / ((∫ t, ex2RawF ε t) + (∫ t, ex2RawG ε t))
theorem ex2MixP_def (ε : ℝ) :
    ex2MixP ε = (∫ t, ex2RawF ε t) / ((∫ t, ex2RawF ε t) + (∫ t, ex2RawG ε t)) := by rfl

/-- Convex mixture density `ex2MixP ε * ex2F ε x + (1 - ex2MixP ε) * ex2G ε x`. -/
noncomputable def ex2Mix (ε : ℝ) (x : ℝ) : ℝ := ex2MixP ε * ex2F ε x + (1 - ex2MixP ε) * ex2G ε x
theorem ex2Mix_def (ε : ℝ) (x : ℝ) :
    ex2Mix ε x = ex2MixP ε * ex2F ε x + (1 - ex2MixP ε) * ex2G ε x := by rfl

private lemma floor_log_eq_of_mem_Ico {n : ℕ} {x : ℝ} (hx : x ∈ Ico (ex2A n) (ex2A (n + 1))) :
    Nat.floor (Real.log x) = n := by
  have hx_pos : 0 < x := (ex2A_pos n).trans_le hx.1
  have hlog_ge : (n : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (by simpa only [ex2A_def] using hx.1)
  have hlog_lt : Real.log x < ((n + 1 : ℕ) : ℝ) :=
    (Real.log_lt_iff_lt_exp hx_pos).mpr (by simpa only [ex2A_def] using hx.2)
  rw [Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hlog_ge)]
  exact ⟨hlog_ge, by simpa only [Nat.cast_add, Nat.cast_one] using hlog_lt⟩

private lemma ex2RawF_of_neg (ε : ℝ) {x : ℝ} (hx : x < 0) : ex2RawF ε x = 0 := by
  rw [ex2RawF_def, ite_eq_left hx]

private lemma ex2RawG_of_neg (ε : ℝ) {x : ℝ} (hx : x < 0) : ex2RawG ε x = 0 := by
  rw [ex2RawG_def, ite_eq_left hx]

private lemma ex2RawF_of_mem_Icc_init (ε : ℝ) {x : ℝ} (hx : x ∈ Icc 0 (ex2A 4)) :
    ex2RawF ε x = ex2W ε 4 := by rw [ex2RawF_def, ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

private lemma ex2RawG_of_mem_Icc_init (ε : ℝ) {x : ℝ} (hx : x ∈ Icc 0 (ex2A 4)) :
    ex2RawG ε x = ex2W ε 4 := by rw [ex2RawG_def, ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

private lemma ex2RawF_Ico (ε : ℝ) {n : ℕ} {x : ℝ} (h4 : ex2A 4 < x)
    (hx : x ∈ Ico (ex2A n) (ex2A (n + 1))) :
    ex2RawF ε x = if x ≤ ex2A1 n then ex2W ε n
      else if x ≤ ex2A2 n then segLerp (ex2A1 n) (ex2A2 n) (ex2W ε n) (ex2V n) x
      else if x ≤ ex2A3 n then segLerp (ex2A2 n) (ex2A3 n) (ex2V n) (ex2W ε n) x
      else segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x := by
  rw [ex2RawF_def, ite_eq_right (not_lt.mpr ((ex2A_pos 4).trans h4).le),
    ite_eq_right (not_le.mpr h4)]; dsimp only; rw [floor_log_eq_of_mem_Ico hx]

private lemma ex2RawG_Ico (ε : ℝ) {n : ℕ} {x : ℝ} (h4 : ex2A 4 < x)
    (hx : x ∈ Ico (ex2A n) (ex2A (n + 1))) :
    ex2RawG ε x = if x ≤ ex2A3 n then ex2W ε n
      else segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x := by
  rw [ex2RawG_def, ite_eq_right (not_lt.mpr ((ex2A_pos 4).trans h4).le),
    ite_eq_right (not_le.mpr h4)]; dsimp only; rw [floor_log_eq_of_mem_Ico hx]

private lemma ex2RawF_of_mem_Icc_1 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A n) (ex2A1 n)) : ex2RawF ε x = ex2W ε n := by
  by_cases hle : x ≤ ex2A 4
  · rw [ex2RawF_of_mem_Icc_init ε ⟨((ex2A_pos n).trans_le hx.1).le, hle⟩,
      strictMono_ex2A.injective (le_antisymm (hx.1.trans hle) (strictMono_ex2A.monotone hn))]
  · rw [ex2RawF_Ico ε (not_le.mp hle) ⟨hx.1, hx.2.trans_lt (ex2A1_lt_ex2A_succ hn)⟩,
      ite_eq_left hx.2]

private lemma ex2RawF_of_mem_Icc_2 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A1 n) (ex2A2 n)) :
    ex2RawF ε x = segLerp (ex2A1 n) (ex2A2 n) (ex2W ε n) (ex2V n) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ex2RawF_of_mem_Icc_1 ε hn ⟨(ex2A_lt_ex2A1 n).le, le_rfl⟩, segLerp_left]
  · rw [ex2RawF_Ico ε ((strictMono_ex2A.monotone hn).trans_lt ((ex2A_lt_ex2A1 n).trans hgt))
      ⟨(ex2A_lt_ex2A1 n).le.trans hgt.le,
        hx.2.trans_lt ((ex2A2_lt_ex2A3 n).trans (ex2A3_lt_ex2A_succ n))⟩,
      ite_eq_right (not_le.mpr hgt), ite_eq_left hx.2]

private lemma ex2RawF_of_mem_Icc_3 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A2 n) (ex2A3 n)) :
    ex2RawF ε x = segLerp (ex2A2 n) (ex2A3 n) (ex2V n) (ex2W ε n) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ex2RawF_of_mem_Icc_2 ε hn ⟨(ex2A1_lt_ex2A2 hn).le, le_rfl⟩,
      segLerp_right (ex2A1_lt_ex2A2 hn).ne, segLerp_left]
  · have ha1 : ex2A1 n < x := (ex2A1_lt_ex2A2 hn).trans hgt
    rw [ex2RawF_Ico ε ((strictMono_ex2A.monotone hn).trans_lt ((ex2A_lt_ex2A1 n).trans ha1))
      ⟨(ex2A_lt_ex2A1 n).le.trans ha1.le, hx.2.trans_lt (ex2A3_lt_ex2A_succ n)⟩,
      ite_eq_right (not_le.mpr ha1), ite_eq_right (not_le.mpr hgt), ite_eq_left hx.2]

private lemma ex2RawF_of_mem_Icc_4 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A3 n) (ex2A (n + 1))) :
    ex2RawF ε x = segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ex2RawF_of_mem_Icc_3 ε hn ⟨(ex2A2_lt_ex2A3 n).le, le_rfl⟩,
      segLerp_right (ex2A2_lt_ex2A3 n).ne, segLerp_left]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [ex2RawF_of_mem_Icc_1 ε (by omega : 4 ≤ n + 1) ⟨le_rfl, (ex2A_lt_ex2A1 (n + 1)).le⟩,
        segLerp_right (ex2A3_lt_ex2A_succ n).ne]
    · have ha1 : ex2A1 n < x := (ex2A1_lt_ex2A2 hn).trans ((ex2A2_lt_ex2A3 n).trans hgt)
      rw [ex2RawF_Ico ε ((strictMono_ex2A.monotone hn).trans_lt ((ex2A_lt_ex2A1 n).trans ha1))
        ⟨(ex2A_lt_ex2A1 n).le.trans ha1.le, hlt⟩, ite_eq_right (not_le.mpr ha1),
        ite_eq_right (not_le.mpr ((ex2A2_lt_ex2A3 n).trans hgt)), ite_eq_right (not_le.mpr hgt)]

private lemma ex2RawG_of_mem_Icc_13 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A n) (ex2A3 n)) : ex2RawG ε x = ex2W ε n := by
  by_cases hle : x ≤ ex2A 4
  · rw [ex2RawG_of_mem_Icc_init ε ⟨((ex2A_pos n).trans_le hx.1).le, hle⟩,
      strictMono_ex2A.injective (le_antisymm (hx.1.trans hle) (strictMono_ex2A.monotone hn))]
  · rw [ex2RawG_Ico ε (not_le.mp hle) ⟨hx.1, hx.2.trans_lt (ex2A3_lt_ex2A_succ n)⟩,
      ite_eq_left hx.2]

private lemma ex2RawG_of_mem_Icc_4 (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A3 n) (ex2A (n + 1))) :
    ex2RawG ε x = segLerp (ex2A3 n) (ex2A (n + 1)) (ex2W ε n) (ex2W ε (n + 1)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [ex2RawG_of_mem_Icc_13 ε hn ⟨(ex2A_lt_ex2A3 hn).le, le_rfl⟩, segLerp_left]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [ex2RawG_of_mem_Icc_13 ε (by omega : 4 ≤ n + 1) ⟨le_rfl, (ex2A_lt_ex2A3 (by omega)).le⟩,
        segLerp_right (ex2A3_lt_ex2A_succ n).ne]
    · rw [ex2RawG_Ico ε ((strictMono_ex2A.monotone hn).trans_lt ((ex2A_lt_ex2A3 hn).trans hgt))
        ⟨(ex2A_lt_ex2A3 hn).le.trans hgt.le, hlt⟩, ite_eq_right (not_le.mpr hgt)]

private lemma ex2RawG_le_ex2RawF {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : ex2RawG ε x ≤ ex2RawF ε x := by
  by_cases hx0 : x < 0
  · rw [ex2RawG_of_neg ε hx0, ex2RawF_of_neg ε hx0]
  · push Not at hx0
    by_cases hxe : x ≤ ex2A 4
    · rw [ex2RawG_of_mem_Icc_init ε ⟨hx0, hxe⟩, ex2RawF_of_mem_Icc_init ε ⟨hx0, hxe⟩]
    · obtain ⟨n, hn, hxn⟩ :=
        exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop 4 (not_le.mp hxe)
      have hlt_v : ex2W ε n ≤ ex2V n := (ex2W_lt_ex2V hε (by omega)).le
      rcases le_total x (ex2A3 n) with h3 | h3
      · rw [ex2RawG_of_mem_Icc_13 ε hn ⟨hxn.1.le, h3⟩]
        rcases le_total x (ex2A1 n) with h1 | h1
        · rw [ex2RawF_of_mem_Icc_1 ε hn ⟨hxn.1.le, h1⟩]
        · rcases le_total x (ex2A2 n) with h2 | h2
          · rw [ex2RawF_of_mem_Icc_2 ε hn ⟨h1, h2⟩]
            simpa only [min_eq_left hlt_v] using
              segLerp_ge_min (ex2A1_lt_ex2A2 hn) (va := ex2W ε n) (vb := ex2V n) ⟨h1, h2⟩
          · rw [ex2RawF_of_mem_Icc_3 ε hn ⟨h2, h3⟩]
            simpa only [min_eq_right hlt_v] using
              segLerp_ge_min (ex2A2_lt_ex2A3 n) (va := ex2V n) (vb := ex2W ε n) ⟨h2, h3⟩
      · rw [ex2RawG_of_mem_Icc_4 ε hn ⟨h3, hxn.2⟩, ex2RawF_of_mem_Icc_4 ε hn ⟨h3, hxn.2⟩]

private lemma ex2RawG_bounds_on_block {ε : ℝ} (hε : -3 ≤ ε) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A n) (ex2A (n + 1))) :
    ex2W ε (n + 1) ≤ ex2RawG ε x ∧ ex2RawG ε x ≤ ex2W ε n := by
  have hanti : ex2W ε (n + 1) ≤ ex2W ε n := ex2W_anti hε (by omega) (Nat.le_succ n)
  rcases le_total x (ex2A3 n) with hle | hge
  · rw [ex2RawG_of_mem_Icc_13 ε hn ⟨hx.1, hle⟩]; exact ⟨hanti, le_rfl⟩
  · rw [ex2RawG_of_mem_Icc_4 ε hn ⟨hge, hx.2⟩]
    exact ⟨by simpa only [min_eq_right hanti] using
        segLerp_ge_min (ex2A3_lt_ex2A_succ n) (va := ex2W ε n) (vb := ex2W ε (n + 1)) ⟨hge, hx.2⟩,
      by simpa only [max_eq_left hanti] using
        segLerp_le_max (ex2A3_lt_ex2A_succ n) (va := ex2W ε n) (vb := ex2W ε (n + 1)) ⟨hge, hx.2⟩⟩

/-- Block lower bound `ex2W ε (n + 1) ≤ ex2RawF ε x` for `x ∈ (a_n, a_{n+1}]` (`n ≥ 4`, `0 ≤ ε`). -/
theorem ex2RawF_ge_on_block {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Ioc (ex2A n) (ex2A (n + 1))) : ex2W ε (n + 1) ≤ ex2RawF ε x :=
  (ex2RawG_bounds_on_block (by linarith) hn (Ioc_subset_Icc_self hx)).1.trans
    (ex2RawG_le_ex2RawF hε x)

private lemma antitoneOn_ex2RawG {ε : ℝ} (hε : -3 ≤ ε) : AntitoneOn (ex2RawG ε) (Ici 0) := by
  intro x hx y hy hxy
  by_cases hxe : x ≤ ex2A 4
  · rw [ex2RawG_of_mem_Icc_init ε ⟨hx, hxe⟩]
    by_cases hye : y ≤ ex2A 4
    · rw [ex2RawG_of_mem_Icc_init ε ⟨hy, hye⟩]
    · obtain ⟨n, hn, hyn⟩ :=
        exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop 4 (not_le.mp hye)
      exact (ex2RawG_bounds_on_block hε hn (Ioc_subset_Icc_self hyn)).2.trans
        (ex2W_anti hε (by omega) hn)
  · obtain ⟨m, hm, hxm⟩ :=
      exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop 4 (not_le.mp hxe)
    obtain ⟨n, hn, hyn⟩ := exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop 4
      ((not_le.mp hxe).trans_le hxy)
    have hmn : m ≤ n := by by_contra! hlt; linarith [strictMono_ex2A.monotone hlt, hxm.1, hyn.2]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rcases le_total x (ex2A3 m) with hx3 | h3x
      · rw [ex2RawG_of_mem_Icc_13 ε hm ⟨hxm.1.le, hx3⟩]
        exact (ex2RawG_bounds_on_block hε hm (Ioc_subset_Icc_self hyn)).2
      · rw [ex2RawG_of_mem_Icc_4 ε hm ⟨h3x, hxm.2⟩,
          ex2RawG_of_mem_Icc_4 ε hm ⟨h3x.trans hxy, hyn.2⟩]
        exact segLerp_antitoneOn (ex2A3_lt_ex2A_succ m) (ex2W_anti hε (by omega) (Nat.le_succ m))
          ⟨h3x, hxm.2⟩ ⟨h3x.trans hxy, hyn.2⟩ hxy
    · exact ((ex2RawG_bounds_on_block hε hn (Ioc_subset_Icc_self hyn)).2.trans
        (ex2W_anti hε (by omega) hlt)).trans
        (ex2RawG_bounds_on_block hε hm (Ioc_subset_Icc_self hxm)).1

private lemma ex2RawG_pos {ε : ℝ} (hε : -3 ≤ ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex2RawG ε x := by
  by_cases hxe : x ≤ ex2A 4
  · rw [ex2RawG_of_mem_Icc_init ε ⟨hx, hxe⟩]; exact ex2W_pos ε (by omega)
  · obtain ⟨n, hn, hxn⟩ :=
      exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop 4 (not_le.mp hxe)
    exact (ex2W_pos ε (by omega)).trans_le
      (ex2RawG_bounds_on_block hε hn (Ioc_subset_Icc_self hxn)).1

private lemma ex2RawG_nonneg {ε : ℝ} (hε : -3 ≤ ε) (x : ℝ) : 0 ≤ ex2RawG ε x :=
  if hx : x < 0 then (ex2RawG_of_neg ε hx).ge else (ex2RawG_pos hε (not_lt.mp hx)).le

/-- `ex2RawF ε x` is strictly positive for all `x ≥ 0` when `0 ≤ ε`. -/
theorem ex2RawF_pos {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex2RawF ε x :=
  (ex2RawG_pos (by linarith) hx).trans_le (ex2RawG_le_ex2RawF hε x)

/-- `ex2RawF ε` is pointwise nonnegative on `ℝ` when `0 ≤ ε`. -/
theorem ex2RawF_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : 0 ≤ ex2RawF ε x :=
  if hx : x < 0 then (ex2RawF_of_neg ε hx).ge else (ex2RawF_pos hε (not_lt.mp hx)).le

private lemma measurable_of_zero_Iio {f : ℝ → ℝ} (hneg : ∀ x < 0, f x = 0)
    (hici : Measurable (fun x ↦ f (max 0 x))) : Measurable f := by
  have heq : f = fun x ↦ if x < 0 then 0 else f (max 0 x) := by
    ext x; by_cases hx : x < 0
    · rw [ite_eq_left hx, hneg x hx]
    · rw [ite_eq_right hx, max_eq_right (not_lt.mp hx)]
  rw [heq]; exact Measurable.ite measurableSet_Iio measurable_const hici

private lemma measurable_ex2RawG {ε : ℝ} (hε : -3 ≤ ε) : Measurable (ex2RawG ε) :=
  measurable_of_zero_Iio (fun _ hx ↦ ex2RawG_of_neg ε hx)
    (Antitone.measurable fun _ _ hxy ↦
      antitoneOn_ex2RawG hε (le_max_left 0 _) (le_max_left 0 _) (max_le_max_left 0 hxy))

private lemma continuousOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn f (Icc a b)) (h2 : ContinuousOn f (Icc b c)) : ContinuousOn f (Icc a c) := by
  intro x hx; rcases lt_trichotomy x b with hxb | rfl | hbx
  · exact (h1 x ⟨hx.1, hxb.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hxb, fun _ hy ↦ ⟨hy.2.1, hy.1.le⟩⟩)
  · rw [← Icc_union_Icc_eq_Icc hab hbc]; exact (h1 x ⟨hab, le_rfl⟩).union (h2 x ⟨le_rfl, hbc⟩)
  · exact (h2 x ⟨hbx.le, hx.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, hbx, fun _ hy ↦ ⟨hy.1.le, hy.2.2⟩⟩)

private lemma continuousOn_ex2RawF_block (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    ContinuousOn (ex2RawF ε) (Icc (ex2A n) (ex2A (n + 1))) :=
  continuousOn_Icc_union (ex2A_lt_ex2A3 hn).le (ex2A3_lt_ex2A_succ n).le
    (continuousOn_Icc_union ((ex2A_lt_ex2A1 n).trans (ex2A1_lt_ex2A2 hn)).le (ex2A2_lt_ex2A3 n).le
      (continuousOn_Icc_union (ex2A_lt_ex2A1 n).le (ex2A1_lt_ex2A2 hn).le
        (continuousOn_const.congr fun _ hx ↦ ex2RawF_of_mem_Icc_1 ε hn hx)
        ((continuous_segLerp _ _ _ _).continuousOn.congr fun _ hx ↦ ex2RawF_of_mem_Icc_2 ε hn hx))
      ((continuous_segLerp _ _ _ _).continuousOn.congr fun _ hx ↦ ex2RawF_of_mem_Icc_3 ε hn hx))
    ((continuous_segLerp _ _ _ _).continuousOn.congr fun _ hx ↦ ex2RawF_of_mem_Icc_4 ε hn hx)

private lemma continuousOn_ex2RawF_Icc_zero (ε : ℝ) :
    ∀ k : ℕ, ContinuousOn (ex2RawF ε) (Icc 0 (ex2A (k + 4)))
  | 0 => continuousOn_const.congr fun _ hx ↦ ex2RawF_of_mem_Icc_init ε hx
  | k + 1 => by
      rw [show k + 1 + 4 = (k + 4) + 1 by omega]
      exact continuousOn_Icc_union (ex2A_pos (k + 4)).le (strictMono_ex2A.monotone (Nat.le_succ _))
        (continuousOn_ex2RawF_Icc_zero ε k) (continuousOn_ex2RawF_block ε (by omega))

/-- `ex2RawF ε` is Borel measurable on `ℝ`. -/
theorem measurable_ex2RawF (ε : ℝ) : Measurable (ex2RawF ε) := by
  have hcont_ici : ContinuousOn (ex2RawF ε) (Ici 0) := fun x hx ↦ by
    obtain ⟨k, hk⟩ :=
      (tendsto_atTop.mp (tendsto_ex2A_atTop.comp (tendsto_add_atTop_nat 4)) (x + 1)).exists
    have hlt : x < ex2A (k + 4) := by dsimp only [Function.comp_apply] at hk; linarith
    exact (continuousOn_ex2RawF_Icc_zero ε k x ⟨hx, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (ex2A (k + 4)), isOpen_Iio, hlt, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  exact measurable_of_zero_Iio (fun _ hx ↦ ex2RawF_of_neg ε hx)
    (hcont_ici.comp_continuous (continuous_const.max continuous_id)
      (fun _ ↦ le_max_left 0 _)).measurable

end Definitions

/-! ### 2. Block Integrals, Normalization, and Convex Mixture -/

section IntegralsAndMixture

private lemma ex2RawF_le_ex2V_on_block {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (ex2A n) (ex2A (n + 1))) : ex2RawF ε x ≤ ex2V n := by
  have hw_le_v : ex2W ε n ≤ ex2V n := (ex2W_lt_ex2V hε (by omega)).le
  have hw1_le_w : ex2W ε (n + 1) ≤ ex2W ε n := ex2W_anti (by linarith) (by omega) (Nat.le_succ n)
  rcases le_total x (ex2A1 n) with h1 | h1
  · rw [ex2RawF_of_mem_Icc_1 ε hn ⟨hx.1, h1⟩]; exact hw_le_v
  · rcases le_total x (ex2A2 n) with h2 | h2
    · rw [ex2RawF_of_mem_Icc_2 ε hn ⟨h1, h2⟩]
      simpa only [max_eq_right hw_le_v] using
        segLerp_le_max (ex2A1_lt_ex2A2 hn) (va := ex2W ε n) (vb := ex2V n) ⟨h1, h2⟩
    · rcases le_total x (ex2A3 n) with h3 | h3
      · rw [ex2RawF_of_mem_Icc_3 ε hn ⟨h2, h3⟩]
        simpa only [max_eq_left hw_le_v] using
          segLerp_le_max (ex2A2_lt_ex2A3 n) (va := ex2V n) (vb := ex2W ε n) ⟨h2, h3⟩
      · rw [ex2RawF_of_mem_Icc_4 ε hn ⟨h3, hx.2⟩]
        exact (segLerp_le_max (ex2A3_lt_ex2A_succ n) (va := ex2W ε n) (vb := ex2W ε (n + 1))
          ⟨h3, hx.2⟩).trans (by rw [max_eq_left hw1_le_w]; exact hw_le_v)

private lemma integrableOn_ex2RawF_Ioc (ε : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn (ex2RawF ε) (Ioc (ex2A n) (ex2A (n + 1))) volume :=
  (continuousOn_ex2RawF_block ε hn).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma setIntegral_ex2RawF_Ioc_le {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 4 ≤ n) :
    ∫ x in Ioc (ex2A n) (ex2A (n + 1)), ex2RawF ε x ≤ (Real.exp 1 - 1) * (((n : ℝ) ^ 2)⁻¹) := by
  refine (setIntegral_mono_on (integrableOn_ex2RawF_Ioc ε hn)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
    fun x hx ↦ ex2RawF_le_ex2V_on_block hε hn (Ioc_subset_Icc_self hx)).trans_eq ?_
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (strictMono_ex2A.monotone (Nat.le_succ n))),
    smul_eq_mul, ex2A_def, ex2A_def, exp_succ_eq, ex2V_def]
  linear_combination ((Real.exp 1 - 1) * ((n : ℝ) ^ 2)⁻¹) * exp_neg_mul_exp (n : ℝ)

/-- `ex2RawF ε` is Lebesgue integrable on `ℝ` when `0 ≤ ε`. -/
theorem integrable_ex2RawF {ε : ℝ} (hε : 0 ≤ ε) : Integrable (ex2RawF ε) volume :=
  integrable_of_block_sum (measurable_ex2RawF ε) (ex2RawF_nonneg hε)
    (fun _ hx ↦ ex2RawF_of_neg ε hx) strictMono_ex2A tendsto_ex2A_atTop (ex2A_pos 4).le
    (continuousOn_ex2RawF_Icc_zero ε 0).integrableOn_Icc (fun _ hn ↦ integrableOn_ex2RawF_Ioc ε hn)
    (Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun x _ ↦ ex2RawF_nonneg hε x)
      (fun n ↦ setIntegral_ex2RawF_Ioc_le hε (Nat.le_add_left 4 n))
      (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective 4)).mul_left (Real.exp 1 - 1)))

private lemma integrable_ex2RawG {ε : ℝ} (hε : 0 ≤ ε) : Integrable (ex2RawG ε) volume :=
  (integrable_ex2RawF hε).mono' (measurable_ex2RawG (by linarith)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (ex2RawG_nonneg (by linarith) x)]; exact ex2RawG_le_ex2RawF hε x)

private lemma integral_pos_of_init_eq_ex2W4 {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_nn : ∀ x, 0 ≤ f x) {ε : ℝ} (hf_init : ∀ x ∈ Icc 0 (ex2A 4), f x = ex2W ε 4) :
    0 < ∫ t, f t := by
  have hinit : 0 < ∫ x in Icc 0 (ex2A 4), f x := by
    rw [setIntegral_congr_fun measurableSet_Icc hf_init, setIntegral_const, Measure.real,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (ex2A_pos 4).le, smul_eq_mul]
    exact mul_pos (ex2A_pos 4) (ex2W_pos ε (by omega))
  exact hinit.trans_le (setIntegral_le_integral hf_int (Eventually.of_forall hf_nn))

/-- Total integral `∫ t, ex2RawF ε t` is strictly positive when `0 ≤ ε`. -/
theorem integral_ex2RawF_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < ∫ t, ex2RawF ε t :=
  integral_pos_of_init_eq_ex2W4 (integrable_ex2RawF hε) (ex2RawF_nonneg hε)
    (fun _ hx ↦ ex2RawF_of_mem_Icc_init ε hx)

private lemma integral_ex2RawG_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < ∫ t, ex2RawG ε t :=
  integral_pos_of_init_eq_ex2W4 (integrable_ex2RawG hε) (ex2RawG_nonneg (by linarith))
    (fun _ hx ↦ ex2RawG_of_mem_Icc_init ε hx)

/-- `ex2F ε` is a positive-half probability density when `0 ≤ ε`. -/
theorem isPosProbDensity_ex2F {ε : ℝ} (hε : 0 ≤ ε) : IsPosProbDensity (ex2F ε) :=
  isPosProbDensity_normalizeDensity (measurable_ex2RawF ε) (ex2RawF_nonneg hε)
    (fun _ hx ↦ ex2RawF_of_neg ε hx) (integrable_ex2RawF hε) (integral_ex2RawF_pos hε)

/-- `ex2G ε` is a positive-half probability density when `0 ≤ ε`. -/
theorem isPosProbDensity_ex2G {ε : ℝ} (hε : 0 ≤ ε) : IsPosProbDensity (ex2G ε) :=
  isPosProbDensity_normalizeDensity (measurable_ex2RawG (by linarith))
    (ex2RawG_nonneg (by linarith)) (fun _ hx ↦ ex2RawG_of_neg ε hx)
    (integrable_ex2RawG hε) (integral_ex2RawG_pos hε)

/-- The mixture weight `ex2MixP ε` lies strictly in `(0, 1)` when `0 ≤ ε`. -/
theorem ex2MixP_mem_Ioo {ε : ℝ} (hε : 0 ≤ ε) : ex2MixP ε ∈ Ioo 0 1 := by
  have hf := integral_ex2RawF_pos hε; have hg := integral_ex2RawG_pos hε
  exact ⟨div_pos hf (add_pos hf hg), (div_lt_one (add_pos hf hg)).mpr (by linarith)⟩

/-- Exact identity `ex2Mix ε = normalizeDensity (ex2RawH ε)` when `0 ≤ ε`. -/
theorem ex2Mix_eq_normalizeDensity_ex2RawH {ε : ℝ} (hε : 0 ≤ ε) :
    ex2Mix ε = normalizeDensity (ex2RawH ε) := by
  ext x; have hf := integral_ex2RawF_pos hε; have hg := integral_ex2RawG_pos hε
  have hint_H : ∫ t, ex2RawH ε t = ((∫ t, ex2RawF ε t) + (∫ t, ex2RawG ε t)) / 2 := by
    have heq : ex2RawH ε = fun t ↦ (1 / 2 : ℝ) * (ex2RawF ε t + ex2RawG ε t) := by
      ext t; rw [ex2RawH_def]; ring
    rw [heq, integral_const_mul, integral_add (integrable_ex2RawF hε) (integrable_ex2RawG hε)]; ring
  rw [ex2Mix_def, ex2MixP_def, ex2F_def, ex2G_def, normalizeDensity_def, normalizeDensity_def,
    normalizeDensity_def, hint_H, ex2RawH_def]
  field_simp [hf.ne', hg.ne', (add_pos hf hg).ne']; ring

/-- `ex2Mix ε` is a positive-half probability density when `0 ≤ ε`. -/
theorem isPosProbDensity_ex2Mix {ε : ℝ} (hε : 0 ≤ ε) : IsPosProbDensity (ex2Mix ε) :=
  isPosProbDensity_convex_comb (isPosProbDensity_ex2F hε) (isPosProbDensity_ex2G hε)
    (ex2MixP_mem_Ioo hε).1.le (ex2MixP_mem_Ioo hε).2.le

end IntegralsAndMixture

/-! ### 3. Monotonicity ($\mathcal{A}, \mathcal{D}$), Non-Almost-Decreasing ($\mathcal{D}^c$),
and Non-Domination -/

section MonotonicityAndNonDomination

/-- `ex2F ε x` is strictly positive for all `x ≥ 0` when `0 ≤ ε`. -/
theorem ex2F_pos {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex2F ε x :=
  normalizeDensity_pos (integral_ex2RawF_pos hε) (ex2RawF_pos hε hx)

private lemma ex2G_pos {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) : 0 < ex2G ε x :=
  normalizeDensity_pos (integral_ex2RawG_pos hε) (ex2RawG_pos (by linarith) hx)

/-- `ex2G ε` is antitone on `[0, ∞)` when `0 ≤ ε`. -/
theorem antitoneOn_ex2G {ε : ℝ} (hε : 0 ≤ ε) : AntitoneOn (ex2G ε) (Ici 0) := fun _ hx _ hy hxy ↦ by
  rw [ex2G_def, ex2G_def, normalizeDensity_def, normalizeDensity_def]
  exact mul_le_mul_of_nonneg_left (antitoneOn_ex2RawG (by linarith) hx hy hxy)
    (inv_nonneg.mpr (integral_ex2RawG_pos hε).le)

/-- `ex2G ε` belongs to the asymptotically non-increasing class `𝒜` when `0 ≤ ε`. -/
theorem isAsymptoticNonIncreasing_ex2G {ε : ℝ} (hε : 0 ≤ ε) : IsAsymptoticNonIncreasing (ex2G ε) :=
  IsAsymptoticNonIncreasing.of_antitoneOn (isPosProbDensity_ex2G hε).isProbDensity.nonneg
    zero_lt_one
    (fun _ hx ↦ ex2G_pos hε (zero_le_one.trans hx))
    ((antitoneOn_ex2G hε).mono (Ici_subset_Ici.mpr zero_le_one))

/-- `ex2G ε` belongs to the almost decreasing class `𝒟` when `0 ≤ ε`. -/
theorem isAlmostDecreasing_ex2G {ε : ℝ} (hε : 0 ≤ ε) : IsAlmostDecreasing (ex2G ε) :=
  (isAsymptoticNonIncreasing_ex2G hε).isAlmostDecreasing

/-- `ex2F ε` does not belong to the almost decreasing class `𝒟` when `0 ≤ ε`, as
`ex2F ε (a_{n,2}) / ex2F ε (a_{n,1}) = n^{1 + ε} → ∞`. -/
theorem not_isAlmostDecreasing_ex2F {ε : ℝ} (hε : 0 ≤ ε) : ¬ IsAlmostDecreasing (ex2F ε) := by
  refine not_isAlmostDecreasing_of_ratio_atTop (x := ex2A1) (y := fun n ↦ ex2A2 n - ex2A1 n)
    (tendsto_atTop_mono (fun n ↦ (ex2A_lt_ex2A1 n).le) tendsto_ex2A_atTop)
    (eventually_atTop.mpr ⟨4, fun _ hn ↦ sub_pos.mpr (ex2A1_lt_ex2A2 hn)⟩)
    (Eventually.of_forall fun n ↦ ex2F_pos hε ((ex2A_pos n).trans (ex2A_lt_ex2A1 n)).le) ?_
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hc_ne : (∫ t, ex2RawF ε t)⁻¹ ≠ 0 := (inv_pos.mpr (integral_ex2RawF_pos hε)).ne'
  rw [add_sub_cancel, ex2F_def, ex2F_def, normalizeDensity_def, normalizeDensity_def,
    mul_div_mul_left _ _ hc_ne, ex2RawF_of_mem_Icc_3 ε hn ⟨le_rfl, (ex2A2_lt_ex2A3 n).le⟩,
    segLerp_left, ex2RawF_of_mem_Icc_1 ε hn ⟨(ex2A_lt_ex2A1 n).le, le_rfl⟩, ex2V_def, ex2W_def,
    mul_div_mul_left _ _ (Real.exp_pos _).ne', rpow_neg_nat_eq hn_pos.le 2, Nat.cast_ofNat,
    ← Real.rpow_sub hn_pos, show (-2 : ℝ) - -(3 + ε) = 1 + ε by ring]
  calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

private lemma not_little_o_of_eq_at_ex2A {ε cf cg : ℝ} {f g : ℝ → ℝ} (hcf : 0 < cf) (hcg : 0 < cg)
    (hf : ∀ n ≥ 4, f (ex2A n) = cf * ex2W ε n) (hg : ∀ n ≥ 4, g (ex2A n) = cg * ex2W ε n) :
    ¬ (f =o[atTop] g) := by
  intro ho; obtain ⟨n, hbound, hn⟩ := ((tendsto_ex2A_atTop.eventually
    (isLittleO_iff.mp ho (half_pos (div_pos hcf hcg)))).and (eventually_ge_atTop 4)).exists
  have hw : 0 < ex2W ε n := ex2W_pos ε (by omega)
  rw [hf n hn, hg n hn, Real.norm_of_nonneg (mul_pos hcf hw).le,
    Real.norm_of_nonneg (mul_pos hcg hw).le,
    show (cf / cg / 2) * (cg * ex2W ε n) = (cf / 2) * ex2W ε n by field_simp [hcg.ne']] at hbound
  linarith [le_of_mul_le_mul_right hbound hw]

/-- `ex2F ε` is not `o(ex2G ε)` as `x → ∞` when `0 ≤ ε`. -/
theorem ex2F_not_little_o_ex2G {ε : ℝ} (hε : 0 ≤ ε) : ¬ ((ex2F ε) =o[atTop] (ex2G ε)) :=
  not_little_o_of_eq_at_ex2A (inv_pos.mpr (integral_ex2RawF_pos hε))
    (inv_pos.mpr (integral_ex2RawG_pos hε))
    (fun _ hn ↦ by rw [ex2F_def, normalizeDensity_def,
      ex2RawF_of_mem_Icc_1 ε hn ⟨le_rfl, (ex2A_lt_ex2A1 _).le⟩])
    (fun _ hn ↦ by rw [ex2G_def, normalizeDensity_def,
      ex2RawG_of_mem_Icc_13 ε hn ⟨le_rfl, (ex2A_lt_ex2A3 hn).le⟩])

/-- `ex2G ε` is not `o(ex2F ε)` as `x → ∞` when `0 ≤ ε`. -/
theorem ex2G_not_little_o_ex2F {ε : ℝ} (hε : 0 ≤ ε) : ¬ ((ex2G ε) =o[atTop] (ex2F ε)) :=
  not_little_o_of_eq_at_ex2A (inv_pos.mpr (integral_ex2RawG_pos hε))
    (inv_pos.mpr (integral_ex2RawF_pos hε))
    (fun _ hn ↦ by rw [ex2G_def, normalizeDensity_def,
      ex2RawG_of_mem_Icc_13 ε hn ⟨le_rfl, (ex2A_lt_ex2A3 hn).le⟩])
    (fun _ hn ↦ by rw [ex2F_def, normalizeDensity_def,
      ex2RawF_of_mem_Icc_1 ε hn ⟨le_rfl, (ex2A_lt_ex2A1 _).le⟩])

end MonotonicityAndNonDomination

/-! ### 4. Window Lipschitz Bounds and Long-Tailedness ($\mathcal{L}$) -/

section LongTailed

private lemma lipschitz_window_of_blocks {f : ℝ → ℝ} {C : ℝ} {n : ℕ} (hn : 5 ≤ n)
    (hblk : ∀ m, n - 1 ≤ m → m ≤ n + 1 →
      ∀ u ∈ Icc (ex2A m) (ex2A (m + 1)), ∀ v ∈ Icc (ex2A m) (ex2A (m + 1)),
        |f u - f v| ≤ C * |u - v|) :
    ∀ u ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)), ∀ v ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)),
      |f u - f v| ≤ C * |u - v| := by
  have h1 := hblk (n - 1) le_rfl (by omega); rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
  exact abs_sub_le_of_Icc_union (strictMono_ex2A.monotone (by omega : n - 1 ≤ n + 1))
    (strictMono_ex2A.monotone (Nat.le_succ (n + 1)))
    (abs_sub_le_of_Icc_union (strictMono_ex2A.monotone (by omega : n - 1 ≤ n))
      (strictMono_ex2A.monotone (Nat.le_succ n)) h1 (hblk n (by omega) (by omega)))
    (hblk (n + 1) (by omega) le_rfl)

private lemma ex2RawG_lipschitz_block {ε : ℝ} (hε : -3 ≤ ε) {m : ℕ} (hm : 4 ≤ m) {C : ℝ}
    (hC : 2 * ex2W ε m * Real.exp (-(m : ℝ)) ≤ C) :
    ∀ u ∈ Icc (ex2A m) (ex2A (m + 1)), ∀ v ∈ Icc (ex2A m) (ex2A (m + 1)),
      |ex2RawG ε u - ex2RawG ε v| ≤ C * |u - v| := by
  have hC_nn : 0 ≤ C :=
    (mul_nonneg (mul_nonneg zero_le_two (ex2W_nonneg ε m)) (Real.exp_pos _).le).trans hC
  refine abs_sub_le_of_Icc_union (ex2A_lt_ex2A3 hm).le (ex2A3_lt_ex2A_succ m).le
    (fun u hu v hv ↦ ?_) (fun u hu v hv ↦ ?_)
  · rw [ex2RawG_of_mem_Icc_13 ε hm hu, ex2RawG_of_mem_Icc_13 ε hm hv, sub_self, abs_zero]
    exact mul_nonneg hC_nn (abs_nonneg _)
  · rw [ex2RawG_of_mem_Icc_4 ε hm hu, ex2RawG_of_mem_Icc_4 ε hm hv]
    refine (abs_segLerp_sub_le _ _ _ _ u v).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have hden_pos : 0 < ((Real.exp 1 - 1) / 2) * Real.exp (m : ℝ) :=
      mul_pos (by linarith [Real.exp_one_gt_two]) (Real.exp_pos _)
    have hden_ge : (1 / 2 : ℝ) * Real.exp (m : ℝ) ≤ ((Real.exp 1 - 1) / 2) * Real.exp (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_two]) (Real.exp_pos _).le
    rw [ex2A_succ_sub_ex2A3, abs_div, abs_of_pos hden_pos,
      abs_of_nonpos (sub_nonpos.mpr (ex2W_anti hε (by omega) (Nat.le_succ m))), neg_sub]
    calc (ex2W ε m - ex2W ε (m + 1)) / (((Real.exp 1 - 1) / 2) * Real.exp (m : ℝ))
        ≤ ex2W ε m / ((1 / 2 : ℝ) * Real.exp (m : ℝ)) :=
          div_le_div₀ (ex2W_nonneg ε m) (by linarith [ex2W_nonneg ε (m + 1)])
            (by positivity) hden_ge
      _ = 2 * ex2W ε m * Real.exp (-(m : ℝ)) := by rw [Real.exp_neg]; field_simp
      _ ≤ C := hC

private lemma ex2RawG_lipschitz_window {ε : ℝ} (hε : -3 ≤ ε) {n : ℕ} (hn : 5 ≤ n) :
    ∀ u ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)), ∀ v ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)),
      |ex2RawG ε u - ex2RawG ε v| ≤
        (2 * ex2W ε (n - 1) * Real.exp (-((n - 1 : ℕ) : ℝ))) * |u - v| :=
  lipschitz_window_of_blocks hn fun m hm _ ↦ ex2RawG_lipschitz_block hε (by omega)
    (mul_le_mul (mul_le_mul_of_nonneg_left (ex2W_anti hε (by omega) hm) zero_le_two)
      (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hm)))
      (Real.exp_pos _).le (mul_nonneg zero_le_two (ex2W_nonneg ε (n - 1))))

private lemma ex2RawF_lipschitz_block {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (hm : 4 ≤ m) {C : ℝ}
    (hC : 2 * Real.exp (-(m : ℝ) - Real.sqrt (m : ℝ)) ≤ C) :
    ∀ u ∈ Icc (ex2A m) (ex2A (m + 1)), ∀ v ∈ Icc (ex2A m) (ex2A (m + 1)),
      |ex2RawF ε u - ex2RawF ε v| ≤ C * |u - v| := by
  have hC_nn : 0 ≤ C := (mul_nonneg zero_le_two (Real.exp_pos _).le).trans hC
  have hexp_2m : Real.exp (-(2 * (m : ℝ))) ≤ Real.exp (-(m : ℝ) - Real.sqrt (m : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [sqrt_le_half_of_ge_four hm, Nat.cast_nonneg (α := ℝ) m])
  have hw_le_v : ex2W ε m ≤ ex2V m := (ex2W_lt_ex2V hε (by omega)).le
  have hv_le_exp : ex2V m ≤ (1 / 16 : ℝ) * Real.exp (-(m : ℝ)) := by
    rw [ex2V_def, mul_comm]; have hm_r : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    exact mul_le_mul_of_nonneg_right
      (by rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)) (Real.exp_pos _).le
  refine abs_sub_le_of_Icc_union (ex2A_lt_ex2A3 hm).le (ex2A3_lt_ex2A_succ m).le
    (abs_sub_le_of_Icc_union ((ex2A_lt_ex2A1 m).trans (ex2A1_lt_ex2A2 hm)).le (ex2A2_lt_ex2A3 m).le
      (abs_sub_le_of_Icc_union (ex2A_lt_ex2A1 m).le (ex2A1_lt_ex2A2 hm).le
        (fun u hu v hv ↦ by
          rw [ex2RawF_of_mem_Icc_1 ε hm hu, ex2RawF_of_mem_Icc_1 ε hm hv, sub_self, abs_zero]
          exact mul_nonneg hC_nn (abs_nonneg _))
        (fun u hu v hv ↦ by
          rw [ex2RawF_of_mem_Icc_2 ε hm hu, ex2RawF_of_mem_Icc_2 ε hm hv]
          refine (abs_segLerp_sub_le _ _ _ _ u v).trans
            (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
          rw [abs_div, abs_of_pos (sub_pos.mpr (ex2A1_lt_ex2A2 hm)),
            abs_of_nonneg (sub_nonneg.mpr hw_le_v)]
          calc (ex2V m - ex2W ε m) / (ex2A2 m - ex2A1 m)
              ≤ ((1 / 16 : ℝ) * Real.exp (-(m : ℝ))) / ((1 / 8 : ℝ) * Real.exp (m : ℝ)) :=
                div_le_div₀ (by positivity) (by linarith [ex2W_nonneg ε m])
                  (by positivity) (ex2A2_sub_ex2A1_ge_eighth hm)
            _ = (1 / 2 : ℝ) * Real.exp (-(2 * (m : ℝ))) := by
                rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, mul_mul_mul_comm, ← Real.exp_add]
                congr 1; · norm_num
                · congr 1; ring
            _ ≤ Real.exp (-(2 * (m : ℝ))) := by linarith [Real.exp_pos (-(2 * (m : ℝ)))]
            _ ≤ C := hexp_2m.trans (by
                have hexp_p := Real.exp_pos (-(m : ℝ) - Real.sqrt (m : ℝ)); linarith)))
      (fun u hu v hv ↦ by
        rw [ex2RawF_of_mem_Icc_3 ε hm hu, ex2RawF_of_mem_Icc_3 ε hm hv]
        refine (abs_segLerp_sub_le _ _ _ _ u v).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [ex2A3_sub_ex2A2, abs_div, abs_of_pos (Real.exp_pos _),
          abs_of_nonpos (sub_nonpos.mpr hw_le_v), neg_sub]
        calc (ex2V m - ex2W ε m) / Real.exp (Real.sqrt (m : ℝ))
            ≤ Real.exp (-(m : ℝ)) / Real.exp (Real.sqrt (m : ℝ)) :=
              div_le_div_of_nonneg_right
                (by linarith [ex2W_nonneg ε m, hv_le_exp, Real.exp_pos (-(m : ℝ))])
                (Real.exp_pos _).le
          _ = Real.exp (-(m : ℝ) - Real.sqrt (m : ℝ)) := (Real.exp_sub _ _).symm
          _ ≤ C := by linarith [Real.exp_pos (-(m : ℝ) - Real.sqrt (m : ℝ))]))
    (fun u hu v hv ↦ by
      rw [ex2RawF_of_mem_Icc_4 ε hm hu, ex2RawF_of_mem_Icc_4 ε hm hv,
        ← ex2RawG_of_mem_Icc_4 ε hm hu, ← ex2RawG_of_mem_Icc_4 ε hm hv]
      refine ex2RawG_lipschitz_block (by linarith) hm ?_
        u ⟨(ex2A_lt_ex2A3 hm).le.trans hu.1, hu.2⟩ v ⟨(ex2A_lt_ex2A3 hm).le.trans hv.1, hv.2⟩
      calc 2 * ex2W ε m * Real.exp (-(m : ℝ))
          ≤ 2 * Real.exp (-(m : ℝ)) * Real.exp (-(m : ℝ)) := by
            gcongr; exact hw_le_v.trans (hv_le_exp.trans (by linarith [Real.exp_pos (-(m : ℝ))]))
        _ = 2 * Real.exp (-(2 * (m : ℝ))) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C := (mul_le_mul_of_nonneg_left hexp_2m zero_le_two).trans hC)

/-- Window Lipschitz bound on `[a_{n-1}, a_{n+2}]` (`n ≥ 5`, `0 ≤ ε`) for `ex2RawF ε` with constant
`2 * exp (-(n - 1) - √(n - 1))`. -/
theorem ex2RawF_lipschitz_on_window {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 5 ≤ n) :
    ∀ u ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)), ∀ v ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)),
      |ex2RawF ε u - ex2RawF ε v| ≤
        (2 * Real.exp (-((n - 1 : ℕ) : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) * |u - v| :=
  lipschitz_window_of_blocks hn fun m hm _ ↦ ex2RawF_lipschitz_block hε (by omega)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith [Real.sqrt_le_sqrt hcast])) zero_le_two)

private lemma ex2RawG_lipschitz_on_window_exp {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 5 ≤ n) :
    ∀ u ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)), ∀ v ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)),
      |ex2RawG ε u - ex2RawG ε v| ≤
        (2 * Real.exp (-((n - 1 : ℕ) : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) * |u - v| := by
  intro u hu v hv
  refine (ex2RawG_lipschitz_window (by linarith) hn u hu v hv).trans
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  set m : ℕ := n - 1
  have hw_le_exp : ex2W ε m ≤ Real.exp (-(m : ℝ)) := by
    rw [ex2W_def]; exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith))
  have hexp_le : Real.exp (-(m : ℝ)) * Real.exp (-(m : ℝ)) ≤
      Real.exp (-(m : ℝ) - Real.sqrt (m : ℝ)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    linarith [sqrt_le_half_of_ge_four (by omega : 4 ≤ m), Nat.cast_nonneg (α := ℝ) m]
  calc 2 * ex2W ε m * Real.exp (-(m : ℝ))
      ≤ 2 * (Real.exp (-(m : ℝ)) * Real.exp (-(m : ℝ))) := by rw [← mul_assoc]; gcongr
    _ ≤ 2 * Real.exp (-(m : ℝ) - Real.sqrt (m : ℝ)) := by gcongr

private lemma tendsto_ex2_slope_ratio {ε : ℝ} (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
      (2 * Real.exp (-((n - 1 : ℕ) : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) / ex2W ε (n + 1))
      atTop (𝓝 0) := by
  let K : ℝ := 2 * Real.exp 2 * 81
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))).congr
      fun _ ↦ by simp [Real.sqrt_eq_rpow]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (by positivity) (ex2W_nonneg ε _))
    ?_ (by simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 1 zero_lt_one).comp hsqrt_top).const_mul K)
  filter_upwards [eventually_ge_atTop 2] with n hn
  set m : ℕ := n - 1; set t : ℝ := Real.sqrt (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_eq : ((n + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    rw [show n + 1 = m + 2 by omega]; push_cast; ring
  have hratio_m : (((n + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4 ≤ 81 := by
    have hle3 : ((n + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hm_pos, hn1_eq]; linarith [Nat.one_le_cast (α := ℝ).mpr (by omega : 1 ≤ m)]
    exact (pow_le_pow_left₀ (by positivity) hle3 4).trans_eq (by norm_num)
  have ht8 : (m : ℝ) ^ 4 = t ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show t ^ 8 = (t ^ 2) ^ 4 by ring, Real.sq_sqrt hm_pos.le]
  calc (2 * Real.exp (-(m : ℝ) - t)) / ex2W ε (n + 1)
      = 2 * Real.exp 2 * Real.exp (-t) * ((n + 1 : ℕ) : ℝ) ^ (3 + ε) := by
        rw [ex2W_def, Real.rpow_neg (by positivity)]
        have hexp_eq : Real.exp (-(m : ℝ) - t) / Real.exp (-((n + 1 : ℕ) : ℝ)) =
            Real.exp 2 * Real.exp (-t) := by
          rw [hn1_eq, ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
        rw [div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, ← div_eq_mul_inv (2 * _),
          mul_div_assoc, hexp_eq]; ring
    _ ≤ 2 * Real.exp 2 * Real.exp (-t) * ((n + 1 : ℕ) : ℝ) ^ 4 := by
        gcongr; rw [← Real.rpow_natCast _ 4]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
          (by push_cast; linarith)
    _ = 2 * Real.exp 2 * ((((n + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 4) * ((m : ℝ) ^ 4 * Real.exp (-t)) := by
        rw [div_pow]; field_simp [hm_pos.ne']
    _ ≤ 2 * Real.exp 2 * 81 * ((m : ℝ) ^ 4 * Real.exp (-t)) := by gcongr
    _ = K * (t ^ (8 : ℝ) * Real.exp (-1 * t)) := by dsimp only [K]; rw [ht8, neg_one_mul]

private lemma isLongTailedFn_ex2Raw_of_window_lip {ε : ℝ} (hε1 : ε < 1) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hlb : ∀ᶠ n in atTop, ∀ x ∈ Ioc (ex2A n) (ex2A (n + 1)), ex2W ε (n + 1) ≤ f x)
    (hlip : ∀ᶠ n in atTop, ∀ u ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)),
      ∀ v ∈ Icc (ex2A (n - 1)) (ex2A (n + 2)),
        |f u - f v| ≤ (2 * Real.exp (-((n - 1 : ℕ) : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) * |u - v|) :
    IsLongTailedFn f :=
  isLongTailedFn_of_block_lipschitz hf_meas hf_nn strictMono_ex2A tendsto_ex2A_atTop
    (by
      have heq : (fun n : ℕ ↦ ex2A (n + 1) - ex2A n) = fun n ↦ (Real.exp 1 - 1) * ex2A n := by
        ext n; rw [ex2A_def, ex2A_def, exp_succ_eq]; ring
      rw [heq]; exact Filter.Tendsto.const_mul_atTop (by linarith [Real.exp_one_gt_two])
        tendsto_ex2A_atTop)
    (Eventually.of_forall fun n ↦ ex2W_pos ε (Nat.succ_le_succ (Nat.zero_le n)))
    (tendsto_ex2_slope_ratio hε1) hlb hlip

/-- `ex2F ε` belongs to the long-tailed class `ℒ` when `0 ≤ ε < 1`. -/
theorem isLongTailedFn_ex2F {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : IsLongTailedFn (ex2F ε) := by
  have hraw := isLongTailedFn_ex2Raw_of_window_lip hε1 (measurable_ex2RawF ε) (ex2RawF_nonneg hε0)
    (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦ ex2RawF_ge_on_block hε0 hn hx⟩)
    (eventually_atTop.mpr ⟨5, fun _ hn ↦ ex2RawF_lipschitz_on_window hε0 hn⟩)
  rwa [show ex2F ε = normalizeDensity (ex2RawF ε) from funext (ex2F_def ε),
    isLongTailedFn_normalizeDensity_iff (integral_ex2RawF_pos hε0)]

private lemma isLongTailedFn_add {f g : ℝ → ℝ} (hf : IsLongTailedFn f) (hg : IsLongTailedFn g) :
    IsLongTailedFn (fun x ↦ f x + g x) := by
  rw [isLongTailedFn_iff]
  refine ⟨hf.measurable.add hg.measurable, fun x ↦ add_nonneg (hf.nonneg x) (hg.nonneg x),
    fun y ↦ Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  filter_upwards [hf.eventually_pos, hg.eventually_pos,
    Metric.tendsto_nhds.mp ((isLongTailedFn_iff.mp hf).2.2 y) η hη,
    Metric.tendsto_nhds.mp ((isLongTailedFn_iff.mp hg).2.2 y) η hη] with x hfx hgx hdf hdg
  rw [Real.dist_eq] at hdf hdg ⊢; have hsum : 0 < f x + g x := add_pos hfx hgx
  have h1 := (div_lt_iff₀ hfx).mp (by rwa [show f (x - y) / f x - 1 = (f (x - y) - f x) / f x by
    field_simp [hfx.ne'], abs_div, abs_of_pos hfx] at hdf)
  have h2 := (div_lt_iff₀ hgx).mp (by rwa [show g (x - y) / g x - 1 = (g (x - y) - g x) / g x by
    field_simp [hgx.ne'], abs_div, abs_of_pos hgx] at hdg)
  rw [show (f (x - y) + g (x - y)) / (f x + g x) - 1 =
      ((f (x - y) - f x) + (g (x - y) - g x)) / (f x + g x) by field_simp [hsum.ne']; ring,
    abs_div, abs_of_pos hsum, div_lt_iff₀ hsum]
  linarith [abs_add_le (f (x - y) - f x) (g (x - y) - g x)]

end LongTailed

/-! ### 5. Subexponentiality of $g$ ($\mathcal{S}$) and Non-Subexponentiality of $f, h_0$
($\mathcal{S}^c$) -/

section SubexpAndNonSubexp

private lemma ex2RawG_le_ellFn {ε : ℝ} (hε0 : 0 ≤ ε) {x : ℝ} (hx : ex2A 4 ≤ x) :
    ex2RawG ε x ≤ ellFn (1 + Real.exp 1) x := by
  obtain ⟨n, hn, hxn⟩ : ∃ n ≥ 4, x ∈ Icc (ex2A n) (ex2A (n + 1)) := by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · exact ⟨4, le_rfl, le_rfl, (strictMono_ex2A (by omega : 4 < 5)).le⟩
    · obtain ⟨n, hn, hxn⟩ := exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop 4 hgt
      exact ⟨n, hn, Ioc_subset_Icc_self hxn⟩
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < (4 : ℕ))).trans_le hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  refine (ex2RawG_bounds_on_block (by linarith) hn hxn).2.trans
    (le_trans ?_ (antitoneOn_ellFn_Ioi_one (by positivity) hx1 (hx1.trans_le hxn.2) hxn.2))
  rw [ex2W_def, ex2A_def, ellFn_exp]
  have hrpow : (n : ℝ) ^ (-(3 + ε)) ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    calc (n : ℝ) ^ (-(3 + ε))
        ≤ (n : ℝ) ^ (-((3 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
      _ = ((n : ℝ) ^ 3)⁻¹ := (rpow_neg_nat_eq (Nat.cast_nonneg n) 3).symm
      _ ≤ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
          rw [inv_pow]; exact inv_anti₀ (by positivity) (by push_cast; nlinarith)
  have hexp_eq : (1 + Real.exp 1) * Real.exp (-((n + 1 : ℕ) : ℝ)) =
      (Real.exp (-1) + 1) * Real.exp (-(n : ℝ)) := by
    rw [show -((n + 1 : ℕ) : ℝ) = -(n : ℝ) + -1 by push_cast; ring, Real.exp_add]
    linear_combination (Real.exp (-(n : ℝ))) * exp_neg_mul_exp 1
  rw [hexp_eq]
  exact mul_le_mul
    (le_mul_of_one_le_left (Real.exp_pos (-(n : ℝ))).le (by linarith [Real.exp_pos (-1)]))
    hrpow (by positivity) (by positivity)

private lemma isInsensitive_ex2RawG {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsInsensitive (ex2RawG ε) (fun x ↦ (1 / 8 : ℝ) * x * (Real.log x) ^ (-((1 - ε) / 4))) := by
  set δ : ℝ := (1 - ε) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let α : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x * (Real.log x) ^ (-δ)
  let B : ℕ → ℝ := fun n ↦ (1 / 8 : ℝ) * ex2A (n + 1) * (n : ℝ) ^ (-δ)
  let L : ℕ → ℝ := fun n ↦ 2 * ex2W ε (n - 1) * Real.exp (-((n - 1 : ℕ) : ℝ))
  let m : ℕ → ℝ := fun n ↦ ex2W ε (n + 1)
  refine isInsensitive_of_block_lipschitz (α := α) (B := B) (L := L) (m := m) strictMono_ex2A
    tendsto_ex2A_atTop ?_ ?_ ?_ ?_ ?_
    (Eventually.of_forall fun n ↦ ex2W_pos ε (Nat.succ_le_succ (Nat.zero_le n)))
    (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦
      (ex2RawG_bounds_on_block (by linarith) hn (Ioc_subset_Icc_self hx)).1⟩)
    (eventually_atTop.mpr ⟨5, fun _ hn ↦ ex2RawG_lipschitz_window (by linarith) hn⟩) ?_
  · refine tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)
        (tendsto_rpow_atTop (by dsimp only [δ]; linarith : 0 < 1 - δ)))
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
    dsimp only [α]
    rw [sub_eq_add_neg, Real.rpow_one_add' hx_pos.le (by dsimp only [δ]; linarith), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ((Real.le_log_iff_exp_le hx_pos).mpr hx))
        (by linarith [Real.log_le_sub_one_of_pos hx_pos]) (by linarith)) (by positivity)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hr1 : (Real.log x) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      ((Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx)).mpr hx) (by linarith)
    dsimp only [α]; nlinarith [(Real.exp_pos 1).trans_le hx]
  · filter_upwards [eventually_ge_atTop 1] with n hn x hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge : (n : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le
      ((ex2A_pos n).trans hx.1)).mpr (by simpa only [ex2A_def] using hx.1.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
      (Real.rpow_le_rpow_of_nonpos hn_pos hlog_ge (by linarith))
      (Real.rpow_nonneg (hn_pos.le.trans hlog_ge) _)
      (mul_nonneg (by norm_num) (ex2A_pos (n + 1)).le)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hB_le : B n ≤ (1 / 8 : ℝ) * (Real.exp 1 * Real.exp (n : ℝ)) := by
      dsimp only [B]; rw [ex2A_def, exp_succ_eq]; exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by linarith))
    have hgap : ex2A n - ex2A (n - 1) = (1 - Real.exp (-1)) * Real.exp (n : ℝ) := by
      rw [ex2A_def, ex2A_def, Nat.cast_sub hn, Nat.cast_one,
        show (n : ℝ) - 1 = -1 + (n : ℝ) by ring, Real.exp_add]; ring
    rw [hgap]; nlinarith [Real.exp_pos (n : ℝ), Real.exp_one_lt_three, Real.exp_neg_one_lt_half]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hB_le : B n ≤ (1 / 8 : ℝ) * ex2A (n + 1) := by
      dsimp only [B]; exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (ex2A_pos _).le)
        (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by linarith))
    have hgap : ex2A (n + 2) - ex2A (n + 1) = (Real.exp 1 - 1) * ex2A (n + 1) := by
      rw [ex2A_def, ex2A_def, show (n + 2 : ℕ) = (n + 1) + 1 by omega, exp_succ_eq]; ring
    rw [hgap]; nlinarith [ex2A_pos (n + 1), Real.exp_one_gt_two]
  · let K : ℝ := (81 / 4) * Real.exp 4
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
      dsimp only [B, L, m]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (ex2W_nonneg ε (n - 1)))
        (Real.exp_pos _).le) (mul_nonneg (mul_nonneg (by norm_num) (ex2A_pos _).le)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))) (ex2W_nonneg ε (n + 1))) ?_
      (by simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul K)
    filter_upwards [eventually_ge_atTop 2] with n hn
    set k : ℕ := n - 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn1_eq : ((n + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by
      rw [show n + 1 = k + 2 by omega]; push_cast; ring
    have hexp : Real.exp (-(k : ℝ)) * Real.exp (-(k : ℝ)) * Real.exp ((n + 1 : ℕ) : ℝ) /
        Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp 4 := by
      rw [hn1_eq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    have hrp : (k : ℝ) ^ (-(3 + ε)) / ((n + 1 : ℕ) : ℝ) ^ (-(3 + ε)) =
        (((n + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (3 + ε) := by
      rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hn1_pos.le, inv_div_inv,
        Real.div_rpow hn1_pos.le hk_pos.le]
    have hrat_le : (((n + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (3 + ε) ≤ 81 := by
      have hge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) / (k : ℝ) := by rw [one_le_div hk_pos, hn1_eq]; linarith
      have hle3 : ((n + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hk_pos, hn1_eq]; linarith [Nat.one_le_cast (α := ℝ).mpr (by omega : 1 ≤ k)]
      exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : 3 + ε ≤ (4 : ℝ))).trans
        ((Real.rpow_le_rpow (by positivity) hle3 (by norm_num)).trans_eq (by norm_num))
    dsimp only [L, m]
    calc (2 * ex2W ε k * Real.exp (-(k : ℝ))) * B n / ex2W ε (n + 1)
        = (1 / 4 : ℝ) * Real.exp 4 * ((((n + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (3 + ε)) *
            (n : ℝ) ^ (-δ) := by
          rw [← hexp, ← hrp]; dsimp only [B]; rw [ex2W_def, ex2W_def, ex2A_def]; ring
      _ ≤ K * (n : ℝ) ^ (-δ) := by
          dsimp only [K]; rw [show (81 / 4) * Real.exp 4 * (n : ℝ) ^ (-δ) =
            (1 / 4 : ℝ) * Real.exp 4 * 81 * (n : ℝ) ^ (-δ) by ring]; gcongr

/-- `ex2G ε` belongs to the long-tailed class `ℒ` when `0 ≤ ε < 1`. -/
theorem isLongTailedFn_ex2G {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : IsLongTailedFn (ex2G ε) := by
  have hraw := isLongTailedFn_ex2Raw_of_window_lip hε1 (measurable_ex2RawG (by linarith))
    (ex2RawG_nonneg (by linarith))
    (eventually_atTop.mpr ⟨4, fun _ hn _ hx ↦
      (ex2RawG_bounds_on_block (by linarith) hn (Ioc_subset_Icc_self hx)).1⟩)
    (eventually_atTop.mpr ⟨5, fun _ hn ↦ ex2RawG_lipschitz_on_window_exp hε0 hn⟩)
  rwa [show ex2G ε = normalizeDensity (ex2RawG ε) from funext (ex2G_def ε),
    isLongTailedFn_normalizeDensity_iff (integral_ex2RawG_pos hε0)]

/-- `ex2Mix ε` belongs to the long-tailed class `ℒ` when `0 ≤ ε < 1`. -/
theorem isLongTailedFn_ex2Mix {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : IsLongTailedFn (ex2Mix ε) := by
  have hp := ex2MixP_mem_Ioo hε0
  exact isLongTailedFn_add ((isLongTailedFn_ex2F hε0 hε1).const_mul hp.1)
    ((isLongTailedFn_ex2G hε0 hε1).const_mul (sub_pos.mpr hp.2))

/-- `ex2G ε` is subexponential (`ex2G ε ∈ 𝒮`) when `0 ≤ ε < 1`. -/
theorem isSubexpDensity_ex2G {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : IsSubexpDensity (ex2G ε) := by
  set δ : ℝ := (1 - ε) / 4
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ ≤ 1 / 4 := by dsimp only [δ]; linarith
  let α : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * x * (Real.log x) ^ (-δ)
  have heq : ex2G ε = normalizeDensity (ex2RawG ε) := funext (ex2G_def ε)
  refine isSubexpDensity_of_insensitive_and_middle (isPosProbDensity_ex2G hε0)
    (isLongTailedFn_ex2G hε0 hε1)
    (by rw [heq, isInsensitive_normalizeDensity_iff (integral_ex2RawG_pos hε0)]
        exact isInsensitive_ex2RawG hε0 hε1) ?_
  rw [heq]; refine tendsto_middle_normalizeDensity (integral_ex2RawG_pos hε0) ?_
  let C : ℝ := 1 + Real.exp 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (eventually_upperEnvelope_bound_middle_integral (measurable_ex2RawG (by linarith))
      (ex2RawG_nonneg (by linarith)) hC
      (by rw [ex2A_def]; exact Real.one_lt_exp_iff.mpr (by norm_num))
      (fun _ ht ↦ ex2RawG_le_ellFn hε0 ht) (isInsensitive_ex2RawG hε0 hε1).tendsto_atTop)
  let K : ℝ := 65536 * C ^ 2 * Real.exp 2
  have hpow_zero : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-((1 - ε) / 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - ε) / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul K
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow_zero.eventually (Iio_mem_nhds hη))
  let N : ℕ := max 1024 N₁
  refine ⟨max M₀ (ex2A N + 1), fun x hx ↦ ?_⟩
  have hxM : M₀ ≤ x := (le_max_left _ _).trans hx
  have hxN : ex2A N + 1 ≤ x := (le_max_right M₀ (ex2A N + 1)).trans hx
  obtain ⟨n, hnN, hxn⟩ := exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop N
    (by linarith : ex2A N < x)
  have hn_r : (1024 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left 1024 N₁).trans hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : 0 < x := (ex2A_pos n).trans hxn.1
  have hlog_pos : 0 < Real.log x :=
    hn_pos.trans_le ((Real.le_log_iff_exp_le hx_pos).mpr (by simpa only [ex2A_def] using hxn.1.le))
  have hα_lb : (1 / 16 : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ (-δ) ≤ α x := by
    have hlog_ub : Real.log x ≤ 2 * (n : ℝ) := by
      have h1 := (Real.log_le_iff_le_exp hx_pos).mpr (by simpa only [ex2A_def] using hxn.2)
      push_cast at h1; linarith
    have hmul_rpow : (1 / 2 : ℝ) * (n : ℝ) ^ (-δ) ≤ (Real.log x) ^ (-δ) :=
      ((mul_le_mul_of_nonneg_right ((by norm_num : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))
        (Real.rpow_nonneg hn_pos.le _)).trans_eq (Real.mul_rpow zero_le_two hn_pos.le).symm).trans
        (Real.rpow_le_rpow_of_nonpos hlog_pos hlog_ub (by linarith))
    have hexp_x : Real.exp (n : ℝ) ≤ x := by simpa only [ex2A_def] using hxn.1.le
    calc (1 / 16 : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ (-δ)
        = ((1 / 8 : ℝ) * Real.exp (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-δ)) := by ring
      _ ≤ ((1 / 8 : ℝ) * x) * (Real.log x) ^ (-δ) :=
          mul_le_mul (by linarith) hmul_rpow (by positivity) (by positivity)
  have hα_pos : 0 < α x :=
    (by positivity : (0 : ℝ) < (1 / 16 : ℝ) * Real.exp (n : ℝ) * (n : ℝ) ^ (-δ)).trans_le hα_lb
  have hell_ub : ellFn C (α x) ≤ 64 * C * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (δ - 2) := by
    have hlog_α : (n : ℝ) / 2 ≤ Real.log (α x) := by
      rw [Real.le_log_iff_exp_le hα_pos]
      have h16n : 16 * (n : ℝ) ≤ Real.exp ((n : ℝ) / 2) := by
        have hp : (Real.exp ((n : ℝ) / 4)) ^ 2 = Real.exp ((n : ℝ) / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hc := hp ▸ pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp ((n : ℝ) / 4)] : (n : ℝ) / 8 ≤ Real.exp ((n : ℝ) / 4)) 2
        nlinarith
      have h1 : Real.exp ((n : ℝ) / 2) ≤ (1 / 16 : ℝ) * Real.exp (n : ℝ) * (n : ℝ)⁻¹ := by
        have hsp : Real.exp (n : ℝ) = Real.exp ((n : ℝ) / 2) * Real.exp ((n : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp ((n : ℝ) / 2)
            = (16 * (n : ℝ)) * ((1 / 16 : ℝ) * Real.exp ((n : ℝ) / 2) * (n : ℝ)⁻¹) := by
                field_simp [hn_pos.ne']
          _ ≤ Real.exp ((n : ℝ) / 2) * ((1 / 16 : ℝ) * Real.exp ((n : ℝ) / 2) * (n : ℝ)⁻¹) := by
                gcongr
          _ = (1 / 16 : ℝ) * Real.exp (n : ℝ) * (n : ℝ)⁻¹ := by rw [hsp]; ring
      have hr_inv : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-δ) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact (h1.trans (mul_le_mul_of_nonneg_left hr_inv (by positivity))).trans hα_lb
    rw [ellFn_def]
    have hinv_α : (α x)⁻¹ ≤ 16 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ δ :=
      (inv_anti₀ (by positivity) hα_lb).trans_eq
        (by rw [Real.exp_neg, Real.rpow_neg hn_pos.le]; field_simp)
    have hinv_log : (Real.log (α x))⁻¹ ^ 2 ≤ 4 * (n : ℝ) ^ (-2 : ℝ) := by
      have hr2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hn_pos.le, ← Real.rpow_natCast (n : ℝ) 2]; norm_num
      exact (pow_le_pow_left₀ (inv_nonneg.mpr ((by positivity : (0 : ℝ) < (n : ℝ) / 2).trans_le
        hlog_α).le) (inv_anti₀ (by positivity) hlog_α) 2).trans_eq
        (by rw [hr2]; field_simp [hn_pos.ne']; ring)
    calc C * (α x)⁻¹ * (Real.log (α x))⁻¹ ^ 2
        ≤ C * (16 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ δ) * (4 * (n : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_α hC) hinv_log (by positivity) (by positivity)
      _ = 64 * C * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (δ - 2) := by
          rw [show C * (16 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ δ) * (4 * (n : ℝ) ^ (-2 : ℝ)) =
            64 * C * Real.exp (-(n : ℝ)) * ((n : ℝ) ^ δ * (n : ℝ) ^ (-2 : ℝ)) by ring,
            ← Real.rpow_add hn_pos, ← sub_eq_add_neg]
  have hg_lb : (1 / 16 : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(3 + ε)) ≤
      ex2RawG ε x := by
    refine le_trans ?_
      (ex2RawG_bounds_on_block (by linarith) (by omega : 4 ≤ n) (Ioc_subset_Icc_self hxn)).1
    rw [ex2W_def]
    have hr1 : (2 : ℝ) ^ (-(3 + ε)) * (n : ℝ) ^ (-(3 + ε)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 + ε)) := by
      rw [← Real.mul_rpow zero_le_two hn_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    have hr2 : (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (-(3 + ε)) :=
      (by norm_num : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    calc (1 / 16 : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(3 + ε))
        = Real.exp (-((n + 1 : ℕ) : ℝ)) * ((1 / 16 : ℝ) * (n : ℝ) ^ (-(3 + ε))) := by ring
      _ ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(3 + ε)) := by
          gcongr; exact (mul_le_mul_of_nonneg_right hr2 (by positivity)).trans hr1
  have hint_nn : 0 ≤ ∫ y in Icc (α x) (x - α x), ex2RawG ε (x - y) * ex2RawG ε y :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      mul_nonneg (ex2RawG_nonneg (by linarith) _) (ex2RawG_nonneg (by linarith) _)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg hint_nn (ex2RawG_pos (by linarith) hx_pos.le).le)]
  have hnum_le : (ellFn C (α x)) ^ 2 * x ≤
      4096 * C ^ 2 * Real.exp 1 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (2 * δ - 4) := by
    have hsq : (ellFn C (α x)) ^ 2 ≤
        4096 * C ^ 2 * Real.exp (-(2 * (n : ℝ))) * (n : ℝ) ^ (2 * δ - 4) := by
      have hexp_2n : Real.exp (-(n : ℝ)) * Real.exp (-(n : ℝ)) = Real.exp (-(2 * (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrp_2n : ((n : ℝ) ^ (δ - 2)) ^ 2 = (n : ℝ) ^ (2 * δ - 4) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
      exact (pow_le_pow_left₀ (ellFn_nonneg hC hα_pos.le) hell_ub 2).trans_eq
        (by rw [← hexp_2n, ← hrp_2n]; ring)
    have hx_le : x ≤ Real.exp 1 * Real.exp (n : ℝ) := by
      simpa only [ex2A_def, exp_succ_eq] using hxn.2
    have hexp_s : Real.exp (-(2 * (n : ℝ))) * Real.exp (n : ℝ) = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul hsq hx_le hx_pos.le (by positivity)).trans_eq (by rw [← hexp_s]; ring)
  have hexp_div : Real.exp (-(n : ℝ)) / Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp 1 := by
    rw [← Real.exp_sub]; congr 1; push_cast; ring
  have hrpow_div : (n : ℝ) ^ (2 * δ - 4) / (n : ℝ) ^ (-(3 + ε)) = (n : ℝ) ^ (-((1 - ε) / 2)) := by
    rw [← Real.rpow_sub hn_pos]; congr 1; dsimp only [δ]; ring
  calc (∫ y in Icc (α x) (x - α x), ex2RawG ε (x - y) * ex2RawG ε y) / ex2RawG ε x
      ≤ (4096 * C ^ 2 * Real.exp 1 * Real.exp (-(n : ℝ)) * (n : ℝ) ^ (2 * δ - 4)) /
          ((1 / 16 : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(3 + ε))) :=
        (div_le_div₀ (by positivity) (hM₀ x hxM) (by positivity) hg_lb).trans
          (div_le_div_of_nonneg_right hnum_le (by positivity))
    _ = 65536 * C ^ 2 * Real.exp 1 * (Real.exp (-(n : ℝ)) / Real.exp (-((n + 1 : ℕ) : ℝ))) *
          ((n : ℝ) ^ (2 * δ - 4) / (n : ℝ) ^ (-(3 + ε))) := by field_simp; ring
    _ = K * (n : ℝ) ^ (-((1 - ε) / 2)) := by
        rw [hexp_div, hrpow_div]; dsimp only [K]
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; ring
    _ < η := hN₁ n ((le_max_right 1024 N₁).trans hnN)

private lemma ex2RawF_peak_estimates {ε : ℝ} (hε0 : 0 < ε) {k : ℕ} (hk : 4 ≤ k) :
    (∀ y ∈ Icc (ex2A k) (ex2A (k + 1)),
      (1 / 2 : ℝ) * ex2V (k ^ 2) ≤ ex2RawF ε (ex2A3 (k ^ 2) - y)) ∧
    (1 / 16 : ℝ) * ((k : ℝ) ^ 2)⁻¹ ≤ ∫ y in Ioc (ex2A k) (ex2A (k + 1)), ex2RawF ε y := by
  have hk2_ge4 : 4 ≤ k ^ 2 := by nlinarith
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · have hexp3 : (16 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_gt_d9]
    have ha3_sub_a2 : ex2A3 (k ^ 2) - ex2A2 (k ^ 2) = ex2A k := by
      rw [ex2A3_sub_ex2A2, ex2A_def, Nat.cast_pow, Real.sqrt_sq hk_pos.le]
    have hz_hi : ex2A3 (k ^ 2) - y ≤ ex2A2 (k ^ 2) := by linarith [hy.1, ha3_sub_a2]
    have hz_lo : ex2A1 (k ^ 2) ≤ ex2A3 (k ^ 2) - y := by
      have ha3_a1 : (1 / 4 : ℝ) * Real.exp ((k ^ 2 : ℕ) : ℝ) ≤ ex2A3 (k ^ 2) - ex2A1 (k ^ 2) := by
        rw [ex2A3_def, ex2A1_def, exp_succ_eq]
        exact (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9] :
          (1 / 4 : ℝ) ≤ (Real.exp 1 - 2) / 2) (Real.exp_pos _).le).trans_eq (by ring)
      have hle_exp : Real.exp (((k + 1 : ℕ) : ℝ) + 3) ≤ Real.exp ((k ^ 2 : ℕ) : ℝ) :=
        Real.exp_le_exp.mpr (by push_cast; nlinarith)
      rw [Real.exp_add, ← ex2A_def] at hle_exp; nlinarith [hy.2, ha3_a1, ex2A_pos (k + 1)]
    have hdiff := abs_segLerp_sub_le (ex2A1 (k ^ 2)) (ex2A2 (k ^ 2)) (ex2W ε (k ^ 2))
      (ex2V (k ^ 2)) (ex2A2 (k ^ 2)) (ex2A3 (k ^ 2) - y)
    rw [segLerp_right (ex2A1_lt_ex2A2 hk2_ge4).ne,
      ← ex2RawF_of_mem_Icc_2 ε hk2_ge4 ⟨hz_lo, hz_hi⟩] at hdiff
    have hv_pos : 0 < ex2V (k ^ 2) := ex2V_pos (by linarith)
    have hslope_le : |(ex2V (k ^ 2) - ex2W ε (k ^ 2)) / (ex2A2 (k ^ 2) - ex2A1 (k ^ 2))| ≤
        8 * ex2V (k ^ 2) * Real.exp (-((k ^ 2 : ℕ) : ℝ)) := by
      rw [abs_div, abs_of_pos (sub_pos.mpr (ex2A1_lt_ex2A2 hk2_ge4)),
        abs_of_nonneg (sub_nonneg.mpr (ex2W_lt_ex2V hε0.le (n := k ^ 2) (by omega)).le)]
      exact (div_le_div₀ hv_pos.le (by linarith [ex2W_nonneg ε (k ^ 2)])
        (by positivity) (ex2A2_sub_ex2A1_ge_eighth hk2_ge4)).trans_eq
        (by rw [Real.exp_neg]; field_simp)
    have hdist_le : |ex2A2 (k ^ 2) - (ex2A3 (k ^ 2) - y)| ≤ ex2A (k + 1) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hz_hi)]; linarith [ha3_sub_a2, ex2A_pos k, hy.2]
    have hexp_le : Real.exp (-((k ^ 2 : ℕ) : ℝ)) * Real.exp ((k + 1 : ℕ) : ℝ) ≤ (1 / 16 : ℝ) := by
      rw [← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by push_cast; nlinarith :
        -((k ^ 2 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ≤ -3)).trans
        (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp3)
    have hdrop : ex2V (k ^ 2) - ex2RawF ε (ex2A3 (k ^ 2) - y) ≤ (1 / 2 : ℝ) * ex2V (k ^ 2) := by
      refine ((le_abs_self _).trans hdiff).trans ((mul_le_mul hslope_le hdist_le (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hv_pos.le) (Real.exp_pos _).le)).trans ?_)
      rw [ex2A_def, mul_assoc (8 * ex2V (k ^ 2))]
      exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num) hv_pos.le)).trans_eq
        (by ring)
    linarith
  · have h12_eq : ∫ y in Ioc (ex2A1 k) (ex2A2 k), ex2RawF ε y =
        (ex2W ε k + ex2V k) * (ex2A2 k - ex2A1 k) / 2 := by
      rw [setIntegral_congr_fun measurableSet_Ioc
          (fun _ hy ↦ ex2RawF_of_mem_Icc_2 ε hk (Ioc_subset_Icc_self hy)),
        setIntegral_Ioc_segLerp (ex2A1_lt_ex2A2 hk)]
    have h1 : ex2V k * ((1 / 8 : ℝ) * Real.exp (k : ℝ)) / 2 = (1 / 16 : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
      rw [ex2V_def]; linear_combination ((1 / 16 : ℝ) * ((k : ℝ) ^ 2)⁻¹) * exp_neg_mul_exp (k : ℝ)
    have hmul := mul_le_mul (by linarith [ex2W_nonneg ε k] : ex2V k ≤ ex2W ε k + ex2V k)
      (ex2A2_sub_ex2A1_ge_eighth hk) (by positivity)
      (add_nonneg (ex2W_nonneg ε k) (ex2V_pos (by omega)).le)
    calc (1 / 16 : ℝ) * ((k : ℝ) ^ 2)⁻¹
        = ex2V k * ((1 / 8 : ℝ) * Real.exp (k : ℝ)) / 2 := h1.symm
      _ ≤ (ex2W ε k + ex2V k) * (ex2A2 k - ex2A1 k) / 2 := by linarith
      _ = ∫ y in Ioc (ex2A1 k) (ex2A2 k), ex2RawF ε y := h12_eq.symm
      _ ≤ ∫ y in Ioc (ex2A k) (ex2A (k + 1)), ex2RawF ε y :=
          setIntegral_mono_set (integrableOn_ex2RawF_Ioc ε hk)
            (Eventually.of_forall (ex2RawF_nonneg hε0.le))
            (Eventually.of_forall (Ioc_subset_Ioc (ex2A_lt_ex2A1 k).le
              ((ex2A2_lt_ex2A3 k).trans (ex2A3_lt_ex2A_succ k)).le))

private lemma not_isSubexpDensity_ex2_comb {ε lam : ℝ} (hε0 : 0 < ε)
    (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2) :
    ¬ IsSubexpDensity (normalizeDensity (fun t ↦ (1 - lam) * ex2RawF ε t + lam * ex2RawG ε t)) := by
  set raw : ℝ → ℝ := fun t ↦ (1 - lam) * ex2RawF ε t + lam * ex2RawG ε t
  have hraw_lb : ∀ t, (1 / 2 : ℝ) * ex2RawF ε t ≤ raw t := fun t ↦ by
    have hF := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - lam) (ex2RawF_nonneg hε0.le t)
    have hG := mul_nonneg hlam0 (ex2RawG_nonneg (ε := ε) (by linarith) t)
    change (1 / 2 : ℝ) * ex2RawF ε t ≤ (1 - lam) * ex2RawF ε t + lam * ex2RawG ε t; linarith
  have hraw_int : Integrable raw volume :=
    ((integrable_ex2RawF hε0.le).const_mul _).add ((integrable_ex2RawG hε0.le).const_mul _)
  have hraw_pos : 0 < ∫ t, raw t :=
    ((mul_pos (by norm_num) (integral_ex2RawF_pos hε0.le)).trans_eq
      (integral_const_mul _ _).symm).trans_le
      (integral_mono ((integrable_ex2RawF hε0.le).const_mul _) hraw_int hraw_lb)
  have hx_top : Tendsto (fun k : ℕ ↦ ex2A3 (k ^ 2)) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ ↦ show ex2A (k ^ 2) ≤ ex2A3 (k ^ 2) by
        have hle := Real.exp_le_exp.mpr (Nat.cast_le (α := ℝ).mpr (Nat.le_succ (k ^ 2)))
        rw [ex2A3_def, ex2A_def]; linarith)
      (tendsto_ex2A_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b, fun k hk ↦ hk.trans (by rw [sq]; exact Nat.le_mul_self k)⟩))
  let c : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * (k : ℝ) ^ (2 + 2 * ε)
  refine not_isSubexpDensity_of_subinterval_lb
    (isPosProbDensity_normalizeDensity
      (((measurable_ex2RawF ε).const_mul _).add ((measurable_ex2RawG (by linarith)).const_mul _))
      (fun t ↦ (mul_nonneg (by positivity) (ex2RawF_nonneg hε0.le t)).trans (hraw_lb t))
      (fun t ht ↦ by dsimp only [raw]; rw [ex2RawF_of_neg ε ht, ex2RawG_of_neg ε ht]; ring)
      hraw_int hraw_pos)
    hx_top (u := ex2A) (v := fun k ↦ ex2A (k + 1)) (c := c) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with k hk
    exact ⟨(ex2A_pos k).le, strictMono_ex2A.monotone (Nat.le_succ k),
      (strictMono_ex2A.monotone (by nlinarith : k + 1 ≤ k ^ 2)).trans
        (ex2A_lt_ex2A3 (by nlinarith)).le⟩
  · filter_upwards [eventually_ge_atTop 4] with k _
    exact normalizeDensity_pos hraw_pos
      ((mul_pos (by norm_num) (ex2RawF_pos hε0.le (by rw [ex2A3_def]; positivity))).trans_le
        (hraw_lb _))
  · filter_upwards [eventually_ge_atTop 4] with k hk y hy
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hF_lb := (ex2RawF_peak_estimates hε0 hk).1 y hy
    have hraw_x : raw (ex2A3 (k ^ 2)) = ex2W ε (k ^ 2) := by
      dsimp only [raw]
      rw [ex2RawF_of_mem_Icc_4 ε (by nlinarith) ⟨le_rfl, (ex2A3_lt_ex2A_succ (k ^ 2)).le⟩,
        segLerp_left,
        ex2RawG_of_mem_Icc_4 ε (by nlinarith) ⟨le_rfl, (ex2A3_lt_ex2A_succ (k ^ 2)).le⟩,
        segLerp_left]; ring
    have hc_eq : c k * ex2W ε (k ^ 2) = (1 / 4 : ℝ) * ex2V (k ^ 2) := by
      dsimp only [c]; rw [ex2W_def, ex2V_def]
      have hr1 : ((k ^ 2 : ℕ) : ℝ) ^ (-(3 + ε)) = (k : ℝ) ^ (-6 - 2 * ε) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le]
        congr 1; push_cast; ring
      have hr2 : (k : ℝ) ^ (2 + 2 * ε) * (k : ℝ) ^ (-6 - 2 * ε) = (((k ^ 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_add hk_pos, show 2 + 2 * ε + (-6 - 2 * ε) = -4 by ring,
          Real.rpow_neg hk_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [hr1]; linear_combination ((1 / 4 : ℝ) * Real.exp (-((k ^ 2 : ℕ) : ℝ))) * hr2
    rw [normalizeDensity_def, normalizeDensity_def, hraw_x, mul_left_comm, hc_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [hraw_lb (ex2A3 (k ^ 2) - y)])
      (inv_nonneg.mpr hraw_pos.le)
  · refine tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop (div_pos (inv_pos.mpr hraw_pos) (by norm_num : (0 : ℝ) < 128))
        ((tendsto_rpow_atTop (by positivity : 0 < 2 * ε)).comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 4] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_F := (ex2RawF_peak_estimates hε0 hk).2
    have hraw_blk : (1 / 2 : ℝ) * ∫ y in Ioc (ex2A k) (ex2A (k + 1)), ex2RawF ε y ≤
        ∫ y in Ioc (ex2A k) (ex2A (k + 1)), raw y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on ((integrableOn_ex2RawF_Ioc ε hk).const_mul _)
        hraw_int.integrableOn measurableSet_Ioc fun y _ ↦ hraw_lb y
    have hint_lb : ((∫ t, raw t)⁻¹ / 32) * ((k : ℝ) ^ 2)⁻¹ ≤
        ∫ y in Icc (ex2A k) (ex2A (k + 1)), normalizeDensity raw y := by
      rw [integral_Icc_eq_integral_Ioc]; simp_rw [normalizeDensity_def]; rw [integral_const_mul]
      rw [show ((∫ t, raw t)⁻¹ / 32) * ((k : ℝ) ^ 2)⁻¹ =
        (∫ t, raw t)⁻¹ * ((1 / 32 : ℝ) * ((k : ℝ) ^ 2)⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hraw_pos.le)
    have hrpow_prod : (k : ℝ) ^ (2 + 2 * ε) * ((k : ℝ) ^ 2)⁻¹ = (k : ℝ) ^ (2 * ε) := by
      rw [rpow_neg_nat_eq hk_pos.le 2, Nat.cast_ofNat, ← Real.rpow_add hk_pos]; congr 1; ring
    dsimp only [Function.comp_apply, c]
    calc ((∫ t, raw t)⁻¹ / 128) * (k : ℝ) ^ (2 * ε)
        = ((1 / 4 : ℝ) * (k : ℝ) ^ (2 + 2 * ε)) *
            (((∫ t, raw t)⁻¹ / 32) * ((k : ℝ) ^ 2)⁻¹) := by rw [← hrpow_prod]; ring
      _ ≤ ((1 / 4 : ℝ) * (k : ℝ) ^ (2 + 2 * ε)) *
            ∫ y in Icc (ex2A k) (ex2A (k + 1)), normalizeDensity raw y :=
          mul_le_mul_of_nonneg_left hint_lb (by positivity)

/-- `ex2F ε` is not subexponential (`ex2F ε ∉ 𝒮`) when `0 < ε`. -/
theorem not_isSubexpDensity_ex2F {ε : ℝ} (hε0 : 0 < ε) : ¬ IsSubexpDensity (ex2F ε) := by
  rw [show ex2F ε = normalizeDensity (fun t ↦ (1 - (0 : ℝ)) * ex2RawF ε t + (0 : ℝ) * ex2RawG ε t)
    by ext x; simp [ex2F_def]]
  exact not_isSubexpDensity_ex2_comb hε0 le_rfl (by norm_num)

/-- `ex2Mix ε` is not subexponential (`ex2Mix ε ∉ 𝒮`) when `0 < ε`. -/
theorem not_isSubexpDensity_ex2Mix {ε : ℝ} (hε0 : 0 < ε) : ¬ IsSubexpDensity (ex2Mix ε) := by
  rw [ex2Mix_eq_normalizeDensity_ex2RawH hε0.le,
    show ex2RawH ε = fun t ↦ (1 - (1 / 2 : ℝ)) * ex2RawF ε t + (1 / 2 : ℝ) * ex2RawG ε t by
      ext t; rw [ex2RawH_def]; ring]
  exact not_isSubexpDensity_ex2_comb hε0 (by norm_num) le_rfl

end SubexpAndNonSubexp

/-! ### 6. Lower Envelope and Combined Example 2 Summary -/

section LowerEnvelope

private lemma hasDerivAt_lowerEnv {p x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-p))
      (-((x ^ 2)⁻¹ * (Real.log x) ^ (-p) + p * (x ^ 2)⁻¹ * (Real.log x) ^ (-p - 1))) x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  refine ((hasDerivAt_inv hx_pos.ne').mul
    ((Real.hasDerivAt_rpow_const (Or.inl (Real.log_pos hx).ne')).comp x
      (Real.hasDerivAt_log hx_pos.ne'))).congr_deriv ?_
  dsimp only [Function.comp_apply]; field_simp [hx_pos.ne']; ring

private lemma convexOn_lowerEnv {p : ℝ} (hp : 0 ≤ p) :
    ConvexOn ℝ (Ici (Real.exp 1)) (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-p)) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine MonotoneOn.convexOn_of_deriv (convex_Ici _)
    (fun _ hx ↦ (hasDerivAt_lowerEnv (he1.trans_le hx)).continuousAt.continuousWithinAt)
    (fun _ hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_lowerEnv (he1.trans hx)).differentiableAt.differentiableWithinAt)
    (fun x hx y hy hxy ↦ ?_)
  rw [interior_Ici] at hx hy
  have hx1 : 1 < x := he1.trans hx; have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hinv_sq : (y ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ := inv_anti₀ (pow_pos hx0 2) (pow_le_pow_left₀ hx0.le hxy 2)
  rw [(hasDerivAt_lowerEnv hx1).deriv, (hasDerivAt_lowerEnv (he1.trans hy)).deriv]
  exact neg_le_neg (add_le_add
    (mul_le_mul hinv_sq (Real.rpow_le_rpow_of_nonpos hlogx hlog_le (by linarith))
      (Real.rpow_nonneg (hlogx.le.trans hlog_le) _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hinv_sq hp)
      (Real.rpow_le_rpow_of_nonpos hlogx hlog_le (by linarith))
      (Real.rpow_nonneg (hlogx.le.trans hlog_le) _) (by positivity)))

private lemma antitoneOn_lowerEnv {p : ℝ} (hp : 0 ≤ p) :
    AntitoneOn (fun t : ℝ ↦ t⁻¹ * (Real.log t) ^ (-p)) (Ioi 1) := fun x hx _ _ hxy ↦ by
  have hx0 : 0 < x := zero_lt_one.trans hx; have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog_le : Real.log x ≤ Real.log _ := Real.log_le_log hx0 hxy
  exact mul_le_mul (inv_anti₀ hx0 hxy) (Real.rpow_le_rpow_of_nonpos hlogx hlog_le (by linarith))
    (Real.rpow_nonneg (hlogx.le.trans hlog_le) _) (by positivity)

/-- Explicit lower-envelope bound `x⁻¹ * (log x)^{-(3 + ε)} ≤ ex2RawF ε x` for all `x ≥ e^4`
when `0 ≤ ε`. -/
theorem ex2RawF_ge_lowerEnvelope {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : Real.exp 4 ≤ x) :
    x⁻¹ * (Real.log x) ^ (-(3 + ε)) ≤ ex2RawF ε x := by
  let u : ℝ → ℝ := fun t ↦ t⁻¹ * (Real.log t) ^ (-(3 + ε))
  have hp : 0 ≤ 3 + ε := by linarith
  have hu_ex2A : ∀ m : ℕ, u (ex2A m) = ex2W ε m := fun m ↦ by
    dsimp only [u]; rw [ex2A_def, ex2W_def, Real.log_exp, Real.exp_neg]
  rw [show Real.exp 4 = ex2A 4 by rw [ex2A_def]; norm_num] at hx
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [ex2RawF_of_mem_Icc_1 ε le_rfl ⟨le_rfl, (ex2A_lt_ex2A1 4).le⟩, ← hu_ex2A 4]
  · obtain ⟨n, hn, hxn⟩ := exists_block_mem_Ioc strictMono_ex2A tendsto_ex2A_atTop 4 hgt
    have han_gt1 : 1 < ex2A n := by
      rw [ex2A_def]; exact Real.one_lt_exp_iff.mpr (Nat.cast_pos.mpr (by omega))
    rcases le_total x (ex2A3 n) with hle3 | hge3
    · exact (antitoneOn_lowerEnv hp han_gt1 (han_gt1.trans hxn.1) hxn.1.le).trans
        ((hu_ex2A n).trans_le ((ex2RawG_of_mem_Icc_13 ε hn ⟨hxn.1.le, hle3⟩).symm.trans_le
          (ex2RawG_le_ex2RawF hε x)))
    · set a : ℝ := ex2A3 n; set b : ℝ := ex2A (n + 1)
      have hab : a < b := ex2A3_lt_ex2A_succ n; have hba : 0 < b - a := sub_pos.mpr hab
      have ha_ge_e : Real.exp 1 ≤ a := by
        have h1 : ex2A 1 ≤ ex2A n := strictMono_ex2A.monotone (by omega)
        rw [ex2A_def, Nat.cast_one] at h1; exact h1.trans (ex2A_lt_ex2A3 hn).le
      let w₁ : ℝ := (b - x) / (b - a); let w₂ : ℝ := (x - a) / (b - a)
      have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hxn.2) hba.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hge3) hba.le
      have hconv := (convexOn_lowerEnv hp).2 ha_ge_e (ha_ge_e.trans hab.le) hw₁ hw₂
        (by dsimp only [w₁, w₂]; rw [← add_div, sub_add_sub_cancel, div_self hba.ne'])
      rw [show w₁ • a + w₂ • b = x by
          dsimp only [w₁, w₂]; rw [smul_eq_mul, smul_eq_mul]; field_simp [hba.ne']; ring,
        smul_eq_mul, smul_eq_mul] at hconv
      have hua : u a ≤ ex2W ε n :=
        (antitoneOn_lowerEnv hp han_gt1 (han_gt1.trans (ex2A_lt_ex2A3 hn))
          (ex2A_lt_ex2A3 hn).le).trans_eq (hu_ex2A n)
      have hseg_eq : w₁ * ex2W ε n + w₂ * ex2W ε (n + 1) =
          segLerp a b (ex2W ε n) (ex2W ε (n + 1)) x := by
        dsimp only [w₁, w₂]; rw [segLerp_def]; field_simp [hba.ne']; ring
      rw [ex2RawF_of_mem_Icc_4 ε hn ⟨hge3, hxn.2⟩, ← hseg_eq]
      exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left hua hw₁)
        (le_of_eq (congrArg (w₂ * ·) (hu_ex2A (n + 1)))))

/-- Normalized lower-envelope bound for `ex2F ε` when `0 ≤ ε`. -/
theorem ex2F_ge_lowerEnvelope {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ c > 0, ∀ x ≥ Real.exp 4, c * (x⁻¹ * (Real.log x) ^ (-(3 + ε))) ≤ ex2F ε x :=
  ⟨(∫ t, ex2RawF ε t)⁻¹, inv_pos.mpr (integral_ex2RawF_pos hε), fun _ hx ↦ by
    rw [ex2F_def, normalizeDensity_def]
    exact mul_le_mul_of_nonneg_left (ex2RawF_ge_lowerEnvelope hε hx)
      (inv_nonneg.mpr (integral_ex2RawF_pos hε).le)⟩

/-- Combined summary of the core Example 2 properties for `0 < ε < 1`:
`ex2F ε ∈ ℒ ∩ 𝒮^c ∩ 𝒟^c`, `ex2G ε ∈ 𝒮 ∩ 𝒜`, `ex2F ε ≠ o(ex2G ε)`, `ex2G ε ≠ o(ex2F ε)`, and
the mixture `ex2Mix ε` (with `ex2MixP ε ∈ (0, 1)`) lies in `ℒ ∩ 𝒮^c`. -/
theorem example2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPosProbDensity (ex2F ε) ∧ IsLongTailedFn (ex2F ε) ∧
      ¬ IsSubexpDensity (ex2F ε) ∧ ¬ IsAlmostDecreasing (ex2F ε) ∧
      IsPosProbDensity (ex2G ε) ∧ IsSubexpDensity (ex2G ε) ∧
      IsAsymptoticNonIncreasing (ex2G ε) ∧ ¬ ((ex2F ε) =o[atTop] (ex2G ε)) ∧
      ¬ ((ex2G ε) =o[atTop] (ex2F ε)) ∧ ex2MixP ε ∈ Ioo 0 1 ∧
      IsPosProbDensity (ex2Mix ε) ∧ IsLongTailedFn (ex2Mix ε) ∧ ¬ IsSubexpDensity (ex2Mix ε) :=
  ⟨isPosProbDensity_ex2F hε0.le, isLongTailedFn_ex2F hε0.le hε1, not_isSubexpDensity_ex2F hε0,
    not_isAlmostDecreasing_ex2F hε0.le, isPosProbDensity_ex2G hε0.le,
    isSubexpDensity_ex2G hε0.le hε1, isAsymptoticNonIncreasing_ex2G hε0.le,
    ex2F_not_little_o_ex2G hε0.le, ex2G_not_little_o_ex2F hε0.le, ex2MixP_mem_Ioo hε0.le,
    isPosProbDensity_ex2Mix hε0.le, isLongTailedFn_ex2Mix hε0.le hε1,
    not_isSubexpDensity_ex2Mix hε0⟩
/-- Convolution non-subexponentiality theorem for Example 2 (`ε ∈ (0, 1)`): since
`ex2Mix ε ∈ 𝒮^c`, the contraposition of Lemma 1(i) (`lem_conv_sum_i`) yields
`ex2F ε ⋆ ex2G ε ∈ ℒ ∩ 𝒮^c`. -/
theorem example2_convolution {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPosProbDensity (ex2F ε ⋆ ex2G ε) ∧ IsLongTailedFn (ex2F ε ⋆ ex2G ε) ∧
      ¬ IsSubexpDensity (ex2F ε ⋆ ex2G ε) := by
  have hf := isPosProbDensity_ex2F hε0.le
  have hg := isPosProbDensity_ex2G hε0.le
  have hfl := isLongTailedFn_ex2F hε0.le hε1
  have hgl := isLongTailedFn_ex2G hε0.le hε1
  refine ⟨isPosProbDensity_convolution hf hg,
    hfl.convolution hgl hf.isProbDensity hg.isProbDensity, fun hconv ↦ ?_⟩
  exact not_isSubexpDensity_ex2Mix hε0
    ((funext (ex2Mix_def ε) : ex2Mix ε = _).symm ▸
      lem_conv_sum_mixture_of_subexp hf hg hfl hgl hconv (ex2MixP_mem_Ioo hε0.le))
end LowerEnvelope

end Papers.arxiv_2308_16727
