module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Real.LogarithmicMean

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Extended Binary Power Means, Cauchy–Stolarsky Means, Dual Means, and Balancing Functions

Formalizes the two-variable means on `[0, ∞) × [0, ∞)` and locally-balanced scaling kernels used
for Markov chain reversibilizations in `arXiv:2303.03650v4`:

1. **Extended binary power means** `binPowerMean p a b` (`p : EReal`), unifying `min` (`⊥`),
   negative-order power means (`p < 0`, guarded by `0` on the boundary axes), `√(a * b)` (`0`),
   positive-order power means (`0 < p`), and `max` (`⊤`), with limits at `0` and `±∞`,
   monotonicity in `p`, and strict equality characterizations.
2. **Quasi-arithmetic, Cauchy, and Lagrange means** (`quasiArithMean`, `cauchyMeanFun`,
   `lagrangeMeanFun`), with bridges to `binPowerMean` and Cauchy mean-value innerness.
3. **Homogeneous Stolarsky–Cauchy and generalized logarithmic means**
   (`stolarskyCauchyMean`, `genLogarithmicMean`), the integer geometric-sum reduction,
   right-hand convergence `q → 0⁺` to `genLogarithmicMean`, and Lin's sharp Lorentz-mean
   sandwich `P_0 ≤ L ≤ P_{1/3} ≤ P_1`.
4. **General binary means, dual means, and balancing functions** (`IsBinaryMean`,
   `IsSymmBinaryMean`, `IsHomogBinaryMean`, `dualBinaryMean`,
   `IsBalancingFunction`, `balancedMean`, and the power, Stolarsky–Cauchy, logarithmic,
   and dual-mean balancing kernels).

## Main declarations

* `binPowerMean`, `binPowerMean_def`, `binPowerMean_bot`, `binPowerMean_top`,
  `binPowerMean_zero`, `binPowerMean_coe_of_pos`, `binPowerMean_coe_of_neg_of_pos`,
  `binPowerMean_coe_neg_one`, `binPowerMean_one`, `binPowerMean_self`,
  `binPowerMean_comm`, `binPowerMean_mul_left`, `min_le_binPowerMean`,
  `binPowerMean_le_max`, `tendsto_binPowerMean_zero`, `tendsto_binPowerMean_atTop`,
  `tendsto_binPowerMean_atBot`, `binPowerMean_mono`,
  `binPowerMean_strictMono_of_pos`, `binPowerMean_eq_iff_of_pos`,
  `binPowerMean_eq_iff_of_zero_lt_right`.
* `quasiArithMean`, `cauchyMeanFun`, `lagrangeMeanFun`, `cauchyMeanFun_mem_Icc`.
* `stolarskyCauchyMean`, `stolarskyCauchyMean_two_one`,
  `stolarskyCauchyMean_nat_one`, `genLogarithmicMean`,
  `genLogarithmicMean_one_eq_logarithmicMean`, `tendsto_stolarskyCauchyMean_zero_right`,
  `logarithmicMean_lt_binPowerMean_third`, `logarithmicMean_le_binPowerMean_third`,
  `binPowerMean_third_le_one`.
* `IsBinaryMean`, `IsSymmBinaryMean`, `IsHomogBinaryMean`, `dualBinaryMean`,
  `dualBinaryMean_binPowerMean`, `dualBinaryMean_one`, `IsBalancingFunction`,
  `balancedMean`, `powerBalancingFun`, `cauchyBalancingFun`, `logBalancingFun`,
  `dualMeanBalancingFun`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2303.03650v4`):
* Section 2 (`\label{def:Pp}`, lines 231–248) & Section 3.5 (lines 1144–1155):
  `binPowerMean` and its limiting, monotonicity, and equality properties.
* Section 4 (`\label{sec:gmean}`, `\label{eq:Fg}`, `\label{def:lcmean}`, lines 1417–1476):
  `quasiArithMean`, `balancedMean`, `IsBalancingFunction`,
  `powerBalancingFun`, `cauchyMeanFun`, `lagrangeMeanFun`.
* Section 4.1 (`\label{thm:cauchymean}`, `\label{thm:logmean}`, `\label{rk:logcauchymean}`,
  `\label{thm:AMLMGM}`, lines 1477–1608): `stolarskyCauchyMean`,
  `cauchyBalancingFun`, `genLogarithmicMean`, `logBalancingFun`,
  `tendsto_stolarskyCauchyMean_zero_right`, `logarithmicMean_le_binPowerMean_third`.
* Section 4.2 (`\label{subsec:dual}`, `\label{thm:dualrev}`, lines 1609–1670):
  `IsBinaryMean`, `IsSymmBinaryMean`, `IsHomogBinaryMean`,
  `dualBinaryMean`, `dualMeanBalancingFun`.
-/
@[expose] public section
open Filter Set
open scoped Topology
namespace Papers.arxiv_2303_03650
open Real

/-! ### 1. Extended Binary Power Mean -/
section BinPowerMean
/-- Extended binary power mean of order `p : EReal` on `[0, ∞) × [0, ∞)` (extended by `0` when
`a < 0` or `b < 0`, and by `0` on the boundary axes when `p < 0`). -/
noncomputable def binPowerMean (p : EReal) (a b : ℝ) : ℝ :=
  if 0 ≤ a ∧ 0 ≤ b then
    if p = ⊥ then min a b else if p = ⊤ then max a b else
      let r := p.toReal
      if r = 0 then √(a * b) else if 0 < r then ((a ^ r + b ^ r) / 2) ^ (1 / r)
      else if 0 < a ∧ 0 < b then ((a ^ r + b ^ r) / 2) ^ (1 / r) else 0
  else 0
theorem binPowerMean_def (p : EReal) (a b : ℝ) :
    binPowerMean p a b = if 0 ≤ a ∧ 0 ≤ b then
        if p = ⊥ then min a b else if p = ⊤ then max a b else
          let r := p.toReal
          if r = 0 then √(a * b) else if 0 < r then ((a ^ r + b ^ r) / 2) ^ (1 / r)
          else if 0 < a ∧ 0 < b then ((a ^ r + b ^ r) / 2) ^ (1 / r) else 0
      else 0 := rfl
@[simp, grind =] theorem binPowerMean_of_lt_zero_left (p : EReal) {a : ℝ} (ha : a < 0)
    (b : ℝ) : binPowerMean p a b = 0 := by simp [binPowerMean_def, not_le.mpr ha]
@[simp, grind =] theorem binPowerMean_of_lt_zero_right (p : EReal) (a : ℝ) {b : ℝ}
    (hb : b < 0) : binPowerMean p a b = 0 := by simp [binPowerMean_def, not_le.mpr hb]
@[simp, grind =] theorem binPowerMean_bot {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean ⊥ a b = min a b := by simp [binPowerMean_def, ha, hb]
@[simp, grind =] theorem binPowerMean_top {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean ⊤ a b = max a b := by simp [binPowerMean_def, ha, hb]
@[simp, grind =] theorem binPowerMean_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean 0 a b = √(a * b) := by rw [binPowerMean_def]; simp [ha, hb, sqrt_mul ha]
@[simp, grind =] theorem binPowerMean_coe_of_pos {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : binPowerMean (r : EReal) a b = ((a ^ r + b ^ r) / 2) ^ (1 / r) := by
  rw [binPowerMean_def]; simp [ha, hb, hr, hr.ne']
@[simp, grind =] theorem binPowerMean_coe_of_neg_of_pos {r a b : ℝ} (hr : r < 0) (ha : 0 < a)
    (hb : 0 < b) : binPowerMean (r : EReal) a b = ((a ^ r + b ^ r) / 2) ^ (1 / r) := by
  rw [binPowerMean_def]; simp [ha.le, hb.le, ha, hb, hr.ne, not_lt.mpr hr.le]

/-- Closed-form power-mean formula for `binPowerMean (r : EReal) a b` when `r ≠ 0` and
`0 < a, 0 < b`. -/
theorem binPowerMean_coe_of_ne_zero {r a b : ℝ} (hr : r ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    binPowerMean (r : EReal) a b = ((a ^ r + b ^ r) / 2) ^ (1 / r) := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · exact binPowerMean_coe_of_neg_of_pos hlt ha hb
  · exact binPowerMean_coe_of_pos hgt ha.le hb.le
@[simp, grind =] theorem binPowerMean_coe_of_neg_zero_left {r : ℝ} (hr : r < 0) (b : ℝ) :
    binPowerMean (r : EReal) 0 b = 0 := by
  by_cases hb : 0 ≤ b
  · rw [binPowerMean_def]; simp [hb, hr.ne, not_lt.mpr hr.le]
  · exact binPowerMean_of_lt_zero_right _ 0 (lt_of_not_ge hb)
@[simp, grind =] theorem binPowerMean_coe_of_neg_zero_right {r : ℝ} (hr : r < 0) (a : ℝ) :
    binPowerMean (r : EReal) a 0 = 0 := by
  by_cases ha : 0 ≤ a
  · rw [binPowerMean_def]; simp [ha, hr.ne, not_lt.mpr hr.le]
  · exact binPowerMean_of_lt_zero_left _ (lt_of_not_ge ha) 0
@[simp, grind =] theorem binPowerMean_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean 1 a b = (a + b) / 2 := by
  change binPowerMean ((1 : ℝ) : EReal) a b = (a + b) / 2
  rw [binPowerMean_coe_of_pos one_pos ha hb]; simp
@[simp, grind =] theorem binPowerMean_coe_neg_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : binPowerMean (-1) a b = 2 * a * b / (a + b) := by
  change binPowerMean ((-1 : ℝ) : EReal) a b = 2 * a * b / (a + b)
  rcases eq_or_lt_of_le ha with rfl | hap
  · rw [binPowerMean_coe_of_neg_zero_left neg_one_lt_zero]; simp
  · rcases eq_or_lt_of_le hb with rfl | hbp
    · rw [binPowerMean_coe_of_neg_zero_right neg_one_lt_zero]; simp
    · rw [binPowerMean_coe_of_neg_of_pos neg_one_lt_zero hap hbp, rpow_neg_one, rpow_neg_one,
        show a⁻¹ + b⁻¹ = (a + b) / (a * b) by field_simp [hap.ne', hbp.ne']; ring,
        show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, rpow_neg_one]
      field_simp [hap.ne', hbp.ne', hab.ne']
@[simp, grind =] theorem binPowerMean_self (p : EReal) {a : ℝ} (ha : 0 ≤ a) :
    binPowerMean p a a = a := by
  cases p with
  | bot => simp [ha]
  | top => simp [ha]
  | coe r =>
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rcases eq_or_lt_of_le ha with rfl | hap; · simp [hr]
      · rw [binPowerMean_coe_of_neg_of_pos hr hap hap, add_self_div_two, ← rpow_mul ha,
          mul_one_div_cancel hr.ne, rpow_one]
    · rw [EReal.coe_zero, binPowerMean_zero ha ha, sqrt_mul_self ha]
    · rw [binPowerMean_coe_of_pos hr ha ha, add_self_div_two, ← rpow_mul ha,
        mul_one_div_cancel hr.ne', rpow_one]
/-- Piecewise harmonic-mean evaluation of `binPowerMean (-1) a b` for `0 ≤ a, 0 ≤ b`. -/
theorem binPowerMean_coe_neg_one_eq_ite {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean (-1) a b = if 0 < a + b then 2 * a * b / (a + b) else 0 := by
  split_ifs with hab; · exact binPowerMean_coe_neg_one ha hb hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; exact binPowerMean_self (-1) le_rfl
/-- Nonnegativity of `binPowerMean` everywhere on `EReal × ℝ × ℝ`. -/
theorem binPowerMean_nonneg (p : EReal) (a b : ℝ) : 0 ≤ binPowerMean p a b := by
  rw [binPowerMean_def]; dsimp only
  split_ifs with hab _ _ _ _ hpos
  · exact le_min hab.1 hab.2
  · exact le_trans hab.1 (le_max_left a b)
  · exact sqrt_nonneg _
  · have ha := hab.1; have hb := hab.2; positivity
  · have ha := hpos.1; have hb := hpos.2; positivity
  · exact le_rfl
  · exact le_rfl
/-- Symmetry of `binPowerMean` in its two real arguments. -/
theorem binPowerMean_comm (p : EReal) (a b : ℝ) : binPowerMean p a b = binPowerMean p b a := by
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · rcases hab with ⟨ha, hb⟩
    cases p with
    | bot => simp [ha, hb, min_comm]
    | top => simp [ha, hb, max_comm]
    | coe r =>
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · by_cases hp : 0 < a ∧ 0 < b
        · rw [binPowerMean_coe_of_neg_of_pos hr hp.1 hp.2,
            binPowerMean_coe_of_neg_of_pos hr hp.2 hp.1, add_comm (a ^ r)]
        · have hp' : ¬(0 < b ∧ 0 < a) := fun h ↦ hp ⟨h.2, h.1⟩
          rw [binPowerMean_def, binPowerMean_def]; simp [ha, hb, hr.ne, not_lt.mpr hr.le, hp, hp']
      · rw [EReal.coe_zero, binPowerMean_zero ha hb, binPowerMean_zero hb ha, mul_comm]
      · rw [binPowerMean_coe_of_pos hr ha hb, binPowerMean_coe_of_pos hr hb ha, add_comm (a ^ r)]
  · have hab' : ¬(0 ≤ b ∧ 0 ≤ a) := fun h ↦ hab ⟨h.2, h.1⟩; simp [binPowerMean_def, hab, hab']
/-- Positive homogeneity of degree `1` for `binPowerMean` on `[0, ∞) × [0, ∞)`. -/
theorem binPowerMean_mul_left (p : EReal) {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean p (c * a) (c * b) = c * binPowerMean p a b := by
  rcases eq_or_lt_of_le hc with rfl | hcp; · simp
  have hca : 0 ≤ c * a := mul_nonneg hc ha; have hcb : 0 ≤ c * b := mul_nonneg hc hb
  cases p with
  | bot =>
    rw [binPowerMean_bot hca hcb, binPowerMean_bot ha hb]
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hc)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hc)]
  | top =>
    rw [binPowerMean_top hca hcb, binPowerMean_top ha hb]
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hc)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hc)]
  | coe r =>
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · by_cases hab : 0 < a ∧ 0 < b
      · rw [binPowerMean_coe_of_neg_of_pos hr (mul_pos hcp hab.1) (mul_pos hcp hab.2),
          binPowerMean_coe_of_neg_of_pos hr hab.1 hab.2, mul_rpow hc ha, mul_rpow hc hb,
          ← mul_add, mul_div_assoc, mul_rpow (rpow_nonneg hc r) (by positivity),
          ← rpow_mul hc, mul_one_div_cancel hr.ne, rpow_one]
      · rcases not_and_or.mp hab with ha0 | hb0
        · rw [le_antisymm (not_lt.mp ha0) ha]; simp [hr]
        · rw [le_antisymm (not_lt.mp hb0) hb]; simp [hr]
    · rw [EReal.coe_zero, binPowerMean_zero hca hcb, binPowerMean_zero ha hb,
        show c * a * (c * b) = c ^ 2 * (a * b) by ring, sqrt_mul (sq_nonneg c), sqrt_sq hc]
    · rw [binPowerMean_coe_of_pos hr hca hcb, binPowerMean_coe_of_pos hr ha hb,
        mul_rpow hc ha, mul_rpow hc hb, ← mul_add, mul_div_assoc,
        mul_rpow (rpow_nonneg hc r) (by positivity), ← rpow_mul hc,
        mul_one_div_cancel hr.ne', rpow_one]
private lemma binPowerMean_coe_neg_eq_inv {r a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    binPowerMean ((-r : ℝ) : EReal) a b = (binPowerMean (r : EReal) a⁻¹ b⁻¹)⁻¹ := by
  by_cases hr : r = 0
  · subst hr; simp only [neg_zero, EReal.coe_zero]
    rw [binPowerMean_zero ha.le hb.le, binPowerMean_zero (inv_nonneg.mpr ha.le)
      (inv_nonneg.mpr hb.le), ← mul_inv, sqrt_inv, inv_inv]
  · rw [binPowerMean_coe_of_ne_zero (neg_ne_zero.mpr hr) ha hb,
      binPowerMean_coe_of_ne_zero hr (inv_pos.mpr ha) (inv_pos.mpr hb),
      rpow_neg ha.le, rpow_neg hb.le, inv_rpow ha.le, inv_rpow hb.le, div_neg,
      rpow_neg (by positivity)]
private lemma inv_max_inv_eq_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (max a⁻¹ b⁻¹)⁻¹ = min a b := by
  rcases le_total a b with h | h
  · rw [max_eq_left (inv_anti₀ ha h), min_eq_left h, inv_inv]
  · rw [max_eq_right (inv_anti₀ hb h), min_eq_right h, inv_inv]
private lemma binPowerMean_mem_Icc (p : EReal) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ binPowerMean p a b ∧ binPowerMean p a b ≤ max a b := by
  have hrpow : ∀ {r x y : ℝ}, 0 < r → 0 ≤ x → 0 ≤ y →
      min x y ≤ ((x ^ r + y ^ r) / 2) ^ (1 / r) ∧
        ((x ^ r + y ^ r) / 2) ^ (1 / r) ≤ max x y := fun {r x y} hr hx hy ↦ by
    have h1 : (min x y ^ r + min x y ^ r) / 2 ≤ (x ^ r + y ^ r) / 2 := by
      linarith [rpow_le_rpow (le_min hx hy) (min_le_left x y) hr.le,
        rpow_le_rpow (le_min hx hy) (min_le_right x y) hr.le]
    have h2 : (x ^ r + y ^ r) / 2 ≤ (max x y ^ r + max x y ^ r) / 2 := by
      linarith [rpow_le_rpow hx (le_max_left x y) hr.le, rpow_le_rpow hy (le_max_right x y) hr.le]
    have hL : min x y = ((min x y ^ r + min x y ^ r) / 2) ^ (1 / r) := by
      rw [add_self_div_two, ← rpow_mul (le_min hx hy), mul_one_div_cancel hr.ne', rpow_one]
    have hU : ((max x y ^ r + max x y ^ r) / 2) ^ (1 / r) = max x y := by
      rw [add_self_div_two, ← rpow_mul (le_trans hx (le_max_left x y)),
        mul_one_div_cancel hr.ne', rpow_one]
    exact ⟨hL ▸ rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hr).le,
      hU ▸ rpow_le_rpow (by positivity) h2 (one_div_pos.mpr hr).le⟩
  cases p with
  | bot => simp [ha, hb]
  | top => simp [ha, hb]
  | coe r =>
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · by_cases hab : 0 < a ∧ 0 < b
      · rw [show (r : EReal) = ((-(-r) : ℝ) : EReal) by simp,
          binPowerMean_coe_neg_eq_inv hab.1 hab.2,
          binPowerMean_coe_of_pos (neg_pos.mpr hr) (inv_nonneg.mpr ha) (inv_nonneg.mpr hb)]
        have hI := hrpow (neg_pos.mpr hr) (inv_nonneg.mpr ha) (inv_nonneg.mpr hb)
        have hpos : 0 < ((a⁻¹ ^ (-r) + b⁻¹ ^ (-r)) / 2) ^ (1 / -r) :=
          rpow_pos_of_pos (by have := rpow_pos_of_pos (inv_pos.mpr hab.1) (-r); positivity) _
        have hmax : (min a⁻¹ b⁻¹)⁻¹ = max a b := by
          rcases le_total a b with h | h
          · rw [min_eq_right (inv_anti₀ hab.1 h), max_eq_right h, inv_inv]
          · rw [min_eq_left (inv_anti₀ hab.2 h), max_eq_left h, inv_inv]
        exact ⟨(inv_max_inv_eq_min hab.1 hab.2) ▸ inv_anti₀ hpos hI.2,
          hmax ▸ inv_anti₀ (lt_min (inv_pos.mpr hab.1) (inv_pos.mpr hab.2)) hI.1⟩
      · rcases not_and_or.mp hab with ha0 | hb0
        · rw [le_antisymm (not_lt.mp ha0) ha, min_eq_left hb, max_eq_right hb,
            binPowerMean_coe_of_neg_zero_left hr]; exact ⟨le_rfl, hb⟩
        · rw [le_antisymm (not_lt.mp hb0) hb, min_eq_right ha, max_eq_left ha,
            binPowerMean_coe_of_neg_zero_right hr]; exact ⟨le_rfl, ha⟩
    · rw [EReal.coe_zero, binPowerMean_zero ha hb]; refine ⟨?_, ?_⟩
      · rw [← sqrt_sq (le_min ha hb), sq]
        exact sqrt_le_sqrt (mul_le_mul (min_le_left a b) (min_le_right a b) (le_min ha hb) ha)
      · rw [← sqrt_sq (le_trans ha (le_max_left a b)), sq]
        exact sqrt_le_sqrt (mul_le_mul (le_max_left a b) (le_max_right a b) hb
          (le_trans ha (le_max_left a b)))
    · rw [binPowerMean_coe_of_pos hr ha hb]; exact hrpow hr ha hb
/-- Lower innerness bound `min a b ≤ binPowerMean p a b` for `0 ≤ a, 0 ≤ b`. -/
theorem min_le_binPowerMean (p : EReal) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ binPowerMean p a b := (binPowerMean_mem_Icc p ha hb).1
/-- Upper innerness bound `binPowerMean p a b ≤ max a b` for `0 ≤ a, 0 ≤ b`. -/
theorem binPowerMean_le_max (p : EReal) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean p a b ≤ max a b := (binPowerMean_mem_Icc p ha hb).2
/-- Strict positivity of `binPowerMean p a b` for `0 < a, 0 < b`. -/
theorem binPowerMean_pos (p : EReal) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < binPowerMean p a b := (lt_min ha hb).trans_le (min_le_binPowerMean p ha.le hb.le)
private lemma tendsto_half_rpow_inv_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ ((1 / 2 : ℝ) ^ (1 / r))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ log (1 / 2) * r⁻¹) (𝓝[>] 0) atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (log_neg (by norm_num) (by norm_num))
      tendsto_inv_nhdsGT_zero
  refine (tendsto_exp_atBot.comp h1).congr fun r ↦ ?_
  rw [Function.comp_apply, rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div r]
/-- Punctured-neighborhood limit `lim_{r → 0} P_r(a, b) = P_0(a, b) = √(a * b)` for
`0 ≤ a, 0 ≤ b`. -/
theorem tendsto_binPowerMean_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun r : ℝ ↦ binPowerMean (r : EReal) a b) (𝓝[≠] 0) (𝓝 (binPowerMean 0 a b)) := by
  by_cases hab : 0 < a ∧ 0 < b
  · rcases hab with ⟨hap, hbp⟩; rw [binPowerMean_zero ha hb]
    let g : ℝ → ℝ := fun r ↦ log ((exp (r * log a) + exp (r * log b)) / 2)
    have hgd : HasDerivAt g ((log a + log b) / 2) 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ exp (r * log a)) (log a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (log a)).exp
      have h2 : HasDerivAt (fun r : ℝ ↦ exp (r * log b)) (log b) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (log b)).exp
      have hval : (exp ((0 : ℝ) * log a) + exp ((0 : ℝ) * log b)) / 2 = 1 := by norm_num
      refine (((h1.add h2).div_const 2).log (by simp)).congr_deriv ?_
      change (log a + log b) / 2 / ((exp (0 * log a) + exp (0 * log b)) / 2) = (log a + log b) / 2
      rw [hval, div_one]
    have hslope : Tendsto (fun r : ℝ ↦ g r / r) (𝓝[≠] 0) (𝓝 ((log a + log b) / 2)) := by
      simpa [show g 0 = 0 by simp [g], div_eq_inv_mul] using hgd.tendsto_slope_zero
    have hlim : exp ((log a + log b) / 2) = √(a * b) := by
      rw [← log_mul hap.ne' hbp.ne', sqrt_eq_rpow, rpow_def_of_pos (mul_pos hap hbp)]; ring_nf
    rw [← hlim]
    refine (continuous_exp.continuousAt.tendsto.comp hslope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    rw [binPowerMean_coe_of_ne_zero hr hap hbp]
    have hsum : (a ^ r + b ^ r) / 2 = (exp (r * log a) + exp (r * log b)) / 2 := by
      rw [rpow_def_of_pos hap, rpow_def_of_pos hbp, mul_comm (log a), mul_comm (log b)]
    have hpos : 0 < (a ^ r + b ^ r) / 2 := by have := rpow_pos_of_pos hap r; positivity
    rw [rpow_def_of_pos hpos, hsum, mul_one_div]; rfl
  · have h0 : binPowerMean 0 a b = 0 := by
      rcases not_and_or.mp hab with ha0 | hb0
      · rw [le_antisymm (not_lt.mp ha0) ha, binPowerMean_zero le_rfl hb, zero_mul, sqrt_zero]
      · rw [le_antisymm (not_lt.mp hb0) hb, binPowerMean_zero ha le_rfl, mul_zero, sqrt_zero]
    have hset : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := Set.ext fun _ ↦ ne_iff_lt_or_gt
    rw [h0, show 𝓝[≠] (0 : ℝ) = 𝓝[Iio 0 ∪ Ioi 0] 0 from congr_arg (nhdsWithin 0) hset,
      nhdsWithin_union, tendsto_sup]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : r < 0)
      rcases not_and_or.mp hab with ha0 | hb0
      · rw [le_antisymm (not_lt.mp ha0) ha, binPowerMean_coe_of_neg_zero_left hr]
      · rw [le_antisymm (not_lt.mp hb0) hb, binPowerMean_coe_of_neg_zero_right hr]
    · by_cases hboth : a = 0 ∧ b = 0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r _
        rw [hboth.1, hboth.2, binPowerMean_self _ le_rfl]
      · have hlim : Tendsto (fun r : ℝ ↦ max a b * (1 / 2 : ℝ) ^ (1 / r)) (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_half_rpow_inv_nhdsGT_zero.const_mul (max a b)
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        rw [binPowerMean_coe_of_pos hr ha hb]
        rcases not_and_or.mp hab with ha0 | hb0
        · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha; subst ha'
          rw [max_eq_right hb, zero_rpow hr.ne', zero_add, show b ^ r / 2 = b ^ r * (1 / 2) by ring,
            mul_rpow (rpow_nonneg hb r) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← rpow_mul hb,
            mul_one_div_cancel hr.ne', rpow_one]
        · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb; subst hb'
          rw [max_eq_left ha, zero_rpow hr.ne', add_zero, show a ^ r / 2 = a ^ r * (1 / 2) by ring,
            mul_rpow (rpow_nonneg ha r) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← rpow_mul ha,
            mul_one_div_cancel hr.ne', rpow_one]
/-- Full-neighborhood continuity limit `lim_{r → 0} P_r(a, b) = P_0(a, b)` for `0 ≤ a, 0 ≤ b`. -/
theorem tendsto_binPowerMean_nhds_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun r : ℝ ↦ binPowerMean (r : EReal) a b) (𝓝 0) (𝓝 (binPowerMean 0 a b)) :=
  continuousAt_iff_punctured_nhds.mpr (tendsto_binPowerMean_zero ha hb)
/-- Upper limit `lim_{r → +∞} P_r(a, b) = P_⊤(a, b) = max a b` for `0 ≤ a, 0 ≤ b`. -/
theorem tendsto_binPowerMean_atTop {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun r : ℝ ↦ binPowerMean (r : EReal) a b) atTop (𝓝 (binPowerMean ⊤ a b)) := by
  rw [binPowerMean_top ha hb]
  have hlow : Tendsto (fun r : ℝ ↦ max a b * (1 / 2 : ℝ) ^ (1 / r)) atTop (𝓝 (max a b)) := by
    have hrpow : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) ^ (1 / r)) atTop (𝓝 ((1 / 2 : ℝ) ^ (0 : ℝ))) :=
      (continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using hrpow.const_mul (max a b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [binPowerMean_coe_of_pos hr ha hb]
    have hsum : max a b ^ r ≤ a ^ r + b ^ r := by
      rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [rpow_nonneg hb r]
      · rw [h]; linarith [rpow_nonneg ha r]
    have hM : 0 ≤ max a b := le_trans ha (le_max_left a b)
    calc max a b * (1 / 2 : ℝ) ^ (1 / r) = (max a b ^ r * (1 / 2)) ^ (1 / r) := by
          rw [mul_rpow (rpow_nonneg hM r) (by norm_num), ← rpow_mul hM,
            mul_one_div_cancel hr.ne', rpow_one]
      _ = (max a b ^ r / 2) ^ (1 / r) := by ring_nf
      _ ≤ ((a ^ r + b ^ r) / 2) ^ (1 / r) :=
          rpow_le_rpow (by positivity) (by linarith) (one_div_pos.mpr hr).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _; exact binPowerMean_le_max _ ha hb
/-- Lower limit `lim_{r → -∞} P_r(a, b) = P_⊥(a, b) = min a b` for `0 ≤ a, 0 ≤ b`. -/
theorem tendsto_binPowerMean_atBot {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun r : ℝ ↦ binPowerMean (r : EReal) a b) atBot (𝓝 (binPowerMean ⊥ a b)) := by
  rw [binPowerMean_bot ha hb]
  by_cases hab : 0 < a ∧ 0 < b
  · rcases hab with ⟨hap, hbp⟩
    have htop := (tendsto_binPowerMean_atTop (inv_nonneg.mpr ha) (inv_nonneg.mpr hb)).comp
      tendsto_neg_atBot_atTop
    rw [binPowerMean_top (inv_nonneg.mpr ha) (inv_nonneg.mpr hb)] at htop
    have hinv := htop.inv₀ (lt_max_of_lt_left (inv_pos.mpr hap)).ne'
    rw [inv_max_inv_eq_min hap hbp] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with r _
    change (binPowerMean ((-r : ℝ) : EReal) a⁻¹ b⁻¹)⁻¹ = binPowerMean (r : EReal) a b
    rw [← binPowerMean_coe_neg_eq_inv hap hbp, neg_neg]
  · rcases not_and_or.mp hab with ha0 | hb0
    · rw [le_antisymm (not_lt.mp ha0) ha, min_eq_left hb]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
      exact (binPowerMean_coe_of_neg_zero_left hr b).symm
    · rw [le_antisymm (not_lt.mp hb0) hb, min_eq_right ha]; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
      exact (binPowerMean_coe_of_neg_zero_right hr a).symm
/-- Strict monotonicity of `p ↦ binPowerMean p a b` on `EReal` for distinct positive `a, b`. -/
theorem binPowerMean_strictMono_of_pos {p q : EReal} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hpq : p < q) : binPowerMean p a b < binPowerMean q a b := by
  have hainv : 0 < a⁻¹ := inv_pos.mpr ha; have hbinv : 0 < b⁻¹ := inv_pos.mpr hb
  have habinv : a⁻¹ ≠ b⁻¹ := fun h ↦ hab (inv_inj.mp h)
  have hpos_reals : ∀ {r s x y : ℝ}, 0 < r → r < s → 0 < x → 0 < y → x ≠ y →
      binPowerMean (r : EReal) x y < binPowerMean (s : EReal) x y :=
    fun {r s x y} hr hrs hx hy hxy ↦ by
      have hs : 0 < s := hr.trans hrs
      rw [binPowerMean_coe_of_pos hr hx.le hy.le, binPowerMean_coe_of_pos hs hx.le hy.le]
      have hne : x ^ r ≠ y ^ r := fun h ↦ hxy <| by
        rw [← rpow_one x, ← rpow_one y, ← mul_one_div_cancel hr.ne', rpow_mul hx.le,
          rpow_mul hy.le, h]
      have hsc := (strictConvexOn_rpow ((one_lt_div hr).mpr hrs)).2
        (mem_Ici.mpr (rpow_nonneg hx.le r)) (mem_Ici.mpr (rpow_nonneg hy.le r)) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hsc
      have hsc' : ((x ^ r + y ^ r) / 2) ^ (s / r) < (x ^ s + y ^ s) / 2 := by
        calc ((x ^ r + y ^ r) / 2) ^ (s / r) = (1 / 2 * x ^ r + 1 / 2 * y ^ r) ^ (s / r) := by
              ring_nf
          _ < 1 / 2 * (x ^ r) ^ (s / r) + 1 / 2 * (y ^ r) ^ (s / r) := hsc
          _ = (x ^ s + y ^ s) / 2 := by
              rw [← rpow_mul hx.le, ← rpow_mul hy.le, mul_div_cancel₀ _ hr.ne']; ring
      calc ((x ^ r + y ^ r) / 2) ^ (1 / r) = (((x ^ r + y ^ r) / 2) ^ (s / r)) ^ (1 / s) := by
            rw [← rpow_mul (by positivity), div_mul_div_cancel₀' hs.ne']
        _ < ((x ^ s + y ^ s) / 2) ^ (1 / s) :=
            rpow_lt_rpow (by positivity) hsc' (one_div_pos.mpr hs)
  have hzero_pos : ∀ {s x y : ℝ}, 0 < s → 0 < x → 0 < y → x ≠ y →
      binPowerMean 0 x y < binPowerMean (s : EReal) x y := fun {s x y} hs hx hy hxy ↦ by
    rw [binPowerMean_zero hx.le hy.le, binPowerMean_coe_of_pos hs hx.le hy.le]
    have hne : √(x ^ s) ≠ √(y ^ s) := fun h ↦ hxy <| by
      have hsq : x ^ s = y ^ s := by
        rw [← sq_sqrt (rpow_nonneg hx.le s), ← sq_sqrt (rpow_nonneg hy.le s), h]
      rw [← rpow_one x, ← rpow_one y, ← mul_one_div_cancel hs.ne', rpow_mul hx.le, rpow_mul hy.le,
        hsq]
    have hamgm : √(x ^ s * y ^ s) < (x ^ s + y ^ s) / 2 := by
      have hdiff : 0 < (√(x ^ s) - √(y ^ s)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hexp : (√(x ^ s) - √(y ^ s)) ^ 2 = x ^ s + y ^ s - 2 * √(x ^ s * y ^ s) := by
        rw [sub_sq, sq_sqrt (rpow_nonneg hx.le s), sq_sqrt (rpow_nonneg hy.le s),
          sqrt_mul (rpow_nonneg hx.le s)]; ring
      linarith
    calc √(x * y) = (√(x ^ s * y ^ s)) ^ (1 / s) := by
          rw [← mul_rpow hx.le hy.le, sqrt_eq_rpow, sqrt_eq_rpow,
            ← rpow_mul (mul_nonneg hx.le hy.le), ← rpow_mul (mul_nonneg hx.le hy.le)]
          congr 1; field_simp [hs.ne']
      _ < ((x ^ s + y ^ s) / 2) ^ (1 / s) := rpow_lt_rpow (sqrt_nonneg _) hamgm (one_div_pos.mpr hs)
  have hpos_top : ∀ {s x y : ℝ}, 0 < s → 0 < x → 0 < y → x ≠ y →
      binPowerMean (s : EReal) x y < binPowerMean ⊤ x y := fun {s x y} hs hx hy hxy ↦ by
    rw [binPowerMean_coe_of_pos hs hx.le hy.le, binPowerMean_top hx.le hy.le]
    have hlt : min x y < max x y := by
      rcases lt_or_gt_of_ne hxy with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h
    have hsum : x ^ s + y ^ s < 2 * max x y ^ s := by
      have hpair : x ^ s + y ^ s = min x y ^ s + max x y ^ s := by
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, add_comm]
      linarith [rpow_lt_rpow (lt_min hx hy).le hlt hs]
    calc ((x ^ s + y ^ s) / 2) ^ (1 / s) < ((2 * max x y ^ s) / 2) ^ (1 / s) :=
          rpow_lt_rpow (by positivity) (by linarith) (one_div_pos.mpr hs)
      _ = max x y := by
          rw [mul_div_cancel_left₀ _ two_ne_zero, ← rpow_mul (lt_max_of_lt_left hx).le,
            mul_one_div_cancel hs.ne', rpow_one]
  have hbot_lt_neg : ∀ {r : ℝ}, r < 0 → binPowerMean ⊥ a b < binPowerMean (r : EReal) a b :=
    fun {r} hr ↦ by
      rw [show (r : EReal) = ((-(-r) : ℝ) : EReal) by simp, binPowerMean_coe_neg_eq_inv ha hb,
        binPowerMean_bot ha.le hb.le, ← inv_max_inv_eq_min ha hb]
      have h1 := hpos_top (neg_pos.mpr hr) hainv hbinv habinv
      rw [binPowerMean_top hainv.le hbinv.le] at h1
      exact inv_strictAnti₀ (binPowerMean_pos _ hainv hbinv) h1
  have hneg_lt_zero : ∀ {r : ℝ}, r < 0 → binPowerMean (r : EReal) a b < binPowerMean 0 a b :=
    fun {r} hr ↦ by
      rw [show (r : EReal) = ((-(-r) : ℝ) : EReal) by simp, binPowerMean_coe_neg_eq_inv ha hb,
        binPowerMean_zero ha.le hb.le]
      have h1 := hzero_pos (neg_pos.mpr hr) hainv hbinv habinv
      rw [binPowerMean_zero hainv.le hbinv.le, ← mul_inv, sqrt_inv] at h1
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr (sqrt_pos.mpr (mul_pos ha hb))) h1
  cases p with
  | top => exact absurd hpq (not_lt_of_ge le_top)
  | bot =>
    cases q with
    | bot => exact absurd hpq (lt_irrefl _)
    | top => exact (hbot_lt_neg neg_one_lt_zero).trans ((hneg_lt_zero neg_one_lt_zero).trans
        ((hzero_pos one_pos ha hb hab).trans (hpos_top one_pos ha hb hab)))
    | coe s =>
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · exact hbot_lt_neg hs
      · rw [EReal.coe_zero]
        exact (hbot_lt_neg neg_one_lt_zero).trans (hneg_lt_zero neg_one_lt_zero)
      · exact (hbot_lt_neg neg_one_lt_zero).trans
          ((hneg_lt_zero neg_one_lt_zero).trans (hzero_pos hs ha hb hab))
  | coe r =>
    cases q with
    | bot => exact absurd hpq (not_lt_of_ge bot_le)
    | top =>
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · exact (hneg_lt_zero hr).trans ((hzero_pos one_pos ha hb hab).trans
          (hpos_top one_pos ha hb hab))
      · rw [EReal.coe_zero]; exact (hzero_pos one_pos ha hb hab).trans (hpos_top one_pos ha hb hab)
      · exact hpos_top hr ha hb hab
    | coe s =>
      have hrs : r < s := EReal.coe_lt_coe_iff.mp hpq
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · rcases lt_trichotomy s 0 with hs | rfl | hs
        · rw [show (r : EReal) = ((-(-r) : ℝ) : EReal) by simp,
            show (s : EReal) = ((-(-s) : ℝ) : EReal) by simp,
            binPowerMean_coe_neg_eq_inv ha hb, binPowerMean_coe_neg_eq_inv ha hb]
          exact inv_strictAnti₀ (binPowerMean_pos _ hainv hbinv)
            (hpos_reals (neg_pos.mpr hs) (neg_lt_neg hrs) hainv hbinv habinv)
        · rw [EReal.coe_zero]; exact hneg_lt_zero hr
        · exact (hneg_lt_zero hr).trans (hzero_pos hs ha hb hab)
      · rw [EReal.coe_zero]; exact hzero_pos hrs ha hb hab
      · exact hpos_reals hr hrs ha hb hab
private lemma binPowerMean_zero_axis_lt {p q : EReal} {b : ℝ} (hb : 0 < b) (hpq : p < q)
    (hq0 : (0 : EReal) < q) : binPowerMean p 0 b < binPowerMean q 0 b := by
  have hval : ∀ {r : ℝ}, 0 < r → binPowerMean (r : EReal) 0 b = b * (1 / 2 : ℝ) ^ (1 / r) :=
    fun {r} hr ↦ by
      rw [binPowerMean_coe_of_pos hr le_rfl hb.le, zero_rpow hr.ne', zero_add,
        show b ^ r / 2 = b ^ r * (1 / 2) by ring,
        mul_rpow (rpow_nonneg hb.le r) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← rpow_mul hb.le,
        mul_one_div_cancel hr.ne', rpow_one]
  by_cases hp0 : p ≤ 0
  · have hzp : binPowerMean p 0 b = 0 := by
      cases p with
      | bot => simp [hb.le]
      | top => exact absurd hp0 (not_le_of_gt (EReal.coe_lt_top 0))
      | coe r =>
        rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.mp hp0) with rfl | hrneg
        · rw [EReal.coe_zero, binPowerMean_zero le_rfl hb.le, zero_mul, sqrt_zero]
        · exact binPowerMean_coe_of_neg_zero_left hrneg b
    rw [hzp]; cases q with
    | bot => exact absurd hq0 (not_lt_of_ge bot_le)
    | top => simp [hb, hb.le]
    | coe s =>
      rw [hval (EReal.coe_lt_coe_iff.mp hq0)]; exact mul_pos hb (rpow_pos_of_pos (by norm_num) _)
  · push Not at hp0; cases p with
    | bot => exact absurd hp0 (not_lt_of_ge bot_le)
    | top => exact absurd hpq (not_lt_of_ge le_top)
    | coe r =>
      have hr : 0 < r := EReal.coe_lt_coe_iff.mp hp0
      rw [hval hr]; cases q with
      | bot => exact absurd hq0 (not_lt_of_ge bot_le)
      | top =>
        rw [binPowerMean_top le_rfl hb.le, max_eq_right hb.le]
        exact mul_lt_of_lt_one_right hb
          (rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hr))
      | coe s =>
        have hrs : r < s := EReal.coe_lt_coe_iff.mp hpq; rw [hval (hr.trans hrs)]
        exact mul_lt_mul_of_pos_left (rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
          (one_div_lt_one_div_of_lt hr hrs)) hb
/-- Monotonicity `binPowerMean p a b ≤ binPowerMean q a b` for `0 ≤ a, 0 ≤ b` and `p ≤ q`. -/
theorem binPowerMean_mono {p q : EReal} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hpq : p ≤ q) :
    binPowerMean p a b ≤ binPowerMean q a b := by
  have haxis : ∀ {x : ℝ}, 0 < x → p < q → binPowerMean p 0 x ≤ binPowerMean q 0 x := by
    intro x hx hlt
    by_cases hq0 : (0 : EReal) < q
    · exact (binPowerMean_zero_axis_lt hx hlt hq0).le
    · have hp0 : p ≤ 0 := hlt.le.trans (not_lt.mp hq0)
      cases p with
      | bot =>
        rw [binPowerMean_bot le_rfl hx.le, min_eq_left hx.le]; exact binPowerMean_nonneg q 0 x
      | top => exact absurd hp0 (not_le_of_gt (EReal.coe_lt_top 0))
      | coe r =>
        rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.mp hp0) with rfl | hrneg
        · rw [EReal.coe_zero, binPowerMean_zero le_rfl hx.le, zero_mul, sqrt_zero]
          exact binPowerMean_nonneg q 0 x
        · rw [binPowerMean_coe_of_neg_zero_left hrneg]; exact binPowerMean_nonneg q 0 x
  rcases eq_or_lt_of_le hpq with rfl | hpq'; · exact le_rfl
  by_cases hab : a = b; · subst hab; rw [binPowerMean_self p ha, binPowerMean_self q ha]
  by_cases hpos : 0 < a ∧ 0 < b
  · exact (binPowerMean_strictMono_of_pos hpos.1 hpos.2 hab hpq').le
  · rcases not_and_or.mp hpos with ha0 | hb0
    · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha
      subst ha'; exact haxis (lt_of_le_of_ne hb hab) hpq'
    · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
      subst hb'; rw [binPowerMean_comm p a 0, binPowerMean_comm q a 0]
      exact haxis (lt_of_le_of_ne ha (fun h ↦ hab h.symm)) hpq'
/-- Equality characterization on `(0, ∞) × (0, ∞)`: for `p < q`,
`binPowerMean p a b = binPowerMean q a b ↔ a = b`. -/
theorem binPowerMean_eq_iff_of_pos {p q : EReal} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpq : p < q) : binPowerMean p a b = binPowerMean q a b ↔ a = b :=
  ⟨fun heq ↦ by_contra fun hab ↦ (binPowerMean_strictMono_of_pos ha hb hab hpq).ne heq,
    fun h ↦ by subst h; rw [binPowerMean_self p ha.le, binPowerMean_self q ha.le]⟩
/-- Equality characterization on `[0, ∞) × [0, ∞)` when `0 < q`: for `p < q` and `0 < q`,
`binPowerMean p a b = binPowerMean q a b ↔ a = b`. -/
theorem binPowerMean_eq_iff_of_zero_lt_right {p q : EReal} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpq : p < q) (hq0 : (0 : EReal) < q) :
    binPowerMean p a b = binPowerMean q a b ↔ a = b := by
  refine ⟨fun heq ↦ by_contra fun hab ↦ ?_,
    fun h ↦ by subst h; rw [binPowerMean_self p ha, binPowerMean_self q ha]⟩
  by_cases hpos : 0 < a ∧ 0 < b
  · exact (binPowerMean_strictMono_of_pos hpos.1 hpos.2 hab hpq).ne heq
  · rcases not_and_or.mp hpos with ha0 | hb0
    · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha
      subst ha'; exact (binPowerMean_zero_axis_lt (lt_of_le_of_ne hb hab) hpq hq0).ne heq
    · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
      subst hb'; rw [binPowerMean_comm p a 0, binPowerMean_comm q a 0] at heq
      exact (binPowerMean_zero_axis_lt (lt_of_le_of_ne ha (fun h ↦ hab h.symm)) hpq hq0).ne heq

end BinPowerMean

/-! ### 2. Quasi-Arithmetic, Cauchy, and Lagrange Means -/

section QuasiArithCauchyLagrange
/-- The Kolmogorov–Nagumo–de Finetti (quasi-arithmetic) mean `φ⁻¹ ((φ a + φ b) / 2)`. -/
noncomputable def quasiArithMean (φ φInv : ℝ → ℝ) (a b : ℝ) : ℝ := φInv ((φ a + φ b) / 2)
theorem quasiArithMean_def (φ φInv : ℝ → ℝ) (a b : ℝ) :
    quasiArithMean φ φInv a b = φInv ((φ a + φ b) / 2) := rfl
/-- Symmetry of `quasiArithMean φ φInv` in `(a, b)`. -/
theorem quasiArithMean_comm (φ φInv : ℝ → ℝ) (a b : ℝ) :
    quasiArithMean φ φInv a b = quasiArithMean φ φInv b a := by simp [quasiArithMean_def, add_comm]
@[simp, grind =] theorem quasiArithMean_self (φ φInv : ℝ → ℝ) {a : ℝ} (hinv : φInv (φ a) = a) :
    quasiArithMean φ φInv a a = a := by simpa [quasiArithMean_def, add_self_div_two] using hinv
/-- Monotonicity of `quasiArithMean φ φInv` when `φ` and `φInv` are monotone on `s` and `t`. -/
theorem quasiArithMean_mono {φ φInv : ℝ → ℝ} {s t : Set ℝ}
    (hφ : MonotoneOn φ s) (hφInv : MonotoneOn φInv t)
    (ht : ∀ ⦃x y : ℝ⦄, x ∈ s → y ∈ s → (φ x + φ y) / 2 ∈ t)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hb₁ : b₁ ∈ s) (hb₂ : b₂ ∈ s)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : quasiArithMean φ φInv a₁ b₁ ≤ quasiArithMean φ φInv a₂ b₂ :=
  hφInv (ht ha₁ hb₁) (ht ha₂ hb₂) (by linarith [hφ ha₁ ha₂ ha, hφ hb₁ hb₂ hb])
/-- Realization of `binPowerMean (r : EReal)` (`r ≠ 0`) on `(0, ∞)²` as `quasiArithMean`. -/
theorem binPowerMean_coe_eq_quasiArithMean {r a b : ℝ} (hr : r ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    binPowerMean (r : EReal) a b = quasiArithMean (fun x ↦ x ^ r) (fun y ↦ y ^ (1 / r)) a b := by
  rw [binPowerMean_coe_of_ne_zero hr ha hb, quasiArithMean_def]
/-- Realization of the geometric mean `binPowerMean 0` on `(0, ∞)²` as `quasiArithMean log exp`. -/
theorem binPowerMean_zero_eq_quasiArithMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    binPowerMean 0 a b = quasiArithMean log exp a b := by
  rw [binPowerMean_zero ha.le hb.le, quasiArithMean_def, sqrt_eq_rpow,
    rpow_def_of_pos (mul_pos ha hb), log_mul ha.ne' hb.ne']; ring_nf
/-- The Cauchy mean generated by `(φ₁, φ₂)` and an inverse `ratioInv` for `φ₁' / φ₂'`. -/
noncomputable def cauchyMeanFun (φ₁ φ₂ ratioInv : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = b then a else ratioInv ((φ₁ b - φ₁ a) / (φ₂ b - φ₂ a))
theorem cauchyMeanFun_def (φ₁ φ₂ ratioInv : ℝ → ℝ) (a b : ℝ) :
    cauchyMeanFun φ₁ φ₂ ratioInv a b =
      if a = b then a else ratioInv ((φ₁ b - φ₁ a) / (φ₂ b - φ₂ a)) := rfl
@[simp, grind =] theorem cauchyMeanFun_self (φ₁ φ₂ ratioInv : ℝ → ℝ) (a : ℝ) :
    cauchyMeanFun φ₁ φ₂ ratioInv a a = a := by simp [cauchyMeanFun_def]
/-- Symmetry of `cauchyMeanFun φ₁ φ₂ ratioInv` in `(a, b)`. -/
theorem cauchyMeanFun_comm (φ₁ φ₂ ratioInv : ℝ → ℝ) (a b : ℝ) :
    cauchyMeanFun φ₁ φ₂ ratioInv a b = cauchyMeanFun φ₁ φ₂ ratioInv b a := by
  rw [cauchyMeanFun_def, cauchyMeanFun_def]
  by_cases hab : a = b; · subst hab; simp
  · simp only [hab, Ne.symm hab, ↓reduceIte]
    rw [← neg_sub (φ₁ a) (φ₁ b), ← neg_sub (φ₂ a) (φ₂ b), neg_div_neg_eq]
/-- The Lagrange mean generated by `φ` and an inverse `derivInv` for `φ'`. -/
noncomputable def lagrangeMeanFun (φ derivInv : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = b then a else derivInv ((φ b - φ a) / (b - a))
theorem lagrangeMeanFun_def (φ derivInv : ℝ → ℝ) (a b : ℝ) :
    lagrangeMeanFun φ derivInv a b =
      if a = b then a else derivInv ((φ b - φ a) / (b - a)) := rfl
@[simp, grind =] theorem lagrangeMeanFun_self (φ derivInv : ℝ → ℝ) (a : ℝ) :
    lagrangeMeanFun φ derivInv a a = a := by simp [lagrangeMeanFun_def]
/-- Every Lagrange mean `lagrangeMeanFun φ derivInv` is `cauchyMeanFun φ id derivInv`. -/
theorem lagrangeMeanFun_eq_cauchyMeanFun (φ derivInv : ℝ → ℝ) (a b : ℝ) :
    lagrangeMeanFun φ derivInv a b = cauchyMeanFun φ id derivInv a b := rfl
/-- Symmetry of `lagrangeMeanFun φ derivInv` in `(a, b)`. -/
theorem lagrangeMeanFun_comm (φ derivInv : ℝ → ℝ) (a b : ℝ) :
    lagrangeMeanFun φ derivInv a b = lagrangeMeanFun φ derivInv b a :=
  cauchyMeanFun_comm φ id derivInv a b
/-- **Cauchy mean-value innerness**: if `φ₁, φ₂` are continuous on `[min a b, max a b]` and
differentiable on `(min a b, max a b)` with `φ₂' > 0`, and `ratioInv (φ₁' x / φ₂' x) = x` on
`(min a b, max a b)`, then `min a b ≤ cauchyMeanFun φ₁ φ₂ ratioInv a b ≤ max a b`. -/
theorem cauchyMeanFun_mem_Icc {φ₁ φ₂ φ₁' φ₂' ratioInv : ℝ → ℝ} {a b : ℝ}
    (hφ₁c : ContinuousOn φ₁ (Icc (min a b) (max a b)))
    (hφ₂c : ContinuousOn φ₂ (Icc (min a b) (max a b)))
    (hφ₁d : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ₁ (φ₁' x) x)
    (hφ₂d : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ₂ (φ₂' x) x)
    (hφ₂pos : ∀ x ∈ Ioo (min a b) (max a b), 0 < φ₂' x)
    (hinv : ∀ x ∈ Ioo (min a b) (max a b), ratioInv (φ₁' x / φ₂' x) = x) :
    min a b ≤ cauchyMeanFun φ₁ φ₂ ratioInv a b ∧
      cauchyMeanFun φ₁ φ₂ ratioInv a b ≤ max a b := by
  by_cases hab : a = b; · subst hab; simp
  have hlt : min a b < max a b := by
    rcases lt_or_gt_of_ne hab with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ₁ φ₁' hlt hφ₁c hφ₁d φ₂ φ₂'
    hφ₂c hφ₂d
  have hφ₂_strict : StrictMonoOn φ₂ (Icc (min a b) (max a b)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hφ₂c
      (fun x hx ↦ (hφ₂d x (by simpa [interior_Icc] using hx)).hasDerivWithinAt)
      (fun x hx ↦ hφ₂pos x (by simpa [interior_Icc] using hx))
  have hφ₂_ne : φ₂ (max a b) - φ₂ (min a b) ≠ 0 :=
    sub_ne_zero.mpr (hφ₂_strict (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).ne'
  have hslope_eq : (φ₁ b - φ₁ a) / (φ₂ b - φ₂ a) = φ₁' c / φ₂' c := by
    have h1 : (φ₁ b - φ₁ a) / (φ₂ b - φ₂ a) =
        (φ₁ (max a b) - φ₁ (min a b)) / (φ₂ (max a b) - φ₂ (min a b)) := by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]
      · rw [min_eq_right h.le, max_eq_left h.le, ← neg_sub (φ₁ a), ← neg_sub (φ₂ a),
          neg_div_neg_eq]
    rw [h1, div_eq_div_iff hφ₂_ne (hφ₂pos c hc).ne']; linarith [hratio]
  rw [cauchyMeanFun_def]; simp only [hab, ↓reduceIte, hslope_eq, hinv c hc]
  exact ⟨hc.1.le, hc.2.le⟩
end QuasiArithCauchyLagrange

/-! ### 3. Stolarsky–Cauchy Mean, Generalized Logarithmic Mean, and Lin's Inequality -/

section StolarskyLogarithmic
/-- Homogeneous Stolarsky–Cauchy mean `C_{p, q}(a, b)` for `0 < p, 0 < q, p ≠ q`, `0 ≤ a, 0 ≤ b`. -/
noncomputable def stolarskyCauchyMean (p q a b : ℝ) : ℝ :=
  if 0 < p ∧ 0 < q ∧ p ≠ q ∧ 0 ≤ a ∧ 0 ≤ b then
    if a = b then a else (q * (a ^ p - b ^ p) / (p * (a ^ q - b ^ q))) ^ (1 / (p - q))
  else 0
theorem stolarskyCauchyMean_def (p q a b : ℝ) :
    stolarskyCauchyMean p q a b =
      if 0 < p ∧ 0 < q ∧ p ≠ q ∧ 0 ≤ a ∧ 0 ≤ b then
        if a = b then a else (q * (a ^ p - b ^ p) / (p * (a ^ q - b ^ q))) ^ (1 / (p - q))
      else 0 := rfl
@[simp, grind =] theorem stolarskyCauchyMean_self {p q a : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (ha : 0 ≤ a) : stolarskyCauchyMean p q a a = a := by
  simp [stolarskyCauchyMean_def, hp, hq, hpq, ha]
/-- Off-diagonal difference-ratio formula for `stolarskyCauchyMean p q a b` when `a ≠ b`. -/
theorem stolarskyCauchyMean_of_ne {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    stolarskyCauchyMean p q a b =
      (q * (a ^ p - b ^ p) / (p * (a ^ q - b ^ q))) ^ (1 / (p - q)) := by
  simp [stolarskyCauchyMean_def, hp, hq, hpq, ha, hb, hab]
/-- Symmetry of `stolarskyCauchyMean p q` in `(a, b)`. -/
theorem stolarskyCauchyMean_comm (p q a b : ℝ) :
    stolarskyCauchyMean p q a b = stolarskyCauchyMean p q b a := by
  by_cases h : 0 < p ∧ 0 < q ∧ p ≠ q ∧ 0 ≤ a ∧ 0 ≤ b
  · rcases eq_or_ne a b with rfl | hab; · rfl
    · rw [stolarskyCauchyMean_of_ne h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hab,
        stolarskyCauchyMean_of_ne h.1 h.2.1 h.2.2.1 h.2.2.2.2 h.2.2.2.1 hab.symm,
        ← neg_sub (b ^ p) (a ^ p), ← neg_sub (b ^ q) (a ^ q), mul_neg, mul_neg, neg_div_neg_eq]
  · have h' : ¬(0 < p ∧ 0 < q ∧ p ≠ q ∧ 0 ≤ b ∧ 0 ≤ a) := fun k ↦
      h ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.2, k.2.2.2.1⟩; simp [stolarskyCauchyMean_def, h, h']
private lemma stolarskyCauchyMean_ratio_nonneg {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ q * (a ^ p - b ^ p) / (p * (a ^ q - b ^ q)) := by
  rcases le_total a b with h | h
  · exact div_nonneg_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr (rpow_le_rpow ha h hp.le)))
      (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (rpow_le_rpow ha h hq.le)))
  · exact div_nonneg (mul_nonneg hq.le (sub_nonneg.mpr (rpow_le_rpow hb h hp.le)))
      (mul_nonneg hp.le (sub_nonneg.mpr (rpow_le_rpow hb h hq.le)))
/-- Nonnegativity of `stolarskyCauchyMean p q a b` for all real parameters and arguments. -/
theorem stolarskyCauchyMean_nonneg (p q a b : ℝ) : 0 ≤ stolarskyCauchyMean p q a b := by
  rw [stolarskyCauchyMean_def]; split_ifs with h _
  · exact h.2.2.2.1
  · exact rpow_nonneg (stolarskyCauchyMean_ratio_nonneg h.1 h.2.1 h.2.2.2.1 h.2.2.2.2) _
  · exact le_rfl
/-- Positive homogeneity of degree `1` for `stolarskyCauchyMean p q`. -/
theorem stolarskyCauchyMean_mul_left (p q : ℝ) {c a b : ℝ} (hc : 0 ≤ c) :
    stolarskyCauchyMean p q (c * a) (c * b) = c * stolarskyCauchyMean p q a b := by
  by_cases hpar : 0 < p ∧ 0 < q ∧ p ≠ q ∧ 0 ≤ a ∧ 0 ≤ b
  · rcases hpar with ⟨hp, hq, hpq, ha, hb⟩
    rcases eq_or_lt_of_le hc with rfl | hcp; · simp [stolarskyCauchyMean_self hp hq hpq le_rfl]
    by_cases hab : a = b
    · subst hab; rw [stolarskyCauchyMean_self hp hq hpq (mul_nonneg hc ha),
        stolarskyCauchyMean_self hp hq hpq ha]
    · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hcp.ne' h)
      rw [stolarskyCauchyMean_of_ne hp hq hpq (mul_nonneg hc ha) (mul_nonneg hc hb) hcab,
        stolarskyCauchyMean_of_ne hp hq hpq ha hb hab, mul_rpow hc ha, mul_rpow hc hb,
        mul_rpow hc ha, mul_rpow hc hb, ← mul_sub (c ^ p), ← mul_sub (c ^ q),
        show q * (c ^ p * (a ^ p - b ^ p)) / (p * (c ^ q * (a ^ q - b ^ q))) =
          c ^ (p - q) * (q * (a ^ p - b ^ p) / (p * (a ^ q - b ^ q))) by
          rw [rpow_sub hcp]; field_simp [(rpow_pos_of_pos hcp q).ne'],
        mul_rpow (rpow_nonneg hc _) (stolarskyCauchyMean_ratio_nonneg hp hq ha hb),
        ← rpow_mul hc, mul_one_div_cancel (sub_ne_zero.mpr hpq), rpow_one]
  · rw [stolarskyCauchyMean_def, stolarskyCauchyMean_def]
    rcases eq_or_lt_of_le hc with rfl | hcp
    · simp only [zero_mul, le_refl, and_true]; split_ifs <;> simp
    · have h' : ¬(0 < p ∧ 0 < q ∧ p ≠ q ∧ 0 ≤ c * a ∧ 0 ≤ c * b) := fun k ↦
        hpar ⟨k.1, k.2.1, k.2.2.1, nonneg_of_mul_nonneg_right k.2.2.2.1 hcp,
          nonneg_of_mul_nonneg_right k.2.2.2.2 hcp⟩; simp [hpar, h']
/-- Innerness of `stolarskyCauchyMean`: for `0 < p, 0 < q, p ≠ q` and `0 ≤ a, 0 ≤ b`,
`min a b ≤ stolarskyCauchyMean p q a b ≤ max a b`. -/
theorem stolarskyCauchyMean_mem_Icc {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ stolarskyCauchyMean p q a b ∧ stolarskyCauchyMean p q a b ≤ max a b := by
  by_cases hpos : 0 < a ∧ 0 < b
  · rcases hpos with ⟨hap, hbp⟩; have hmin_pos : 0 < min a b := lt_min hap hbp
    have hbridge : stolarskyCauchyMean p q a b =
        cauchyMeanFun (· ^ p) (· ^ q) (fun u ↦ (q * u / p) ^ (1 / (p - q))) a b := by
      by_cases hab : a = b; · subst hab; simp [hp, hq, hpq, ha]
      · rw [stolarskyCauchyMean_of_ne hp hq hpq ha hb hab, cauchyMeanFun_def]
        simp only [hab, ↓reduceIte, ← neg_sub (a ^ p) (b ^ p), ← neg_sub (a ^ q) (b ^ q),
          neg_div_neg_eq]; congr 1; rw [mul_div_assoc]; field_simp [hp.ne']
    rw [hbridge]; refine cauchyMeanFun_mem_Icc
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hmin_pos.trans_le hx.1).ne')
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hmin_pos.trans_le hx.1).ne')
      (fun x hx ↦ hasDerivAt_rpow_const (Or.inl (hmin_pos.trans hx.1).ne'))
      (fun x hx ↦ hasDerivAt_rpow_const (Or.inl (hmin_pos.trans hx.1).ne'))
      (fun x hx ↦ mul_pos hq (rpow_pos_of_pos (hmin_pos.trans hx.1) _)) fun x hx ↦ ?_
    have hxp : 0 < x := hmin_pos.trans hx.1
    rw [show q * (p * x ^ (p - 1) / (q * x ^ (q - 1))) / p = x ^ (p - q) by
      rw [rpow_sub hxp, rpow_sub hxp, rpow_sub hxp, rpow_one]; field_simp [hp.ne', hq.ne', hxp.ne'],
      ← rpow_mul hxp.le, mul_one_div_cancel (sub_ne_zero.mpr hpq), rpow_one]
  · have hcase : ∀ {x : ℝ}, 0 ≤ x →
        0 ≤ stolarskyCauchyMean p q 0 x ∧ stolarskyCauchyMean p q 0 x ≤ x := fun {x} hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxp; · simp [hp, hq, hpq]
      · rw [stolarskyCauchyMean_of_ne hp hq hpq le_rfl hx hxp.ne, zero_rpow hp.ne',
          zero_rpow hq.ne', zero_sub, zero_sub, mul_neg, mul_neg, neg_div_neg_eq,
          show q * x ^ p / (p * x ^ q) = (q / p) * x ^ (p - q) by
            rw [rpow_sub hxp]; field_simp [hp.ne'],
          mul_rpow (div_nonneg hq.le hp.le) (rpow_nonneg hx _), ← rpow_mul hx,
          mul_one_div_cancel (sub_ne_zero.mpr hpq), rpow_one]
        refine ⟨mul_nonneg (rpow_nonneg (div_nonneg hq.le hp.le) _) hx,
          mul_le_of_le_one_left hx ?_⟩
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact rpow_le_one_of_one_le_of_nonpos ((one_le_div hp).mpr hlt.le)
            (one_div_neg.mpr (sub_neg.mpr hlt)).le
        · exact rpow_le_one (div_nonneg hq.le hp.le) ((div_le_one hp).mpr hgt.le)
            (one_div_pos.mpr (sub_pos.mpr hgt)).le
    rcases not_and_or.mp hpos with ha0 | hb0
    · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha
      subst ha'; simpa [min_eq_left hb, max_eq_right hb] using hcase hb
    · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
      subst hb'; rw [stolarskyCauchyMean_comm]
      simpa [min_eq_right ha, max_eq_left ha] using hcase ha
@[simp, grind =] theorem stolarskyCauchyMean_two_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyCauchyMean 2 1 a b = (a + b) / 2 := by
  by_cases hab : a = b
  · subst hab; rw [stolarskyCauchyMean_self (by norm_num) one_pos (by norm_num) ha]; ring
  · rw [stolarskyCauchyMean_of_ne (by norm_num) one_pos (by norm_num) ha hb hab,
      show (1 : ℝ) * (a ^ (2 : ℝ) - b ^ (2 : ℝ)) / (2 * (a ^ (1 : ℝ) - b ^ (1 : ℝ))) =
        (a + b) / 2 by
        rw [rpow_two, rpow_two, rpow_one, rpow_one, one_mul,
          show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring,
          mul_div_mul_right _ _ (sub_ne_zero.mpr hab)],
      show (1 : ℝ) / (2 - 1 : ℝ) = 1 by norm_num, rpow_one]
/-- Integer geometric-sum identity for `stolarskyCauchyMean (n : ℝ) 1`. -/
theorem stolarskyCauchyMean_nat_one {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    stolarskyCauchyMean (n : ℝ) 1 a b =
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * b ^ i) ^ (1 / ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1; have hn_ne : (n : ℝ) ≠ 1 := hn1.ne'
  by_cases hab : a = b
  · subst hab; rw [stolarskyCauchyMean_self hn0 one_pos hn_ne ha]
    have hsum : ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * a ^ i = (n : ℝ) * a ^ (n - 1) := by
      calc ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * a ^ i
          = ∑ _i ∈ Finset.range n, a ^ (n - 1) := Finset.sum_congr rfl fun i hi ↦ by
            rw [← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]
        _ = (n : ℝ) * a ^ (n - 1) := by simp
    rw [hsum, ← mul_assoc, one_div_mul_cancel hn0.ne', one_mul, ← rpow_natCast a (n - 1),
      ← rpow_mul ha, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      mul_one_div_cancel (sub_ne_zero.mpr hn_ne), rpow_one]
  · rw [stolarskyCauchyMean_of_ne hn0 one_pos hn_ne ha hb hab]
    have hgeom : (a - b) * ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * b ^ i = a ^ n - b ^ n := by
      have hcomm := (Commute.all a b).mul_geom_sum₂ n
      rw [show ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * b ^ i =
          ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) by
        rw [← geom_sum₂_comm b a n]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, hcomm]
    rw [show (1 : ℝ) * (a ^ (n : ℝ) - b ^ (n : ℝ)) / ((n : ℝ) * (a ^ (1 : ℝ) - b ^ (1 : ℝ))) =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a ^ (n - 1 - i) * b ^ i by
      rw [one_mul, rpow_natCast, rpow_natCast, rpow_one, rpow_one, ← hgeom]
      field_simp [hn0.ne', sub_ne_zero.mpr hab]]
/-- Generalized logarithmic mean `C_{p, ln}(a, b)` for `0 < p` and `0 < a, 0 < b`. -/
noncomputable def genLogarithmicMean (p a b : ℝ) : ℝ :=
  if 0 < p ∧ 0 < a ∧ 0 < b then
    if a = b then a else ((a ^ p - b ^ p) / (p * (log a - log b))) ^ (1 / p)
  else 0
theorem genLogarithmicMean_def (p a b : ℝ) :
    genLogarithmicMean p a b =
      if 0 < p ∧ 0 < a ∧ 0 < b then
        if a = b then a else ((a ^ p - b ^ p) / (p * (log a - log b))) ^ (1 / p)
      else 0 := rfl
@[simp, grind =] theorem genLogarithmicMean_self {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) :
    genLogarithmicMean p a a = a := by
  rw [genLogarithmicMean_def]; rcases eq_or_lt_of_le ha with rfl | hap <;> simp [*]
@[simp, grind =] theorem genLogarithmicMean_of_nonpos_left (p : ℝ) {a : ℝ} (ha : a ≤ 0)
    (b : ℝ) : genLogarithmicMean p a b = 0 := by simp [genLogarithmicMean_def, not_lt.mpr ha]
@[simp, grind =] theorem genLogarithmicMean_of_nonpos_right (p a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    genLogarithmicMean p a b = 0 := by simp [genLogarithmicMean_def, not_lt.mpr hb]
/-- Off-diagonal logarithmic-ratio formula for `genLogarithmicMean p a b` when `0 < a, 0 < b` and
`a ≠ b`. -/
theorem genLogarithmicMean_of_pos_ne {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    genLogarithmicMean p a b = ((a ^ p - b ^ p) / (p * (log a - log b))) ^ (1 / p) := by
  simp [genLogarithmicMean_def, hp, ha, hb, hab]
/-- Symmetry of `genLogarithmicMean p` in `(a, b)`. -/
theorem genLogarithmicMean_comm (p a b : ℝ) :
    genLogarithmicMean p a b = genLogarithmicMean p b a := by
  by_cases h : 0 < p ∧ 0 < a ∧ 0 < b
  · rcases eq_or_ne a b with rfl | hab; · rfl
    · rw [genLogarithmicMean_of_pos_ne h.1 h.2.1 h.2.2 hab,
        genLogarithmicMean_of_pos_ne h.1 h.2.2 h.2.1 hab.symm,
        ← neg_sub (b ^ p) (a ^ p), ← neg_sub (log b) (log a), mul_neg, neg_div_neg_eq]
  · have h' : ¬(0 < p ∧ 0 < b ∧ 0 < a) := fun k ↦ h ⟨k.1, k.2.2, k.2.1⟩
    simp [genLogarithmicMean_def, h, h']
private lemma genLogarithmicMean_ratio_nonneg {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a ^ p - b ^ p) / (p * (log a - log b)) := by
  rcases le_total a b with h | h
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (rpow_le_rpow ha.le h hp.le))
      (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (log_le_log ha h)))
  · exact div_nonneg (sub_nonneg.mpr (rpow_le_rpow hb.le h hp.le))
      (mul_nonneg hp.le (sub_nonneg.mpr (log_le_log hb h)))
/-- Nonnegativity of `genLogarithmicMean p a b` for all real parameters and arguments. -/
theorem genLogarithmicMean_nonneg (p a b : ℝ) : 0 ≤ genLogarithmicMean p a b := by
  rw [genLogarithmicMean_def]; split_ifs with h _
  · exact h.2.1.le
  · exact rpow_nonneg (genLogarithmicMean_ratio_nonneg h.1 h.2.1 h.2.2) _
  · exact le_rfl
/-- Positive homogeneity of degree `1` for `genLogarithmicMean p`. -/
theorem genLogarithmicMean_mul_left (p : ℝ) {c a b : ℝ} (hc : 0 ≤ c) :
    genLogarithmicMean p (c * a) (c * b) = c * genLogarithmicMean p a b := by
  rcases eq_or_lt_of_le hc with rfl | hcp; · simp
  by_cases hpar : 0 < p ∧ 0 < a ∧ 0 < b
  · rcases hpar with ⟨hp, ha, hb⟩
    by_cases hab : a = b
    · subst hab; rw [genLogarithmicMean_self hp (mul_nonneg hc ha.le),
        genLogarithmicMean_self hp ha.le]
    · have hcab : c * a ≠ c * b := fun h ↦ hab (mul_left_cancel₀ hcp.ne' h)
      rw [genLogarithmicMean_of_pos_ne hp (mul_pos hcp ha) (mul_pos hcp hb) hcab,
        genLogarithmicMean_of_pos_ne hp ha hb hab, mul_rpow hc ha.le, mul_rpow hc hb.le,
        ← mul_sub (c ^ p), log_mul hcp.ne' ha.ne', log_mul hcp.ne' hb.ne',
        show log c + log a - (log c + log b) = log a - log b by ring, mul_div_assoc,
        mul_rpow (rpow_nonneg hc p) (genLogarithmicMean_ratio_nonneg hp ha hb),
        ← rpow_mul hc, mul_one_div_cancel hp.ne', rpow_one]
  · rw [genLogarithmicMean_def, genLogarithmicMean_def]
    have h' : ¬(0 < p ∧ 0 < c * a ∧ 0 < c * b) := fun k ↦
      hpar ⟨k.1, pos_of_mul_pos_right k.2.1 hc, pos_of_mul_pos_right k.2.2 hc⟩
    simp [hpar, h']
/-- Innerness of `genLogarithmicMean`: for `0 < p` and `0 ≤ a, 0 ≤ b`,
`min a b ≤ genLogarithmicMean p a b ≤ max a b`. -/
theorem genLogarithmicMean_mem_Icc {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ genLogarithmicMean p a b ∧ genLogarithmicMean p a b ≤ max a b := by
  by_cases hpos : 0 < a ∧ 0 < b
  · rcases hpos with ⟨hap, hbp⟩; have hmin_pos : 0 < min a b := lt_min hap hbp
    have hbridge : genLogarithmicMean p a b =
        cauchyMeanFun (· ^ p) log (fun u ↦ (u / p) ^ (1 / p)) a b := by
      by_cases hab : a = b; · subst hab; simp [hp, ha]
      · rw [genLogarithmicMean_of_pos_ne hp hap hbp hab, cauchyMeanFun_def]
        simp only [hab, ↓reduceIte, ← neg_sub (a ^ p) (b ^ p), ← neg_sub (log a) (log b),
          neg_div_neg_eq]; congr 1; rw [div_div, mul_comm p]
    rw [hbridge]; refine cauchyMeanFun_mem_Icc
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hmin_pos.trans_le hx.1).ne')
      (continuousOn_log.mono fun x hx ↦ (hmin_pos.trans_le hx.1).ne')
      (fun x hx ↦ hasDerivAt_rpow_const (Or.inl (hmin_pos.trans hx.1).ne'))
      (fun x hx ↦ hasDerivAt_log (hmin_pos.trans hx.1).ne')
      (fun x hx ↦ inv_pos.mpr (hmin_pos.trans hx.1)) fun x hx ↦ ?_
    have hxp : 0 < x := hmin_pos.trans hx.1
    rw [show (p * x ^ (p - 1)) / x⁻¹ / p = x ^ p by
      rw [rpow_sub hxp, rpow_one]; field_simp [hp.ne', hxp.ne'],
      ← rpow_mul hxp.le, mul_one_div_cancel hp.ne', rpow_one]
  · rcases not_and_or.mp hpos with ha0 | hb0
    · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha
      subst ha'; simp [min_eq_left hb, le_max_of_le_right hb]
    · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
      subst hb'; simp [min_eq_right ha, le_max_of_le_left ha]
@[simp, grind =] theorem genLogarithmicMean_one_eq_logarithmicMean (a b : ℝ) :
    genLogarithmicMean 1 a b = logarithmicMean a b := by
  rw [genLogarithmicMean_def, logarithmicMean_def]
  simp only [one_pos, true_and, rpow_one, one_mul, div_one]
/-- Right-hand limit at zero: for `0 < p` and `0 < a, 0 < b`,
`stolarskyCauchyMean p q a b → genLogarithmicMean p a b` as `q → 0⁺`. -/
theorem tendsto_stolarskyCauchyMean_zero_right {p a b : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hb : 0 < b) :
    Tendsto (fun q : ℝ ↦ stolarskyCauchyMean p q a b) (𝓝[>] 0)
      (𝓝 (genLogarithmicMean p a b)) := by
  by_cases hab : a = b
  · subst hab; rw [genLogarithmicMean_self hp ha.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hp] with q hq
    exact (stolarskyCauchyMean_self hp hq.1 hq.2.ne' ha.le).symm
  · rw [genLogarithmicMean_of_pos_ne hp ha hb hab]
    have hlog_lim : ∀ {x : ℝ}, 0 < x →
        Tendsto (fun q : ℝ ↦ (x ^ q - 1) / q) (𝓝[>] 0) (𝓝 (log x)) := fun {x} hx ↦ by
      have h0 := (by simpa using (hasDerivAt_id (0 : ℝ)).const_rpow hx :
        HasDerivAt (fun q : ℝ ↦ x ^ q) (log x) 0).tendsto_slope_zero
      refine (h0.mono_left (nhdsWithin_mono _ (fun _ hq ↦ (mem_Ioi.mp hq).ne'))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q _; simp [div_eq_inv_mul]
    have hlog_ne : log a - log b ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (log_injOn_pos ha hb h)
    have hden := ((hlog_lim ha).sub (hlog_lim hb)).const_mul p
    have hbase : Tendsto (fun q : ℝ ↦ (a ^ p - b ^ p) / (p * ((a ^ q - 1) / q - (b ^ q - 1) / q)))
        (𝓝[>] 0) (𝓝 ((a ^ p - b ^ p) / (p * (log a - log b)))) :=
      tendsto_const_nhds.div hden (mul_ne_zero hp.ne' hlog_ne)
    have hexp : Tendsto (fun q : ℝ ↦ 1 / (p - q)) (𝓝[>] 0) (𝓝 (1 / p)) := by
      refine tendsto_const_nhds.div ?_ hp.ne'
      have hsub : Tendsto (fun q : ℝ ↦ p - q) (𝓝[>] 0) (𝓝 (p - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa using hsub
    have hratio_pos : 0 < (a ^ p - b ^ p) / (p * (log a - log b)) := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (rpow_lt_rpow ha.le h hp))
          (mul_neg_of_pos_of_neg hp (sub_neg.mpr (log_lt_log ha h)))
      · exact div_pos (sub_pos.mpr (rpow_lt_rpow hb.le h hp))
          (mul_pos hp (sub_pos.mpr (log_lt_log hb h)))
    refine (hbase.rpow hexp (Or.inl hratio_pos.ne')).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hp] with q hq
    rw [stolarskyCauchyMean_of_ne hp hq.1 hq.2.ne' ha.le hb.le hab]
    have hq0 : q ≠ 0 := hq.1.ne'; congr 1; field_simp [hq0]; ring
/-- Geometric–logarithmic mean bound `binPowerMean 0 a b ≤ logarithmicMean a b` (`0 ≤ a, b`). -/
theorem binPowerMean_zero_le_logarithmicMean {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean 0 a b ≤ logarithmicMean a b := by
  rw [binPowerMean_zero ha hb]; exact sqrt_mul_le_logarithmicMean ha hb
private lemma sinh_three_mul_div_cosh_cube_lt {u : ℝ} (hu : 0 < u) :
    sinh (3 * u) / cosh u ^ 3 < 3 * u := by
  let ψ : ℝ → ℝ := fun x ↦ 3 * x - sinh (3 * x) / cosh x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt ψ (3 * (sinh x / cosh x) ^ 4) x := fun x ↦ by
    have hcosh_ne : cosh x ≠ 0 := (cosh_pos x).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ sinh (3 * t)) (3 * cosh (3 * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul 3).sinh
    have h2 : HasDerivAt (fun t : ℝ ↦ cosh t ^ 3) (3 * cosh x ^ 2 * sinh x) x := by
      simpa [mul_assoc] using HasDerivAt.fun_pow (hasDerivAt_cosh x) 3
    refine (((by simpa using (hasDerivAt_id x).const_mul 3 :
      HasDerivAt (fun t : ℝ ↦ 3 * t) 3 x)).sub (h1.div h2 (pow_ne_zero 3 hcosh_ne))).congr_deriv ?_
    have hid1 : cosh (3 * x) * cosh x - sinh (3 * x) * sinh x = cosh (2 * x) := by
      have hsub := cosh_sub (3 * x) x; rw [show 3 * x - x = 2 * x by ring] at hsub; exact hsub.symm
    have hid2 : cosh x ^ 4 - cosh (2 * x) = sinh x ^ 4 := by
      have hc2 : cosh (2 * x) = cosh x ^ 2 + sinh x ^ 2 := by
        have hadd := cosh_add x x; rw [show x + x = 2 * x by ring, ← sq, ← sq] at hadd; exact hadd
      have hsc : cosh x ^ 2 - sinh x ^ 2 = 1 := cosh_sq_sub_sinh_sq x
      rw [hc2, show cosh x ^ 4 - (cosh x ^ 2 + sinh x ^ 2) =
        cosh x ^ 2 * (cosh x ^ 2 - 1) - sinh x ^ 2 by ring,
        show cosh x ^ 2 - 1 = sinh x ^ 2 by linarith]
      calc cosh x ^ 2 * sinh x ^ 2 - sinh x ^ 2 = sinh x ^ 2 * (cosh x ^ 2 - 1) := by ring
        _ = sinh x ^ 4 := by rw [show cosh x ^ 2 - 1 = sinh x ^ 2 by linarith]; ring
    have hmain : 3 * cosh x ^ 6 - (3 * cosh (3 * x) * cosh x ^ 3 -
        sinh (3 * x) * (3 * cosh x ^ 2 * sinh x)) = 3 * cosh x ^ 2 * sinh x ^ 4 := by
      rw [show 3 * cosh x ^ 6 - (3 * cosh (3 * x) * cosh x ^ 3 -
        sinh (3 * x) * (3 * cosh x ^ 2 * sinh x)) = 3 * cosh x ^ 2 *
        (cosh x ^ 4 - (cosh (3 * x) * cosh x - sinh (3 * x) * sinh x)) by ring, hid1, hid2]
    field_simp [hcosh_ne]; linarith [hmain]
  obtain ⟨c, hcI, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hu
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x _ ↦ hderiv x
  have hsinh_pos : 0 < sinh c := sinh_pos_iff.mpr hcI.1
  have hderiv_pos : 0 < 3 * (sinh c / cosh c) ^ 4 := by positivity
  have hψu : 0 < ψ u := by
    have heq : (ψ u - ψ 0) / (u - 0) = 3 * (sinh c / cosh c) ^ 4 := hslope.symm
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hψ0, sub_zero, sub_zero, div_eq_iff hu.ne'] at heq; rw [heq]; exact mul_pos hderiv_pos hu
  linarith [show ψ u = 3 * u - sinh (3 * u) / cosh u ^ 3 by rfl]
/-- Sharp strict Lin (1974) inequality: for `0 < a, 0 < b` with `a ≠ b`,
`logarithmicMean a b < binPowerMean ((1 / 3 : ℝ) : EReal) a b`. -/
theorem logarithmicMean_lt_binPowerMean_third {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : logarithmicMean a b < binPowerMean ((1 / 3 : ℝ) : EReal) a b := by
  suffices h : ∀ {x y : ℝ}, 0 < y → y < x →
      logarithmicMean x y < binPowerMean ((1 / 3 : ℝ) : EReal) x y by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [logarithmicMean_comm, binPowerMean_comm]; exact h ha hlt
    · exact h hb hlt
  intro x y hy hyx
  have hx : 0 < x := hy.trans hyx; set t : ℝ := log (x / y) / 6
  have ht : 0 < t := div_pos (log_pos ((one_lt_div hy).mpr hyx)) (by norm_num)
  have hxy_exp : x = y * exp (6 * t) := by
    rw [show 6 * t = log (x / y) by simp [t]; ring, exp_log (div_pos hx hy)]; field_simp [hy.ne']
  have hL : logarithmicMean x y = y * exp (3 * t) * (sinh (3 * t) / (3 * t)) := by
    rw [logarithmicMean_of_pos_ne hx hy hyx.ne', hxy_exp, log_mul hy.ne' (exp_pos _).ne', log_exp,
      show log y + 6 * t - log y = 6 * t by ring, sinh_eq,
      show exp (6 * t) = exp (3 * t) * exp (3 * t) by rw [← exp_add]; ring_nf, exp_neg]
    field_simp [ht.ne', (exp_pos (3 * t)).ne']; ring
  have hP : binPowerMean ((1 / 3 : ℝ) : EReal) x y = y * exp (3 * t) * cosh t ^ 3 := by
    rw [binPowerMean_coe_of_pos (by norm_num : (0 : ℝ) < 1 / 3) hx.le hy.le, hxy_exp,
      mul_rpow hy.le (exp_pos _).le, ← exp_mul, show (6 * t) * (1 / 3 : ℝ) = 2 * t by ring,
      show y ^ (1 / 3 : ℝ) * exp (2 * t) + y ^ (1 / 3 : ℝ) =
        y ^ (1 / 3 : ℝ) * (exp (2 * t) + 1) by ring, mul_div_assoc,
      mul_rpow (rpow_nonneg hy.le _) (by positivity), ← rpow_mul hy.le,
      show (1 / 3 : ℝ) * (1 / (1 / 3 : ℝ)) = 1 by norm_num, rpow_one,
      show (1 / (1 / 3 : ℝ)) = (3 : ℕ) by norm_num, rpow_natCast,
      show (exp (2 * t) + 1) / 2 = exp t * cosh t by
        rw [cosh_eq, show exp (2 * t) = exp t * exp t by rw [← exp_add]; ring_nf, exp_neg]
        field_simp [(exp_pos t).ne'],
      mul_pow, ← exp_nat_mul]; simp only [Nat.cast_ofNat]; exact (mul_assoc _ _ _).symm
  rw [hL, hP]
  have hlt := sinh_three_mul_div_cosh_cube_lt ht
  have hmain : sinh (3 * t) / (3 * t) < cosh t ^ 3 := by
    rw [div_lt_iff₀ (mul_pos (by norm_num) ht)]
    rw [div_lt_iff₀ (pow_pos (cosh_pos t) 3)] at hlt; linarith [hlt]
  exact mul_lt_mul_of_pos_left hmain (mul_pos hy (exp_pos _))
/-- Lin's (1974) upper bound: `logarithmicMean a b ≤ binPowerMean ((1 / 3 : ℝ) : EReal) a b` for
all `0 ≤ a, 0 ≤ b`. -/
theorem logarithmicMean_le_binPowerMean_third {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logarithmicMean a b ≤ binPowerMean ((1 / 3 : ℝ) : EReal) a b := by
  by_cases hpos : 0 < a ∧ 0 < b
  · by_cases hab : a = b; · subst hab; rw [logarithmicMean_self ha, binPowerMean_self _ ha]
    · exact (logarithmicMean_lt_binPowerMean_third hpos.1 hpos.2 hab).le
  · rcases not_and_or.mp hpos with ha0 | hb0
    · rw [le_antisymm (not_lt.mp ha0) ha, logarithmicMean_of_nonpos_left le_rfl b]
      exact binPowerMean_nonneg _ _ _
    · rw [le_antisymm (not_lt.mp hb0) hb, logarithmicMean_of_nonpos_right a le_rfl]
      exact binPowerMean_nonneg _ _ _
/-- Lorentz–arithmetic mean inequality `P_{1/3}(a, b) ≤ P_1(a, b)` for `0 ≤ a, 0 ≤ b`. -/
theorem binPowerMean_third_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binPowerMean ((1 / 3 : ℝ) : EReal) a b ≤ binPowerMean 1 a b :=
  binPowerMean_mono ha hb (EReal.coe_le_coe_iff.mpr (by norm_num))
end StolarskyLogarithmic

/-! ### 4. General Binary Means, Dual Means, and Balancing Functions -/

section DualAndBalancing
/-- Binary-mean innerness on `[0, ∞)²`: `min a b ≤ M a b ≤ max a b` for all `0 ≤ a, 0 ≤ b`. -/
class IsBinaryMean (M : ℝ → ℝ → ℝ) : Prop where
  /-- Pointwise innerness `min a b ≤ M a b ∧ M a b ≤ max a b` on `[0, ∞)²`. -/
  mem_Icc : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → min a b ≤ M a b ∧ M a b ≤ max a b
theorem isBinaryMean_def (M : ℝ → ℝ → ℝ) :
    IsBinaryMean M ↔ ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → min a b ≤ M a b ∧ M a b ≤ max a b :=
  ⟨fun h ↦ h.mem_Icc, fun h ↦ ⟨h⟩⟩
@[simp, grind =] theorem isBinaryMean_iff (M : ℝ → ℝ → ℝ) :
    IsBinaryMean M ↔ ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → min a b ≤ M a b ∧ M a b ≤ max a b :=
  isBinaryMean_def M
/-- Symmetry `M a b = M b a` of a binary function on `[0, ∞)²`. -/
class IsSymmBinaryMean (M : ℝ → ℝ → ℝ) : Prop where
  /-- Symmetry `M a b = M b a` for nonnegative arguments. -/
  comm : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → M a b = M b a
theorem isSymmBinaryMean_def (M : ℝ → ℝ → ℝ) :
    IsSymmBinaryMean M ↔ ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → M a b = M b a :=
  ⟨fun h ↦ h.comm, fun h ↦ ⟨h⟩⟩
@[simp, grind =] theorem isSymmBinaryMean_iff (M : ℝ → ℝ → ℝ) :
    IsSymmBinaryMean M ↔ ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → M a b = M b a := isSymmBinaryMean_def M
/-- Degree-one positive homogeneity `M (c * a) (c * b) = c * M a b` on `[0, ∞)²`. -/
class IsHomogBinaryMean (M : ℝ → ℝ → ℝ) : Prop where
  /-- Nonnegative scalar homogeneity `M (c * a) (c * b) = c * M a b`. -/
  mul_left : ∀ ⦃c a b : ℝ⦄, 0 ≤ c → 0 ≤ a → 0 ≤ b → M (c * a) (c * b) = c * M a b
theorem isHomogBinaryMean_def (M : ℝ → ℝ → ℝ) :
    IsHomogBinaryMean M ↔ ∀ ⦃c a b : ℝ⦄, 0 ≤ c → 0 ≤ a → 0 ≤ b → M (c * a) (c * b) = c * M a b :=
  ⟨fun h ↦ h.mul_left, fun h ↦ ⟨h⟩⟩
@[simp, grind =] theorem isHomogBinaryMean_iff (M : ℝ → ℝ → ℝ) :
    IsHomogBinaryMean M ↔ ∀ ⦃c a b : ℝ⦄, 0 ≤ c → 0 ≤ a → 0 ≤ b → M (c * a) (c * b) = c * M a b :=
  isHomogBinaryMean_def M
/-- Nonnegativity `0 ≤ M a b` of any `IsBinaryMean` on `[0, ∞)²`. -/
theorem IsBinaryMean.nonneg {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 0 ≤ M a b := (le_min ha hb).trans (hM.mem_Icc ha hb).1
/-- Reflexivity `M a a = a` of any `IsBinaryMean` for `0 ≤ a`. -/
theorem IsBinaryMean.self {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M) {a : ℝ} (ha : 0 ≤ a) :
    M a a = a := by
  have h := hM.mem_Icc ha ha; simp only [min_self, max_self] at h; exact le_antisymm h.2 h.1
/-- Strict positivity `0 < M a b` of any `IsBinaryMean` on `(0, ∞)²`. -/
theorem IsBinaryMean.pos {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : 0 < M a b := (lt_min ha hb).trans_le (hM.mem_Icc ha.le hb.le).1
/-- `binPowerMean p` satisfies `IsBinaryMean` for every `p : EReal`. -/
instance instIsBinaryMean_binPowerMean (p : EReal) : IsBinaryMean (binPowerMean p) :=
  ⟨fun _ _ ha hb ↦ binPowerMean_mem_Icc p ha hb⟩
/-- `binPowerMean p` satisfies `IsSymmBinaryMean` for every `p : EReal`. -/
instance instIsSymmBinaryMean_binPowerMean (p : EReal) : IsSymmBinaryMean (binPowerMean p) :=
  ⟨fun a b _ _ ↦ binPowerMean_comm p a b⟩
/-- `binPowerMean p` satisfies `IsHomogBinaryMean` for every `p : EReal`. -/
instance instIsHomogBinaryMean_binPowerMean (p : EReal) : IsHomogBinaryMean (binPowerMean p) :=
  ⟨fun _ _ _ hc ha hb ↦ binPowerMean_mul_left p hc ha hb⟩
/-- `stolarskyCauchyMean p q` satisfies `IsBinaryMean` for `0 < p, 0 < q, p ≠ q`. -/
theorem isBinaryMean_stolarskyCauchyMean {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    IsBinaryMean (stolarskyCauchyMean p q) :=
  ⟨fun _ _ ha hb ↦ stolarskyCauchyMean_mem_Icc hp hq hpq ha hb⟩
/-- `stolarskyCauchyMean p q` satisfies `IsSymmBinaryMean`. -/
theorem isSymmBinaryMean_stolarskyCauchyMean (p q : ℝ) :
    IsSymmBinaryMean (stolarskyCauchyMean p q) := ⟨fun a b _ _ ↦ stolarskyCauchyMean_comm p q a b⟩
/-- `stolarskyCauchyMean p q` satisfies `IsHomogBinaryMean`. -/
theorem isHomogBinaryMean_stolarskyCauchyMean (p q : ℝ) :
    IsHomogBinaryMean (stolarskyCauchyMean p q) :=
  ⟨fun _ _ _ hc _ _ ↦ stolarskyCauchyMean_mul_left p q hc⟩
/-- `genLogarithmicMean p` satisfies `IsBinaryMean` for `0 < p`. -/
theorem isBinaryMean_genLogarithmicMean {p : ℝ} (hp : 0 < p) :
    IsBinaryMean (genLogarithmicMean p) := ⟨fun _ _ ha hb ↦ genLogarithmicMean_mem_Icc hp ha hb⟩
/-- `genLogarithmicMean p` satisfies `IsSymmBinaryMean`. -/
theorem isSymmBinaryMean_genLogarithmicMean (p : ℝ) :
    IsSymmBinaryMean (genLogarithmicMean p) := ⟨fun a b _ _ ↦ genLogarithmicMean_comm p a b⟩
/-- `genLogarithmicMean p` satisfies `IsHomogBinaryMean`. -/
theorem isHomogBinaryMean_genLogarithmicMean (p : ℝ) :
    IsHomogBinaryMean (genLogarithmicMean p) :=
  ⟨fun _ _ _ hc _ _ ↦ genLogarithmicMean_mul_left p hc⟩
/-- `Real.logarithmicMean` satisfies `IsBinaryMean`. -/
instance instIsBinaryMean_logarithmicMean : IsBinaryMean logarithmicMean :=
  ⟨fun _ _ ha hb ↦ ⟨min_le_logarithmicMean ha hb, logarithmicMean_le_max ha hb⟩⟩
/-- `Real.logarithmicMean` satisfies `IsSymmBinaryMean`. -/
instance instIsSymmBinaryMean_logarithmicMean : IsSymmBinaryMean logarithmicMean :=
  ⟨fun a b _ _ ↦ logarithmicMean_comm a b⟩
/-- `Real.logarithmicMean` satisfies `IsHomogBinaryMean`. -/
instance instIsHomogBinaryMean_logarithmicMean : IsHomogBinaryMean logarithmicMean :=
  ⟨fun _ _ _ hc _ _ ↦ logarithmicMean_smul hc⟩
/-- The **dual mean** `M^*(a, b) = (a * b) / M(a, b)` for `0 < a ∨ 0 < b`, and `0` at `(0, 0)`. -/
noncomputable def dualBinaryMean (M : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  if 0 < a ∨ 0 < b then (a * b) / M a b else 0
theorem dualBinaryMean_def (M : ℝ → ℝ → ℝ) (a b : ℝ) :
    dualBinaryMean M a b = if 0 < a ∨ 0 < b then (a * b) / M a b else 0 := rfl
@[simp, grind =] theorem dualBinaryMean_zero_zero (M : ℝ → ℝ → ℝ) :
    dualBinaryMean M 0 0 = 0 := by simp [dualBinaryMean_def]
/-- Evaluation of `dualBinaryMean M a b` as `(a * b) / M a b` whenever `0 < a ∨ 0 < b`. -/
theorem dualBinaryMean_of_pos_or_pos (M : ℝ → ℝ → ℝ) {a b : ℝ} (h : 0 < a ∨ 0 < b) :
    dualBinaryMean M a b = (a * b) / M a b := by simp [dualBinaryMean_def, h]
/-- `dualBinaryMean M` satisfies `IsBinaryMean` whenever `M` satisfies `IsBinaryMean`. -/
theorem isBinaryMean_dualBinaryMean {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M) :
    IsBinaryMean (dualBinaryMean M) := by
  refine ⟨fun a b ha hb ↦ ?_⟩
  by_cases hpos : 0 < a ∧ 0 < b
  · rcases hpos with ⟨hap, hbp⟩; rw [dualBinaryMean_of_pos_or_pos M (Or.inl hap)]
    have hIcc := hM.mem_Icc ha hb; have hMpos : 0 < M a b := hM.pos hap hbp
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h] at hIcc ⊢
      refine ⟨(le_div_iff₀ hMpos).mpr (mul_le_mul_of_nonneg_left hIcc.2 ha),
        (div_le_iff₀ hMpos).mpr ?_⟩; rw [mul_comm b]; exact mul_le_mul_of_nonneg_right hIcc.1 hb
    · rw [min_eq_right h, max_eq_left h] at hIcc ⊢
      refine ⟨(le_div_iff₀ hMpos).mpr ?_,
        (div_le_iff₀ hMpos).mpr (mul_le_mul_of_nonneg_left hIcc.1 ha)⟩
      rw [mul_comm a b]; exact mul_le_mul_of_nonneg_left hIcc.2 hb
  · rcases not_and_or.mp hpos with ha0 | hb0
    · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha; subst ha'
      rcases eq_or_lt_of_le hb with rfl | hbp <;>
        simp [*, dualBinaryMean_of_pos_or_pos M]
    · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb; subst hb'
      rcases eq_or_lt_of_le ha with rfl | hap <;>
        simp [*, dualBinaryMean_of_pos_or_pos M]
/-- `dualBinaryMean M` inherits `IsSymmBinaryMean` from `M`. -/
theorem isSymmBinaryMean_dualBinaryMean {M : ℝ → ℝ → ℝ} (hM : IsSymmBinaryMean M) :
    IsSymmBinaryMean (dualBinaryMean M) := by
  refine ⟨fun a b ha hb ↦ ?_⟩
  by_cases h : 0 < a ∨ 0 < b
  · rw [dualBinaryMean_of_pos_or_pos M h, dualBinaryMean_of_pos_or_pos M h.symm,
      mul_comm a b, hM.comm ha hb]
  · have ha0 : a = 0 := le_antisymm (not_lt.mp fun k ↦ h (Or.inl k)) ha
    have hb0 : b = 0 := le_antisymm (not_lt.mp fun k ↦ h (Or.inr k)) hb; subst ha0 hb0; simp
/-- `dualBinaryMean M` inherits `IsHomogBinaryMean` from `M`. -/
theorem isHomogBinaryMean_dualBinaryMean {M : ℝ → ℝ → ℝ} (hM : IsHomogBinaryMean M) :
    IsHomogBinaryMean (dualBinaryMean M) := by
  refine ⟨fun c a b hc ha hb ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hcp; · simp
  by_cases h : 0 < a ∨ 0 < b
  · rw [dualBinaryMean_of_pos_or_pos M (h.imp (mul_pos hcp) (mul_pos hcp)),
      dualBinaryMean_of_pos_or_pos M h, hM.mul_left hc ha hb]; field_simp [hcp.ne']
  · have ha0 : a = 0 := le_antisymm (not_lt.mp fun k ↦ h (Or.inl k)) ha
    have hb0 : b = 0 := le_antisymm (not_lt.mp fun k ↦ h (Or.inr k)) hb; subst ha0 hb0; simp
/-- Dual of `binPowerMean (p : EReal)` (`p ≠ 0`) on `(0, ∞)²` equals `binPowerMean (-p)`. -/
theorem dualBinaryMean_binPowerMean_of_pos {p a b : ℝ} (_ : p ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    dualBinaryMean (binPowerMean (p : EReal)) a b = binPowerMean ((-p : ℝ) : EReal) a b := by
  rw [dualBinaryMean_of_pos_or_pos _ (Or.inl ha), binPowerMean_coe_neg_eq_inv ha hb]
  have hhom := binPowerMean_mul_left (p : EReal) (mul_pos ha hb).le (inv_nonneg.mpr ha.le)
    (inv_nonneg.mpr hb.le)
  rw [show (a * b) * a⁻¹ = b by field_simp [ha.ne'], show (a * b) * b⁻¹ = a by field_simp [hb.ne'],
    binPowerMean_comm] at hhom
  rw [div_eq_iff (binPowerMean_pos _ ha hb).ne', hhom]
  field_simp [(binPowerMean_pos _ (inv_pos.mpr ha) (inv_pos.mpr hb)).ne']
/-- Dual of `binPowerMean (p : EReal)` (`0 < p`) on `[0, ∞)²` equals `binPowerMean (-p)`. -/
theorem dualBinaryMean_binPowerMean {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dualBinaryMean (binPowerMean (p : EReal)) a b = binPowerMean ((-p : ℝ) : EReal) a b := by
  by_cases hpos : 0 < a ∧ 0 < b
  · exact dualBinaryMean_binPowerMean_of_pos hp.ne' hpos.1 hpos.2
  · rcases not_and_or.mp hpos with ha0 | hb0
    · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha
      subst ha'; rw [binPowerMean_coe_of_neg_zero_left (neg_neg_of_pos hp)]
      rcases eq_or_lt_of_le hb with rfl | hbp; · exact dualBinaryMean_zero_zero _
      · rw [dualBinaryMean_of_pos_or_pos _ (Or.inr hbp), zero_mul, zero_div]
    · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
      subst hb'; rw [binPowerMean_coe_of_neg_zero_right (neg_neg_of_pos hp)]
      rcases eq_or_lt_of_le ha with rfl | hap; · exact dualBinaryMean_zero_zero _
      · rw [dualBinaryMean_of_pos_or_pos _ (Or.inl hap), mul_zero, zero_div]
/-- Dual of the arithmetic mean `binPowerMean 1` on `[0, ∞)²` is the harmonic mean `P_{-1}`. -/
theorem dualBinaryMean_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dualBinaryMean (binPowerMean 1) a b = binPowerMean (-1) a b :=
  dualBinaryMean_binPowerMean one_pos ha hb
/-- Order reversal of `dualBinaryMean` on `[0, ∞)²` when `0 < M₁ ≤ M₂` on `(0, ∞)²`. -/
theorem dualBinaryMean_le_dualBinaryMean {M₁ M₂ : ℝ → ℝ → ℝ}
    (hpos : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → 0 < M₁ x y)
    (hle : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → M₁ x y ≤ M₂ x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : dualBinaryMean M₂ a b ≤ dualBinaryMean M₁ a b := by
  by_cases hp : 0 < a ∧ 0 < b
  · rw [dualBinaryMean_of_pos_or_pos M₁ (Or.inl hp.1),
      dualBinaryMean_of_pos_or_pos M₂ (Or.inl hp.1)]
    exact div_le_div_of_nonneg_left (mul_nonneg ha hb) (hpos hp.1 hp.2) (hle hp.1 hp.2)
  · rcases not_and_or.mp hp with ha0 | hb0
    · have ha' : a = 0 := le_antisymm (not_lt.mp ha0) ha
      subst ha'; rcases eq_or_lt_of_le hb with rfl | hbp <;>
        simp [*, dualBinaryMean_of_pos_or_pos]
    · have hb' : b = 0 := le_antisymm (not_lt.mp hb0) hb
      subst hb'; rcases eq_or_lt_of_le ha with rfl | hap <;>
        simp [*, dualBinaryMean_of_pos_or_pos]
/-- A **balancing function** is nonnegative on `[0, ∞)` and satisfies `g t = t * g (1 / t)` for
all `0 < t`. -/
class IsBalancingFunction (g : ℝ → ℝ) : Prop where
  /-- Nonnegativity `0 ≤ g t` on `[0, ∞)`. -/
  nonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ g t
  /-- Balancing functional equation `g t = t * g (1 / t)` on `(0, ∞)`. -/
  functional_eq : ∀ ⦃t : ℝ⦄, 0 < t → g t = t * g (1 / t)
theorem isBalancingFunction_def (g : ℝ → ℝ) :
    IsBalancingFunction g ↔
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ g t) ∧ (∀ ⦃t : ℝ⦄, 0 < t → g t = t * g (1 / t)) :=
  ⟨fun h ↦ ⟨h.nonneg, h.functional_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩
@[simp, grind =] theorem isBalancingFunction_iff (g : ℝ → ℝ) :
    IsBalancingFunction g ↔
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ g t) ∧ (∀ ⦃t : ℝ⦄, 0 < t → g t = t * g (1 / t)) :=
  isBalancingFunction_def g
/-- Balanced binary mean `F_g(a, b)` generated by a balancing function `g`. -/
noncomputable def balancedMean (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if 0 ≤ a ∧ 0 ≤ b then
    if a = b then a else if a = 0 then g 0 * b else g (b / a) * a
  else 0
theorem balancedMean_def (g : ℝ → ℝ) (a b : ℝ) :
    balancedMean g a b = if 0 ≤ a ∧ 0 ≤ b then
        if a = b then a else if a = 0 then g 0 * b else g (b / a) * a
      else 0 := rfl
@[simp, grind =] theorem balancedMean_self (g : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    balancedMean g a a = a := by simp [balancedMean_def, ha]
/-- Nonnegativity of `balancedMean g a b` whenever `IsBalancingFunction g`. -/
theorem balancedMean_nonneg {g : ℝ → ℝ} (hg : IsBalancingFunction g) (a b : ℝ) :
    0 ≤ balancedMean g a b := by
  rw [balancedMean_def]; split_ifs with h _ ha0
  · exact h.1
  · exact mul_nonneg (hg.nonneg le_rfl) h.2
  · exact mul_nonneg (hg.nonneg (div_nonneg h.2 h.1)) h.1
  · exact le_rfl
/-- Symmetry of `balancedMean g` in `(a, b)` whenever `IsBalancingFunction g`. -/
theorem balancedMean_comm {g : ℝ → ℝ} (hg : IsBalancingFunction g) (a b : ℝ) :
    balancedMean g a b = balancedMean g b a := by
  by_cases h : 0 ≤ a ∧ 0 ≤ b
  · rcases eq_or_ne a b with rfl | hab; · rfl
    rw [show balancedMean g a b = if a = 0 then g 0 * b else g (b / a) * a by
        simp [balancedMean_def, h, hab],
      show balancedMean g b a = if b = 0 then g 0 * a else g (a / b) * b by
        simp [balancedMean_def, h.1, h.2, hab.symm]]
    by_cases ha0 : a = 0; · subst ha0; simp [hab.symm, zero_div]
    · by_cases hb0 : b = 0; · subst hb0; simp [ha0, zero_div]
      · have hap : 0 < a := lt_of_le_of_ne h.1 (Ne.symm ha0)
        have hbp : 0 < b := lt_of_le_of_ne h.2 (Ne.symm hb0)
        simp only [ha0, hb0, ↓reduceIte]
        have hfeq := hg.functional_eq (div_pos hbp hap)
        rw [one_div_div] at hfeq; rw [hfeq]; field_simp [hap.ne']
  · have h' : ¬(0 ≤ b ∧ 0 ≤ a) := fun k ↦ h ⟨k.2, k.1⟩; simp [balancedMean_def, h, h']
/-- Positive homogeneity of degree `1` for `balancedMean g`. -/
theorem balancedMean_mul_left (g : ℝ → ℝ) {c a b : ℝ} (hc : 0 ≤ c) :
    balancedMean g (c * a) (c * b) = c * balancedMean g a b := by
  rcases eq_or_lt_of_le hc with rfl | hcp; · simp
  by_cases h : 0 ≤ a ∧ 0 ≤ b
  · have h' : 0 ≤ c * a ∧ 0 ≤ c * b := ⟨mul_nonneg hc h.1, mul_nonneg hc h.2⟩
    by_cases hab : a = b; · subst hab; simp [h.1, mul_nonneg hc h.1]
    · have hcab : c * a ≠ c * b := fun k ↦ hab (mul_left_cancel₀ hcp.ne' k)
      rw [show balancedMean g (c * a) (c * b) =
          if c * a = 0 then g 0 * (c * b) else g ((c * b) / (c * a)) * (c * a) by
          simp [balancedMean_def, h', hcab],
        show balancedMean g a b = if a = 0 then g 0 * b else g (b / a) * a by
          simp [balancedMean_def, h, hab]]
      by_cases ha0 : a = 0; · subst ha0; simp only [mul_zero, ↓reduceIte]; ring
      · have hca0 : c * a ≠ 0 := mul_ne_zero hcp.ne' ha0
        simp only [ha0, hca0, ↓reduceIte, mul_div_mul_left _ _ hcp.ne']; ring
  · have h' : ¬(0 ≤ c * a ∧ 0 ≤ c * b) := fun k ↦
      h ⟨nonneg_of_mul_nonneg_right k.1 hcp, nonneg_of_mul_nonneg_right k.2 hcp⟩
    simp [balancedMean_def, h, h']
private lemma balancedMean_eq_of_homog {M : ℝ → ℝ → ℝ}
    (hself : ∀ ⦃x : ℝ⦄, 0 ≤ x → M x x = x) (hcomm0 : ∀ ⦃x : ℝ⦄, 0 ≤ x → M 1 0 * x = M 0 x)
    (hhom : ∀ ⦃c x : ℝ⦄, 0 ≤ c → 0 ≤ x → M (c * 1) (c * x) = c * M 1 x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    balancedMean (fun t ↦ M 1 t) a b = M a b := by
  rw [balancedMean_def]; simp only [ha, hb, and_self, ↓reduceIte]
  by_cases hab : a = b; · subst hab; simp [hself ha]
  · by_cases ha0 : a = 0; · subst ha0; simp [hab, hcomm0 hb]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hdiv : 0 ≤ b / a := div_nonneg hb ha; simp only [hab, ha0, ↓reduceIte]
      have h0 := hhom ha hdiv; rw [mul_one, mul_div_cancel₀ _ hap.ne'] at h0; rw [mul_comm, h0]
/-- Power-mean balancing function `t ↦ if 0 ≤ t then binPowerMean (p : EReal) 1 t else 0`. -/
noncomputable def powerBalancingFun (p : ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then binPowerMean (p : EReal) 1 t else 0
theorem powerBalancingFun_def (p t : ℝ) :
    powerBalancingFun p t = if 0 ≤ t then binPowerMean (p : EReal) 1 t else 0 := rfl
/-- Explicit formula `((t ^ p + 1) / 2) ^ (1 / p)` for `powerBalancingFun p t` (`p ≠ 0, 0 < t`). -/
theorem powerBalancingFun_of_ne_zero {p t : ℝ} (hp : p ≠ 0) (ht : 0 < t) :
    powerBalancingFun p t = ((t ^ p + 1) / 2) ^ (1 / p) := by
  simp only [powerBalancingFun_def, ht.le, ↓reduceIte,
    binPowerMean_coe_of_ne_zero hp one_pos ht, one_rpow, add_comm]
/-- `powerBalancingFun p` satisfies `IsBalancingFunction` for every `p : ℝ`. -/
theorem isBalancingFunction_powerBalancingFun (p : ℝ) :
    IsBalancingFunction (powerBalancingFun p) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [powerBalancingFun_def, ht, ↓reduceIte]; exact binPowerMean_nonneg _ _ _
  · simp only [powerBalancingFun_def, ht.le, ↓reduceIte, (one_div_pos.mpr ht).le]
    have hhom := binPowerMean_mul_left (p : EReal) ht.le zero_le_one (one_div_pos.mpr ht).le
    rw [mul_one, mul_one_div_cancel ht.ne', binPowerMean_comm] at hhom; exact hhom
/-- `balancedMean (powerBalancingFun p)` agrees with `binPowerMean (p : EReal)` on `[0, ∞)²`. -/
theorem balancedMean_powerBalancingFun (p : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    balancedMean (powerBalancingFun p) a b = binPowerMean (p : EReal) a b := by
  have hc : balancedMean (powerBalancingFun p) a b =
      balancedMean (fun t ↦ binPowerMean (p : EReal) 1 t) a b := by
    rw [balancedMean_def, balancedMean_def]
    simp only [ha, hb, and_self, ↓reduceIte, powerBalancingFun_def]
    by_cases hab : a = b; · simp [hab]
    · by_cases ha0 : a = 0 <;> simp [*, div_nonneg hb ha]
  rw [hc]; exact balancedMean_eq_of_homog (fun _ hx ↦ binPowerMean_self _ hx)
    (fun x hx ↦ by
      have h := binPowerMean_mul_left (p : EReal) hx zero_le_one le_rfl
      rw [mul_one, mul_zero, binPowerMean_comm (p : EReal) x 0,
        binPowerMean_comm (p : EReal) 1 0] at h; rw [mul_comm, h, binPowerMean_comm])
    (fun c x hc hx ↦ binPowerMean_mul_left (p : EReal) hc zero_le_one hx) ha hb
/-- Homogeneous Stolarsky–Cauchy balancing function `t ↦ stolarskyCauchyMean p q 1 t`. -/
noncomputable def cauchyBalancingFun (p q : ℝ) (t : ℝ) : ℝ := stolarskyCauchyMean p q 1 t
theorem cauchyBalancingFun_def (p q t : ℝ) :
    cauchyBalancingFun p q t = stolarskyCauchyMean p q 1 t := rfl
/-- Difference-ratio formula for `cauchyBalancingFun p q t` when `t ≠ 1`. -/
theorem cauchyBalancingFun_of_ne {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (ht : 0 ≤ t) (ht1 : t ≠ 1) :
    cauchyBalancingFun p q t = (q * (t ^ p - 1) / (p * (t ^ q - 1))) ^ (1 / (p - q)) := by
  rw [cauchyBalancingFun_def, stolarskyCauchyMean_of_ne hp hq hpq zero_le_one ht ht1.symm,
    one_rpow, one_rpow, ← neg_sub (t ^ p) 1, ← neg_sub (t ^ q) 1, mul_neg, mul_neg,
    neg_div_neg_eq]
/-- `cauchyBalancingFun p q` satisfies `IsBalancingFunction` for all `p, q : ℝ`. -/
theorem isBalancingFunction_cauchyBalancingFun (p q : ℝ) :
    IsBalancingFunction (cauchyBalancingFun p q) := by
  refine ⟨fun t _ ↦ stolarskyCauchyMean_nonneg p q 1 t, fun t ht ↦ ?_⟩
  rw [cauchyBalancingFun_def, cauchyBalancingFun_def]
  have hhom := stolarskyCauchyMean_mul_left p q (c := t) ht.le (a := 1) (b := 1 / t)
  rw [mul_one, mul_one_div_cancel ht.ne', stolarskyCauchyMean_comm] at hhom; exact hhom
/-- `balancedMean (cauchyBalancingFun p q)` agrees with `stolarskyCauchyMean p q` on `[0, ∞)²`. -/
theorem balancedMean_cauchyBalancingFun {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    balancedMean (cauchyBalancingFun p q) a b = stolarskyCauchyMean p q a b :=
  balancedMean_eq_of_homog (fun _ hx ↦ stolarskyCauchyMean_self hp hq hpq hx)
    (fun x hx ↦ by
      have h := stolarskyCauchyMean_mul_left p q (c := x) hx (a := 1) (b := 0)
      rw [mul_one, mul_zero, stolarskyCauchyMean_comm p q x 0,
        stolarskyCauchyMean_comm p q 1 0] at h; rw [mul_comm, h, stolarskyCauchyMean_comm])
    (fun c x hc _ ↦ stolarskyCauchyMean_mul_left p q hc) ha hb
/-- Generalized logarithmic mean balancing function `t ↦ genLogarithmicMean p 1 t`. -/
noncomputable def logBalancingFun (p : ℝ) (t : ℝ) : ℝ := genLogarithmicMean p 1 t
theorem logBalancingFun_def (p t : ℝ) : logBalancingFun p t = genLogarithmicMean p 1 t := rfl
/-- Logarithmic-ratio formula for `logBalancingFun p t` when `0 < p`, `0 < t`, and `t ≠ 1`. -/
theorem logBalancingFun_of_ne {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (ht1 : t ≠ 1) :
    logBalancingFun p t = ((t ^ p - 1) / (p * log t)) ^ (1 / p) := by
  rw [logBalancingFun_def, genLogarithmicMean_of_pos_ne hp one_pos ht ht1.symm, one_rpow,
    log_one, ← neg_sub (t ^ p) 1, ← neg_sub (log t) 0, sub_zero, mul_neg, neg_div_neg_eq]
/-- `logBalancingFun p` satisfies `IsBalancingFunction` for every `p : ℝ`. -/
theorem isBalancingFunction_logBalancingFun (p : ℝ) :
    IsBalancingFunction (logBalancingFun p) := by
  refine ⟨fun t _ ↦ genLogarithmicMean_nonneg p 1 t, fun t ht ↦ ?_⟩
  rw [logBalancingFun_def, logBalancingFun_def]
  have hhom := genLogarithmicMean_mul_left p (c := t) ht.le (a := 1) (b := 1 / t)
  rw [mul_one, mul_one_div_cancel ht.ne', genLogarithmicMean_comm] at hhom; exact hhom
/-- `balancedMean (logBalancingFun p)` agrees with `genLogarithmicMean p` on `[0, ∞)²`. -/
theorem balancedMean_logBalancingFun {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    balancedMean (logBalancingFun p) a b = genLogarithmicMean p a b :=
  balancedMean_eq_of_homog (fun _ hx ↦ genLogarithmicMean_self hp hx)
    (fun x _ ↦ by simp [genLogarithmicMean_of_nonpos_right, genLogarithmicMean_of_nonpos_left])
    (fun c x hc _ ↦ genLogarithmicMean_mul_left p hc) ha hb
/-- Dual-mean balancing function `t ↦ if 0 < t then 1 / M (1 / t) 1 else 0`. -/
noncomputable def dualMeanBalancingFun (M : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then 1 / M (1 / t) 1 else 0
theorem dualMeanBalancingFun_def (M : ℝ → ℝ → ℝ) (t : ℝ) :
    dualMeanBalancingFun M t = if 0 < t then 1 / M (1 / t) 1 else 0 := rfl
/-- `dualMeanBalancingFun M` satisfies `IsBalancingFunction` for any symmetric homogeneous mean. -/
theorem isBalancingFunction_dualMeanBalancingFun {M : ℝ → ℝ → ℝ}
    (hM : IsBinaryMean M) (hSymm : IsSymmBinaryMean M) (hHom : IsHomogBinaryMean M) :
    IsBalancingFunction (dualMeanBalancingFun M) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [dualMeanBalancingFun_def]; split_ifs with htp
    · exact div_nonneg zero_le_one (hM.nonneg (one_div_pos.mpr htp).le zero_le_one)
    · exact le_rfl
  · simp only [dualMeanBalancingFun_def, ht, ↓reduceIte, one_div_pos.mpr ht, one_div_div, div_one]
    have hhom := hHom.mul_left ht.le zero_le_one (one_div_pos.mpr ht).le
    rw [mul_one, mul_one_div_cancel ht.ne', hSymm.comm ht.le zero_le_one] at hhom
    have hMpos : 0 < M t 1 := hM.pos ht one_pos
    rw [hSymm.comm (one_div_pos.mpr ht).le zero_le_one, hSymm.comm ht.le zero_le_one] at *
    rw [hhom]; field_simp [hMpos.ne', ht.ne']
/-- Evaluation of `balancedMean (dualMeanBalancingFun M)` as `dualBinaryMean M` on `[0, ∞)²`. -/
theorem balancedMean_dualMeanBalancingFun {M : ℝ → ℝ → ℝ}
    (hM : IsBinaryMean M) (hHom : IsHomogBinaryMean M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    balancedMean (dualMeanBalancingFun M) a b = dualBinaryMean M a b := by
  rw [balancedMean_def]; simp only [ha, hb, and_self, ↓reduceIte]
  split_ifs with hab ha0
  · subst hab; rcases eq_or_lt_of_le ha with rfl | hap
    · exact (dualBinaryMean_zero_zero M).symm
    · rw [dualBinaryMean_of_pos_or_pos M (Or.inl hap), hM.self ha, mul_div_cancel_right₀ _ hap.ne']
  · subst ha0; have hbp : 0 < b := lt_of_le_of_ne hb hab
    simp only [dualMeanBalancingFun_def, lt_irrefl, ↓reduceIte, zero_mul,
      dualBinaryMean_of_pos_or_pos M (Or.inr hbp), zero_div]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    rcases eq_or_lt_of_le hb with rfl | hbp
    · simp only [zero_div, dualMeanBalancingFun_def, lt_irrefl, ↓reduceIte, zero_mul,
        dualBinaryMean_of_pos_or_pos M (Or.inl hap), mul_zero]
    · simp only [dualMeanBalancingFun_def, div_pos hbp hap, ↓reduceIte,
        dualBinaryMean_of_pos_or_pos M (Or.inl hap), one_div_div]
      have hhom := hHom.mul_left hb (div_nonneg ha hb) zero_le_one
      rw [mul_div_cancel₀ _ hbp.ne', mul_one] at hhom
      have hMpos : 0 < M (a / b) 1 := hM.pos (div_pos hap hbp) one_pos
      rw [hhom]; field_simp [hbp.ne', hMpos.ne']
end DualAndBalancing

end Papers.arxiv_2303_03650
