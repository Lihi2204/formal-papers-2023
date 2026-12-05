module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li, Ryo Ikehata, "Fast energy decay
   for wave equation with a monotone potential and an effective damping", arXiv:2305.12666,
   https://arxiv.org/abs/2305.12666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Li and Ryo Ikehata,
"Fast energy decay for wave equation with a monotone potential and an effective damping",
arXiv:2305.12666 (v1), https://arxiv.org/abs/2305.12666.
Original paper copyright (c) 2023 Xiaoyan Li and Ryo Ikehata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2305_12666/README.md.
-/

public import Papers.arxiv_2305_12666.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multiplier Coefficients, Spatial Cutoffs, and Parameter Estimates

Spatial cutoffs `φ(x)` and `x φ(x)`, multiplier expressions `F₁, F₂, F₃, F₄, K₁, K₂, G, K`, smooth
pointwise multiplier identity and Young inequality, unified `θ`-multipliers `(f, g, h)`, sharp
cone-restricted and global positivity bounds across `0 ≤ α < 1` and `α = 1` (`a₁ > 2` and
`0 < a₁ ≤ 2`), a counterexample to global `K₁ ≥ 0` for `0 < α ≤ 1`, and lower energy comparison.

## Main declarations

* `Papers.arxiv_2305_12666.cutoffPhi`, `Papers.arxiv_2305_12666.cutoffXPhi`,
  `Papers.arxiv_2305_12666.cutoffXPhiBCF`, `Papers.arxiv_2305_12666.cutoffXPhiLpTop`
* `Papers.arxiv_2305_12666.multiplierF1`–`Papers.arxiv_2305_12666.multiplierF4`,
  `Papers.arxiv_2305_12666.multiplierK1`, `Papers.arxiv_2305_12666.multiplierK2`,
  `Papers.arxiv_2305_12666.multiplierG`, `Papers.arxiv_2305_12666.multiplierK`
* `Papers.arxiv_2305_12666.pointwise_multiplier_identity`,
  `Papers.arxiv_2305_12666.pointwise_young_multiplierF4`
* `Papers.arxiv_2305_12666.thetaF`, `Papers.arxiv_2305_12666.thetaG`,
  `Papers.arxiv_2305_12666.thetaH`
* `Papers.arxiv_2305_12666.exists_multiplierK1_lt_zero_of_alpha_pos`,
  `Papers.arxiv_2305_12666.counterexample_global_multiplierK1`
* `Papers.arxiv_2305_12666.exists_sec2_params_subcritical`,
  `Papers.arxiv_2305_12666.exists_sec2_params_critical_gt_two`,
  `Papers.arxiv_2305_12666.exists_sec3_params_critical_le_two`
* `Papers.arxiv_2305_12666.integrable_thetaH_mul_h1DerivL_mul_waveTimeDeriv`,
  `Papers.arxiv_2305_12666.half_thetaF_energy_le`

## Source correspondence

* `main.tex` (`arXiv:2305.12666v1`, Sections 2 and 3):
  - Multiplier identity: `multiplierF1`–`multiplierF4`,
    `multiplierG`, `multiplierK`, `pointwise_multiplier_identity`.
  - Young estimate and reduced coefficients:
    `pointwise_young_multiplierF4`, `multiplierK1`, `multiplierK2`.
  - Cutoffs and `θ`-multipliers (lines 338–348, 615–617): `cutoffPhi`, `cutoffXPhi`, `thetaF`,
    `thetaG`, `thetaH`.
  - Section 2 bounds: `exists_sec2_params_subcritical`,
    `exists_sec2_params_critical_gt_two`, `exists_multiplierK1_lt_zero_of_alpha_pos`,
    `counterexample_global_multiplierK1`.
  - Lower energy comparison:
    `integrable_thetaH_mul_h1DerivL_mul_waveTimeDeriv`, `half_thetaF_energy_le`.
  - Section 3 critical `0 < a₁ ≤ 2` bounds: `exists_sec3_params_critical_le_two`.

## Formalization Notes

* **Light-cone restriction in `K₁(t, x) ≥ 0` (`arXiv:2305.12666v1`, Lemma 2.2(i))**:
  Lemma 2.2(i) displays `K₁(t, x) ≥ 0` for `x ∈ ℝ`, whereas lines 379 and 393–397 of its proof use
  finite speed of propagation (`|x| ≤ R + t`) to bound `1 + |x| ≤ 1 + R + t`. For `α ∈ (0, 1]`,
  `a` satisfying `(A.1)`, `ε₁, ε₂, ε₃, k > 0`, and `t > 0`, `K₁(t, x) → -2(ε₁ + ε₂)(1 + t) - ε₃ < 0`
  as `|x| → ∞` (`exists_multiplierK1_lt_zero_of_alpha_pos`, `counterexample_global_multiplierK1`).
  Restricting `K₁ ≥ 0` to `|x| ≤ R + t` (and globally on `ℝ` when `α = 0`) suffices for `(2.8)`.
* **Sign of `θ - 1` and light-cone bound for `-F₃` in Section 3 (`arXiv:2305.12666v1`, lines 628,
  641, 661, 672)**: `|h_t|` contributes `ε₃ |θ - 1| (1 + t)^{θ - 2} |x φ(x)|` when
  `0 < θ < 1`, and `\label{c33}` uses `|x| ≤ R + t` (`exists_sec3_params_critical_le_two`).
* **Minor display typos after `(2.1)` (`arXiv:2305.12666v1`, lines 265 and 268)**: `2 g(x)` and
  `f(t, x)` stand for `2 g(t)` and `f(t)` as used throughout `\label{c2}`–`\label{c3}`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2305_12666

open TauCeti

/-! ### 1. Spatial cutoff functions `cutoffPhi` and `cutoffXPhi` -/

/-- Radial spatial cutoff `φ(x) = 1` for `|x| ≤ 1` and `φ(x) = |x|⁻¹` for `|x| > 1`. -/
def cutoffPhi (x : ℝ) : ℝ := if |x| ≤ 1 then 1 else |x|⁻¹
theorem cutoffPhi_def (x : ℝ) : cutoffPhi x = if |x| ≤ 1 then 1 else |x|⁻¹ := (rfl)

/-- `cutoffPhi x` is nonnegative for all `x ∈ ℝ`. -/
theorem cutoffPhi_nonneg (x : ℝ) : 0 ≤ cutoffPhi x := by
  rw [cutoffPhi_def]; split_ifs
  · exact zero_le_one
  · exact inv_nonneg.mpr (abs_nonneg x)

/-- Odd Lipschitz saturation function `x φ(x)` used in the spatial multiplier `h(t, x)`. -/
def cutoffXPhi (x : ℝ) : ℝ := x * cutoffPhi x
theorem cutoffXPhi_def (x : ℝ) : cutoffXPhi x = x * cutoffPhi x := (rfl)

/-- Closed-form clamping identity `cutoffXPhi x = max (-1) (min 1 x)` for all `x ∈ ℝ`. -/
theorem cutoffXPhi_eq_max_min (x : ℝ) : cutoffXPhi x = max (-1) (min 1 x) := by
  rw [cutoffXPhi_def, cutoffPhi_def]; split_ifs with hx
  · obtain ⟨hl, hu⟩ := abs_le.mp hx; rw [mul_one, min_eq_right hu, max_eq_right hl]
  · rcases lt_abs.mp (not_le.mp hx) with hgt | hlt
    · have hp : 0 < x := by linarith
      rw [abs_of_pos hp, mul_inv_cancel₀ hp.ne', min_eq_left hgt.le, max_eq_right (by norm_num)]
    · have hn : x < 0 := by linarith
      rw [abs_of_neg hn, inv_neg, mul_neg, mul_inv_cancel₀ hn.ne, min_eq_right (by linarith),
        max_eq_left (by linarith)]

/-- Uniform bound `|cutoffXPhi x| ≤ 1` on `ℝ`. -/
theorem abs_cutoffXPhi_le_one (x : ℝ) : |cutoffXPhi x| ≤ 1 := by
  rw [cutoffXPhi_eq_max_min, abs_le]
  exact ⟨le_max_left (-1) (min 1 x), max_le (by norm_num) (min_le_left 1 x)⟩

private theorem abs_cutoffXPhi_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : |cutoffXPhi x| = 1 := by
  rw [cutoffXPhi_eq_max_min]; rcases le_abs.mp hx with hge | hle
  · rw [min_eq_left hge, max_eq_right (by norm_num), abs_one]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_one]

/-- `cutoffXPhi` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_cutoffXPhi : LipschitzWith 1 cutoffXPhi := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, cutoffXPhi_eq_max_min]
  have haux : ∀ a b : ℝ, max (-1) (min 1 a) - max (-1) (min 1 b) ≤ |a - b| := fun a b ↦ by
    have hab : a - b ≤ |a - b| := le_abs_self (a - b)
    have h0 : 0 ≤ |a - b| := abs_nonneg (a - b)
    have hmin : min 1 a ≤ min 1 b + |a - b| := by
      rcases le_total 1 b with hb | hb
      · rw [min_eq_left hb]; exact (min_le_left 1 a).trans (by linarith)
      · rw [min_eq_right hb]; exact (min_le_right 1 a).trans (by linarith)
    linarith [max_le (by linarith [le_max_left (-1) (min 1 b)] : -1 ≤ max (-1) (min 1 b) + |a - b|)
      (hmin.trans (by linarith [le_max_right (-1) (min 1 b)]))]
  exact abs_sub_le_iff.mpr ⟨haux x y, by simpa only [abs_sub_comm] using haux y x⟩

/-- Continuity of `cutoffXPhi` on `ℝ`. -/
theorem continuous_cutoffXPhi : Continuous cutoffXPhi := lipschitzWith_cutoffXPhi.continuous

/-- Nonnegativity `0 ≤ x * cutoffXPhi x` on `ℝ`. -/
theorem mul_cutoffXPhi_nonneg (x : ℝ) : 0 ≤ x * cutoffXPhi x := by
  rw [cutoffXPhi_def, ← mul_assoc, ← sq]; exact mul_nonneg (sq_nonneg x) (cutoffPhi_nonneg x)

private theorem hasDerivAt_cutoffXPhi_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasDerivAt cutoffXPhi 1 x := by
  refine (hasDerivAt_id' x).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
  obtain ⟨hl, hu⟩ := abs_lt.mp hy
  rw [cutoffXPhi_eq_max_min, min_eq_right hu.le, max_eq_right hl.le]

private theorem hasDerivAt_cutoffXPhi_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt cutoffXPhi 0 x := by
  rcases lt_abs.mp hx with hgt | hlt
  · refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : 1 < y)
    rw [cutoffXPhi_eq_max_min, min_eq_left hy.le, max_eq_right (by norm_num)]
  · refine (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (by linarith : x < -1)] with y (hy : y < -1)
    rw [cutoffXPhi_eq_max_min, min_eq_right (by linarith), max_eq_left hy.le]

/-- `cutoffXPhi` is differentiable at every `x ∈ ℝ` with `|x| ≠ 1`. -/
theorem differentiableAt_cutoffXPhi_of_abs_ne_one {x : ℝ} (hx : |x| ≠ 1) :
    DifferentiableAt ℝ cutoffXPhi x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · exact (hasDerivAt_cutoffXPhi_of_abs_lt_one hlt).differentiableAt
  · exact absurd heq hx
  · exact (hasDerivAt_cutoffXPhi_of_one_lt_abs hgt).differentiableAt

/-- For `|x| < 1`, `deriv cutoffXPhi x = 1`. -/
theorem deriv_cutoffXPhi_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : deriv cutoffXPhi x = 1 :=
  (hasDerivAt_cutoffXPhi_of_abs_lt_one hx).deriv

/-- For `1 < |x|`, `deriv cutoffXPhi x = 0`. -/
theorem deriv_cutoffXPhi_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : deriv cutoffXPhi x = 0 :=
  (hasDerivAt_cutoffXPhi_of_one_lt_abs hx).deriv

private theorem not_differentiableAt_cutoffXPhi_one : ¬ DifferentiableAt ℝ cutoffXPhi 1 := by
  intro hd
  have hleft : HasDerivWithinAt cutoffXPhi 1 (Set.Iic 1) 1 := by
    refine (hasDerivWithinAt_id (1 : ℝ) (Set.Iic 1)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
        self_mem_nhdsWithin] with y (hy1 : -1 < y) (hy2 : y ≤ 1)
      rw [cutoffXPhi_eq_max_min, min_eq_right hy2, max_eq_right hy1.le]; rfl
    · rw [cutoffXPhi_eq_max_min, min_self, max_eq_right (by norm_num)]; rfl
  have hright : HasDerivWithinAt cutoffXPhi 0 (Set.Ici 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr (fun y hy ↦ ?_) ?_
    · rw [cutoffXPhi_eq_max_min, min_eq_left hy, max_eq_right (by norm_num)]
    · rw [cutoffXPhi_eq_max_min, min_self, max_eq_right (by norm_num)]
  have h1 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 1 1 le_rfl)).symm.trans
    (hleft.derivWithin (uniqueDiffOn_Iic 1 1 le_rfl))
  have h0 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl)).symm.trans
    (hright.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl))
  linarith

/-- `cutoffXPhi` is not differentiable at `x = ±1` (`|x| = 1`). -/
theorem not_differentiableAt_cutoffXPhi_of_abs_eq_one {x : ℝ} (hx : |x| = 1) :
    ¬ DifferentiableAt ℝ cutoffXPhi x := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx with rfl | rfl
  · exact not_differentiableAt_cutoffXPhi_one
  · intro hd
    have hodd : cutoffXPhi = fun y : ℝ ↦ -cutoffXPhi (-y) := by
      ext y; rw [cutoffXPhi_def, cutoffXPhi_def, cutoffPhi_def, cutoffPhi_def, abs_neg]; ring
    exact not_differentiableAt_cutoffXPhi_one
      (hodd ▸ (hd.comp (1 : ℝ) differentiableAt_id.neg).neg)

/-- Everywhere formula `deriv cutoffXPhi x = if |x| < 1 then 1 else 0` on `ℝ`. -/
theorem deriv_cutoffXPhi_eq (x : ℝ) : deriv cutoffXPhi x = if |x| < 1 then 1 else 0 := by
  split_ifs with hx
  · exact deriv_cutoffXPhi_of_abs_lt_one hx
  · rcases eq_or_lt_of_le (not_lt.mp hx) with heq | hgt
    · exact deriv_zero_of_not_differentiableAt
        (not_differentiableAt_cutoffXPhi_of_abs_eq_one heq.symm)
    · exact deriv_cutoffXPhi_of_one_lt_abs hgt

/-- Nonnegativity `0 ≤ deriv cutoffXPhi x` everywhere on `ℝ`. -/
theorem deriv_cutoffXPhi_nonneg (x : ℝ) : 0 ≤ deriv cutoffXPhi x := by
  rw [deriv_cutoffXPhi_eq]; split_ifs <;> norm_num

/-- Upper bound `deriv cutoffXPhi x ≤ 1` everywhere on `ℝ`. -/
theorem deriv_cutoffXPhi_le_one (x : ℝ) : deriv cutoffXPhi x ≤ 1 := by
  rw [deriv_cutoffXPhi_eq]; split_ifs <;> norm_num

/-- Bundled bounded continuous function representative of `cutoffXPhi`. -/
def cutoffXPhiBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup cutoffXPhi continuous_cutoffXPhi 1 fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_cutoffXPhi_le_one x
theorem cutoffXPhiBCF_def : cutoffXPhiBCF =
    BoundedContinuousFunction.ofNormedAddCommGroup cutoffXPhi continuous_cutoffXPhi 1
      (fun x ↦ Real.norm_eq_abs _ ▸ abs_cutoffXPhi_le_one x) := (rfl)
@[simp, grind =] theorem cutoffXPhiBCF_apply (x : ℝ) : cutoffXPhiBCF x = cutoffXPhi x := (rfl)

/-- Bundled `L^∞(ℝ)` representative of `cutoffXPhi`. -/
def cutoffXPhiLpTop : Lp ℝ ⊤ (volume : Measure ℝ) :=
  BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ cutoffXPhiBCF
theorem cutoffXPhiLpTop_def : cutoffXPhiLpTop =
    BoundedContinuousFunction.toLpTop (volume : Measure ℝ) ℝ cutoffXPhiBCF := (rfl)

/-- Almost-everywhere evaluation of `cutoffXPhiLpTop`. -/
theorem cutoffXPhiLpTop_ae : (cutoffXPhiLpTop : ℝ → ℝ) =ᵐ[volume] cutoffXPhi :=
  BoundedContinuousFunction.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℝ) cutoffXPhiBCF

/-! ### 2. General multiplier expressions, pointwise identity, and Young inequality -/

/-- Kinetic multiplier coefficient `F₁(t, x) = 2 f(t) a(x) - f'(t) - 2 g(t) + h_x(t, x)`. -/
def multiplierF1 (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  2 * f t * a x - deriv f t - 2 * g t + deriv (fun y ↦ h t y) x
theorem multiplierF1_def (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    multiplierF1 a f g h =
      fun t x ↦ 2 * f t * a x - deriv f t - 2 * g t + deriv (fun y ↦ h t y) x := (rfl)
@[simp, grind =] theorem multiplierF1_apply (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    multiplierF1 a f g h t x =
      2 * f t * a x - deriv f t - 2 * g t + deriv (fun y ↦ h t y) x := (rfl)

/-- Gradient multiplier coefficient `F₂(t, x) = 2 g(t) - f'(t) + h_x(t, x)`. -/
def multiplierF2 (f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  2 * g t - deriv f t + deriv (fun y ↦ h t y) x
theorem multiplierF2_def (f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    multiplierF2 f g h = fun t x ↦ 2 * g t - deriv f t + deriv (fun y ↦ h t y) x := (rfl)
@[simp, grind =] theorem multiplierF2_apply (f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    multiplierF2 f g h t x = 2 * g t - deriv f t + deriv (fun y ↦ h t y) x := (rfl)

/-- Potential/displacement multiplier coefficient
`F₃(t, x) = g''(t) - g'(t) a(x) - V(x) f'(t) + 2 V(x) g(t) - V'(x) h(t, x) - V(x) h_x(t, x)`. -/
def multiplierF3 (V a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (deriv g) t - deriv g t * a x - V x * deriv f t + 2 * V x * g t -
    deriv V x * h t x - V x * deriv (fun y ↦ h t y) x
theorem multiplierF3_def (V a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    multiplierF3 V a f g h = fun t x ↦
      deriv (deriv g) t - deriv g t * a x - V x * deriv f t + 2 * V x * g t -
        deriv V x * h t x - V x * deriv (fun y ↦ h t y) x := (rfl)
@[simp, grind =] theorem multiplierF3_apply (V a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    multiplierF3 V a f g h t x =
      deriv (deriv g) t - deriv g t * a x - V x * deriv f t + 2 * V x * g t -
        deriv V x * h t x - V x * deriv (fun y ↦ h t y) x := (rfl)

/-- Cross-term multiplier coefficient `F₄(t, x) = h(t, x) a(x) - h_t(t, x)`. -/
def multiplierF4 (a : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  h t x * a x - deriv (fun s ↦ h s x) t
theorem multiplierF4_def (a : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    multiplierF4 a h = fun t x ↦ h t x * a x - deriv (fun s ↦ h s x) t := (rfl)
@[simp, grind =] theorem multiplierF4_apply (a : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t x : ℝ) :
    multiplierF4 a h t x = h t x * a x - deriv (fun s ↦ h s x) t := (rfl)

/-- Reduced kinetic coefficient `K₁(t, x) = F₁(t, x) - k |h(t, x)| a(x) - |h_t(t, x)|`. -/
def multiplierK1 (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (k t x : ℝ) : ℝ :=
  multiplierF1 a f g h t x - k * |h t x| * a x - |deriv (fun s ↦ h s x) t|
theorem multiplierK1_def (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    multiplierK1 a f g h = fun k t x ↦
      multiplierF1 a f g h t x - k * |h t x| * a x - |deriv (fun s ↦ h s x) t| := (rfl)
@[simp, grind =] theorem multiplierK1_apply (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (k t x : ℝ) :
    multiplierK1 a f g h k t x =
      multiplierF1 a f g h t x - k * |h t x| * a x - |deriv (fun s ↦ h s x) t| := (rfl)

/-- Reduced gradient coefficient `K₂(t, x) = F₂(t, x) - k⁻¹ |h(t, x)| a(x) - |h_t(t, x)|`. -/
def multiplierK2 (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (k t x : ℝ) : ℝ :=
  multiplierF2 f g h t x - k⁻¹ * |h t x| * a x - |deriv (fun s ↦ h s x) t|
theorem multiplierK2_def (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    multiplierK2 a f g h = fun k t x ↦
      multiplierF2 f g h t x - k⁻¹ * |h t x| * a x - |deriv (fun s ↦ h s x) t| := (rfl)
@[simp, grind =] theorem multiplierK2_apply (a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (k t x : ℝ) :
    multiplierK2 a f g h k t x =
      multiplierF2 f g h t x - k⁻¹ * |h t x| * a x - |deriv (fun s ↦ h s x) t| := (rfl)

/-- Modified multiplier energy functional `G(t)` along a Sobolev trajectory `u : ℝ≥0 → H¹(ℝ)`. -/
def multiplierG (V a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) : ℝ :=
  ∫ x : ℝ, (f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
      V x * (h1ValueL (u t) x) ^ 2) + 2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x +
    (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2 +
    2 * h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x)
theorem multiplierG_def (V a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) :
    multiplierG V a f g h u = fun (t : ℝ≥0) ↦ ∫ x : ℝ,
      (f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
          V x * (h1ValueL (u t) x) ^ 2) + 2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x +
        (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2 +
        2 * h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x) := (rfl)
@[simp, grind =] theorem multiplierG_apply (V a f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    multiplierG V a f g h u t = ∫ x : ℝ,
      (f (t : ℝ) * ((waveTimeDeriv u t x) ^ 2 + (h1DerivL (u t) x) ^ 2 +
          V x * (h1ValueL (u t) x) ^ 2) + 2 * g (t : ℝ) * h1ValueL (u t) x * waveTimeDeriv u t x +
        (g (t : ℝ) * a x - deriv g (t : ℝ)) * (h1ValueL (u t) x) ^ 2 +
        2 * h (t : ℝ) x * waveTimeDeriv u t x * h1DerivL (u t) x) := (rfl)

/-- Spatial divergence flux
`K(t, x) = -2 f(t) u_t u_x - 2 g(t) u u_x - h(t, x) (u_t² + u_x²) + V(x) h(t, x) u²`. -/
def multiplierK (V f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u ut ux : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -2 * f t * ut t x * ux t x - 2 * g t * u t x * ux t x -
    h t x * (ut t x) ^ 2 - h t x * (ux t x) ^ 2 + V x * h t x * (u t x) ^ 2
theorem multiplierK_def (V f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (u ut ux : ℝ → ℝ → ℝ) :
    multiplierK V f g h u ut ux = fun t x ↦
      -2 * f t * ut t x * ux t x - 2 * g t * u t x * ux t x -
        h t x * (ut t x) ^ 2 - h t x * (ux t x) ^ 2 + V x * h t x * (u t x) ^ 2 := (rfl)
@[simp, grind =] theorem multiplierK_apply (V f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (u ut ux : ℝ → ℝ → ℝ) (t x : ℝ) :
    multiplierK V f g h u ut ux t x =
      -2 * f t * ut t x * ux t x - 2 * g t * u t x * ux t x -
        h t x * (ut t x) ^ 2 - h t x * (ux t x) ^ 2 + V x * h t x * (u t x) ^ 2 := (rfl)

private lemma hasDerivAt_fst_slice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t x : ℝ) :
    HasDerivAt (fun s ↦ u (s, x)) (fderiv ℝ u (t, x) (1, 0)) t :=
  (hu.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_snd_slice {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t x : ℝ) :
    HasDerivAt (fun y ↦ u (t, y)) (fderiv ℝ u (t, x) (0, 1)) x :=
  (hu.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

private lemma hasDerivAt_fderiv_comp {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {z : ℝ} (hc : HasDerivAt c w z) (v : ℝ × ℝ) :
    HasDerivAt (fun r ↦ fderiv ℝ u (c r) v) (fderiv ℝ (fderiv ℝ u) (c z) w v) z :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt z
    (((hu.contDiffAt.fderiv_right (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt z hc)

/-- Pointwise multiplier divergence identity for any `C²(ℝ × ℝ)` solution `u` of
`u_{tt} - u_{xx} + V(x) u + a(x) u_t = 0` at `(t, x)`: combining the multipliers `f(t) u_t`,
`g(t) u`, and `h(t, x) u_x` expresses `0` as `(1/2) ∂_t 𝓖 + (1/2) F₁ u_t² + (1/2) F₂ u_x² +
(1/2) F₃ u² + F₄ u_x u_t + (1/2) ∂_x K`. -/
theorem pointwise_multiplier_identity {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {V a f g : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {t x : ℝ}
    (hV : DifferentiableAt ℝ V x) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (hdg : DifferentiableAt ℝ (deriv g) t)
    (hht : DifferentiableAt ℝ (fun s ↦ h s x) t) (hhx : DifferentiableAt ℝ (fun y ↦ h t y) x)
    (hpde : deriv (fun s ↦ deriv (fun τ ↦ u (τ, x)) s) t -
        deriv (fun y ↦ deriv (fun z ↦ u (t, z)) y) x +
        V x * u (t, x) + a x * deriv (fun s ↦ u (s, x)) t = 0) :
    let u0 : ℝ → ℝ → ℝ := fun s y ↦ u (s, y)
    let ut : ℝ → ℝ → ℝ := fun s y ↦ deriv (fun τ ↦ u (τ, y)) s
    let ux : ℝ → ℝ → ℝ := fun s y ↦ deriv (fun z ↦ u (s, z)) y
    (1 / 2 : ℝ) * deriv (fun s ↦
        f s * ((ut s x) ^ 2 + (ux s x) ^ 2 + V x * (u0 s x) ^ 2) +
          2 * g s * u0 s x * ut s x + (g s * a x - deriv g s) * (u0 s x) ^ 2 +
          2 * h s x * ut s x * ux s x) t +
      (1 / 2 : ℝ) * multiplierF1 a f g h t x * (ut t x) ^ 2 +
      (1 / 2 : ℝ) * multiplierF2 f g h t x * (ux t x) ^ 2 +
      (1 / 2 : ℝ) * multiplierF3 V a f g h t x * (u0 t x) ^ 2 +
      multiplierF4 a h t x * ux t x * ut t x +
      (1 / 2 : ℝ) * deriv (fun y ↦ multiplierK V f g h u0 ut ux t y) x = 0 := by
  intro u0 ut ux
  have hc_t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hc_x := (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  have hu_t := (hasDerivAt_fst_slice hu t x).congr_deriv (hasDerivAt_fst_slice hu t x).deriv.symm
  have hu_x := (hasDerivAt_snd_slice hu t x).congr_deriv (hasDerivAt_snd_slice hu t x).deriv.symm
  have hut_t : HasDerivAt (fun s ↦ ut s x) (deriv (fun s ↦ ut s x) t) t :=
    ((funext fun s ↦ (hasDerivAt_fst_slice hu s x).deriv) ▸
      hasDerivAt_fderiv_comp hu hc_t (1, 0)).differentiableAt.hasDerivAt
  have hux_x : HasDerivAt (fun y ↦ ux t y) (deriv (fun y ↦ ux t y) x) x :=
    ((funext fun y ↦ (hasDerivAt_snd_slice hu t y).deriv) ▸
      hasDerivAt_fderiv_comp hu hc_x (0, 1)).differentiableAt.hasDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ u) (t, x) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u) (t, x) (1, 0) (0, 1) :=
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
  have hux_t := (funext fun s ↦ (hasDerivAt_snd_slice hu s x).deriv) ▸
    hasDerivAt_fderiv_comp hu hc_t (0, 1)
  have hut_x := hsymm ▸ (funext fun y ↦ (hasDerivAt_fst_slice hu t y).deriv) ▸
    hasDerivAt_fderiv_comp hu hc_x (1, 0)
  have hdG : HasDerivAt (fun s ↦
      f s * ((ut s x) ^ 2 + (ux s x) ^ 2 + V x * (u0 s x) ^ 2) +
        2 * g s * u0 s x * ut s x + (g s * a x - deriv g s) * (u0 s x) ^ 2 +
        2 * h s x * ut s x * ux s x) _ t :=
    ((((hf.hasDerivAt.mul (((hut_t.mul hut_t).add (hux_t.mul hux_t)).add
      ((hu_t.mul hu_t).const_mul (V x)))).add (((hg.hasDerivAt.const_mul 2).mul hu_t).mul
      hut_t)).add (((hg.hasDerivAt.mul_const (a x)).sub hdg.hasDerivAt).mul
      (hu_t.mul hu_t))).add (((hht.hasDerivAt.const_mul 2).mul hut_t).mul
      hux_t)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
  have hdK : HasDerivAt (fun y ↦ multiplierK V f g h u0 ut ux t y) _ x :=
    ((((((hut_x.const_mul (-2 * f t)).mul hux_x).sub ((hu_x.const_mul (2 * g t)).mul hux_x)).sub
      (hhx.hasDerivAt.mul (hut_x.mul hut_x))).sub (hhx.hasDerivAt.mul (hux_x.mul hux_x))).add
      ((hV.hasDerivAt.mul hhx.hasDerivAt).mul (hu_x.mul hu_x))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, multiplierK_apply]; ring)
  rw [hdG.deriv, hdK.deriv, multiplierF1_apply, multiplierF2_apply, multiplierF3_apply,
    multiplierF4_apply]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  change _ = (0 : ℝ)
  linear_combination (f t * ut t x + g t * u0 t x + h t x * ux t x) * hpde

private lemma two_mul_abs_mul_le_sq_add_sq (a b : ℝ) : 2 * |a * b| ≤ b ^ 2 + a ^ 2 := by
  rw [abs_mul]
  have hexp : (|b| - |a|) ^ 2 = |b| ^ 2 - 2 * (|a| * |b|) + |a| ^ 2 := by ring
  rw [sq_abs, sq_abs] at hexp; linarith [sq_nonneg (|b| - |a|)]

/-- Pointwise weighted Young inequality bounding the cross-term `F₄(t, x) u_x u_t` from below for
any `k > 0` and `0 ≤ a x`. -/
theorem pointwise_young_multiplierF4 {a : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {k t x : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a x) (ux ut : ℝ) :
    -(k / 2 * |h t x| * a x * ut ^ 2 + 1 / (2 * k) * |h t x| * a x * ux ^ 2 +
        1 / 2 * |deriv (fun s ↦ h s x) t| * ut ^ 2 +
        1 / 2 * |deriv (fun s ↦ h s x) t| * ux ^ 2) ≤
      multiplierF4 a h t x * ux * ut := by
  have hy1 : 2 * k * |ux * ut| ≤ k ^ 2 * ut ^ 2 + ux ^ 2 := by
    have h1 := two_mul_abs_mul_le_sq_add_sq ux (k * ut)
    rw [show ux * (k * ut) = k * (ux * ut) by ring, abs_mul, abs_of_pos hk, mul_pow,
      ← mul_assoc] at h1; exact h1
  have hb1 : |h t x| * a x * |ux * ut| ≤
      k / 2 * |h t x| * a x * ut ^ 2 + 1 / (2 * k) * |h t x| * a x * ux ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hy1 (mul_nonneg (abs_nonneg (h t x)) ha)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * k)
    refine (by ring : 2 * k * (|h t x| * a x * |ux * ut|) =
        |h t x| * a x * (2 * k * |ux * ut|)).trans_le (hmul.trans_eq ?_)
    have hk0 : k ≠ 0 := hk.ne'; field_simp
  have hs1 : -(h t x * a x * ux * ut) ≤ |h t x| * a x * |ux * ut| :=
    (neg_le_abs _).trans_eq (by
      rw [show h t x * a x * ux * ut = h t x * a x * (ux * ut) by ring,
        abs_mul, abs_mul, abs_of_nonneg ha])
  have hb2 : |deriv (fun s ↦ h s x) t| * |ux * ut| ≤
      1 / 2 * |deriv (fun s ↦ h s x) t| * ut ^ 2 +
        1 / 2 * |deriv (fun s ↦ h s x) t| * ux ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (two_mul_abs_mul_le_sq_add_sq ux ut)
      (abs_nonneg (deriv (fun s ↦ h s x) t))]
  have hs2 : deriv (fun s ↦ h s x) t * ux * ut ≤ |deriv (fun s ↦ h s x) t| * |ux * ut| := by
    simpa only [mul_assoc, abs_mul] using le_abs_self (deriv (fun s ↦ h s x) t * (ux * ut))
  rw [multiplierF4_apply]; linarith

/-! ### 3. Unified polynomial `θ`-multipliers -/

/-- Time multiplier `f(t) = ε₁ (1 + t)^θ`. -/
def thetaF (ε₁ θ t : ℝ) : ℝ := ε₁ * (1 + t) ^ θ
theorem thetaF_def (ε₁ θ : ℝ) : thetaF ε₁ θ = fun t ↦ ε₁ * (1 + t) ^ θ := (rfl)
@[simp, grind =] theorem thetaF_apply (ε₁ θ t : ℝ) : thetaF ε₁ θ t = ε₁ * (1 + t) ^ θ := (rfl)

/-- Displacement multiplier `g(t) = ε₂ (1 + t)^{θ - 1}`. -/
def thetaG (ε₂ θ t : ℝ) : ℝ := ε₂ * (1 + t) ^ (θ - 1)
theorem thetaG_def (ε₂ θ : ℝ) : thetaG ε₂ θ = fun t ↦ ε₂ * (1 + t) ^ (θ - 1) := (rfl)
@[simp, grind =] theorem thetaG_apply (ε₂ θ t : ℝ) :
    thetaG ε₂ θ t = ε₂ * (1 + t) ^ (θ - 1) := (rfl)

/-- Space-time cutoff multiplier `h(t, x) = ε₃ (1 + t)^{θ - 1} x φ(x)`. -/
def thetaH (ε₃ θ t x : ℝ) : ℝ := ε₃ * (1 + t) ^ (θ - 1) * cutoffXPhi x
theorem thetaH_def (ε₃ θ : ℝ) :
    thetaH ε₃ θ = fun t x ↦ ε₃ * (1 + t) ^ (θ - 1) * cutoffXPhi x := (rfl)
@[simp, grind =] theorem thetaH_apply (ε₃ θ t x : ℝ) :
    thetaH ε₃ θ t x = ε₃ * (1 + t) ^ (θ - 1) * cutoffXPhi x := (rfl)

/-- Quadratic specialization `thetaF ε₁ 2 t = ε₁ * (1 + t) ^ 2`. -/
theorem thetaF_two_eq (ε₁ t : ℝ) : thetaF ε₁ 2 t = ε₁ * (1 + t) ^ 2 := by
  rw [thetaF_apply, Real.rpow_two]
/-- Linear specialization `thetaG ε₂ 2 t = ε₂ * (1 + t)`. -/
theorem thetaG_two_eq (ε₂ t : ℝ) : thetaG ε₂ 2 t = ε₂ * (1 + t) := by
  rw [thetaG_apply, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
/-- Linear-in-time specialization `thetaH ε₃ 2 t x = ε₃ * (1 + t) * cutoffXPhi x`. -/
theorem thetaH_two_eq (ε₃ t x : ℝ) : thetaH ε₃ 2 t x = ε₃ * (1 + t) * cutoffXPhi x := by
  rw [thetaH_apply, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

private theorem hasDerivAt_one_add_rpow (p : ℝ) {s : ℝ} (hs : -1 < s) :
    HasDerivAt (fun τ : ℝ ↦ (1 + τ) ^ p) (p * (1 + s) ^ (p - 1)) s :=
  (((hasDerivAt_id' s).const_add (1 : ℝ)).rpow_const (p := p) (Or.inl (by linarith))).congr_deriv
    (by ring)

/-- Derivative `HasDerivAt` of `thetaF ε₁ θ` at any `t ≥ 0`. -/
theorem hasDerivAt_thetaF (ε₁ θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (thetaF ε₁ θ) (ε₁ * θ * (1 + t) ^ (θ - 1)) t :=
  thetaF_def ε₁ θ ▸ ((hasDerivAt_one_add_rpow θ (by linarith)).const_mul ε₁).congr_deriv (by ring)
/-- Derivative formula `deriv (thetaF ε₁ θ) t = ε₁ * θ * (1 + t) ^ (θ - 1)` for `t ≥ 0`. -/
theorem deriv_thetaF (ε₁ θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (thetaF ε₁ θ) t = ε₁ * θ * (1 + t) ^ (θ - 1) := (hasDerivAt_thetaF ε₁ θ ht).deriv

private theorem hasDerivAt_thetaG_of_gt_neg_one (ε₂ θ : ℝ) {s : ℝ} (hs : -1 < s) :
    HasDerivAt (thetaG ε₂ θ) (ε₂ * (θ - 1) * (1 + s) ^ (θ - 2)) s :=
  thetaG_def ε₂ θ ▸ ((hasDerivAt_one_add_rpow (θ - 1) hs).const_mul ε₂).congr_deriv
    (by rw [show θ - 1 - 1 = θ - 2 by ring]; ring)

/-- Derivative `HasDerivAt` of `thetaG ε₂ θ` at any `t ≥ 0`. -/
theorem hasDerivAt_thetaG (ε₂ θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (thetaG ε₂ θ) (ε₂ * (θ - 1) * (1 + t) ^ (θ - 2)) t :=
  hasDerivAt_thetaG_of_gt_neg_one ε₂ θ (by linarith)
/-- Derivative formula `deriv (thetaG ε₂ θ) t = ε₂ * (θ - 1) * (1 + t) ^ (θ - 2)` for `t ≥ 0`. -/
theorem deriv_thetaG (ε₂ θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (thetaG ε₂ θ) t = ε₂ * (θ - 1) * (1 + t) ^ (θ - 2) := (hasDerivAt_thetaG ε₂ θ ht).deriv

/-- Second derivative `HasDerivAt` of `thetaG ε₂ θ` at any `t ≥ 0`. -/
theorem hasDerivAt_deriv_thetaG (ε₂ θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (deriv (thetaG ε₂ θ)) (ε₂ * (θ - 1) * (θ - 2) * (1 + t) ^ (θ - 3)) t := by
  have hev : deriv (thetaG ε₂ θ) =ᶠ[𝓝 t] fun s : ℝ ↦ ε₂ * (θ - 1) * (1 + s) ^ (θ - 2) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -1 < t)] with s (hs : -1 < s)
    exact (hasDerivAt_thetaG_of_gt_neg_one ε₂ θ hs).deriv
  refine (((hasDerivAt_one_add_rpow (θ - 2) (by linarith : -1 < t)).const_mul
    (ε₂ * (θ - 1))).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [show θ - 2 - 1 = θ - 3 by ring]; ring
/-- Second derivative formula `deriv (deriv (thetaG ε₂ θ)) t = ε₂ (θ - 1) (θ - 2) (1 + t)^{θ - 3}`
for `t ≥ 0`. -/
theorem deriv_deriv_thetaG (ε₂ θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (deriv (thetaG ε₂ θ)) t = ε₂ * (θ - 1) * (θ - 2) * (1 + t) ^ (θ - 3) :=
  (hasDerivAt_deriv_thetaG ε₂ θ ht).deriv

/-- Time derivative `HasDerivAt` of `s ↦ thetaH ε₃ θ s x` at any `t ≥ 0`. -/
theorem hasDerivAt_thetaH_time (ε₃ θ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ thetaH ε₃ θ s x)
      (ε₃ * (θ - 1) * (1 + t) ^ (θ - 2) * cutoffXPhi x) t :=
  (hasDerivAt_thetaG ε₃ θ ht).mul_const (cutoffXPhi x)
/-- Time derivative formula of `s ↦ thetaH ε₃ θ s x` for `t ≥ 0`. -/
theorem deriv_thetaH_time (ε₃ θ x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun s ↦ thetaH ε₃ θ s x) t = ε₃ * (θ - 1) * (1 + t) ^ (θ - 2) * cutoffXPhi x :=
  (hasDerivAt_thetaH_time ε₃ θ x ht).deriv
/-- Space derivative formula of `y ↦ thetaH ε₃ θ t y` valid at every `x ∈ ℝ`. -/
theorem deriv_thetaH_space (ε₃ θ t x : ℝ) :
    deriv (fun y ↦ thetaH ε₃ θ t y) x = ε₃ * (1 + t) ^ (θ - 1) * deriv cutoffXPhi x := by
  simpa only [thetaH_apply] using
    deriv_const_mul_field (x := x) (v := cutoffXPhi) (ε₃ * (1 + t) ^ (θ - 1))
/-- Spatial differentiability of `thetaH ε₃ θ t` at every `x ∈ ℝ` with `|x| ≠ 1`. -/
theorem differentiableAt_thetaH_space_of_abs_ne_one (ε₃ θ t : ℝ) {x : ℝ} (hx : |x| ≠ 1) :
    DifferentiableAt ℝ (thetaH ε₃ θ t) x :=
  thetaH_def ε₃ θ ▸ (differentiableAt_cutoffXPhi_of_abs_ne_one hx).const_mul _

private lemma abs_thetaH_le {ε₃ θ t : ℝ} (hε₃ : 0 < ε₃) (ht : 0 ≤ t) (x : ℝ) :
    |thetaH ε₃ θ t x| ≤ ε₃ * (1 + t) ^ (θ - 1) := by
  have ht1 : 0 < 1 + t := by linarith
  rw [thetaH_apply, abs_mul, abs_of_pos (mul_pos hε₃ (Real.rpow_pos_of_pos ht1 _))]
  exact mul_le_of_le_one_right (by positivity) (abs_cutoffXPhi_le_one x)

private lemma abs_deriv_thetaH_time_le {ε₃ θ t : ℝ} (hε₃ : 0 < ε₃) (ht : 0 ≤ t) (x : ℝ) :
    |deriv (fun s ↦ thetaH ε₃ θ s x) t| ≤ ε₃ * |θ - 1| * (1 + t) ^ (θ - 2) := by
  have ht1 : 0 < 1 + t := by linarith
  rw [deriv_thetaH_time ε₃ θ x ht, abs_mul, abs_mul, abs_mul, abs_of_pos hε₃,
    abs_of_pos (Real.rpow_pos_of_pos ht1 _)]
  exact mul_le_of_le_one_right (by positivity) (abs_cutoffXPhi_le_one x)

/-! ### 4. Counterexample to global `K₁ ≥ 0`, sharp parameter bounds, and lower energy bound -/

/-- Whenever `α ∈ (0, 1]`, for every damping `a` satisfying `IsEffectiveDamping a α a₁`, every
positive parameter tuple `ε₁, ε₂, ε₃, k > 0`, and every threshold `t₀ : ℝ`, there exist
`t > max 0 t₀` and `x > 1` at which `thetaH ε₃ 2 t` is smooth in `x` and `K₁(t, x) < 0`. -/
theorem exists_multiplierK1_lt_zero_of_alpha_pos {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (hα : α ∈ Set.Ioc 0 1)
    {ε₁ ε₂ ε₃ k : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hk : 0 < k) (t₀ : ℝ) :
    ∃ t > max 0 t₀, ∃ x > 1, DifferentiableAt ℝ (thetaH ε₃ 2 t) x ∧
      multiplierK1 a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) k t x < 0 := by
  obtain ⟨a₂, ha₂, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
  let t : ℝ := max 0 t₀ + 1
  have ht0 : max 0 t₀ < t := by linarith
  have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left 0 t₀) ht0
  let M : ℝ := 2 * ε₁ * (1 + t) ^ 2 * a₂
  let B : ℝ := 2 * (ε₁ + ε₂) * (1 + t) + ε₃
  have hM : 0 < M := by positivity
  have hB : 0 < B := by positivity
  let x : ℝ := max 2 ((M / B + 1) ^ α⁻¹)
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hxabs : |x| = x := abs_of_pos (by linarith)
  refine ⟨t, ht0, x, hx1, differentiableAt_thetaH_space_of_abs_ne_one ε₃ 2 t (by linarith), ?_⟩
  have hdiv_lt : M / (1 + x) ^ α < B := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _)
      (by linarith [le_max_right 2 ((M / B + 1) ^ α⁻¹)] : (M / B + 1) ^ α⁻¹ < 1 + x) hα.1
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.1.ne', Real.rpow_one] at hlt
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) α), ← div_lt_iff₀' hB]; linarith
  have ha_upper : a x ≤ a₂ / (1 + x) ^ α := by simpa only [hxabs] using (hbd x).2
  have ha_nn : 0 ≤ a x := ha.nonneg x
  rw [multiplierK1_apply, multiplierF1_apply, thetaF_two_eq, deriv_thetaF ε₁ 2 ht_pos.le,
    thetaG_two_eq, deriv_thetaH_space, deriv_cutoffXPhi_of_one_lt_abs (hxabs.symm ▸ hx1),
    deriv_thetaH_time ε₃ 2 x ht_pos.le, thetaH_two_eq,
    show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
    Real.rpow_one, Real.rpow_zero, mul_zero, add_zero]
  have hphi1 : |cutoffXPhi x| = 1 := abs_cutoffXPhi_of_one_le_abs (hxabs.symm ▸ hx1.le)
  rw [show |ε₃ * (1 + t) * cutoffXPhi x| = ε₃ * (1 + t) by
      rw [abs_mul, hphi1, mul_one, abs_of_pos (by positivity)],
    show |ε₃ * 1 * 1 * cutoffXPhi x| = ε₃ by
      rw [mul_one, mul_one, abs_mul, hphi1, mul_one, abs_of_pos hε₃]]
  have hprod : 2 * (ε₁ * (1 + t) ^ 2) * a x ≤ M / (1 + x) ^ α :=
    (mul_le_mul_of_nonneg_left ha_upper (by positivity)).trans_eq (by dsimp [M]; ring)
  have hnonneg_k : 0 ≤ k * (ε₃ * (1 + t)) * a x := by positivity
  linarith

/-- Concrete benchmark counterexample on `a(x) = 3 / (1 + |x|) ^ α` (`a₁ = 3 > 2`): for every
`α ∈ (0, 1]`, `a` satisfies `(A.1)` with `a₁ = 3`, yet no choice of positive parameters
`ε₁, ε₂, ε₃, k > 0` and threshold `t₀ : ℝ` makes `K₁(t, x) ≥ 0` on all of `ℝ` for `t > max 0 t₀`. -/
theorem counterexample_global_multiplierK1 {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    IsEffectiveDamping (fun x ↦ 3 / (1 + |x|) ^ α) α 3 ∧
      ¬ ∃ ε₁ > 0, ∃ ε₂ > 0, ∃ ε₃ > 0, ∃ k > 0, ∃ t₀ : ℝ,
        ∀ t > max 0 t₀, ∀ x : ℝ,
          0 ≤ multiplierK1 (fun y ↦ 3 / (1 + |y|) ^ α)
            (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) k t x := by
  have ha := isEffectiveDamping_invOneAddAbsPow hα.1.le hα.2 (by norm_num : (0 : ℝ) < 3)
  refine ⟨ha, fun ⟨ε₁, hε₁, ε₂, hε₂, ε₃, hε₃, k, hk, t₀, hglob⟩ ↦ ?_⟩
  obtain ⟨t, ht, x, _, _, hlt⟩ :=
    exists_multiplierK1_lt_zero_of_alpha_pos ha hα hε₁ hε₂ hε₃ hk t₀
  exact hlt.not_ge (hglob t ht x)

private lemma multiplierK1_theta_lower_bound {a : ℝ → ℝ} {α a₁ a₂ : ℝ}
    (ha : IsEffectiveDamping a α a₁) (ha₂ : ∀ y : ℝ, a y ≤ a₂ / (1 + |y|) ^ α)
    {ε₁ ε₂ ε₃ θ k t : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃) (hk : 0 < k) (ht : 0 ≤ t) (x : ℝ) :
    (1 + t) ^ θ / (1 + |x|) ^ α *
        (2 * ε₁ * a₁ - (θ * ε₁ + 2 * ε₂) * (1 + |x|) ^ α / (1 + t) -
          k * ε₃ * a₂ / (1 + t) - ε₃ * |θ - 1| * (1 + |x|) ^ α / (1 + t) ^ 2) ≤
      multiplierK1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k t x := by
  have ht1 : 0 < 1 + t := by linarith
  have hx1 : 0 < (1 + |x|) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hh_le := abs_thetaH_le (θ := θ) hε₃ ht x
  have hht_le := abs_deriv_thetaH_time_le (θ := θ) hε₃ ht x
  rw [multiplierK1_apply, multiplierF1_apply, thetaF_apply, deriv_thetaF ε₁ θ ht, thetaG_apply,
    deriv_thetaH_space]
  have hhx_nn : 0 ≤ ε₃ * (1 + t) ^ (θ - 1) * deriv cutoffXPhi x :=
    mul_nonneg (mul_nonneg hε₃.le (Real.rpow_nonneg ht1.le _)) (deriv_cutoffXPhi_nonneg x)
  have hka_le : k * |thetaH ε₃ θ t x| * a x ≤
      k * ε₃ * (1 + t) ^ (θ - 1) * (a₂ / (1 + |x|) ^ α) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le hk.le) (ha.nonneg x)).trans
      (mul_le_mul_of_nonneg_left (ha₂ x) (by positivity))).trans_eq (by ring)
  have hfa_ge := mul_le_mul_of_nonneg_left (ha.lower_bound x)
    (by positivity : 0 ≤ 2 * (ε₁ * (1 + t) ^ θ))
  have hrpow1 : (1 + t) ^ θ / (1 + t) = (1 + t) ^ (θ - 1) := (Real.rpow_sub_one ht1.ne' θ).symm
  have hrpow2 : (1 + t) ^ θ / (1 + t) ^ 2 = (1 + t) ^ (θ - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_sub ht1]
  have hident : (1 + t) ^ θ / (1 + |x|) ^ α *
        (2 * ε₁ * a₁ - (θ * ε₁ + 2 * ε₂) * (1 + |x|) ^ α / (1 + t) -
          k * ε₃ * a₂ / (1 + t) - ε₃ * |θ - 1| * (1 + |x|) ^ α / (1 + t) ^ 2) =
      2 * (ε₁ * (1 + t) ^ θ) * (a₁ / (1 + |x|) ^ α) - ε₁ * θ * ((1 + t) ^ θ / (1 + t)) -
        2 * (ε₂ * ((1 + t) ^ θ / (1 + t))) -
        k * ε₃ * ((1 + t) ^ θ / (1 + t)) * (a₂ / (1 + |x|) ^ α) -
        ε₃ * |θ - 1| * ((1 + t) ^ θ / (1 + t) ^ 2) := by
    have hx_ne := hx1.ne'; have ht_ne := ht1.ne'; field_simp; ring
  rw [hident, hrpow1, hrpow2]; linarith

private lemma multiplierK1_crit_nonneg {a : ℝ → ℝ} {a₁ a₂ ε₂ ε₃ θ k R δ₁ t x : ℝ}
    (ha : IsEffectiveDamping a 1 a₁) (ha₂ : ∀ y : ℝ, a y ≤ a₂ / (1 + |y|) ^ (1 : ℝ))
    (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hθ : 0 < θ) (hk : 0 < k) (hR : 0 ≤ R) (hδ₁ : 0 < δ₁)
    (hgap : 2 * a₁ - (θ + 2 * ε₂) = δ₁) (ht1 : 1 ≤ t)
    (htN : ((θ + 2 * ε₂) * R + k * ε₃ * a₂ + ε₃ * |θ - 1| * (1 + R)) / δ₁ ≤ 1 + t)
    (hx : |x| ≤ R + t) :
    0 ≤ multiplierK1 a (thetaF 1 θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k t x := by
  have ht_nn : 0 ≤ t := by linarith
  have ht1_pos : 0 < 1 + t := by linarith
  refine le_trans ?_ (multiplierK1_theta_lower_bound ha ha₂ one_pos hε₃ hk ht_nn x)
  refine mul_nonneg (div_nonneg (Real.rpow_nonneg ht1_pos.le _)
    (Real.rpow_nonneg (by positivity) _)) ?_
  rw [Real.rpow_one]
  have hq1 : (1 + |x|) / (1 + t) ≤ 1 + R / (1 + t) :=
    (div_le_div_of_nonneg_right (by linarith : 1 + |x| ≤ 1 + t + R) ht1_pos.le).trans_eq
      (by rw [add_div, div_self ht1_pos.ne'])
  have hq2 : (1 + |x|) / (1 + t) ^ 2 ≤ (1 + R) / (1 + t) :=
    (div_le_div_of_nonneg_right (by nlinarith : 1 + |x| ≤ (1 + R) * (1 + t))
      (sq_nonneg _)).trans_eq (by rw [sq, mul_div_mul_right _ _ ht1_pos.ne'])
  have hN_le : ((θ + 2 * ε₂) * R + k * ε₃ * a₂ + ε₃ * |θ - 1| * (1 + R)) / (1 + t) ≤ δ₁ := by
    rwa [div_le_iff₀ ht1_pos, ← div_le_iff₀' hδ₁]
  have hm1 := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ θ * (1 : ℝ) + 2 * ε₂)
  have hm2 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ ε₃ * |θ - 1|)
  have hrew : 2 * (1 : ℝ) * a₁ - (θ * 1 + 2 * ε₂) * (1 + |x|) / (1 + t) -
      k * ε₃ * a₂ / (1 + t) - ε₃ * |θ - 1| * (1 + |x|) / (1 + t) ^ 2 =
      2 * a₁ - ((θ * 1 + 2 * ε₂) * ((1 + |x|) / (1 + t)) +
        k * ε₃ * a₂ / (1 + t) + ε₃ * |θ - 1| * ((1 + |x|) / (1 + t) ^ 2)) := by ring
  have hN_eq : (θ + 2 * ε₂) +
      ((θ + 2 * ε₂) * R + k * ε₃ * a₂ + ε₃ * |θ - 1| * (1 + R)) / (1 + t) =
      (θ * 1 + 2 * ε₂) * (1 + R / (1 + t)) + k * ε₃ * a₂ / (1 + t) +
        ε₃ * |θ - 1| * ((1 + R) / (1 + t)) := by ring
  clear htN; rw [hrew]; linarith

private lemma multiplierK2_theta_nonneg {a : ℝ → ℝ} {α a₁ : ℝ}
    (ha : IsEffectiveDamping a α a₁) {ε₁ ε₂ ε₃ θ k δ₂ t : ℝ}
    (hε₃ : 0 < ε₃) (hk : 0 < k) (hδ₂ : 0 < δ₂)
    (hgap : δ₂ ≤ 2 * ε₂ - θ * ε₁ - ε₃ * (‖dampingBCF a ha‖ / k))
    (ht0 : 0 ≤ t) (ht : ε₃ * |θ - 1| / δ₂ ≤ 1 + t) (x : ℝ) :
    0 ≤ multiplierK2 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k t x := by
  have ht1 : 0 < 1 + t := by linarith
  have hh_le : k⁻¹ * |thetaH ε₃ θ t x| * a x ≤
      ε₃ * (‖dampingBCF a ha‖ / k) * (1 + t) ^ (θ - 1) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (abs_thetaH_le hε₃ ht0 x) (inv_nonneg.mpr hk.le))
      (apply_le_norm_dampingBCF ha x) (ha.nonneg x) (by positivity)).trans_eq (by ring)
  have hht_le : |deriv (fun s ↦ thetaH ε₃ θ s x) t| ≤
      ε₃ * |θ - 1| / (1 + t) * (1 + t) ^ (θ - 1) :=
    (abs_deriv_thetaH_time_le hε₃ ht0 x).trans_eq
      (by rw [show θ - 2 = (θ - 1) - 1 by ring, Real.rpow_sub_one ht1.ne']; ring)
  rw [multiplierK2_apply, multiplierF2_apply, deriv_thetaF ε₁ θ ht0, thetaG_apply,
    deriv_thetaH_space]
  have hhx_nn : 0 ≤ ε₃ * (1 + t) ^ (θ - 1) * deriv cutoffXPhi x :=
    mul_nonneg (mul_nonneg hε₃.le (Real.rpow_nonneg ht1.le _)) (deriv_cutoffXPhi_nonneg x)
  have hsub : ε₃ * |θ - 1| / (1 + t) ≤ δ₂ := by rwa [div_le_iff₀ ht1, ← div_le_iff₀' hδ₂]
  clear ht
  have hcoef : 0 ≤ (2 * ε₂ - θ * ε₁ - ε₃ * (‖dampingBCF a ha‖ / k) -
      ε₃ * |θ - 1| / (1 + t)) * (1 + t) ^ (θ - 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg ht1.le _)
  linarith

private lemma neg_multiplierF3_theta_le {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (a : ℝ → ℝ) {ε₁ ε₂ ε₃ θ t : ℝ} (hε₃ : 0 < ε₃) (hcoef : θ * ε₁ - 2 * ε₂ + ε₃ ≤ 0)
    (ht : 0 ≤ t) (x : ℝ) :
    -multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) t x ≤
      -deriv (deriv (thetaG ε₂ θ)) t + deriv (thetaG ε₂ θ) t * a x := by
  have ht1 : 0 < 1 + t := by linarith
  have hVx_np : deriv V x * thetaH ε₃ θ t x ≤ 0 := by
    rw [thetaH_apply, cutoffXPhi_def,
      show deriv V x * (ε₃ * (1 + t) ^ (θ - 1) * (x * cutoffPhi x)) =
        (ε₃ * (1 + t) ^ (θ - 1) * cutoffPhi x) * (x * deriv V x) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hε₃.le (Real.rpow_nonneg ht1.le _)) (cutoffPhi_nonneg x))
      (hV.mul_deriv_nonpos x)
  have hVhx_le : V x * deriv (fun y ↦ thetaH ε₃ θ t y) x ≤ V x * (ε₃ * (1 + t) ^ (θ - 1)) := by
    rw [deriv_thetaH_space]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg hε₃.le (Real.rpow_nonneg ht1.le _))
        (deriv_cutoffXPhi_le_one x)) (hV.nonneg x)
  have hVcomb : V x * deriv (thetaF ε₁ θ) t - 2 * V x * thetaG ε₂ θ t +
      deriv V x * thetaH ε₃ θ t x + V x * deriv (fun y ↦ thetaH ε₃ θ t y) x ≤ 0 := by
    rw [deriv_thetaF ε₁ θ ht, thetaG_apply]
    have hnp : V x * (1 + t) ^ (θ - 1) * (θ * ε₁ - 2 * ε₂ + ε₃) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hV.nonneg x) (Real.rpow_nonneg ht1.le _)) hcoef
    linarith [show V x * (ε₁ * θ * (1 + t) ^ (θ - 1)) - 2 * V x * (ε₂ * (1 + t) ^ (θ - 1)) +
      V x * (ε₃ * (1 + t) ^ (θ - 1)) = V x * (1 + t) ^ (θ - 1) * (θ * ε₁ - 2 * ε₂ + ε₃) by ring]
  rw [multiplierF3_apply]; linarith

private lemma neg_multiplierF3_two_le {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (a : ℝ → ℝ) {ε₁ ε₂ ε₃ t : ℝ} (hε₃ : 0 < ε₃) (hcoef : 2 * ε₁ - 2 * ε₂ + ε₃ ≤ 0)
    (ht : 0 ≤ t) (x : ℝ) :
    -multiplierF3 V a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) t x ≤ ε₂ * a x := by
  have hf3 := neg_multiplierF3_theta_le (θ := 2) hV a hε₃ hcoef ht x
  rw [deriv_thetaG ε₂ 2 ht, deriv_deriv_thetaG ε₂ 2 ht,
    show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero] at hf3
  linarith

/-- Sharp Section 2 parameter existence in the subcritical regime `0 ≤ α < 1`: there exist
`ε₁, ε₂, ε₃, k, C₃ > 0` and `t₀ ≥ 1` such that for all `t ≥ t₀`, `K₁(t, x) ≥ 0` on the light cone
`|x| ≤ R + t` (and on all of `ℝ` when `α = 0`), `K₂(t, x) ≥ 0` on `ℝ`, and `-F₃(t, x) ≤ C₃ a(x)` on
`ℝ`. -/
theorem exists_sec2_params_subcritical {V a : ℝ → ℝ} {α a₁ R : ℝ}
    (ha : IsEffectiveDamping a α a₁) (hα : α < 1) (hV : IsMonotonePotential V) (hR : 0 ≤ R) :
    ∃ ε₁ > 0, ∃ ε₂ > 0, ∃ ε₃ > 0, ∃ k > 0, ∃ C₃ > 0, ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      (∀ x : ℝ, |x| ≤ R + t →
        0 ≤ multiplierK1 a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) k t x) ∧
      (α = 0 → ∀ x : ℝ,
        0 ≤ multiplierK1 a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) k t x) ∧
      (∀ x : ℝ, 0 ≤ multiplierK2 a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) k t x) ∧
      (∀ x : ℝ, -multiplierF3 V a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) t x ≤ C₃ * a x) := by
  obtain ⟨a₂, ha₂_pos, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
  have ha₁_pos : 0 < a₁ := ha.a1_pos
  have hα_nn : 0 ≤ α := ha.alpha_nonneg
  have h1mα : 0 < 1 - α := by linarith
  let k : ℝ := ‖dampingBCF a ha‖ + 1
  have hnorm_pos : 0 < ‖dampingBCF a ha‖ := norm_dampingBCF_pos ha
  have hk_pos : 0 < k := by positivity
  let N₀ : ℝ := (17 / 2 : ℝ) * (1 + R) ^ α + k * (1 / 2) * a₂
  let t₀ : ℝ := max 1 ((N₀ / (2 * a₁)) ^ (1 - α)⁻¹)
  refine ⟨1, one_pos, 3, by norm_num, 1 / 2, by norm_num, k, hk_pos, 3, by norm_num,
    t₀, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_nn : 0 ≤ t := by linarith
  have ht1_pos : 0 < 1 + t := by linarith
  have hsmall : N₀ / (1 + t) ^ (1 - α) ≤ 2 * a₁ := by
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
      (by linarith [(le_max_right 1 ((N₀ / (2 * a₁)) ^ (1 - α)⁻¹)).trans ht] :
        (N₀ / (2 * a₁)) ^ (1 - α)⁻¹ ≤ 1 + t) h1mα.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1mα.ne', Real.rpow_one] at hrpow
    rwa [div_le_iff₀ (Real.rpow_pos_of_pos ht1_pos _), ← div_le_iff₀' (by positivity)]
  have hsplit_t : (1 + t) ^ (1 - α) * (1 + t) ^ α = 1 + t := by
    rw [← Real.rpow_add ht1_pos, show 1 - α + α = 1 by ring, Real.rpow_one]
  have hp : 0 < (1 + t) ^ (1 - α) := Real.rpow_pos_of_pos ht1_pos _
  have hdiv_rpow : (1 + t) ^ α / (1 + t) = 1 / (1 + t) ^ (1 - α) := by
    rw [div_eq_div_iff ht1_pos.ne' hp.ne', one_mul, mul_comm, hsplit_t]
  have hinv_le : 1 / (1 + t) ≤ 1 / (1 + t) ^ (1 - α) :=
    one_div_le_one_div_of_le hp
      ((le_mul_of_one_le_right hp.le (Real.one_le_rpow (by linarith) hα_nn)).trans_eq hsplit_t)
  have hk1 : ∀ x : ℝ, (1 + |x|) ^ α ≤ (1 + R) ^ α * (1 + t) ^ α →
      0 ≤ multiplierK1 a (thetaF 1 2) (thetaG 3 2) (thetaH (1 / 2) 2) k t x := fun x hxpow ↦ by
    refine le_trans ?_ (multiplierK1_theta_lower_bound (θ := 2) (ε₂ := 3) ha
      (fun y ↦ (hbd y).2) one_pos (by norm_num) hk_pos ht_nn x)
    refine mul_nonneg (div_nonneg (Real.rpow_nonneg ht1_pos.le _)
      (Real.rpow_nonneg (by positivity) _)) ?_
    have hq1 : (1 + |x|) ^ α / (1 + t) ≤ (1 + R) ^ α * (1 / (1 + t) ^ (1 - α)) :=
      (div_le_div_of_nonneg_right hxpow ht1_pos.le).trans_eq (by rw [mul_div_assoc, hdiv_rpow])
    have hq2 : (1 + |x|) ^ α / (1 + t) ^ 2 ≤ (1 + R) ^ α * (1 / (1 + t) ^ (1 - α)) :=
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) ht1_pos (by nlinarith)).trans
        hq1
    have hq3 : k * (1 / 2) * a₂ / (1 + t) ≤ k * (1 / 2) * a₂ * (1 / (1 + t) ^ (1 - α)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    rw [show |(2 : ℝ) - 1| = 1 by norm_num]
    have hN : N₀ / (1 + t) ^ (1 - α) =
        (17 / 2 : ℝ) * ((1 + R) ^ α * (1 / (1 + t) ^ (1 - α))) +
          k * (1 / 2) * a₂ * (1 / (1 + t) ^ (1 - α)) := by dsimp [N₀]; ring
    linarith [show 2 * (1 : ℝ) * a₁ - (2 * 1 + 2 * 3) * (1 + |x|) ^ α / (1 + t) -
      k * (1 / 2) * a₂ / (1 + t) - (1 / 2) * 1 * (1 + |x|) ^ α / (1 + t) ^ 2 =
      2 * a₁ - (8 * ((1 + |x|) ^ α / (1 + t)) + k * (1 / 2) * a₂ / (1 + t) +
        (1 / 2) * ((1 + |x|) ^ α / (1 + t) ^ 2)) by ring]
  exact ⟨fun x hx ↦ hk1 x ((Real.rpow_le_rpow (by positivity) (by nlinarith) hα_nn).trans_eq
      (Real.mul_rpow (by positivity) ht1_pos.le)),
    fun hα0 x ↦ hk1 x (by rw [hα0, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero, one_mul]),
    fun x ↦ multiplierK2_theta_nonneg (δ₂ := 7 / 2) ha (by norm_num) hk_pos (by norm_num)
      (by linarith [div_le_one_of_le₀ (by dsimp [k]; linarith : ‖dampingBCF a ha‖ ≤ k) hk_pos.le])
      ht_nn (by rw [show |(2 : ℝ) - 1| = 1 by norm_num]; linarith) x,
    neg_multiplierF3_two_le hV a (by norm_num) (by norm_num) ht_nn⟩

/-- Sharp Section 2 parameter existence in the critical regime `α = 1` with `a₁ > 2`: there exist
`ε₁, ε₂, ε₃, k, C₃ > 0` and `t₀ ≥ 1` such that for all `t ≥ t₀`, `K₁(t, x) ≥ 0` on the light cone
`|x| ≤ R + t`, `K₂(t, x) ≥ 0` on `ℝ`, and `-F₃(t, x) ≤ C₃ a(x)` on `ℝ`. -/
theorem exists_sec2_params_critical_gt_two {V a : ℝ → ℝ} {a₁ R : ℝ}
    (ha : IsEffectiveDamping a 1 a₁) (ha₁ : 2 < a₁) (hV : IsMonotonePotential V) (hR : 0 ≤ R) :
    ∃ ε₁ > 0, ∃ ε₂ > 0, ∃ ε₃ > 0, ∃ k > 0, ∃ C₃ > 0, ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      (∀ x : ℝ, |x| ≤ R + t →
        0 ≤ multiplierK1 a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) k t x) ∧
      (∀ x : ℝ, 0 ≤ multiplierK2 a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) k t x) ∧
      (∀ x : ℝ, -multiplierF3 V a (thetaF ε₁ 2) (thetaG ε₂ 2) (thetaH ε₃ 2) t x ≤ C₃ * a x) := by
  obtain ⟨a₂, ha₂_pos, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
  let lam : ℝ := a₁ - 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  let ε₂ : ℝ := 1 + lam / 2
  let ε₃ : ℝ := lam / 4
  let k : ℝ := ‖dampingBCF a ha‖ + 1
  have hk_pos : 0 < k := by linarith [norm_dampingBCF_pos ha]
  let N₁ : ℝ := (2 + 2 * ε₂) * R + k * ε₃ * a₂ + ε₃ * |(2 : ℝ) - 1| * (1 + R)
  have hgap2 : (3 : ℝ) * lam / 4 ≤ 2 * ε₂ - 2 * 1 - ε₃ * (‖dampingBCF a ha‖ / k) := by
    have he3 := mul_le_of_le_one_right (by positivity : 0 ≤ ε₃)
      (div_le_one_of_le₀ (by dsimp [k]; linarith : ‖dampingBCF a ha‖ ≤ k) hk_pos.le)
    dsimp [ε₂, ε₃] at he3 ⊢; linarith
  refine ⟨1, one_pos, ε₂, by positivity, ε₃, by positivity, k, hk_pos, ε₂, by positivity,
    max 1 (N₁ / lam), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_nn : 0 ≤ t := by linarith
  have ht_N : N₁ / lam ≤ 1 + t := by linarith [(le_max_right 1 (N₁ / lam)).trans ht]
  clear ht
  refine ⟨fun x hx ↦ multiplierK1_crit_nonneg (δ₁ := lam) ha (fun y ↦ (hbd y).2) (by positivity)
      (by positivity) two_pos hk_pos hR hlam (by dsimp [ε₂, lam]; ring) ht1 ht_N hx,
    fun x ↦ ?_, neg_multiplierF3_two_le hV a (by positivity) (by dsimp [ε₂, ε₃]; linarith) ht_nn⟩
  clear ht_N
  refine multiplierK2_theta_nonneg (δ₂ := 3 * lam / 4) ha (by positivity) hk_pos (by positivity)
    hgap2 ht_nn ?_ x
  rw [show |(2 : ℝ) - 1| = 1 by norm_num,
    show ε₃ * 1 / (3 * lam / 4) = 1 / 3 by dsimp [ε₃]; field_simp [hlam.ne']]
  linarith

/-- Sharp Section 3 parameter existence in the critical regime `α = 1` with `0 < a₁ ≤ 2` and
`0 < θ < a₁`: there exist `ε₁, ε₂, ε₃, k, C₃ > 0` and `t₀ ≥ 1` such that for all `t ≥ t₀`,
`K₁(t, x) ≥ 0` on `|x| ≤ R + t`, `K₂(t, x) ≥ 0` on `ℝ`, and `-F₃(t, x) ≤ C₃ a(x)` on
`|x| ≤ R + t`. -/
theorem exists_sec3_params_critical_le_two {V a : ℝ → ℝ} {a₁ θ R : ℝ}
    (ha : IsEffectiveDamping a 1 a₁) (ha₁_le : a₁ ≤ 2) (hθ_pos : 0 < θ) (hθ_lt : θ < a₁)
    (hV : IsMonotonePotential V) (hR : 0 ≤ R) :
    ∃ ε₁ > 0, ∃ ε₂ > 0, ∃ ε₃ > 0, ∃ k > 0, ∃ C₃ > 0, ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      (∀ x : ℝ, |x| ≤ R + t →
        0 ≤ multiplierK1 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k t x) ∧
      (∀ x : ℝ, 0 ≤ multiplierK2 a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) k t x) ∧
      (∀ x : ℝ, |x| ≤ R + t →
        -multiplierF3 V a (thetaF ε₁ θ) (thetaG ε₂ θ) (thetaH ε₃ θ) t x ≤ C₃ * a x) := by
  obtain ⟨a₂, ha₂_pos, hbd⟩ := (isEffectiveDamping_iff.mp ha).2.2.2.2
  have ha₁_pos : 0 < a₁ := ha.a1_pos
  let γ : ℝ := a₁ - θ
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let ε₂ : ℝ := a₁ / 2
  let ε₃ : ℝ := γ / 2
  let k : ℝ := ‖dampingBCF a ha‖ + 1
  have hk_pos : 0 < k := by linarith [norm_dampingBCF_pos ha]
  let C₃ : ℝ := ε₂ * (|(θ - 1) * (θ - 2)| * (1 + R) / a₁ + |θ - 1| + 1)
  let N₁ : ℝ := (θ + 2 * ε₂) * R + k * ε₃ * a₂ + ε₃ * |θ - 1| * (1 + R)
  have hgap2 : ε₃ ≤ 2 * ε₂ - θ * 1 - ε₃ * (‖dampingBCF a ha‖ / k) := by
    have he3 := mul_le_of_le_one_right (by positivity : 0 ≤ ε₃)
      (div_le_one_of_le₀ (by dsimp [k]; linarith : ‖dampingBCF a ha‖ ≤ k) hk_pos.le)
    dsimp [ε₂, ε₃, γ] at he3 ⊢; linarith
  refine ⟨1, one_pos, ε₂, by positivity, ε₃, by positivity, k, hk_pos, C₃, by positivity,
    max 1 (max (N₁ / γ) |θ - 1|), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_nn : 0 ≤ t := by linarith
  have ht1_pos : 0 < 1 + t := by linarith
  have ht_N : N₁ / γ ≤ 1 + t := by linarith [(le_max_left _ _).trans ((le_max_right 1 _).trans ht)]
  have ht_abs : |θ - 1| ≤ t := (le_max_right _ _).trans ((le_max_right 1 _).trans ht)
  clear ht
  refine ⟨fun x hx ↦ multiplierK1_crit_nonneg (δ₁ := γ) ha (fun y ↦ (hbd y).2) (by positivity)
      (by positivity) hθ_pos hk_pos hR hγ (by dsimp [ε₂, γ]; ring) ht1 ht_N hx,
    fun x ↦ multiplierK2_theta_nonneg (δ₂ := ε₃) ha (by positivity) hk_pos (by positivity)
      hgap2 ht_nn (by rw [mul_div_cancel_left₀ _ (by positivity : ε₃ ≠ 0)]; linarith) x,
    fun x hx ↦ ?_⟩
  clear ht_N ht_abs hgap2
  have hf3 := neg_multiplierF3_theta_le (ε₁ := 1) (ε₂ := ε₂) (ε₃ := ε₃) (θ := θ) hV a
    (by positivity) (by dsimp [ε₂, ε₃, γ]; linarith) ht_nn x
  rw [deriv_thetaG ε₂ θ ht_nn, deriv_deriv_thetaG ε₂ θ ht_nn] at hf3
  have hθ2 : θ ≤ 2 := hθ_lt.le.trans ha₁_le
  have hrpow_le1 : (1 + t) ^ (θ - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hrpow_le_inv : (1 + t) ^ (θ - 3) ≤ 1 / (1 + t) := by
    rw [show θ - 3 = (θ - 2) - 1 by ring, Real.rpow_sub_one ht1_pos.ne']
    exact div_le_div_of_nonneg_right hrpow_le1 ht1_pos.le
  have hlow_a : a₁ / (1 + |x|) ≤ a x := by simpa only [Real.rpow_one] using ha.lower_bound x
  have ha_nn : 0 ≤ a x := ha.nonneg x
  have hinv_a : 1 / (1 + t) ≤ (1 + R) / a₁ * a x := by
    rw [div_le_iff₀ ht1_pos, show (1 + R) / a₁ * a x * (1 + t) =
      a x * ((1 + R) * (1 + t)) / a₁ by ring, le_div_iff₀ ha₁_pos, one_mul]
    exact ((div_le_iff₀ (by positivity)).mp hlow_a).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) ha_nn)
  have hb_gtt : -(ε₂ * (θ - 1) * (θ - 2) * (1 + t) ^ (θ - 3)) ≤
      ε₂ * (|(θ - 1) * (θ - 2)| * (1 + R) / a₁) * a x := by
    have h1 : -(ε₂ * (θ - 1) * (θ - 2) * (1 + t) ^ (θ - 3)) ≤
        ε₂ * |(θ - 1) * (θ - 2)| * (1 + t) ^ (θ - 3) := by
      have hn := neg_le_abs (ε₂ * ((θ - 1) * (θ - 2)) * (1 + t) ^ (θ - 3))
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ε₂),
        abs_of_pos (Real.rpow_pos_of_pos ht1_pos _)] at hn; linarith
    exact (h1.trans (mul_le_mul_of_nonneg_left (hrpow_le_inv.trans hinv_a)
      (by positivity))).trans_eq (by ring)
  have hb_gt : ε₂ * (θ - 1) * (1 + t) ^ (θ - 2) * a x ≤ ε₂ * |θ - 1| * a x :=
    mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      (Real.rpow_nonneg ht1_pos.le _)).trans
      (mul_le_of_le_one_right (by positivity) hrpow_le1))) ha_nn
  have hC₃_expand : C₃ * a x = ε₂ * (|(θ - 1) * (θ - 2)| * (1 + R) / a₁) * a x +
      ε₂ * |θ - 1| * a x + ε₂ * a x := by dsimp [C₃]; ring
  clear hlow_a hinv_a; linarith [show 0 ≤ ε₂ * a x by positivity]

private lemma l2_norm_sq_eq_integral_sq (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
  simpa only [RCLike.inner_apply, conj_trivial, sq] using
    (real_inner_self_eq_norm_sq g).symm.trans (L2.inner_def (𝕜 := ℝ) g g)

/-- Bochner integrability of `x ↦ thetaH ε₃ θ t x * u_x(t, x) * u_t(t, x)` for any Sobolev
trajectory `u : ℝ≥0 → H¹(ℝ)` and `t : ℝ≥0`. -/
theorem integrable_thetaH_mul_h1DerivL_mul_waveTimeDeriv (ε₃ θ : ℝ)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) (t : ℝ≥0) :
    Integrable (fun x : ℝ ↦ thetaH ε₃ θ (t : ℝ) x * h1DerivL (u t) x * waveTimeDeriv u t x)
      (volume : Measure ℝ) := by
  have hprod := ((Lp.memLp (h1DerivL (u t))).integrable_mul (Lp.memLp (waveTimeDeriv u t))).norm
  have hcont : Continuous (thetaH ε₃ θ (t : ℝ)) := by
    rw [thetaH_def]; exact continuous_const.mul continuous_cutoffXPhi
  refine (hprod.const_mul |ε₃ * (1 + (t : ℝ)) ^ (θ - 1)|).mono'
    ((hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
      (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, thetaH_apply, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cutoffXPhi_le_one x)) (abs_nonneg _)

/-- Lower energy comparison: whenever `0 < ε₁`, `0 < ε₃`, and `2 * ε₃ ≤ ε₁ * (1 + t)`, the mixed
functional `thetaF ε₁ θ t * E(t) + ∫ thetaH ε₃ θ t x * u_x(t, x) * u_t(t, x) dx` is bounded below
by `(1 / 2) * thetaF ε₁ θ t * E(t)`. -/
theorem half_thetaF_energy_le {V : ℝ → ℝ} (hV : IsMonotonePotential V)
    (u : ℝ≥0 → W1p (volume : Measure ℝ) ⊤ 2) {ε₁ ε₃ θ : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃)
    {t : ℝ≥0} (ht : 2 * ε₃ ≤ ε₁ * (1 + (t : ℝ))) :
    (1 / 2 : ℝ) * thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V u t ≤
      thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V u t +
        ∫ x : ℝ, thetaH ε₃ θ (t : ℝ) x * h1DerivL (u t) x * waveTimeDeriv u t x := by
  have ht1 : 0 < 1 + (t : ℝ) := by positivity
  have hut2 := (Lp.memLp (waveTimeDeriv u t)).integrable_sq
  have hux2 := (Lp.memLp (h1DerivL (u t))).integrable_sq
  have hint := integrable_thetaH_mul_h1DerivL_mul_waveTimeDeriv ε₃ θ u t
  have hneg_le : -(∫ x : ℝ, thetaH ε₃ θ (t : ℝ) x * h1DerivL (u t) x * waveTimeDeriv u t x) ≤
      (1 / 2 : ℝ) * ε₃ * (1 + (t : ℝ)) ^ (θ - 1) *
        (‖waveTimeDeriv u t‖ ^ 2 + ‖h1DerivL (u t)‖ ^ 2) := by
    rw [← integral_neg, l2_norm_sq_eq_integral_sq (waveTimeDeriv u t),
      l2_norm_sq_eq_integral_sq (h1DerivL (u t)), ← integral_add hut2 hux2, ← integral_const_mul]
    refine integral_mono hint.neg ((hut2.add hux2).const_mul _) fun x ↦ ?_
    have hn := neg_le_abs (thetaH ε₃ θ (t : ℝ) x * (h1DerivL (u t) x * waveTimeDeriv u t x))
    rw [abs_mul, ← mul_assoc] at hn
    have habs := mul_le_mul_of_nonneg_right (abs_thetaH_le (θ := θ) hε₃ t.2 x)
      (abs_nonneg (h1DerivL (u t) x * waveTimeDeriv u t x))
    have hmul := mul_le_mul_of_nonneg_left
      (two_mul_abs_mul_le_sq_add_sq (h1DerivL (u t) x) (waveTimeDeriv u t x))
      (by positivity : 0 ≤ (1 / 2 : ℝ) * ε₃ * (1 + (t : ℝ)) ^ (θ - 1))
    have heq : ε₃ * (1 + (t : ℝ)) ^ (θ - 1) * |h1DerivL (u t) x * waveTimeDeriv u t x| =
        (1 / 2 : ℝ) * ε₃ * (1 + (t : ℝ)) ^ (θ - 1) *
          (2 * |h1DerivL (u t) x * waveTimeDeriv u t x|) := by ring
    exact (hn.trans habs).trans (heq.trans_le hmul)
  have hrpow : (1 + (t : ℝ)) ^ θ = (1 + (t : ℝ)) * (1 + (t : ℝ)) ^ (θ - 1) := by
    simpa only [sub_add_cancel, mul_comm (1 + (t : ℝ))] using Real.rpow_add_one ht1.ne' (θ - 1)
  have hcoef : (1 / 2 : ℝ) * ε₃ * (1 + (t : ℝ)) ^ (θ - 1) ≤
      (1 / 4 : ℝ) * thetaF ε₁ θ (t : ℝ) := by
    rw [thetaF_apply, hrpow]; nlinarith [Real.rpow_nonneg ht1.le (θ - 1)]
  have hpot_nn : 0 ≤ ∫ x : ℝ, V x * (h1ValueL (u t) x) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hV.nonneg x) (sq_nonneg _)
  have hf_pos : 0 < thetaF ε₁ θ (t : ℝ) := by
    rw [thetaF_apply]; exact mul_pos hε₁ (Real.rpow_pos_of_pos ht1 _)
  have henergy_ge : (1 / 4 : ℝ) * thetaF ε₁ θ (t : ℝ) *
      (‖waveTimeDeriv u t‖ ^ 2 + ‖h1DerivL (u t)‖ ^ 2) ≤
      (1 / 2 : ℝ) * thetaF ε₁ θ (t : ℝ) * dampedWaveEnergy V u t := by
    rw [dampedWaveEnergy_apply]; nlinarith
  linarith [mul_le_mul_of_nonneg_right hcoef
    (by positivity : 0 ≤ ‖waveTimeDeriv u t‖ ^ 2 + ‖h1DerivL (u t)‖ ^ 2)]

end Papers.arxiv_2305_12666

end
