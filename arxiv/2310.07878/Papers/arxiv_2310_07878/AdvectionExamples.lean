module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smita Sahu, "Coupled Scheme for Linear and
   Hamilton-Jacobi Equations: Theoretical and Numerical Aspects", arXiv:2310.07878 (v1),
   https://arxiv.org/abs/2310.07878. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07878.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Advection Test Profiles (Section 4, Examples 1–3)

Formalizes the constant-velocity and variable-velocity advection test profiles, junction smoothness
properties, regularity-indicator classifications, and stability checks of Section 4
(`main_v3.tex:852-1160`) from Smita Sahu, *"Coupled Scheme for Linear and Hamilton-Jacobi
Equations: Theoretical and Numerical Aspects"* (`arXiv:2310.07878v1`):

1. **Example 1**: smooth bump `v0Smooth` ($C^2(\mathbb{R})$, zero junction derivatives at
   $x = \pm 1$, $|v_0''| \le 56$), Courant number check `courantNumber_c_one_nine_tenths`, and step
   profile `v0Jump` ($\sigma \equiv 0$ everywhere, reducing `coupledWBarNext` to `ubAdvectStep`).
2. **Example 2**: three-bump profile `v0Mix` with non-differentiable corner at $x = -3$, jump
   discontinuity at $x = 2$, and coexisting regular ($\sigma = 1$) and singular ($\sigma = 0$)
   cells.
3. **Example 3**: variable velocity `velVar`, compactly supported $C^1$ profile `v0VarVel` with
   piecewise second derivative bounded by `128`, and `[0, 1]` interval preservation for both
   `slVarVelStep` and `ubHJStep` with `velVarCourant`.

## Main declarations

- `Papers.arxiv_2310_07878.v0Smooth`
- `Papers.arxiv_2310_07878.hasDerivAt_v0Smooth_eq`
- `Papers.arxiv_2310_07878.contDiff_two_v0Smooth`
- `Papers.arxiv_2310_07878.abs_iteratedDeriv_two_v0Smooth_le`
- `Papers.arxiv_2310_07878.v0Jump`
- `Papers.arxiv_2310_07878.regularityIndicator_sample_v0Jump_eq_zero`
- `Papers.arxiv_2310_07878.coupled_v0Jump_eq_ubAdvectStep`
- `Papers.arxiv_2310_07878.v0Mix`
- `Papers.arxiv_2310_07878.not_differentiableAt_v0Mix_neg_three`
- `Papers.arxiv_2310_07878.not_continuousAt_v0Mix_two`
- `Papers.arxiv_2310_07878.regularityIndicator_sample_v0Mix_coexistence`
- `Papers.arxiv_2310_07878.velVar`
- `Papers.arxiv_2310_07878.v0VarVel`
- `Papers.arxiv_2310_07878.contDiff_one_v0VarVel`
- `Papers.arxiv_2310_07878.iteratedDeriv_two_v0VarVel_bounds`
- `Papers.arxiv_2310_07878.slVarVelStep`
- `Papers.arxiv_2310_07878.ubHJStep_velVarCourant_mem_Icc`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Section 4, Example 1 (lines 852–996): `v0Smooth`, `deriv_v0Smooth_one`,
  `deriv_v0Smooth_neg_one`, `contDiff_two_v0Smooth`, `abs_iteratedDeriv_two_v0Smooth_le`,
  `courantNumber_c_one_nine_tenths`, `v0Jump`, `regularityIndicator_sample_v0Jump_eq_zero`,
  `coupled_v0Jump_eq_ubAdvectStep`.
- Section 4, Example 2 (lines 1001–1076): `v0Mix`, `v0Mix_mem_Icc`, `v0Mix_eq_zero_of_outside`,
  `not_differentiableAt_v0Mix_neg_three`, `not_continuousAt_v0Mix_two`,
  `regularityIndicator_sample_v0Mix_coexistence`.
- Section 4, Example 3 (lines 1081–1160): `velVar`, `v0VarVel`, `contDiff_one_v0VarVel`,
  `iteratedDeriv_two_v0VarVel_bounds`, `slVarVelStep`, `velVarCourant`,
  `ubHJStep_velVarCourant_mem_Icc`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Constant-Velocity Advection Profiles (`v0Smooth` and `v0Jump`) -/

section ConstantVelocityAdvection

private lemma hasDerivAt_zero_of_abs_le_sq {g : ℝ → ℝ} {x C : ℝ} (hgx : g x = 0)
    (hbnd : ∀ t : ℝ, |g (x + t)| ≤ C * |t| ^ 2) : HasDerivAt g 0 x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (squeeze_zero_norm (a := fun t : ℝ ↦ C * |t|) ?_ ?_).mono_left nhdsWithin_le_nhds
  · intro t
    rw [hgx, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases ht : t = 0
    · subst ht; simp
    · have hne : |t| ≠ 0 := abs_ne_zero.mpr ht
      calc |t|⁻¹ * |g (x + t)| ≤ |t|⁻¹ * (C * |t| ^ 2) :=
            mul_le_mul_of_nonneg_left (hbnd t) (inv_nonneg.mpr (abs_nonneg t))
        _ = C * |t| := by field_simp
  · have hc : Continuous (fun t : ℝ ↦ C * |t|) := continuous_const.mul continuous_abs
    simpa using hc.tendsto 0

private lemma abs_one_sub_sq_add_le {x t : ℝ} (hx : |x| = 1) (hxt : |x + t| ≤ 1) :
    |1 - (x + t) ^ 2| ≤ 2 * |t| ∧ |t| ≤ 2 := by
  have hx2 : x ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
  have hxb := abs_le.mp hx.le
  have hxtb := abs_le.mp hxt
  have h2 : |2 * x + t| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rw [show 1 - (x + t) ^ 2 = -t * (2 * x + t) by linear_combination -hx2, abs_mul, abs_neg]
  nlinarith [abs_nonneg t]

private lemma hasDerivAt_piecewise_abs_one {f f' p p' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y, f y = if |y| ≤ 1 then p y else 0)
    (hf' : ∀ y, f' y = if |y| ≤ 1 then p' y else 0)
    (hp : ∀ x, HasDerivAt p (p' x) x) (hp1 : ∀ x, |x| = 1 → p x = 0 ∧ p' x = 0)
    (hbnd : ∀ x t, |x| = 1 → |x + t| ≤ 1 → |p (x + t)| ≤ C * |t| ^ 2) (x : ℝ) :
    HasDerivAt f (f' x) x := by
  rcases lt_trichotomy |x| 1 with hlt | heq | hgt
  · have hnhds := (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hev : f =ᶠ[nhds x] p := Filter.eventually_of_mem hnhds fun y (hy : |y| < 1) ↦ by
      rw [hf y, ite_eq_left_iff.mpr fun hc ↦ absurd hy.le hc]
    rw [hf' x, ite_eq_left_iff.mpr fun hc ↦ absurd hlt.le hc]
    exact (hp x).congr_of_eventuallyEq hev
  · rw [hf' x, ite_eq_left_iff.mpr fun hc ↦ absurd heq.le hc, (hp1 x heq).2]
    refine hasDerivAt_zero_of_abs_le_sq (C := C)
      (by rw [hf x, ite_eq_left_iff.mpr fun hc ↦ absurd heq.le hc, (hp1 x heq).1]) fun t ↦ ?_
    rw [hf (x + t)]
    split_ifs with hxt
    · exact hbnd x t heq hxt
    · rw [abs_zero]; exact mul_nonneg hC (sq_nonneg _)
  · have hnhds := (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem hnhds fun y (hy : 1 < |y|) ↦ by
        rw [hf y, ite_eq_right_iff.mpr fun hc ↦ absurd hy (not_lt_of_ge hc)]
    rw [hf' x, ite_eq_right_iff.mpr fun hc ↦ absurd hgt (not_lt_of_ge hc)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- Compactly supported smooth bump initial condition $v_0(x) = (1 - x^2)^4$ for $|x| \le 1$ and
$0$ otherwise. -/
noncomputable def v0Smooth (x : ℝ) : ℝ := if |x| ≤ 1 then (1 - x ^ 2) ^ 4 else 0

lemma v0Smooth_def : v0Smooth = fun x : ℝ ↦ if |x| ≤ 1 then (1 - x ^ 2) ^ 4 else 0 := by rfl

@[simp, grind =] lemma v0Smooth_apply (x : ℝ) :
    v0Smooth x = if |x| ≤ 1 then (1 - x ^ 2) ^ 4 else 0 := by rfl

/-- `v0Smooth` is an even function on $\mathbb{R}$. -/
theorem v0Smooth_even (x : ℝ) : v0Smooth (-x) = v0Smooth x := by simp [v0Smooth_apply]

/-- `v0Smooth` takes values in `[0, 1]`. -/
theorem v0Smooth_mem_Icc (x : ℝ) : v0Smooth x ∈ Set.Icc 0 1 := by
  rw [v0Smooth_apply]
  split_ifs with h
  · have hx := abs_le.mp h
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact ⟨pow_nonneg h1 4, pow_le_one₀ h1 (by nlinarith [sq_nonneg x])⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `v0Smooth` attains peak value `1` at `0`. -/
theorem v0Smooth_zero : v0Smooth 0 = 1 := by norm_num [v0Smooth_apply]

/-- `v0Smooth` vanishes at the right support endpoint `1`. -/
theorem v0Smooth_one : v0Smooth 1 = 0 := by norm_num [v0Smooth_apply]

/-- `v0Smooth` vanishes at the left support endpoint `-1`. -/
theorem v0Smooth_neg_one : v0Smooth (-1) = 0 := by norm_num [v0Smooth_apply]

/-- `v0Smooth` vanishes identically outside `[-1, 1]`. -/
theorem v0Smooth_eq_zero_of_abs_gt_one {x : ℝ} (hx : 1 < |x|) : v0Smooth x = 0 := by
  rw [v0Smooth_apply, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_ge h)]

/-- `v0Smooth` vanishes whenever `1 ≤ |x|` (including the support endpoints `x = ±1`). -/
theorem v0Smooth_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : v0Smooth x = 0 := by
  rcases eq_or_lt_of_le hx with heq | hgt
  · rw [v0Smooth_apply, ite_eq_left_iff.mpr fun hc ↦ absurd heq.symm.le hc, ← sq_abs, ← heq]; ring
  · exact v0Smooth_eq_zero_of_abs_gt_one hgt

private noncomputable def v0SmoothDeriv1 (x : ℝ) : ℝ :=
  if |x| ≤ 1 then -8 * x * (1 - x ^ 2) ^ 3 else 0

private noncomputable def v0SmoothDeriv2 (x : ℝ) : ℝ :=
  if |x| ≤ 1 then -8 * (1 - x ^ 2) ^ 3 + 48 * x ^ 2 * (1 - x ^ 2) ^ 2 else 0

/-- Explicit first derivative of `v0Smooth` on all of $\mathbb{R}$, including the junction points
$x = \pm 1$. -/
theorem hasDerivAt_v0Smooth_eq (x : ℝ) :
    HasDerivAt v0Smooth (if |x| ≤ 1 then -8 * x * (1 - x ^ 2) ^ 3 else 0) x := by
  refine hasDerivAt_piecewise_abs_one (p := fun y ↦ (1 - y ^ 2) ^ 4)
    (p' := fun y ↦ -8 * y * (1 - y ^ 2) ^ 3) (C := 64) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y ↦ (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).pow 4).congr_deriv
      (by norm_num; ring))
    (fun y hy ↦ by
      have hy2 : y ^ 2 = 1 := by rw [← sq_abs, hy, one_pow]
      rw [hy2]; norm_num)
    (fun y t hy hyt ↦ ?_) x
  obtain ⟨hsub, ht⟩ := abs_one_sub_sq_add_le hy hyt
  have hp4 : |1 - (y + t) ^ 2| ^ 4 ≤ (2 * |t|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hsub 4
  have ht2 : |t| ^ 2 ≤ 4 := by nlinarith [abs_nonneg t]
  rw [abs_pow]
  calc |1 - (y + t) ^ 2| ^ 4 ≤ 16 * |t| ^ 2 * |t| ^ 2 := by linear_combination hp4
    _ ≤ 64 * |t| ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg |t|)

/-- Pointwise formula for `deriv v0Smooth` on $\mathbb{R}$. -/
theorem deriv_v0Smooth_eq (x : ℝ) :
    deriv v0Smooth x = if |x| ≤ 1 then -8 * x * (1 - x ^ 2) ^ 3 else 0 :=
  (hasDerivAt_v0Smooth_eq x).deriv

/-- The derivative of `v0Smooth` vanishes at the right junction point $x = 1$. -/
theorem deriv_v0Smooth_one : deriv v0Smooth 1 = 0 := by
  rw [deriv_v0Smooth_eq]; norm_num

/-- The derivative of `v0Smooth` vanishes at the left junction point $x = -1$. -/
theorem deriv_v0Smooth_neg_one : deriv v0Smooth (-1) = 0 := by
  rw [deriv_v0Smooth_eq]; norm_num

private lemma hasDerivAt_v0SmoothDeriv1 (x : ℝ) :
    HasDerivAt v0SmoothDeriv1 (v0SmoothDeriv2 x) x := by
  refine hasDerivAt_piecewise_abs_one (p := fun y ↦ -8 * y * (1 - y ^ 2) ^ 3)
    (p' := fun y ↦ -8 * (1 - y ^ 2) ^ 3 + 48 * y ^ 2 * (1 - y ^ 2) ^ 2)
    (C := 128) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y ↦ (((hasDerivAt_id y).const_mul (-8 : ℝ)).mul
      (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).pow 3)).congr_deriv
      (by norm_num; ring))
    (fun y hy ↦ by
      have hy2 : y ^ 2 = 1 := by rw [← sq_abs, hy, one_pow]
      rw [hy2]; norm_num)
    (fun y t hy hyt ↦ ?_) x
  obtain ⟨hsub, ht⟩ := abs_one_sub_sq_add_le hy hyt
  have hp3 : |1 - (y + t) ^ 2| ^ 3 ≤ (2 * |t|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hsub 3
  rw [show -8 * (y + t) * (1 - (y + t) ^ 2) ^ 3 = -(8 * (y + t) * (1 - (y + t) ^ 2) ^ 3) by ring,
    abs_neg, abs_mul, abs_mul, abs_pow, show |(8 : ℝ)| = 8 by norm_num]
  have h1 : 8 * |y + t| * |1 - (y + t) ^ 2| ^ 3 ≤ 8 * 1 * (2 * |t|) ^ 3 :=
    mul_le_mul (by linarith) hp3 (pow_nonneg (abs_nonneg _) 3) (by norm_num)
  calc 8 * |y + t| * |1 - (y + t) ^ 2| ^ 3 ≤ (64 * |t|) * |t| ^ 2 := by linear_combination h1
    _ ≤ 128 * |t| ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg |t|)

private lemma continuous_v0SmoothDeriv2 : Continuous v0SmoothDeriv2 := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const
    fun x hx ↦ ?_
  have hx2 : x ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
  rw [hx2]; ring

/-- `v0Smooth` belongs to $C^2(\mathbb{R})$. -/
theorem contDiff_two_v0Smooth : ContDiff ℝ 2 v0Smooth := by
  have hd0 : Differentiable ℝ v0Smooth := fun x ↦ (hasDerivAt_v0Smooth_eq x).differentiableAt
  have hderiv1 : deriv v0Smooth = v0SmoothDeriv1 := funext deriv_v0Smooth_eq
  have hd1 : Differentiable ℝ v0SmoothDeriv1 :=
    fun x ↦ (hasDerivAt_v0SmoothDeriv1 x).differentiableAt
  have hderiv2 : deriv v0SmoothDeriv1 = v0SmoothDeriv2 :=
    funext fun x ↦ (hasDerivAt_v0SmoothDeriv1 x).deriv
  have hc1 : ContDiff ℝ 1 v0SmoothDeriv1 :=
    contDiff_one_iff_deriv.mpr ⟨hd1, hderiv2 ▸ continuous_v0SmoothDeriv2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd0, by simp, hderiv1 ▸ hc1⟩

/-- Uniform second-derivative bound $|v_0''(y)| \le 56$ for `v0Smooth` on all of $\mathbb{R}$. -/
theorem abs_iteratedDeriv_two_v0Smooth_le (y : ℝ) : |iteratedDeriv 2 v0Smooth y| ≤ 56 := by
  have hderiv1 : deriv v0Smooth = v0SmoothDeriv1 := funext deriv_v0Smooth_eq
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1, (hasDerivAt_v0SmoothDeriv1 y).deriv,
    v0SmoothDeriv2]
  split_ifs with hy
  · have hyb := abs_le.mp hy
    set s : ℝ := 1 - y ^ 2
    have hs0 : 0 ≤ s := by dsimp [s]; nlinarith [hyb.1, hyb.2]
    have hs1 : s ≤ 1 := by dsimp [s]; nlinarith [sq_nonneg y]
    rw [show -8 * s ^ 3 + 48 * y ^ 2 * s ^ 2 = s ^ 2 * (48 - 56 * s) by dsimp [s]; ring, abs_le]
    have hsq1 : s ^ 2 ≤ 1 := by nlinarith
    constructor <;> nlinarith [sq_nonneg s]
  · norm_num

/-- Courant number identity and CFL bound for unit velocity `c = 1` and `dt = (9 / 10) * dx`
(`0 < dx`). -/
theorem courantNumber_c_one_nine_tenths {dx : ℝ} (hdx : 0 < dx) :
    courantNumber 1 ((9 / 10) * dx) dx = 9 / 10 ∧
      |courantNumber 1 ((9 / 10) * dx) dx| ≤ 1 := by
  have hc : courantNumber 1 ((9 / 10) * dx) dx = 9 / 10 := by
    rw [courantNumber_apply, one_mul, mul_div_cancel_right₀ _ hdx.ne']
  exact ⟨hc, by rw [hc]; norm_num⟩

/-- Compactly supported step initial condition $v_0(x) = 1$ for $|x| \le 1$ and $0$ otherwise. -/
noncomputable def v0Jump (x : ℝ) : ℝ := if |x| ≤ 1 then 1 else 0

lemma v0Jump_def : v0Jump = fun x : ℝ ↦ if |x| ≤ 1 then 1 else 0 := by rfl

@[simp, grind =] lemma v0Jump_apply (x : ℝ) : v0Jump x = if |x| ≤ 1 then 1 else 0 := by rfl

/-- `v0Jump` takes values in `[0, 1]`. -/
theorem v0Jump_mem_Icc (x : ℝ) : v0Jump x ∈ Set.Icc 0 1 := by
  rw [v0Jump_apply]; split_ifs <;> simp

/-- `v0Jump` vanishes outside `[-1, 1]`. -/
theorem v0Jump_eq_zero_of_abs_gt_one {x : ℝ} (hx : 1 < |x|) : v0Jump x = 0 := by
  rw [v0Jump_apply, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_ge h)]

/-- Any `{0, 1}`-valued grid profile has `regularityIndicator δ dx u j = 0` everywhere. -/
theorem regularityIndicator_eq_zero_of_zero_or_one (δ dx : ℝ) {u : ℤ → ℝ}
    (hu : ∀ k : ℤ, u k = 0 ∨ u k = 1) (j : ℤ) : regularityIndicator δ dx u j = 0 := by
  rw [regularityIndicator_eq_zero_iff, isRegularCell_iff]
  rintro ⟨_, hpos, _⟩
  rw [backwardDiff_def, backwardDiff_def, smul_eq_mul, smul_eq_mul,
    show j - 1 - 1 = j - 2 by omega] at hpos
  have hprod : (u (j - 1) - u (j - 2)) * (u j - u (j - 1)) ≤ 0 := by
    rcases hu (j - 2) with h2 | h2 <;> rcases hu (j - 1) with h1 | h1 <;>
      rcases hu j with h0 | h0 <;> norm_num [h2, h1, h0]
  have hle : (dx⁻¹ * (u (j - 1) - u (j - 2))) * (dx⁻¹ * (u j - u (j - 1))) ≤ 0 := by
    rw [show (dx⁻¹ * (u (j - 1) - u (j - 2))) * (dx⁻¹ * (u j - u (j - 1))) =
      (dx⁻¹) ^ 2 * ((u (j - 1) - u (j - 2)) * (u j - u (j - 1))) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hprod
  linarith

/-- On `sampleUniformGrid dx v0Jump`, `regularityIndicator δ dx` vanishes at every cell
`j : ℤ`. -/
theorem regularityIndicator_sample_v0Jump_eq_zero (δ dx : ℝ) (j : ℤ) :
    regularityIndicator δ dx (sampleUniformGrid dx v0Jump) j = 0 := by
  refine regularityIndicator_eq_zero_of_zero_or_one δ dx (fun k ↦ ?_) j
  rw [sampleUniformGrid_apply, v0Jump_apply]; split_ifs <;> simp

/-- Because `sampleUniformGrid dx v0Jump` has `σ ≡ 0`, the first coupled step from `v0Jump`
reduces on every dual cell to the pure Ultra-Bee step `ubAdvectStep`. -/
theorem coupled_v0Jump_eq_ubAdvectStep (δ dx dt c : ℝ) (wBar0 : ℤ → ℝ) (j : ℤ) :
    (coupledIter δ dx dt c (sampleUniformGrid dx v0Jump) wBar0 1).2.1 j =
      ubAdvectStep (courantNumber c dt dx) wBar0 j := by
  rw [coupledIter_succ, coupledIter_zero]
  dsimp only
  have h0 := regularityIndicator_sample_v0Jump_eq_zero δ dx
  have hin : coupledUBInput (sampleUniformGrid dx v0Jump) wBar0
      (regularityIndicator δ dx (sampleUniformGrid dx v0Jump)) = wBar0 := by
    ext k; exact coupledUBInput_eq_self (by rw [h0 k]; norm_num)
  rw [coupledWBarNext_apply, h0 j, hin]
  simp

end ConstantVelocityAdvection

/-! ### 2. Mixed-Regularity Three-Bump Profile (`v0Mix`) -/

section MixedRegularityAdvection

private lemma not_differentiableAt_of_left_right_deriv {f fL fR : ℝ → ℝ} {x r dL dR : ℝ}
    (hr : 0 < r) (hne : dL ≠ dR)
    (hL_eq : ∀ y ∈ Set.Ioc (x - r) x, f y = fL y) (hL_deriv : HasDerivAt fL dL x)
    (hR_eq : ∀ y ∈ Set.Ico x (x + r), f y = fR y) (hR_deriv : HasDerivAt fR dR x) :
    ¬ DifferentiableAt ℝ f x := by
  intro hd
  have h := hd.hasDerivAt
  have hevL : f =ᶠ[nhdsWithin x (Set.Iio x)] fL :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) fun y hy ↦ hL_eq y ⟨hy.1, hy.2.le⟩
  have hevR : f =ᶠ[nhdsWithin x (Set.Ioi x)] fR :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith)) fun y hy ↦ hR_eq y ⟨hy.1.le, hy.2⟩
  have hwL := hL_deriv.hasDerivWithinAt.congr_of_eventuallyEq hevL (hL_eq x ⟨by linarith, le_rfl⟩)
  have hwR := hR_deriv.hasDerivWithinAt.congr_of_eventuallyEq hevR (hR_eq x ⟨le_rfl, by linarith⟩)
  have eqL : dL = deriv f x := by
    simpa using congr_arg (fun L ↦ L 1) ((uniqueDiffWithinAt_Iio x).eq hwL h.hasDerivWithinAt)
  have eqR : dR = deriv f x := by
    simpa using congr_arg (fun L ↦ L 1) ((uniqueDiffWithinAt_Ioi x).eq hwR h.hasDerivWithinAt)
  exact hne (eqL.trans eqR.symm)

/-- Three-bump mixed-regularity initial datum combining a hat wave on `(-4, -2)`, a smooth quartic
bump on `(-1, 1)`, and a unit step on `(2, 3)`. -/
noncomputable def v0Mix (x : ℝ) : ℝ :=
  if -4 < x ∧ x < -2 then 1 - |x + 3|
  else if -1 < x ∧ x < 1 then (1 - x ^ 2) ^ 4
  else if 2 < x ∧ x < 3 then 1 else 0

lemma v0Mix_def : v0Mix = fun x : ℝ ↦
    if -4 < x ∧ x < -2 then 1 - |x + 3| else if -1 < x ∧ x < 1 then (1 - x ^ 2) ^ 4
    else if 2 < x ∧ x < 3 then 1 else 0 := by rfl

@[simp, grind =] lemma v0Mix_apply (x : ℝ) : v0Mix x =
    if -4 < x ∧ x < -2 then 1 - |x + 3| else if -1 < x ∧ x < 1 then (1 - x ^ 2) ^ 4
    else if 2 < x ∧ x < 3 then 1 else 0 := by rfl

/-- `v0Mix` takes values in `[0, 1]`. -/
theorem v0Mix_mem_Icc (x : ℝ) : v0Mix x ∈ Set.Icc 0 1 := by
  rw [v0Mix_apply]
  split_ifs with h1 h2 h3
  · have habs : |x + 3| ≤ 1 := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    exact ⟨by linarith, by linarith [abs_nonneg (x + 3)]⟩
  · have h1' : 0 ≤ 1 - x ^ 2 := by nlinarith [h2.1, h2.2]
    exact ⟨pow_nonneg h1' 4, pow_le_one₀ h1' (by nlinarith [sq_nonneg x])⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `v0Mix` vanishes outside `(-4, 3)` (hence compactly supported inside `(-9 / 2, 9 / 2)`). -/
theorem v0Mix_eq_zero_of_outside {x : ℝ} (hx : x ≤ -4 ∨ 3 ≤ x) : v0Mix x = 0 := by
  rw [v0Mix_apply]
  rcases hx with h | h <;>
    simp [show ¬ (-4 < x ∧ x < -2) by intro hc; linarith,
      show ¬ (-1 < x ∧ x < 1) by intro hc; linarith,
      show ¬ (2 < x ∧ x < 3) by intro hc; linarith]

/-- `v0Mix` attains peak value `1` at `-3`, `0`, and `5 / 2`. -/
theorem v0Mix_peaks : v0Mix (-3) = 1 ∧ v0Mix 0 = 1 ∧ v0Mix (5 / 2) = 1 := by
  norm_num [v0Mix_apply]

/-- `v0Mix` has a non-differentiable corner at the hat peak $x = -3$. -/
theorem not_differentiableAt_v0Mix_neg_three : ¬ DifferentiableAt ℝ v0Mix (-3) := by
  refine not_differentiableAt_of_left_right_deriv (fL := fun y ↦ y + 4) (fR := fun y ↦ -y - 2)
    (r := 1 / 2) (dL := 1) (dR := -1) (by norm_num) (by norm_num) ?_
    ((hasDerivAt_id (-3 : ℝ)).add_const 4) ?_ ((hasDerivAt_id (-3 : ℝ)).neg.sub_const 2)
  · intro y hy
    have hcond : -4 < y ∧ y < -2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [v0Mix_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc,
      abs_of_nonpos (by linarith [hy.2])]; ring
  · intro y hy
    have hcond : -4 < y ∧ y < -2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [v0Mix_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc,
      abs_of_nonneg (by linarith [hy.1])]; ring

/-- `v0Mix` has a jump discontinuity at $x = 2$. -/
theorem not_continuousAt_v0Mix_two : ¬ ContinuousAt v0Mix 2 := by
  intro hc
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have ha0 : Filter.Tendsto a Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
  have h2a : Filter.Tendsto (fun n : ℕ ↦ 2 + a n) Filter.atTop (nhds 2) := by
    simpa using tendsto_const_nhds.add ha0
  have hev : (fun n : ℕ ↦ v0Mix (2 + a n)) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    have hpos : 0 < a n := by dsimp [a]; positivity
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle : a n ≤ 2⁻¹ := by
      dsimp [a]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)
    simp [v0Mix_apply, show ¬ (-4 < 2 + a n ∧ 2 + a n < -2) by intro h; linarith,
      show ¬ (-1 < 2 + a n ∧ 2 + a n < 1) by intro h; linarith,
      show 2 < 2 + a n ∧ 2 + a n < 3 from ⟨by linarith, by linarith⟩]
  have ht := hc.tendsto.comp h2a
  rw [show v0Mix 2 = 0 by norm_num [v0Mix_apply]] at ht
  change Filter.Tendsto (fun n : ℕ ↦ v0Mix (2 + a n)) Filter.atTop (nhds 0) at ht
  rw [hev] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- On `sampleUniformGrid (1 / 4) v0Mix` with threshold $\delta = 10$, both regular
($\sigma_{-14} = 1$) and singular ($\sigma_8 = 0$) cells coexist. -/
theorem regularityIndicator_sample_v0Mix_coexistence :
    regularityIndicator 10 (1 / 4) (sampleUniformGrid (1 / 4) v0Mix) (-14) = 1 ∧
      regularityIndicator 10 (1 / 4) (sampleUniformGrid (1 / 4) v0Mix) 8 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [regularityIndicator_eq_one_iff, isRegularCell_iff]
    simp only [backwardDiff_def, sampleUniformGrid_apply, uniformGridNode_apply, v0Mix_apply,
      smul_eq_mul]; norm_num
  · rw [regularityIndicator_eq_zero_iff, isRegularCell_iff]
    simp only [backwardDiff_def, sampleUniformGrid_apply, uniformGridNode_apply, v0Mix_apply,
      smul_eq_mul]; norm_num

end MixedRegularityAdvection

/-! ### 3. Variable-Velocity Advection (`velVar` and `v0VarVel`) -/

section VariableVelocityAdvection

/-- Linear variable velocity field $c(x) = -(x - 11/10)$. -/
noncomputable def velVar (x : ℝ) : ℝ := -(x - 11 / 10)

lemma velVar_def : velVar = fun x : ℝ ↦ -(x - 11 / 10) := by rfl

@[simp, grind =] lemma velVar_apply (x : ℝ) : velVar x = -(x - 11 / 10) := by rfl

/-- On `[0, 1]`, `velVar x` lies in `[1 / 10, 11 / 10]`. -/
theorem velVar_mem_Icc_on_unit {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    velVar x ∈ Set.Icc (1 / 10) (11 / 10) := by
  rw [velVar_apply, Set.mem_Icc] at *; constructor <;> linarith

/-- Compactly supported $C^1$ bump profile $v_0(x) = \max(0, 1 - 16(x - 1/4)^2)^2$. -/
noncomputable def v0VarVel (x : ℝ) : ℝ := (max 0 (1 - 16 * (x - 1 / 4) ^ 2)) ^ 2

lemma v0VarVel_def : v0VarVel = fun x : ℝ ↦ (max 0 (1 - 16 * (x - 1 / 4) ^ 2)) ^ 2 := by rfl

@[simp, grind =] lemma v0VarVel_apply (x : ℝ) :
    v0VarVel x = (max 0 (1 - 16 * (x - 1 / 4) ^ 2)) ^ 2 := by rfl

/-- `v0VarVel` takes values in `[0, 1]`. -/
theorem v0VarVel_mem_Icc (x : ℝ) : v0VarVel x ∈ Set.Icc 0 1 := by
  rw [v0VarVel_apply]
  have hm1 : max (0 : ℝ) (1 - 16 * (x - 1 / 4) ^ 2) ≤ 1 :=
    max_le zero_le_one (by nlinarith [sq_nonneg (x - 1 / 4)])
  exact ⟨sq_nonneg _, pow_le_one₀ (le_max_left _ _) hm1⟩

/-- `v0VarVel` attains peak value `1` at `1 / 4`. -/
theorem v0VarVel_quarter : v0VarVel (1 / 4) = 1 := by norm_num [v0VarVel_apply]

/-- `v0VarVel` vanishes outside `(0, 1 / 2)`. -/
theorem v0VarVel_eq_zero_of_outside {x : ℝ} (hx : x ≤ 0 ∨ 1 / 2 ≤ x) : v0VarVel x = 0 := by
  rw [v0VarVel_apply, max_eq_left (by rcases hx with h | h <;> nlinarith)]; norm_num

private noncomputable def quarticCap (u : ℝ) : ℝ := if |u| ≤ 1 then (1 - u ^ 2) ^ 2 else 0
private noncomputable def quarticCapDeriv (u : ℝ) : ℝ := if |u| ≤ 1 then -4 * u * (1 - u ^ 2) else 0

private lemma hasDerivAt_quarticCap (u : ℝ) : HasDerivAt quarticCap (quarticCapDeriv u) u := by
  refine hasDerivAt_piecewise_abs_one (p := fun y ↦ (1 - y ^ 2) ^ 2)
    (p' := fun y ↦ -4 * y * (1 - y ^ 2)) (C := 4) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y ↦ (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).pow 2).congr_deriv
      (by norm_num; ring))
    (fun y hy ↦ by
      have hy2 : y ^ 2 = 1 := by rw [← sq_abs, hy, one_pow]
      rw [hy2]; norm_num)
    (fun y t hy hyt ↦ ?_) u
  obtain ⟨hsub, _⟩ := abs_one_sub_sq_add_le hy hyt
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans_eq (by ring)

private noncomputable def v0VarVelDeriv1 (x : ℝ) : ℝ :=
  if x ∈ Set.Icc 0 (1 / 2) then -64 * (x - 1 / 4) * (1 - 16 * (x - 1 / 4) ^ 2) else 0

private lemma mem_Icc_half_iff_abs (x : ℝ) : x ∈ Set.Icc 0 (1 / 2) ↔ |4 * (x - 1 / 4)| ≤ 1 := by
  rw [Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith

private lemma hasDerivAt_v0VarVel (x : ℝ) : HasDerivAt v0VarVel (v0VarVelDeriv1 x) x := by
  have heq : v0VarVel = fun y : ℝ ↦ quarticCap (4 * (y - 1 / 4)) := by
    ext y; rw [v0VarVel_apply, quarticCap]
    split_ifs with h
    · have hb := abs_le.mp h
      rw [max_eq_right (by nlinarith [hb.1, hb.2])]; ring
    · have hlt : 1 < |4 * (y - 1 / 4)| := lt_of_not_ge h
      have hsq : 1 < (4 * (y - 1 / 4)) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (4 * (y - 1 / 4))]
      rw [max_eq_left (by nlinarith)]; norm_num
  have hcomp := (hasDerivAt_quarticCap (4 * (x - 1 / 4))).comp x
    (((hasDerivAt_id x).sub_const (1 / 4)).const_mul 4)
  rw [heq]
  refine hcomp.congr_deriv ?_
  rw [quarticCapDeriv, v0VarVelDeriv1]
  by_cases hx : x ∈ Set.Icc 0 (1 / 2)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ((mem_Icc_half_iff_abs x).mp hx) hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd hx hc]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd ((mem_Icc_half_iff_abs x).mpr hc) hx,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc hx]; ring

/-- Explicit piecewise formula for `deriv v0VarVel` on $\mathbb{R}$. -/
theorem deriv_v0VarVel_eq (x : ℝ) :
    deriv v0VarVel x =
      if x ∈ Set.Icc 0 (1 / 2) then -64 * (x - 1 / 4) * (1 - 16 * (x - 1 / 4) ^ 2) else 0 :=
  (hasDerivAt_v0VarVel x).deriv

/-- `v0VarVel` belongs to $C^1(\mathbb{R})$. -/
theorem contDiff_one_v0VarVel : ContDiff ℝ 1 v0VarVel := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_v0VarVel x).differentiableAt, ?_⟩
  have hrew : deriv v0VarVel = fun x : ℝ ↦
      if |4 * (x - 1 / 4)| ≤ 1 then -64 * (x - 1 / 4) * (1 - 16 * (x - 1 / 4) ^ 2) else 0 := by
    ext x; rw [deriv_v0VarVel_eq]
    by_cases hx : x ∈ Set.Icc 0 (1 / 2)
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hx hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd ((mem_Icc_half_iff_abs x).mp hx) hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hx,
        ite_eq_right_iff.mpr fun hc ↦ absurd ((mem_Icc_half_iff_abs x).mpr hc) hx]
  rw [hrew]
  refine Continuous.if_le (by fun_prop) continuous_const (by fun_prop) continuous_const
    fun x hx ↦ ?_
  have hsq : 16 * (x - 1 / 4) ^ 2 = 1 := by
    have h1 : (4 * (x - 1 / 4)) ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
    linear_combination h1
  rw [hsq]; ring

/-- `v0VarVel` has second derivative bounded by `128` on `(0, 1 / 2)` and `0` outside
`[0, 1 / 2]`. -/
theorem iteratedDeriv_two_v0VarVel_bounds :
    (∀ x ∈ Set.Ioo 0 (1 / 2), |iteratedDeriv 2 v0VarVel x| ≤ 128) ∧
      (∀ x : ℝ, (x < 0 ∨ 1 / 2 < x) → iteratedDeriv 2 v0VarVel x = 0) := by
  have hd1 : deriv v0VarVel = v0VarVelDeriv1 := funext deriv_v0VarVel_eq
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hev : v0VarVelDeriv1 =ᶠ[nhds x]
        fun y : ℝ ↦ -64 * (y - 1 / 4) + 1024 * (y - 1 / 4) ^ 3 :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
        rw [v0VarVelDeriv1, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hy.1.le, hy.2.le⟩ hc]; ring
    have hp := (((hasDerivAt_id x).sub_const (1 / 4)).const_mul (-64 : ℝ)).add
      ((((hasDerivAt_id x).sub_const (1 / 4)).pow 3).const_mul (1024 : ℝ))
    have hp' := hp.congr_deriv (show -64 * (1 : ℝ) +
      1024 * (((3 : ℕ) : ℝ) * (x - 1 / 4) ^ (3 - 1) * 1) = -64 + 3072 * (x - 1 / 4) ^ 2 by
      norm_num; ring)
    rw [(hp'.congr_of_eventuallyEq hev).deriv, abs_le]
    have hsq : (x - 1 / 4) ^ 2 ≤ 1 / 16 := by nlinarith [hx.1, hx.2]
    constructor <;> nlinarith [sq_nonneg (x - 1 / 4)]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    rcases hx with hlt | hgt
    · have hev : v0VarVelDeriv1 =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y (hy : y < 0) ↦ by
          rw [v0VarVelDeriv1, ite_eq_right_iff.mpr fun h ↦ by linarith [h.1]]
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    · have hev : v0VarVelDeriv1 =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y (hy : 1 / 2 < y) ↦ by
          rw [v0VarVelDeriv1, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]]
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv

/-- First-order $P_1$ semi-Lagrangian step for variable velocity `velVar` via Euler characteristic
foot $x_j - c(x_j)\Delta t$. -/
noncomputable def slVarVelStep (dx dt : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  linearGridInterp dx u (uniformGridNode dx j - velVar (uniformGridNode dx j) * dt)

lemma slVarVelStep_def (dx dt : ℝ) (u : ℤ → ℝ) : slVarVelStep dx dt u = fun j : ℤ ↦
    linearGridInterp dx u (uniformGridNode dx j - velVar (uniformGridNode dx j) * dt) := by rfl

@[simp, grind =] lemma slVarVelStep_apply (dx dt : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    slVarVelStep dx dt u j =
      linearGridInterp dx u (uniformGridNode dx j - velVar (uniformGridNode dx j) * dt) := by rfl

/-- Unconditional interval preservation for `slVarVelStep`. -/
theorem slVarVelStep_mem_Icc {dx dt m M : ℝ} {u : ℤ → ℝ}
    (hu : ∀ k : ℤ, u k ∈ Set.Icc m M) (j : ℤ) :
    slVarVelStep dx dt u j ∈ Set.Icc m M :=
  linearGridInterp_mem_Icc dx hu _

/-- Clamped local Courant field on `[0, 1]` for variable velocity `velVar`. -/
noncomputable def velVarCourant (dx dt : ℝ) (j : ℤ) : ℝ :=
  courantNumber (velVar (min 1 (max 0 (ubGridNode dx j)))) dt dx

lemma velVarCourant_def (dx dt : ℝ) : velVarCourant dx dt =
    fun j : ℤ ↦ courantNumber (velVar (min 1 (max 0 (ubGridNode dx j)))) dt dx := by rfl

@[simp, grind =] lemma velVarCourant_apply (dx dt : ℝ) (j : ℤ) :
    velVarCourant dx dt j = courantNumber (velVar (min 1 (max 0 (ubGridNode dx j)))) dt dx := by
  rfl

/-- Variable-velocity Ultra-Bee stability on `[0, 1]` under `(11 / 10) * (dt / dx) ≤ 1`. -/
theorem ubHJStep_velVarCourant_mem_Icc {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : (11 / 10) * (dt / dx) ≤ 1) {uBar : ℤ → ℝ}
    (hu : ∀ k : ℤ, uBar k ∈ Set.Icc 0 1) (j : ℤ) :
    |velVarCourant dx dt j| ≤ 1 ∧
      ubHJStep (velVarCourant dx dt) (velVarCourant dx dt) uBar j ∈ Set.Icc 0 1 := by
  have hν : ∀ i : ℤ, |velVarCourant dx dt i| ≤ 1 := fun i ↦ by
    have hv := velVar_mem_Icc_on_unit (x := min 1 (max 0 (ubGridNode dx i)))
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hdiv : 0 ≤ dt / dx := div_nonneg hdt hdx.le
    rw [velVarCourant_apply, courantNumber_apply, mul_div_assoc, abs_le]
    exact ⟨by nlinarith [hv.1], (mul_le_mul_of_nonneg_right hv.2 hdiv).trans hcfl⟩
  exact ⟨hν j, ubHJStep_mem_Icc hν hν hu j⟩

end VariableVelocityAdvection

end Papers.arxiv_2310_07878
