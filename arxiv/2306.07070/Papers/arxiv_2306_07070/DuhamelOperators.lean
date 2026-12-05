module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.SlabDomains

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Duhamel Wave Integral Operators: Algebraic, Support, and Continuity Theory

Definitions and basic analytic properties of the three 1D Duhamel integral operators
`duhamelWaveOp` ($L$), `duhamelDerivOp` ($L'$), and `duhamelConjDerivOp` ($\overline{L'}$) from
Section 2 of `arXiv:2306.07070v1`: linearity, positivity/monotonicity, the pointwise domination
$|\overline{L'}(v)| \le L'(|v|)$, support propagation inside `waveCone R T`, and joint continuity
on `slab T`.

## Main declarations

- `duhamelWaveOp`, `duhamelWaveOp_def`, `duhamelWaveOp_apply`, `duhamelWaveOp_time_zero`:
  Duhamel wave operator $L(v)$ (eq. 2.5).
- `duhamelDerivOp`, `duhamelDerivOp_def`, `duhamelDerivOp_apply`, `duhamelDerivOp_time_zero`,
  `duhamelDerivOp_zero`: Duhamel time-derivative operator $L'(v)$ (eq. 2.8).
- `duhamelConjDerivOp`, `duhamelConjDerivOp_def`, `duhamelConjDerivOp_apply`,
  `duhamelConjDerivOp_time_zero`, `duhamelConjDerivOp_zero`: conjugate Duhamel space-derivative
  operator $\overline{L'}(v)$ (eq. 2.11).
- `abs_duhamelConjDerivOp_le`, `duhamelDerivOp_add`, `duhamelDerivOp_sub`,
  `duhamelDerivOp_const_mul`, `duhamelConjDerivOp_add`, `duhamelConjDerivOp_sub`,
  `duhamelConjDerivOp_const_mul`, `duhamelDerivOp_mono`, `duhamelDerivOp_nonneg`: algebraic and
  order estimates.
- `duhamelWaveOp_eq_zero_of_outside_waveCone`, `duhamelDerivOp_eq_zero_of_outside_waveCone`,
  `duhamelConjDerivOp_eq_zero_of_outside_waveCone`: support propagation inside `waveCone R T`.
- `continuousOn_duhamelDerivOp`, `continuousOn_duhamelConjDerivOp`,
  `continuousOn_duhamelWaveOp`: joint continuity on `slab T`.

## Source correspondence

- `\label{nonlinear}`, `\label{nonlinear_derivative_conjugate}`
  (eqs. 2.5, 2.8, 2.11): `duhamelWaveOp`, `duhamelDerivOp`, `duhamelConjDerivOp`.
- Section 3 cone preservation (lines 402–405) and $|\overline{L'}(v)| \le L'(|v|)$ (line 442):
  `duhamelConjDerivOp_eq_zero_of_outside_waveCone`, `abs_duhamelConjDerivOp_le`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology

/-! ### Duhamel integral operators: algebraic, support, and continuity properties -/

section DuhamelOperators

/-- Duhamel wave operator $L(v)$ (eq. 2.5):
$L(v)(x, t) =
\frac{1}{2} \int_0^t \int_{x - t + s}^{x + t - s} v(y, s)\,\mathrm{d}y\,\mathrm{d}s$. -/
def duhamelWaveOp (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v y s

/-- Definitional formula for `duhamelWaveOp`. -/
theorem duhamelWaveOp_def (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelWaveOp v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v y s :=
  rfl

/-- Pointwise evaluation formula for `duhamelWaveOp`. -/
@[simp, grind =]
theorem duhamelWaveOp_apply (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelWaveOp v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v y s :=
  rfl

/-- Duhamel time-derivative operator $L'(v)$ (eq. 2.8):
$L'(v)(x, t) =
\frac{1}{2} \int_0^t \bigl(v(x + t - s, s) + v(x - t + s, s)\bigr)\,\mathrm{d}s$. -/
def duhamelDerivOp (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s) s + v (x - t + s) s)

/-- Definitional formula for `duhamelDerivOp`. -/
theorem duhamelDerivOp_def (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelDerivOp v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s) s + v (x - t + s) s) :=
  rfl

/-- Pointwise evaluation formula for `duhamelDerivOp`. -/
@[simp, grind =]
theorem duhamelDerivOp_apply (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelDerivOp v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s) s + v (x - t + s) s) :=
  rfl

/-- Conjugate Duhamel space-derivative operator $\overline{L'}(v)$ (eq. 2.11):
$\overline{L'}(v)(x, t) =
\frac{1}{2} \int_0^t \bigl(v(x + t - s, s) - v(x - t + s, s)\bigr)\,\mathrm{d}s$. -/
def duhamelConjDerivOp (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s) s - v (x - t + s) s)

/-- Definitional formula for `duhamelConjDerivOp`. -/
theorem duhamelConjDerivOp_def (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelConjDerivOp v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s) s - v (x - t + s) s) :=
  rfl

/-- Pointwise evaluation formula for `duhamelConjDerivOp`. -/
@[simp, grind =]
theorem duhamelConjDerivOp_apply (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelConjDerivOp v x t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (x + t - s) s - v (x - t + s) s) :=
  rfl

/-- Initial value `duhamelWaveOp v x 0 = 0`. -/
theorem duhamelWaveOp_time_zero (v : ℝ → ℝ → ℝ) (x : ℝ) : duhamelWaveOp v x 0 = 0 := by
  simp [duhamelWaveOp_apply]

/-- Initial value `duhamelDerivOp v x 0 = 0`. -/
theorem duhamelDerivOp_time_zero (v : ℝ → ℝ → ℝ) (x : ℝ) : duhamelDerivOp v x 0 = 0 := by
  simp [duhamelDerivOp_apply]

/-- Initial value `duhamelConjDerivOp v x 0 = 0`. -/
theorem duhamelConjDerivOp_time_zero (v : ℝ → ℝ → ℝ) (x : ℝ) : duhamelConjDerivOp v x 0 = 0 := by
  simp [duhamelConjDerivOp_apply]

/-- Evaluation of `duhamelDerivOp` on the zero function. -/
theorem duhamelDerivOp_zero (x t : ℝ) : duhamelDerivOp (fun _ _ ↦ 0) x t = 0 := by
  simp [duhamelDerivOp_apply]

/-- Evaluation of `duhamelConjDerivOp` on the zero function. -/
theorem duhamelConjDerivOp_zero (x t : ℝ) : duhamelConjDerivOp (fun _ _ ↦ 0) x t = 0 := by
  simp [duhamelConjDerivOp_apply]

private theorem intervalIntegrable_char_plus {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ v (x + t - s) s) volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ v (x + t - s) s) (Set.Icc 0 t) := by
    refine hv.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn ?_
    intro s hs
    exact mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact hcont.integrableOn_Icc

private theorem intervalIntegrable_char_minus {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ v (x - t + s) s) volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ v (x - t + s) s) (Set.Icc 0 t) := by
    refine hv.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn ?_
    intro s hs
    exact mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact hcont.integrableOn_Icc

/-- Pointwise bound $|\overline{L'}(v)(x, t)| \le L'(|v|)(x, t)$ for $v$ continuous on `slab T`
and $t \in [0, T]$. -/
theorem abs_duhamelConjDerivOp_le {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |duhamelConjDerivOp v x t| ≤ duhamelDerivOp (fun y s ↦ |v y s|) x t := by
  rw [duhamelConjDerivOp_apply, duhamelDerivOp_apply, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hi1 := intervalIntegrable_char_plus hv x ht
  have hi2 := intervalIntegrable_char_minus hv x ht
  have hi_abs : IntervalIntegrable (fun s ↦ |v (x + t - s) s| + |v (x - t + s) s|) volume 0 t :=
    hi1.norm.add hi2.norm
  calc |∫ s in (0 : ℝ)..t, (v (x + t - s) s - v (x - t + s) s)|
      ≤ ∫ s in (0 : ℝ)..t, |v (x + t - s) s - v (x - t + s) s| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ s in (0 : ℝ)..t, (|v (x + t - s) s| + |v (x - t + s) s|) := by
        refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).abs hi_abs ?_
        intro s _
        exact abs_sub _ _

/-- Additivity of `duhamelDerivOp` on `slab T`. -/
theorem duhamelDerivOp_add {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (slab T))
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    duhamelDerivOp (fun y s ↦ u y s + v y s) x t =
      duhamelDerivOp u x t + duhamelDerivOp v x t := by
  have h1 := (intervalIntegrable_char_plus hu x ht).add (intervalIntegrable_char_minus hu x ht)
  have h2 := (intervalIntegrable_char_plus hv x ht).add (intervalIntegrable_char_minus hv x ht)
  simp only [duhamelDerivOp_apply]
  have heq : (fun s ↦ (u (x + t - s) s + v (x + t - s) s) + (u (x - t + s) s + v (x - t + s) s)) =
      fun s ↦ (u (x + t - s) s + u (x - t + s) s) + (v (x + t - s) s + v (x - t + s) s) := by
    ext s; ring
  rw [heq, intervalIntegral.integral_add h1 h2, mul_add]

/-- Subtractivity of `duhamelDerivOp` on `slab T`. -/
theorem duhamelDerivOp_sub {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (slab T))
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    duhamelDerivOp (fun y s ↦ u y s - v y s) x t =
      duhamelDerivOp u x t - duhamelDerivOp v x t := by
  have h1 := (intervalIntegrable_char_plus hu x ht).add (intervalIntegrable_char_minus hu x ht)
  have h2 := (intervalIntegrable_char_plus hv x ht).add (intervalIntegrable_char_minus hv x ht)
  simp only [duhamelDerivOp_apply]
  have heq : (fun s ↦ (u (x + t - s) s - v (x + t - s) s) + (u (x - t + s) s - v (x - t + s) s)) =
      fun s ↦ (u (x + t - s) s + u (x - t + s) s) - (v (x + t - s) s + v (x - t + s) s) := by
    ext s; ring
  rw [heq, intervalIntegral.integral_sub h1 h2, mul_sub]

/-- Scalar homogeneity of `duhamelDerivOp`. -/
theorem duhamelDerivOp_const_mul (c : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelDerivOp (fun y s ↦ c * v y s) x t = c * duhamelDerivOp v x t := by
  simp only [duhamelDerivOp_apply]
  have heq : (fun s ↦ c * v (x + t - s) s + c * v (x - t + s) s) =
      fun s ↦ c * (v (x + t - s) s + v (x - t + s) s) := by ext s; ring
  rw [heq, intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `duhamelConjDerivOp` on `slab T`. -/
theorem duhamelConjDerivOp_add {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (slab T))
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    duhamelConjDerivOp (fun y s ↦ u y s + v y s) x t =
      duhamelConjDerivOp u x t + duhamelConjDerivOp v x t := by
  have h1 := (intervalIntegrable_char_plus hu x ht).sub (intervalIntegrable_char_minus hu x ht)
  have h2 := (intervalIntegrable_char_plus hv x ht).sub (intervalIntegrable_char_minus hv x ht)
  simp only [duhamelConjDerivOp_apply]
  have heq : (fun s ↦ (u (x + t - s) s + v (x + t - s) s) - (u (x - t + s) s + v (x - t + s) s)) =
      fun s ↦ (u (x + t - s) s - u (x - t + s) s) + (v (x + t - s) s - v (x - t + s) s) := by
    ext s; ring
  rw [heq, intervalIntegral.integral_add h1 h2, mul_add]

/-- Subtractivity of `duhamelConjDerivOp` on `slab T`. -/
theorem duhamelConjDerivOp_sub {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (slab T))
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    duhamelConjDerivOp (fun y s ↦ u y s - v y s) x t =
      duhamelConjDerivOp u x t - duhamelConjDerivOp v x t := by
  have h1 := (intervalIntegrable_char_plus hu x ht).sub (intervalIntegrable_char_minus hu x ht)
  have h2 := (intervalIntegrable_char_plus hv x ht).sub (intervalIntegrable_char_minus hv x ht)
  simp only [duhamelConjDerivOp_apply]
  have heq : (fun s ↦ (u (x + t - s) s - v (x + t - s) s) - (u (x - t + s) s - v (x - t + s) s)) =
      fun s ↦ (u (x + t - s) s - u (x - t + s) s) - (v (x + t - s) s - v (x - t + s) s) := by
    ext s; ring
  rw [heq, intervalIntegral.integral_sub h1 h2, mul_sub]

/-- Scalar homogeneity of `duhamelConjDerivOp`. -/
theorem duhamelConjDerivOp_const_mul (c : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelConjDerivOp (fun y s ↦ c * v y s) x t = c * duhamelConjDerivOp v x t := by
  simp only [duhamelConjDerivOp_apply]
  have heq : (fun s ↦ c * v (x + t - s) s - c * v (x - t + s) s) =
      fun s ↦ c * (v (x + t - s) s - v (x - t + s) s) := by ext s; ring
  rw [heq, intervalIntegral.integral_const_mul]
  ring

/-- Monotonicity of `duhamelDerivOp` on `slab T`. -/
theorem duhamelDerivOp_mono {u v : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (slab T))
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (huv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, u y s ≤ v y s)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    duhamelDerivOp u x t ≤ duhamelDerivOp v x t := by
  rw [duhamelDerivOp_apply, duhamelDerivOp_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hiu := (intervalIntegrable_char_plus hu x ht).add (intervalIntegrable_char_minus hu x ht)
  have hiv := (intervalIntegrable_char_plus hv x ht).add (intervalIntegrable_char_minus hv x ht)
  refine intervalIntegral.integral_mono_on ht.1 hiu hiv fun s hs ↦ ?_
  exact add_le_add (huv _ s ⟨hs.1, hs.2.trans ht.2⟩) (huv _ s ⟨hs.1, hs.2.trans ht.2⟩)

/-- Nonnegativity of `duhamelDerivOp` for nonnegative continuous inputs on `slab T`. -/
theorem duhamelDerivOp_nonneg {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hv_nonneg : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, 0 ≤ v y s)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ duhamelDerivOp v x t := by
  simpa using duhamelDerivOp_mono continuousOn_const hv hv_nonneg ht

/-- Support propagation inside `waveCone R T` for `duhamelWaveOp`. -/
theorem duhamelWaveOp_eq_zero_of_outside_waveCone {v : ℝ → ℝ → ℝ} {R T x t : ℝ}
    (hv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → v y s = 0)
    (ht : t ∈ Set.Icc 0 T) (hx : t + R < |x|) :
    duhamelWaveOp v x t = 0 := by
  rw [duhamelWaveOp_apply]
  have hcongr : Set.EqOn (fun s ↦ ∫ y in (x - t + s)..(x + t - s), v y s) (fun _ ↦ 0)
      (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hinner : Set.EqOn (fun y ↦ v y s) (fun _ ↦ 0) (uIcc (x - t + s) (x + t - s)) := by
      intro y hy
      rw [uIcc_of_le (by linarith [hs.2] : x - t + s ≤ x + t - s)] at hy
      refine hv y s ⟨hs.1, hs.2.trans ht.2⟩ ?_
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        linarith [hy.1, le_abs_self y]
      · rw [abs_of_neg hx0] at hx
        linarith [hy.2, neg_le_abs y]
    dsimp only
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]

private lemma char_outside_cone {R x t s : ℝ} (hs : s ≤ t) (hx : t + R < |x|) :
    s + R < |x + t - s| ∧ s + R < |x - t + s| := by
  have hplus : s + R < |x + t - s| := by
    have h2 := abs_add_le (x + t - s) (-(t - s))
    have heq : x + t - s + -(t - s) = x := by ring
    rw [heq, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs)] at h2
    linarith
  have hminus : s + R < |x - t + s| := by
    have h2 := abs_add_le (x - t + s) (t - s)
    have heq : x - t + s + (t - s) = x := by ring
    rw [heq, abs_of_nonneg (sub_nonneg.mpr hs)] at h2
    linarith
  exact ⟨hplus, hminus⟩

/-- Support propagation inside `waveCone R T` for `duhamelDerivOp`. -/
theorem duhamelDerivOp_eq_zero_of_outside_waveCone {v : ℝ → ℝ → ℝ} {R T x t : ℝ}
    (hv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → v y s = 0)
    (ht : t ∈ Set.Icc 0 T) (hx : t + R < |x|) :
    duhamelDerivOp v x t = 0 := by
  rw [duhamelDerivOp_apply]
  have hcongr : Set.EqOn (fun s ↦ v (x + t - s) s + v (x - t + s) s) (fun _ ↦ 0) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    obtain ⟨hplus, hminus⟩ := char_outside_cone hs.2 hx
    dsimp only
    rw [hv _ s ⟨hs.1, hs.2.trans ht.2⟩ hplus, hv _ s ⟨hs.1, hs.2.trans ht.2⟩ hminus, add_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]

/-- Support propagation inside `waveCone R T` for `duhamelConjDerivOp`. -/
theorem duhamelConjDerivOp_eq_zero_of_outside_waveCone {v : ℝ → ℝ → ℝ} {R T x t : ℝ}
    (hv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, s + R < |y| → v y s = 0)
    (ht : t ∈ Set.Icc 0 T) (hx : t + R < |x|) :
    duhamelConjDerivOp v x t = 0 := by
  rw [duhamelConjDerivOp_apply]
  have hcongr : Set.EqOn (fun s ↦ v (x + t - s) s - v (x - t + s) s) (fun _ ↦ 0) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    obtain ⟨hplus, hminus⟩ := char_outside_cone hs.2 hx
    dsimp only
    rw [hv _ s ⟨hs.1, hs.2.trans ht.2⟩ hplus, hv _ s ⟨hs.1, hs.2.trans ht.2⟩ hminus, sub_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]

private theorem continuousOn_char_integral {T : ℝ} {Φ : ℝ × ℝ → ℝ → ℝ}
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, Φ p s) (slab T) := by
  intro p₀ hp₀
  rcases p₀ with ⟨x₀, t₀⟩
  have ht₀ : t₀ ∈ Set.Icc 0 T := mem_slab.mp hp₀
  have hK : IsCompact (Metric.closedBall (x₀, t₀) 1 ×ˢ Set.Icc 0 T) :=
    (isCompact_closedBall (x₀, t₀) 1).prod isCompact_Icc
  have hΦ_K : ContinuousOn (Function.uncurry Φ) (Metric.closedBall (x₀, t₀) 1 ×ˢ Set.Icc 0 T) :=
    hΦ.mono (Set.prod_mono_left (subset_univ _))
  obtain ⟨q₀, _, hq₀_max⟩ := hK.exists_isMaxOn
    ⟨((x₀, t₀), 0), ⟨Metric.mem_closedBall_self zero_le_one, ⟨le_rfl, ht₀.1.trans ht₀.2⟩⟩⟩
    (continuous_norm.comp_continuousOn hΦ_K)
  set M : ℝ := |Function.uncurry Φ q₀|
  have hΦ_le : ∀ p ∈ Metric.closedBall (x₀, t₀) 1, ∀ s ∈ Set.Icc 0 T, |Φ p s| ≤ M :=
    fun p hp s hs ↦ isMaxOn_iff.mp hq₀_max (p, s) ⟨hp, hs⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hΦ_K)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hT1 : 0 < T + 1 := by linarith [ht₀.1, ht₀.2]
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hunif_ball⟩ := hunif (ε / (2 * (T + 1))) (div_pos hε (by positivity))
  set δ : ℝ := min 1 (min δ₁ (ε / (2 * (M + 1))))
  refine ⟨δ, lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity))), fun p hp hdist ↦ ?_⟩
  have ht : p.2 ∈ Set.Icc 0 T := mem_slab.mp hp
  have hp_ball : p ∈ Metric.closedBall (x₀, t₀) 1 :=
    Metric.mem_closedBall.mpr (hdist.le.trans (min_le_left _ _))
  have hp₀_ball : (x₀, t₀) ∈ Metric.closedBall (x₀, t₀) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hi_pt₀ : IntervalIntegrable (Φ p) volume 0 t₀ :=
    (hΦ_K.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
      ⟨hp_ball, (uIcc_of_le ht₀.1 ▸ hs).1,
        (uIcc_of_le ht₀.1 ▸ hs).2.trans ht₀.2⟩).intervalIntegrable
  have hi_p₀t₀ : IntervalIntegrable (Φ (x₀, t₀)) volume 0 t₀ :=
    (hΦ_K.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
      ⟨hp₀_ball, (uIcc_of_le ht₀.1 ▸ hs).1,
        (uIcc_of_le ht₀.1 ▸ hs).2.trans ht₀.2⟩).intervalIntegrable
  have hi_pt₀p : IntervalIntegrable (Φ p) volume t₀ p.2 :=
    (hΦ_K.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
      ⟨hp_ball, uIcc_subset_Icc ht₀ ht hs⟩).intervalIntegrable
  have hsplit : (∫ s in (0 : ℝ)..p.2, Φ p s) - (∫ s in (0 : ℝ)..t₀, Φ (x₀, t₀) s) =
      (∫ s in (0 : ℝ)..t₀, (Φ p s - Φ (x₀, t₀) s)) + ∫ s in t₀..p.2, Φ p s := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals hi_pt₀ hi_pt₀p).symm
    have hsub := (intervalIntegral.integral_sub hi_pt₀ hi_p₀t₀).symm
    rw [hadj, add_sub_right_comm, hsub]
  have h1 : |∫ s in (0 : ℝ)..t₀, (Φ p s - Φ (x₀, t₀) s)| ≤ (ε / (2 * (T + 1))) * |t₀ - 0| := by
    change ‖∫ s in (0 : ℝ)..t₀, (Φ p s - Φ (x₀, t₀) s)‖ ≤ (ε / (2 * (T + 1))) * |t₀ - 0|
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le ht₀.1] at hs
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht₀.2⟩
    have hdist_q : dist (p, s) ((x₀, t₀), s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hunif_ball (p, s) ⟨hp_ball, hs_mem⟩ ((x₀, t₀), s) ⟨hp₀_ball, hs_mem⟩ hdist_q).le
  have h2 : |∫ s in t₀..p.2, Φ p s| ≤ M * |p.2 - t₀| := by
    change ‖∫ s in t₀..p.2, Φ p s‖ ≤ M * |p.2 - t₀|
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    exact hΦ_le p hp_ball s (uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs))
  have hb1 : (ε / (2 * (T + 1))) * |t₀ - 0| < ε / 2 := by
    have ht_abs : |t₀ - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht₀.1]; exact ht₀.2
    have hpos : 0 < ε / (2 * (T + 1)) := div_pos hε (by positivity)
    calc (ε / (2 * (T + 1))) * |t₀ - 0|
        ≤ (ε / (2 * (T + 1))) * T := mul_le_mul_of_nonneg_left ht_abs hpos.le
      _ < (ε / (2 * (T + 1))) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) hpos
      _ = ε / 2 := by field_simp [hT1.ne']
  have hb2 : M * |p.2 - t₀| < ε / 2 := by
    have hpt_lt : |p.2 - t₀| < ε / (2 * (M + 1)) := by
      have hp_snd : dist p.2 t₀ ≤ dist p (x₀, t₀) := le_max_right _ _
      rw [Real.dist_eq] at hp_snd
      exact hp_snd.trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    calc M * |p.2 - t₀|
        ≤ (M + 1) * |p.2 - t₀| := by nlinarith [abs_nonneg (p.2 - t₀)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hpt_lt hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  rw [Real.dist_eq, hsplit]
  linarith [abs_add_le (∫ s in (0 : ℝ)..t₀, (Φ p s - Φ (x₀, t₀) s)) (∫ s in t₀..p.2, Φ p s)]

/-- Joint continuity of `duhamelDerivOp v` on `slab T`. -/
theorem continuousOn_duhamelDerivOp {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) :
    ContinuousOn (Function.uncurry (duhamelDerivOp v)) (slab T) := by
  let Φ : ℝ × ℝ → ℝ → ℝ := fun p s ↦ v (p.1 + p.2 - s) s + v (p.1 - p.2 + s) s
  have hΦ : ContinuousOn (Function.uncurry Φ) (Set.univ ×ˢ Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ v (q.1.1 + q.1.2 - q.2) q.2)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      hv.comp (((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)).sub
        continuous_snd |>.prodMk continuous_snd).continuousOn fun _ hq ↦ mem_slab.mpr hq.2
    have h2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ v (q.1.1 - q.1.2 + q.2) q.2)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      hv.comp (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).add
        continuous_snd |>.prodMk continuous_snd).continuousOn fun _ hq ↦ mem_slab.mpr hq.2
    exact h1.add h2
  exact (continuousOn_const.mul (continuousOn_char_integral hΦ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, Φ p s) (slab T))

/-- Joint continuity of `duhamelConjDerivOp v` on `slab T`. -/
theorem continuousOn_duhamelConjDerivOp {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) :
    ContinuousOn (Function.uncurry (duhamelConjDerivOp v)) (slab T) := by
  let Φ : ℝ × ℝ → ℝ → ℝ := fun p s ↦ v (p.1 + p.2 - s) s - v (p.1 - p.2 + s) s
  have hΦ : ContinuousOn (Function.uncurry Φ) (Set.univ ×ˢ Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ v (q.1.1 + q.1.2 - q.2) q.2)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      hv.comp (((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)).sub
        continuous_snd |>.prodMk continuous_snd).continuousOn fun _ hq ↦ mem_slab.mpr hq.2
    have h2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ v (q.1.1 - q.1.2 + q.2) q.2)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      hv.comp (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).add
        continuous_snd |>.prodMk continuous_snd).continuousOn fun _ hq ↦ mem_slab.mpr hq.2
    exact h1.sub h2
  exact (continuousOn_const.mul (continuousOn_char_integral hΦ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, Φ p s) (slab T))

private theorem continuousOn_primitive_space {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..q.1, v y q.2) (slab T) := by
  intro q₀ hq₀
  rcases q₀ with ⟨y₀, s₀⟩
  have hs₀ : s₀ ∈ Set.Icc 0 T := mem_slab.mp hq₀
  set A : ℝ := |y₀| + 1
  have hK : IsCompact (Set.Icc (-A) A ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hv_K : ContinuousOn (Function.uncurry v) (Set.Icc (-A) A ×ˢ Set.Icc 0 T) :=
    hv.mono fun _ h ↦ mem_slab.mpr h.2
  have hy₀_mem : y₀ ∈ Set.Icc (-A) A :=
    ⟨by dsimp [A]; linarith [neg_abs_le y₀], by dsimp [A]; linarith [le_abs_self y₀]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-A) A :=
    ⟨by dsimp [A]; linarith [abs_nonneg y₀], by dsimp [A]; linarith [abs_nonneg y₀]⟩
  obtain ⟨w₀, _, hw₀⟩ := hK.exists_isMaxOn ⟨(0, s₀), ⟨h0_mem, hs₀⟩⟩
    (continuous_norm.comp_continuousOn hv_K)
  set M : ℝ := |Function.uncurry v w₀|
  have hv_le : ∀ z ∈ Set.Icc (-A) A, ∀ s ∈ Set.Icc 0 T, |v z s| ≤ M :=
    fun z hz s hs ↦ isMaxOn_iff.mp hw₀ (z, s) ⟨hz, hs⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hv_K)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hA1 : 0 < |y₀| + 1 := by positivity
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hunif_ball⟩ := hunif (ε / (2 * (|y₀| + 1))) (div_pos hε (by positivity))
  set δ : ℝ := min 1 (min δ₁ (ε / (2 * (M + 1))))
  refine ⟨δ, lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity))), fun q hq hdist ↦ ?_⟩
  rcases q with ⟨y, s⟩
  have hs : s ∈ Set.Icc 0 T := mem_slab.mp hq
  have hy_dist : |y - y₀| < δ := (le_max_left |y - y₀| |s - s₀|).trans_lt hdist
  have hs_dist : |s - s₀| < δ := (le_max_right |y - y₀| |s - s₀|).trans_lt hdist
  have hy_mem : y ∈ Set.Icc (-A) A := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    exact ⟨by dsimp [A]; linarith [abs_lt.mp hy_dist, neg_abs_le y₀],
      by dsimp [A]; linarith [abs_lt.mp hy_dist, le_abs_self y₀]⟩
  have hi_0y₀_s := intervalIntegral.intervalIntegrable_slice_left hv_K h0_mem hy₀_mem hs
  have hi_0y₀_s₀ := intervalIntegral.intervalIntegrable_slice_left hv_K h0_mem hy₀_mem hs₀
  have hi_y₀y_s := intervalIntegral.intervalIntegrable_slice_left hv_K hy₀_mem hy_mem hs
  have hsplit : (∫ z in (0 : ℝ)..y, v z s) - (∫ z in (0 : ℝ)..y₀, v z s₀) =
      (∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)) + ∫ z in y₀..y, v z s := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals hi_0y₀_s hi_y₀y_s).symm
    have hsub := (intervalIntegral.integral_sub hi_0y₀_s hi_0y₀_s₀).symm
    rw [hadj, add_sub_right_comm, hsub]
  have h1 : |∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)| ≤ (ε / (2 * (|y₀| + 1))) * |y₀ - 0| := by
    change ‖∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)‖ ≤ (ε / (2 * (|y₀| + 1))) * |y₀ - 0|
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Icc (-A) A := uIcc_subset_Icc h0_mem hy₀_mem (uIoc_subset_uIcc hz)
    have hdist_z : dist (z, s) (z, s₀) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact hs_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hunif_ball (z, s) ⟨hz_mem, hs⟩ (z, s₀) ⟨hz_mem, hs₀⟩ hdist_z).le
  have h2 : |∫ z in y₀..y, v z s| ≤ M * |y - y₀| := by
    change ‖∫ z in y₀..y, v z s‖ ≤ M * |y - y₀|
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦
      hv_le z (uIcc_subset_Icc hy₀_mem hy_mem (uIoc_subset_uIcc hz)) s hs
  have hb1 : (ε / (2 * (|y₀| + 1))) * |y₀ - 0| < ε / 2 := by
    rw [sub_zero]
    calc (ε / (2 * (|y₀| + 1))) * |y₀|
        < (ε / (2 * (|y₀| + 1))) * (|y₀| + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hA1.ne']
  have hb2 : M * |y - y₀| < ε / 2 := by
    have hy_lt : |y - y₀| < ε / (2 * (M + 1)) :=
      hy_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc M * |y - y₀|
        ≤ (M + 1) * |y - y₀| := by nlinarith [abs_nonneg (y - y₀)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hy_lt hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  rw [Real.dist_eq, hsplit]
  linarith [abs_add_le (∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)) (∫ z in y₀..y, v z s)]

/-- Joint continuity of `duhamelWaveOp v` on `slab T`. -/
theorem continuousOn_duhamelWaveOp {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) :
    ContinuousOn (Function.uncurry (duhamelWaveOp v)) (slab T) := by
  let V : ℝ → ℝ → ℝ := fun y s ↦ ∫ z in (0 : ℝ)..y, v z s
  have hV : ContinuousOn (Function.uncurry V) (slab T) := continuousOn_primitive_space hv
  let Φ : ℝ × ℝ → ℝ → ℝ := fun p s ↦ V (p.1 + p.2 - s) s - V (p.1 - p.2 + s) s
  have hΦ : ContinuousOn (Function.uncurry Φ) (Set.univ ×ˢ Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ V (q.1.1 + q.1.2 - q.2) q.2)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      hV.comp (((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst)).sub
        continuous_snd |>.prodMk continuous_snd).continuousOn fun _ hq ↦ mem_slab.mpr hq.2
    have h2 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ V (q.1.1 - q.1.2 + q.2) q.2)
        (Set.univ ×ˢ Set.Icc 0 T) :=
      hV.comp (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).add
        continuous_snd |>.prodMk continuous_snd).continuousOn fun _ hq ↦ mem_slab.mpr hq.2
    exact h1.sub h2
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..p.2, Φ p s) (slab T) :=
    continuousOn_const.mul (continuousOn_char_integral hΦ)
  refine hcont.congr fun p hp ↦ ?_
  rcases p with ⟨x, t⟩
  have ht : t ∈ Set.Icc 0 T := mem_slab.mp hp
  change duhamelWaveOp v x t = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, Φ (x, t) s
  rw [duhamelWaveOp_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs_slab : Continuous (fun z ↦ v z s) := continuousOn_univ.mp
    (hv.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩)
  exact (intervalIntegral.integral_interval_sub_left
    (hs_slab.intervalIntegrable 0 (x + t - s)) (hs_slab.intervalIntegrable 0 (x - t + s))).symm

end DuhamelOperators

end Papers.arxiv_2306_07070
