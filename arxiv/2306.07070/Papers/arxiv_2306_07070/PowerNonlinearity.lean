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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# $C^1$ Regularity and Difference Estimates for $|r|^p$ ($p > 1$)

Differentiability, $C^1(\mathbb{R})$ regularity, and sharp Hölder/Lipschitz difference bounds for
$r \mapsto |r|^p$ and its derivative $r \mapsto p |r|^{p - 2} r$ ($p > 1$) in both regimes
$p \ge 2$ and $1 < p < 2$, supporting Section 3 of `arXiv:2306.07070v1`.

## Main declarations

- `abs_abs_rpow_sub_two_mul`, `abs_mul_abs_rpow_sub_two_mul`, `hasDerivAt_abs_rpow`,
  `deriv_abs_rpow`, `continuous_mul_abs_rpow_sub_two`, `contDiff_one_abs_rpow`: $C^1(\mathbb{R})$
  regularity of $r \mapsto |r|^p$ ($p > 1$) with derivative $p |r|^{p - 2} r$.
- `abs_rpow_sub_abs_rpow_le`: difference estimate
  $\bigl||a|^p - |b|^p\bigr| \le 2^{p-1} p (|a|^{p-1} + |b|^{p-1}) |a - b|$.
- `abs_signed_rpow_sub_le_of_two_le`, `abs_signed_rpow_sub_le_of_lt_two`: difference estimates for
  $|a|^{p-2} a - |b|^{p-2} b$ for $p \ge 2$ and $1 < p < 2$.

## Source correspondence

- Section 3 contraction inequalities (lines 458, 502–510 of `arXiv:2306.07070v1`):
  `abs_rpow_sub_abs_rpow_le`, `abs_signed_rpow_sub_le_of_two_le`,
  `abs_signed_rpow_sub_le_of_lt_two`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function Filter
open scoped Topology ContDiff

/-! ### Power nonlinearity $|r|^p$ calculus and difference estimates -/

section PowerNonlinearity

/-- Absolute value identity `|(|r| ^ (p - 2) * r)| = |r| ^ (p - 1)` for `p > 1`. -/
theorem abs_abs_rpow_sub_two_mul {p : ℝ} (hp : 1 < p) (r : ℝ) :
    |(|r| ^ (p - 2) * r)| = |r| ^ (p - 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hpos : 0 < |r| := abs_pos.mpr hr
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg r) _)]
  have h1 : |r| ^ (p - 1) = |r| ^ (p - 2) * |r| := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hpos.ne']
  exact h1.symm

/-- Absolute value identity `|p * |r| ^ (p - 2) * r| = p * |r| ^ (p - 1)` for `p > 1`. -/
theorem abs_mul_abs_rpow_sub_two_mul {p : ℝ} (hp : 1 < p) (r : ℝ) :
    |p * |r| ^ (p - 2) * r| = p * |r| ^ (p - 1) := by
  rw [mul_assoc, abs_mul, abs_of_pos (zero_lt_one.trans hp), abs_abs_rpow_sub_two_mul hp r]

/-- Derivative of $s \mapsto |s|^p$ on $\mathbb{R}$ for $p > 1$:
$\frac{\mathrm{d}}{\mathrm{d}s} |s|^p = p |s|^{p - 2} s$. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |r| ^ (p - 2) * r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 r] fun s : ℝ ↦ (-s) ^ p := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      rw [abs_of_neg hs]
    have hneg : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-r) ^ (p - 1) * (-1)) r := by
      have hid := (hasDerivAt_id r).neg
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hr).ne')).comp r hid
    have hd_eq : p * (-r) ^ (p - 1) * (-1) = p * |r| ^ (p - 2) * r := by
      rw [abs_of_neg hr]
      have hsub : (-r) ^ (p - 1) = (-r) ^ (p - 2) * (-r) := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (neg_pos.mpr hr).ne']
      rw [hsub]; ring
    exact (hneg.congr_of_eventuallyEq hev).congr_deriv hd_eq
  · rw [mul_zero, hasDerivAt_iff_tendsto_slope]
    have hslope : slope (fun s : ℝ ↦ |s| ^ p) 0 = fun y ↦ (|y| ^ p) / y := by
      ext y
      rw [slope_def_field, abs_zero, Real.zero_rpow (by linarith), sub_zero, sub_zero]
    rw [hslope]
    have hnorm : Tendsto (fun y : ℝ ↦ |y| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ |y| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le
      have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by rw [h0])
    have hbound : ∀ᶠ y in 𝓝[≠] (0 : ℝ), ‖|y| ^ p / y - 0‖ ≤ |y| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [sub_zero, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
        Real.rpow_sub_one (abs_pos.mpr hy).ne', div_eq_mul_inv]
    exact (squeeze_zero_norm' hbound hnorm).congr'
      (Eventually.of_forall fun y ↦ sub_zero (|y| ^ p / y))
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ p := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [abs_of_pos hs]
    have hpos : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hd_eq : p * r ^ (p - 1) = p * |r| ^ (p - 2) * r := by
      rw [abs_of_pos hr]
      have hsub : r ^ (p - 1) = r ^ (p - 2) * r := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hr.ne']
      rw [hsub]; ring
    exact (hpos.congr_of_eventuallyEq hev).congr_deriv hd_eq

/-- Value of `deriv (fun s ↦ |s| ^ p) r` for `p > 1`. -/
theorem deriv_abs_rpow {p : ℝ} (hp : 1 < p) (r : ℝ) :
    deriv (fun s : ℝ ↦ |s| ^ p) r = p * |r| ^ (p - 2) * r :=
  (hasDerivAt_abs_rpow hp r).deriv

/-- Continuity of $r \mapsto p |r|^{p - 2} r$ on $\mathbb{R}$ for $p > 1$. -/
theorem continuous_mul_abs_rpow_sub_two {p : ℝ} (hp : 1 < p) :
    Continuous (fun r : ℝ ↦ p * |r| ^ (p - 2) * r) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [ContinuousAt, mul_zero]
    have hnorm : Tendsto (fun y : ℝ ↦ p * |y| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ p * |y| ^ (p - 1)) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le)
      have h0 : p * |(0 : ℝ)| ^ (p - 1) = 0 := by simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
      have ht := hc.tendsto 0
      rwa [h0] at ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hle : ∀ y : ℝ, ‖p * |y| ^ (p - 2) * y‖ ≤ p * |y| ^ (p - 1) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul_abs_rpow_sub_two_mul hp y]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hnorm
  · refine (continuousAt_const.mul ?_).mul continuousAt_id
    exact ContinuousAt.rpow continuous_abs.continuousAt continuousAt_const
      (Or.inl (abs_pos.mpr hr).ne')

/-- For $p > 1$, the map $r \mapsto |r|^p$ belongs to $C^1(\mathbb{R})$. -/
theorem contDiff_one_abs_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun r : ℝ ↦ |r| ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_abs_rpow hp r).differentiableAt, ?_⟩
  simpa only [funext (deriv_abs_rpow hp)] using continuous_mul_abs_rpow_sub_two hp

/-- Difference bound for $|r|^p$ ($p > 1$):
$\bigl||a|^p - |b|^p\bigr| \le 2^{p-1} p (|a|^{p-1} + |b|^{p-1}) |a - b|$. -/
theorem abs_rpow_sub_abs_rpow_le {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    |(|a| ^ p - |b| ^ p)| ≤ 2 ^ (p - 1) * p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have h2_ge_one : (1 : ℝ) ≤ 2 ^ (p - 1) := Real.one_le_rpow one_le_two hp1
  have hstep : |(|a| ^ p - |b| ^ p)| ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := by
    wlog hab : |b| ≤ |a| generalizing a b
    · rw [abs_sub_comm (|a| ^ p), abs_sub_comm a b, add_comm (|a| ^ (p - 1))]
      exact this b a (le_of_not_ge hab)
    have hdiff_nonneg : 0 ≤ |a| ^ p - |b| ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hab hp0.le)
    rw [abs_of_nonneg hdiff_nonneg]
    have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hp.le (abs_nonneg b) (abs_nonneg a)
    have h1 : |a| ^ p - |b| ^ p ≤ p * |a| ^ (p - 1) * (|a| - |b|) := by linarith
    have ha_le : |a| ^ (p - 1) ≤ |a| ^ (p - 1) + |b| ^ (p - 1) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) _)
    have hab_tri : |a| - |b| ≤ |a - b| := abs_sub_abs_le_abs_sub a b
    have hpa : 0 ≤ p * |a| ^ (p - 1) := mul_nonneg hp0.le (Real.rpow_nonneg (abs_nonneg a) _)
    calc |a| ^ p - |b| ^ p
        ≤ p * |a| ^ (p - 1) * (|a| - |b|) := h1
      _ ≤ p * |a| ^ (p - 1) * |a - b| := mul_le_mul_of_nonneg_left hab_tri hpa
      _ ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hp0.le) (abs_nonneg _)
  have hnonneg : 0 ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| :=
    mul_nonneg (mul_nonneg hp0.le (add_nonneg (Real.rpow_nonneg (abs_nonneg a) _)
      (Real.rpow_nonneg (abs_nonneg b) _))) (abs_nonneg _)
  calc |(|a| ^ p - |b| ^ p)|
      ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := hstep
    _ = 1 * (p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b|) := (one_mul _).symm
    _ ≤ 2 ^ (p - 1) * (p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b|) :=
        mul_le_mul_of_nonneg_right h2_ge_one hnonneg
    _ = 2 ^ (p - 1) * p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := by ring

/-- Difference bound for $|r|^{p - 2} r$ when $p \ge 2$:
$\bigl||a|^{p-2} a - |b|^{p-2} b\bigr| \le (p - 1) 2^{p - 2} (|a|^{p-2} + |b|^{p-2}) |a - b|$. -/
theorem abs_signed_rpow_sub_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)| ≤
      (p - 1) * 2 ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b| := by
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have h2_ge_one : (1 : ℝ) ≤ 2 ^ (p - 2) := Real.one_le_rpow one_le_two hp2
  have hstep : |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)| ≤
      (p - 1) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b| := by
    let ψ : ℝ → ℝ := fun r ↦ |r| ^ (p - 2) * r
    have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ ((p - 1) * |r| ^ (p - 2)) r := by
      intro r
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · have hev : ψ =ᶠ[𝓝 r] fun s : ℝ ↦ -((-s) ^ (p - 1)) := by
          filter_upwards [Iio_mem_nhds hr] with s hs
          dsimp [ψ]
          rw [abs_of_neg hs]
          have hs' : (-s) ^ (p - 2) * (-s) = (-s) ^ (p - 1) := by
            rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (neg_pos.mpr hs).ne']
          linarith [hs']
        have hneg : HasDerivAt (fun s : ℝ ↦ -((-s) ^ (p - 1)))
            (-((p - 1) * (-r) ^ (p - 2) * (-1))) r := by
          have hid := (hasDerivAt_id r).neg
          have hp_eq : p - 1 - 1 = p - 2 := by ring
          have hpow := (Real.hasDerivAt_rpow_const (p := p - 1)
            (Or.inl (neg_pos.mpr hr).ne')).comp r hid
          rw [hp_eq] at hpow
          exact hpow.neg
        have hd_eq : -((p - 1) * (-r) ^ (p - 2) * (-1)) = (p - 1) * |r| ^ (p - 2) := by
          rw [abs_of_neg hr]; ring
        exact (hneg.congr_of_eventuallyEq hev).congr_deriv hd_eq
      · rcases hp.eq_or_lt with h2 | h2
        · have hψ_eq : ψ = id := by ext s; simp [ψ, ← h2]
          have hd_eq : (p - 1) * |(0 : ℝ)| ^ (p - 2) = 1 := by rw [← h2]; norm_num
          rw [hψ_eq, hd_eq]
          exact hasDerivAt_id 0
        · rw [hasDerivAt_iff_tendsto_slope]
          have hp2_pos : 0 < p - 2 := sub_pos.mpr h2
          have hslope : slope ψ 0 = fun y ↦ |y| ^ (p - 2) := by
            ext y
            by_cases hy : y = 0
            · subst hy; simp [ψ, Real.zero_rpow hp2_pos.ne']
            · simp [ψ, slope_def_field, hy]
          rw [hslope]
          have hc : Continuous (fun y : ℝ ↦ |y| ^ (p - 2)) :=
            continuous_abs.rpow_const fun _ ↦ Or.inr hp2
          have h0 : |(0 : ℝ)| ^ (p - 2) = 0 := by simp [Real.zero_rpow hp2_pos.ne']
          have h0' : (p - 1) * |(0 : ℝ)| ^ (p - 2) = 0 := by rw [h0, mul_zero]
          have hlim : Tendsto (fun y : ℝ ↦ |y| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) :=
            ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by rw [h0])
          rwa [h0']
      · have hev : ψ =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ (p - 1) := by
          filter_upwards [Ioi_mem_nhds hr] with s hs
          dsimp [ψ]
          rw [abs_of_pos hs, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hs.ne']
        have hpos : HasDerivAt (fun s : ℝ ↦ s ^ (p - 1)) ((p - 1) * r ^ (p - 2)) r := by
          have hp_eq : p - 1 - 1 = p - 2 := by ring
          simpa [hp_eq] using Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hr.ne')
        exact (hpos.congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_pos hr])
    have hbound : ∀ r ∈ uIcc a b, ‖(p - 1) * |r| ^ (p - 2)‖ ≤
        (p - 1) * (|a| ^ (p - 2) + |b| ^ (p - 2)) := by
      intro r hr
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg r) _))]
      have hr_le : |r| ≤ max |a| |b| := by
        rcases le_total a b with hab | hba
        · rw [uIcc_of_le hab] at hr
          exact abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans
            ((neg_abs_le a).trans hr.1), hr.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
        · rw [uIcc_comm, uIcc_of_le hba] at hr
          exact abs_le.mpr ⟨(neg_le_neg (le_max_right |a| |b|)).trans
            ((neg_abs_le b).trans hr.1), hr.2.trans ((le_abs_self a).trans (le_max_left |a| |b|))⟩
      have hpow : |r| ^ (p - 2) ≤ max |a| |b| ^ (p - 2) :=
        Real.rpow_le_rpow (abs_nonneg r) hr_le hp2
      have hmax : max |a| |b| ^ (p - 2) ≤ |a| ^ (p - 2) + |b| ^ (p - 2) := by
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) _)
      exact mul_le_mul_of_nonneg_left (hpow.trans hmax) (by linarith)
    have hmvt := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hψ_deriv r).hasDerivWithinAt) hbound right_mem_uIcc left_mem_uIcc
    simpa [ψ, Real.norm_eq_abs] using hmvt
  have hnonneg : 0 ≤ (p - 1) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b| :=
    mul_nonneg (mul_nonneg (by linarith) (add_nonneg (Real.rpow_nonneg (abs_nonneg a) _)
      (Real.rpow_nonneg (abs_nonneg b) _))) (abs_nonneg _)
  calc |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)|
      ≤ (p - 1) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b| := hstep
    _ = 1 * ((p - 1) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b|) := (one_mul _).symm
    _ ≤ 2 ^ (p - 2) * ((p - 1) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b|) :=
        mul_le_mul_of_nonneg_right h2_ge_one hnonneg
    _ = (p - 1) * 2 ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) * |a - b| := by ring

private lemma rpow_add_le_add_rpow {α u v : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : (u + v) ^ α ≤ u ^ α + v ^ α := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow hα0.ne']
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp [Real.zero_rpow hα0.ne']
  have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
  have h1 : (u / (u + v)) ^ (1 : ℝ) ≤ (u / (u + v)) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hu_pos huv_pos)
      (div_le_one_of_le₀ (by linarith) huv_pos.le) hα1
  have h2 : (v / (u + v)) ^ (1 : ℝ) ≤ (v / (u + v)) ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hv_pos huv_pos)
      (div_le_one_of_le₀ (by linarith) huv_pos.le) hα1
  rw [Real.rpow_one, Real.div_rpow hu huv_pos.le] at h1
  rw [Real.rpow_one, Real.div_rpow hv huv_pos.le] at h2
  have hsum : (u + v) / (u + v) ≤ (u ^ α + v ^ α) / (u + v) ^ α := by
    have heq : (u + v) / (u + v) = u / (u + v) + v / (u + v) := by ring
    have heq2 : (u ^ α + v ^ α) / (u + v) ^ α = u ^ α / (u + v) ^ α + v ^ α / (u + v) ^ α := by
      ring
    linarith
  rw [div_self huv_pos.ne', le_div_iff₀ (Real.rpow_pos_of_pos huv_pos α), one_mul] at hsum
  exact hsum

/-- Difference bound for $|r|^{p - 2} r$ when $1 < p < 2$:
$\bigl||a|^{p-2} a - |b|^{p-2} b\bigr| \le 2 |a - b|^{p - 1}$. -/
theorem abs_signed_rpow_sub_le_of_lt_two {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) (a b : ℝ) :
    |(|a| ^ (p - 2) * a - |b| ^ (p - 2) * b)| ≤ 2 * |a - b| ^ (p - 1) := by
  have hα0 : 0 < p - 1 := sub_pos.mpr hp₁
  have hα1 : p - 1 ≤ 1 := by linarith
  let ψ : ℝ → ℝ := fun r ↦ |r| ^ (p - 2) * r
  have hψ_abs (r : ℝ) : |ψ r| = |r| ^ (p - 1) := abs_abs_rpow_sub_two_mul hp₁ r
  have hψ_nonneg {r : ℝ} (hr : 0 ≤ r) : ψ r = r ^ (p - 1) := by
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [ψ, Real.zero_rpow hα0.ne']
    · dsimp [ψ]
      rw [abs_of_pos hr_pos, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hr_pos.ne']
  have hψ_nonpos {r : ℝ} (hr : r ≤ 0) : ψ r = -((-r) ^ (p - 1)) := by
    rcases hr.eq_or_lt with rfl | hr_neg
    · simp [ψ, Real.zero_rpow hα0.ne']
    · dsimp [ψ]
      rw [abs_of_neg hr_neg]
      have hs' : (-r) ^ (p - 2) * (-r) = (-r) ^ (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (neg_pos.mpr hr_neg).ne']
      linarith [hs']
  change |ψ a - ψ b| ≤ 2 * |a - b| ^ (p - 1)
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm (ψ a), abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases le_or_gt 0 b with hb | hb
  · have ha : 0 ≤ a := hb.trans hab
    rw [hψ_nonneg ha, hψ_nonneg hb]
    have hmono : b ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hb hab hα0.le
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hab)]
    have hsub := rpow_add_le_add_rpow hα0 hα1 hb (sub_nonneg.mpr hab)
    rw [add_sub_cancel] at hsub
    have h1 : a ^ (p - 1) - b ^ (p - 1) ≤ (a - b) ^ (p - 1) := by linarith
    have h2 : (a - b) ^ (p - 1) ≤ 2 * (a - b) ^ (p - 1) :=
      le_mul_of_one_le_left (Real.rpow_nonneg (sub_nonneg.mpr hab) _) one_le_two
    exact h1.trans h2
  · rcases le_or_gt a 0 with ha | ha
    · rw [hψ_nonpos ha, hψ_nonpos hb.le]
      have hneg_le : -a ≤ -b := neg_le_neg hab
      have hmono : (-a) ^ (p - 1) ≤ (-b) ^ (p - 1) :=
        Real.rpow_le_rpow (neg_nonneg.mpr ha) hneg_le hα0.le
      have heq : -((-a) ^ (p - 1)) - -((-b) ^ (p - 1)) = (-b) ^ (p - 1) - (-a) ^ (p - 1) := by ring
      rw [heq, abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hab)]
      have hsub := rpow_add_le_add_rpow hα0 hα1 (neg_nonneg.mpr ha) (sub_nonneg.mpr hab)
      have heq2 : -a + (a - b) = -b := by ring
      rw [heq2] at hsub
      have h1 : (-b) ^ (p - 1) - (-a) ^ (p - 1) ≤ (a - b) ^ (p - 1) := by linarith
      have h2 : (a - b) ^ (p - 1) ≤ 2 * (a - b) ^ (p - 1) :=
        le_mul_of_one_le_left (Real.rpow_nonneg (sub_nonneg.mpr hab) _) one_le_two
      exact h1.trans h2
    · have ha_le : a ≤ a - b := by linarith
      have hb_le : -b ≤ a - b := by linarith
      have h1 : |ψ a| ≤ |a - b| ^ (p - 1) := by
        rw [hψ_abs, abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact Real.rpow_le_rpow ha.le ha_le hα0.le
      have h2 : |ψ b| ≤ |a - b| ^ (p - 1) := by
        rw [hψ_abs, abs_of_neg hb, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact Real.rpow_le_rpow (neg_pos.mpr hb).le hb_le hα0.le
      exact (abs_sub (ψ a) (ψ b)).trans (by linarith)

end PowerNonlinearity

end Papers.arxiv_2306_07070
