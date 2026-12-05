module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Herbert Egger and Michael Mandlmayr,
"On implicit interpolation models for nonlinear anisotropic magnetic material behavior",
arXiv:2311.02380 (v1), https://arxiv.org/abs/2311.02380v1.
Original paper copyright (c) 2023 Herbert Egger and Michael Mandlmayr, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2311_02380/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Signed Power Calculus, Planar Weighted $\ell^n$ Norms, and Closed-Form Anisotropic Models

This module formalizes the signed power calculus (`absPow`, `absPowDeriv`), planar weighted
$\ell^n$ norms (`weightedLpNorm`), contour convexity (`convex_weightedLpSublevel`,
`convex_weightedLinftySublevel`), weighted Hölder and Fenchel–Young duality, and the closed-form
anisotropic magnetic coenergy/energy functionals (`exampleCoenergy`, `exampleEnergy`,
`exampleDualFlux`) and hard-magnetization direction results for `arXiv:2311.02380v1`
(`anisotropic.tex`).

## Main declarations

- **Signed / Absolute Power Calculus**:
  - `MagneticAnisotropy.absPow`, `MagneticAnisotropy.absPowDeriv`,
    `MagneticAnisotropy.hasDerivAt_absPow`, `MagneticAnisotropy.contDiff_one_absPow`,
    `MagneticAnisotropy.not_differentiableAt_absPow_one`,
    `MagneticAnisotropy.hasDerivAt_absPowDeriv`, `MagneticAnisotropy.contDiff_two_absPow`,
    `MagneticAnisotropy.contDiffAt_top_absPow_of_ne_zero`,
    `MagneticAnisotropy.tendsto_deriv_absPowDeriv_nhdsNE_zero`.
- **Planar Weighted $\ell^n$ Norm & Contour Convexity**:
  - `MagneticAnisotropy.weightedLpNorm`, `MagneticAnisotropy.weightedLpNorm_smul`,
    `MagneticAnisotropy.mul_norm_le_weightedLpNorm`,
    `MagneticAnisotropy.weightedLpNorm_le_mul_norm`,
    `MagneticAnisotropy.continuous_weightedLpNorm`, `MagneticAnisotropy.weightedLpNorm_add_le`,
    `MagneticAnisotropy.convexOn_weightedLpNorm`, `MagneticAnisotropy.convex_weightedLpSublevel`,
    `MagneticAnisotropy.convex_weightedLinftySublevel`.
- **Weighted Hölder Inequality, Dual Map, and Closed-Form Functionals**:
  - `MagneticAnisotropy.exampleCoenergy`, `MagneticAnisotropy.exampleEnergy`,
    `MagneticAnisotropy.exampleDualFlux`, `MagneticAnisotropy.exampleDualFlux_of_ne_zero`,
    `MagneticAnisotropy.inner_le_weightedLpNorm_mul`,
    `MagneticAnisotropy.inner_le_exampleCoenergy_add_exampleEnergy`,
    `MagneticAnisotropy.weightedLpNorm_dual_exampleDualFlux`,
    `MagneticAnisotropy.inner_exampleDualFlux`,
    `MagneticAnisotropy.inner_eq_exampleCoenergy_add_exampleEnergy_iff`,
    `MagneticAnisotropy.eq_exampleDualFlux_iff`,
    `MagneticAnisotropy.fenchelConjugate_exampleCoenergy`,
    `MagneticAnisotropy.fenchelConjugate_exampleEnergy`,
    `MagneticAnisotropy.hasGradientAt_exampleCoenergy`,
    `MagneticAnisotropy.gradient_exampleCoenergy`,
    `MagneticAnisotropy.hasGradientAt_exampleEnergy`,
    `MagneticAnisotropy.gradient_exampleEnergy`.
- **Hard-Magnetization Direction**:
  - `MagneticAnisotropy.norm_gradient_exampleEnergy_two_le`,
    `MagneticAnisotropy.norm_gradient_exampleEnergy_two_eq_iff`,
    `MagneticAnisotropy.exists_hard_direction_exampleEnergy`,
    `MagneticAnisotropy.exists_hard_direction_example1`.

## Source correspondence

- `\label{lem:3}` & Section 2.4 (`anisotropic.tex:135–160, 210`): regularity and
  second-derivative blow-up of `t ↦ |t|^n` (`hasDerivAt_absPow`, `contDiff_one_absPow`,
  `hasDerivAt_absPowDeriv`, `contDiff_two_absPow`, `tendsto_deriv_absPowDeriv_nhdsNE_zero`).
- Section 2.5 (`anisotropic.tex:179–181`): convexity of weighted $\ell^n$ and $\ell^\infty$
  sublevel sets (`convex_weightedLpSublevel`, `convex_weightedLinftySublevel`).
- `\label{eq:ex1}` & `\label{eq:ex1b}` (`anisotropic.tex:220–270`): closed-form linear-axis
  anisotropic coenergy/energy models (`exampleCoenergy`, `exampleEnergy`, `exampleDualFlux`),
  Fenchel–Legendre duality (`fenchelConjugate_exampleCoenergy`, `eq_exampleDualFlux_iff`), and
  hard-magnetization direction analysis (`norm_gradient_exampleEnergy_two_eq_iff`,
  `exists_hard_direction_exampleEnergy`).
-/

@[expose] public section

open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2311_02380

namespace MagneticAnisotropy

/-! ### 1. Signed and Absolute Power Calculus -/

/-- The unsigned power function `t ↦ |t| ^ n` on `ℝ`. -/
noncomputable def absPow (n t : ℝ) : ℝ := |t| ^ n

/-- Definitional equation for `absPow`. -/
theorem absPow_def (n t : ℝ) : absPow n t = |t| ^ n := rfl

/-- Evaluation lemma for `absPow`. -/
@[simp, grind =]
theorem absPow_apply (n t : ℝ) : absPow n t = |t| ^ n := rfl

/-- The signed derivative profile `t ↦ n * |t| ^ (n - 1) * Real.sign t` of `absPow n`. -/
noncomputable def absPowDeriv (n t : ℝ) : ℝ := n * |t| ^ (n - 1) * Real.sign t

/-- Definitional equation for `absPowDeriv`. -/
theorem absPowDeriv_def (n t : ℝ) : absPowDeriv n t = n * |t| ^ (n - 1) * Real.sign t := rfl

/-- Evaluation lemma for `absPowDeriv`. -/
@[simp, grind =]
theorem absPowDeriv_apply (n t : ℝ) : absPowDeriv n t = n * |t| ^ (n - 1) * Real.sign t := rfl

private lemma abs_mul_sign (t : ℝ) : |t| * Real.sign t = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
  · simp
  · rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]

private lemma mul_sign (t : ℝ) : t * Real.sign t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
  · simp
  · rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]

private lemma sign_mul_of_pos {r x : ℝ} (hr : 0 < r) : Real.sign (r * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg hr hx)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hr hx)]

private lemma sign_div_of_pos {x c : ℝ} (hc : 0 < c) : Real.sign (x / c) = Real.sign x := by
  simpa [div_eq_inv_mul] using sign_mul_of_pos (inv_pos.mpr hc)

/-- `absPow n` is an even function. -/
theorem absPow_neg (n t : ℝ) : absPow n (-t) = absPow n t := by simp [absPow]

/-- `absPow n` is everywhere nonnegative. -/
theorem absPow_nonneg (n t : ℝ) : 0 ≤ absPow n t := Real.rpow_nonneg (abs_nonneg t) n

/-- For positive exponent `n`, `absPow n 0 = 0`. -/
theorem absPow_zero {n : ℝ} (hn : 0 < n) : absPow n 0 = 0 := by
  simp [absPow, Real.zero_rpow hn.ne']

/-- For positive exponent `n`, `absPow n t` is positive if and only if `t ≠ 0`. -/
theorem absPow_pos_iff {n : ℝ} (hn : 0 < n) {t : ℝ} : 0 < absPow n t ↔ t ≠ 0 :=
  ⟨fun h ht ↦ lt_irrefl (0 : ℝ) (by rwa [ht, absPow_zero hn] at h),
    fun ht ↦ Real.rpow_pos_of_pos (abs_pos.mpr ht) n⟩

/-- `absPowDeriv n` vanishes at `0` for every real exponent `n`. -/
theorem absPowDeriv_zero {n : ℝ} : absPowDeriv n 0 = 0 := by simp [absPowDeriv]

/-- `absPowDeriv n` is an odd function. -/
theorem absPowDeriv_neg (n t : ℝ) : absPowDeriv n (-t) = -absPowDeriv n t := by
  simp [absPowDeriv, Real.sign_neg, mul_neg]

/-- Away from `0`, `absPowDeriv n t` equals `n * |t| ^ (n - 2) * t`. -/
theorem absPowDeriv_eq_of_ne_zero {n t : ℝ} (ht : t ≠ 0) :
    absPowDeriv n t = n * |t| ^ (n - 2) * t := by
  have habs : 0 < |t| := abs_pos.mpr ht
  rw [absPowDeriv_apply, show n - 1 = (n - 2) + 1 by ring, Real.rpow_add habs, Real.rpow_one]
  calc
    n * (|t| ^ (n - 2) * |t|) * Real.sign t = n * |t| ^ (n - 2) * (|t| * Real.sign t) := by ring
    _ = n * |t| ^ (n - 2) * t := by rw [abs_mul_sign]

/-- Away from `0`, `absPowDeriv n t` equals `n * (t ^ 2) ^ (n / 2 - 1) * t`. -/
theorem absPowDeriv_eq_sq_rpow {n t : ℝ} (ht : t ≠ 0) :
    absPowDeriv n t = n * (t ^ 2) ^ (n / 2 - 1) * t := by
  rw [absPowDeriv_eq_of_ne_zero ht, ← sq_abs t, ← Real.rpow_two |t|,
    ← Real.rpow_mul (abs_nonneg t)]
  congr 2; ring_nf

private lemma hasDerivAt_zero_of_abs_le_rpow {f : ℝ → ℝ} (C : ℝ) {α : ℝ} (hα : 1 < α)
    (hf0 : f 0 = 0) (hbound : ∀ x, |f x| ≤ C * |x| ^ α) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpow : Filter.Tendsto (fun x : ℝ ↦ |x| ^ (α - 1)) (nhds 0) (nhds 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ |x| ^ (α - 1)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα1.le).continuousAt
    simpa [Real.zero_rpow hα1.ne'] using hcont.tendsto
  have hlim : Filter.Tendsto (fun x : ℝ ↦ C * |x| ^ (α - 1)) (nhds 0) (nhds 0) := by
    simpa using tendsto_const_nhds.mul hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun x ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun x ↦ ?_
  simp only [sub_zero, hf0, smul_zero, Real.norm_eq_abs]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hα1.ne']
  · have hpos : 0 < |x| := abs_pos.mpr hx
    calc
      |x|⁻¹ * |f x| ≤ |x|⁻¹ * (C * |x| ^ α) :=
        mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hpos.le)
      _ = C * (|x| ^ (-1 : ℝ) * |x| ^ α) := by rw [Real.rpow_neg_one]; ring
      _ = C * |x| ^ (α - 1) := by rw [← Real.rpow_add hpos, neg_add_eq_sub]

/-- For `1 < n`, `absPow n` is everywhere differentiable with derivative `absPowDeriv n`. -/
theorem hasDerivAt_absPow {n : ℝ} (hn : 1 < n) (t : ℝ) :
    HasDerivAt (absPow n) (absPowDeriv n t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : absPow n =ᶠ[nhds t] fun x ↦ (-x) ^ n :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx ↦ by simp [absPow, abs_of_neg hx]
    have hcomp : HasDerivAt (fun x ↦ (-x) ^ n) (n * (-t) ^ (n - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [absPowDeriv, abs_of_neg ht, Real.sign_of_neg ht]
  · rw [absPowDeriv_zero]
    exact hasDerivAt_zero_of_abs_le_rpow 1 hn (absPow_zero (zero_lt_one.trans hn))
      fun x ↦ by simp [absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) n)]
  · have hev : absPow n =ᶠ[nhds t] fun x ↦ x ^ n :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦ by simp [absPow, abs_of_pos hx]
    have hid : HasDerivAt (fun x ↦ x ^ n) (n * t ^ (n - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    refine (hid.congr_of_eventuallyEq hev).congr_deriv ?_
    simp [absPowDeriv, abs_of_pos ht, Real.sign_of_pos ht]

/-- For `1 < n`, `absPowDeriv n` is continuous on `ℝ`. -/
theorem continuous_absPowDeriv {n : ℝ} (hn : 1 < n) : Continuous (absPowDeriv n) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : absPowDeriv n =ᶠ[nhds t] fun x ↦ -(n * (-x) ^ (n - 1)) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx ↦ by
        simp [absPowDeriv, abs_of_neg hx, Real.sign_of_neg hx]
    rw [continuousAt_congr hev]
    exact (continuous_const.mul (continuous_neg.rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr hn.le))).neg.continuousAt
  · have hn1 : 0 < n - 1 := sub_pos.mpr hn
    have hpow : Filter.Tendsto (fun x : ℝ ↦ |x| ^ (n - 1)) (nhds 0) (nhds 0) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ |x| ^ (n - 1)) 0 :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr hn1.le).continuousAt
      simpa [Real.zero_rpow hn1.ne'] using hcont.tendsto
    have hlim : Filter.Tendsto (fun x : ℝ ↦ n * |x| ^ (n - 1)) (nhds 0) (nhds 0) := by
      simpa using tendsto_const_nhds.mul hpow
    rw [ContinuousAt, absPowDeriv_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim ?_ ?_ <;>
      intro x <;>
      have hnn : 0 ≤ n * |x| ^ (n - 1) :=
        mul_nonneg (zero_lt_one.trans hn).le (Real.rpow_nonneg (abs_nonneg x) _) <;>
      rcases Real.sign_apply_eq x with hs | hs | hs <;> simp [absPowDeriv, hs] <;> linarith
  · have hev : absPowDeriv n =ᶠ[nhds t] fun x ↦ n * x ^ (n - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦ by
        simp [absPowDeriv, abs_of_pos hx, Real.sign_of_pos hx]
    rw [continuousAt_congr hev]
    exact (continuous_const.mul (continuous_id.rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr hn.le))).continuousAt

/-- For `1 < n`, `absPow n` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_absPow {n : ℝ} (hn : 1 < n) : ContDiff ℝ 1 (absPow n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_absPow hn t).differentiableAt, ?_⟩
  rw [show deriv (absPow n) = absPowDeriv n from funext fun t ↦ (hasDerivAt_absPow hn t).deriv]
  exact continuous_absPowDeriv hn

/-- The right-hand derivative of `absPow 1 = |·|` at `0` is `1`. -/
theorem hasDerivWithinAt_absPow_one_Ioi : HasDerivWithinAt (absPow 1) 1 (Set.Ioi 0) 0 := by
  refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp [absPow])
  intro x hx; simp [absPow, abs_of_pos hx]

/-- The left-hand derivative of `absPow 1 = |·|` at `0` is `-1`. -/
theorem hasDerivWithinAt_absPow_one_Iio : HasDerivWithinAt (absPow 1) (-1) (Set.Iio 0) 0 := by
  refine (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp [absPow])
  intro x hx; simp [absPow, abs_of_neg hx]

/-- `absPow 1 = |·|` is not differentiable at `0` due to the derivative jump `-1` vs `1`. -/
theorem not_differentiableAt_absPow_one : ¬ DifferentiableAt ℝ (absPow 1) 0 := by
  intro h
  have h1 : derivWithin (absPow 1) (Set.Ioi 0) 0 = 1 :=
    hasDerivWithinAt_absPow_one_Ioi.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have h2 : derivWithin (absPow 1) (Set.Ioi 0) 0 = deriv (absPow 1) 0 :=
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have h3 : derivWithin (absPow 1) (Set.Iio 0) 0 = -1 :=
    hasDerivWithinAt_absPow_one_Iio.derivWithin (uniqueDiffWithinAt_Iio 0)
  have h4 : derivWithin (absPow 1) (Set.Iio 0) 0 = deriv (absPow 1) 0 :=
    h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)
  linarith

/-- Away from `0`, `absPowDeriv n` is differentiable with derivative
`n * (n - 1) * |t| ^ (n - 2)` for any real exponent `n`. -/
theorem hasDerivAt_absPowDeriv_of_ne_zero (n : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (absPowDeriv n) (n * (n - 1) * |t| ^ (n - 2)) t := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · have hev : absPowDeriv n =ᶠ[nhds t] fun x ↦ -(n * (-x) ^ (n - 1)) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht_neg) fun x hx ↦ by
        simp [absPowDeriv, abs_of_neg hx, Real.sign_of_neg hx]
    have hcomp : HasDerivAt (fun x ↦ -(n * (-x) ^ (n - 1)))
        (-(n * ((n - 1) * (-t) ^ (n - 1 - 1) * (-1)))) t :=
      (((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht_neg).ne')).comp t
        (hasDerivAt_neg t)).const_mul n).neg
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht_neg]; ring_nf
  · have hev : absPowDeriv n =ᶠ[nhds t] fun x ↦ n * x ^ (n - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun x hx ↦ by
        simp [absPowDeriv, abs_of_pos hx, Real.sign_of_pos hx]
    have hpos : HasDerivAt (fun x ↦ n * x ^ (n - 1)) (n * ((n - 1) * t ^ (n - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul n
    refine (hpos.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht_pos]; ring_nf

/-- For `2 ≤ n`, `absPowDeriv n` is everywhere differentiable with derivative
`n * (n - 1) * |t| ^ (n - 2)`. -/
theorem hasDerivAt_absPowDeriv {n : ℝ} (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (absPowDeriv n) (n * (n - 1) * |t| ^ (n - 2)) t := by
  rcases ne_or_eq t 0 with ht | rfl
  · exact hasDerivAt_absPowDeriv_of_ne_zero n ht
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · have heq : absPowDeriv 2 = fun x : ℝ ↦ 2 * x := by
        ext x
        rw [absPowDeriv_apply, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc,
          abs_mul_sign]
      rw [heq]
      convert (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ) using 1 <;> norm_num
    · have hn2_pos : 0 < n - 2 := sub_pos.mpr hn2
      rw [abs_zero, Real.zero_rpow hn2_pos.ne', mul_zero]
      refine hasDerivAt_zero_of_abs_le_rpow |n| (α := n - 1) (by linarith) absPowDeriv_zero
        fun x ↦ ?_
      rw [absPowDeriv_apply, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
      have hsign : |Real.sign x| ≤ 1 := by
        rcases Real.sign_apply_eq x with hs | hs | hs <;> simp [hs]
      calc
        |n| * |x| ^ (n - 1) * |Real.sign x| ≤ |n| * |x| ^ (n - 1) * 1 :=
          mul_le_mul_of_nonneg_left hsign
            (mul_nonneg (abs_nonneg n) (Real.rpow_nonneg (abs_nonneg x) _))
        _ = |n| * |x| ^ (n - 1) := mul_one _

/-- For `2 ≤ n`, `absPow n` is twice continuously differentiable (`C²`) on `ℝ`. -/
theorem contDiff_two_absPow {n : ℝ} (hn : 2 ≤ n) : ContDiff ℝ 2 (absPow n) := by
  have hn1 : 1 < n := lt_of_lt_of_le one_lt_two hn
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_absPow hn1 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (absPow n) = absPowDeriv n from funext fun t ↦ (hasDerivAt_absPow hn1 t).deriv,
    contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_absPowDeriv hn t).differentiableAt, ?_⟩
  rw [show deriv (absPowDeriv n) = fun t ↦ n * (n - 1) * |t| ^ (n - 2) from
    funext fun t ↦ (hasDerivAt_absPowDeriv hn t).deriv]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hn))

/-- Away from `0`, `absPow n` is smooth (`C^ω`, hence `C^∞`) for every real exponent `n`. -/
theorem contDiffAt_top_absPow_of_ne_zero (n : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (absPow n) t := by
  rcases ht.lt_or_gt with ht_neg | ht_pos
  · have hev : absPow n =ᶠ[nhds t] fun x ↦ (-x) ^ n :=
      Filter.eventually_of_mem (Iio_mem_nhds ht_neg) fun x hx ↦ by simp [absPow, abs_of_neg hx]
    exact ((Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.mpr ht)).comp t
      contDiffAt_id.neg).congr_of_eventuallyEq hev
  · have hev : absPow n =ᶠ[nhds t] fun x ↦ x ^ n :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun x hx ↦ by simp [absPow, abs_of_pos hx]
    exact (Real.contDiffAt_rpow_const_of_ne ht).congr_of_eventuallyEq hev

/-- For `1 < n < 2`, the second derivative `deriv (absPowDeriv n)` blows up to `+∞` at `0`. -/
theorem tendsto_deriv_absPowDeriv_nhdsNE_zero {n : ℝ} (hn1 : 1 < n) (hn2 : n < 2) :
    Filter.Tendsto (deriv (absPowDeriv n)) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  have heq : deriv (absPowDeriv n) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun t ↦ n * (n - 1) * |t| ^ (n - 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hasDerivAt_absPowDeriv_of_ne_zero n ht).deriv
  rw [Filter.tendsto_congr' heq]
  have hcoeff : 0 < n * (n - 1) := mul_pos (zero_lt_one.trans hn1) (sub_pos.mpr hn1)
  have habs : Filter.Tendsto (fun t : ℝ ↦ |t|) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) := by
    have hcont : ContinuousAt (abs : ℝ → ℝ) 0 := continuous_abs.continuousAt
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact abs_pos.mpr ht
  exact ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hn2)).comp habs).const_mul_atTop hcoeff

/-! ### 2. Planar Weighted $\ell^n$ Gauge / Norm and Contour Convexity -/

/-- The planar weighted $\ell^n$ gauge
`((|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n) ^ (1 / n)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def weightedLpNorm (w₁ w₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n) ^ (1 / n)

/-- Definitional equation for `weightedLpNorm`. -/
theorem weightedLpNorm_def (w₁ w₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm w₁ w₂ n h = ((|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n) ^ (1 / n) := rfl

/-- Evaluation lemma for `weightedLpNorm`. -/
@[simp, grind =]
theorem weightedLpNorm_apply (w₁ w₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm w₁ w₂ n h = ((|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n) ^ (1 / n) := rfl

/-- For positive exponent `n`, `weightedLpNorm w₁ w₂ n 0 = 0`. -/
theorem weightedLpNorm_zero {w₁ w₂ n : ℝ} (hn : 0 < n) : weightedLpNorm w₁ w₂ n 0 = 0 := by
  rw [weightedLpNorm_apply]
  simp [Real.zero_rpow hn.ne', Real.zero_rpow (inv_ne_zero hn.ne')]

/-- `weightedLpNorm` is symmetric under negation. -/
theorem weightedLpNorm_neg (w₁ w₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm w₁ w₂ n (-h) = weightedLpNorm w₁ w₂ n h := by simp [weightedLpNorm]

/-- `weightedLpNorm` is nonnegative for positive weights `w₁, w₂`. -/
theorem weightedLpNorm_nonneg {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : 0 ≤ weightedLpNorm w₁ w₂ n h :=
  Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₁.le) n)
    (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₂.le) n)) _

/-- Raising `weightedLpNorm w₁ w₂ n h` to power `n` recovers
`(|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n`. -/
theorem weightedLpNorm_rpow {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    (weightedLpNorm w₁ w₂ n h) ^ n = (|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n := by
  have hsum : 0 ≤ (|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n :=
    add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₁.le) n)
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₂.le) n)
  rw [weightedLpNorm_apply, ← Real.rpow_mul hsum, one_div_mul_cancel hn.ne', Real.rpow_one]

/-- `weightedLpNorm w₁ w₂ n h = 0` if and only if `h = 0`, for positive weights and exponent. -/
theorem weightedLpNorm_eq_zero_iff {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} : weightedLpNorm w₁ w₂ n h = 0 ↔ h = 0 := by
  constructor
  · intro hz
    have hp : (|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n = 0 := by
      rw [← weightedLpNorm_rpow hw₁ hw₂ hn h, hz, Real.zero_rpow hn.ne']
    have h0_nn : 0 ≤ (|h 0| / w₁) ^ n := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₁.le) n
    have h1_nn : 0 ≤ (|h 1| / w₂) ^ n := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₂.le) n
    have h0_abs : |h 0| / w₁ = 0 :=
      (Real.rpow_eq_zero (div_nonneg (abs_nonneg _) hw₁.le) hn.ne').mp (by linarith)
    have h1_abs : |h 1| / w₂ = 0 :=
      (Real.rpow_eq_zero (div_nonneg (abs_nonneg _) hw₂.le) hn.ne').mp (by linarith)
    have h0 : h 0 = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp h0_abs).resolve_right hw₁.ne')
    have h1 : h 1 = 0 := abs_eq_zero.mp ((div_eq_zero_iff.mp h1_abs).resolve_right hw₂.ne')
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl; exact weightedLpNorm_zero hn

/-- `weightedLpNorm w₁ w₂ n h` is strictly positive if and only if `h ≠ 0`. -/
theorem weightedLpNorm_pos_iff {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} : 0 < weightedLpNorm w₁ w₂ n h ↔ h ≠ 0 :=
  ⟨fun hpos heq ↦ by rw [heq, weightedLpNorm_zero hn] at hpos; exact lt_irrefl 0 hpos,
    fun hne ↦ lt_of_le_of_ne (weightedLpNorm_nonneg hw₁ hw₂ n h)
      (Ne.symm ((weightedLpNorm_eq_zero_iff hw₁ hw₂ hn).not.2 hne))⟩

/-- `weightedLpNorm` is positively and absolutely homogeneous for `0 < w₁, w₂, n`. -/
theorem weightedLpNorm_smul {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (c : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm w₁ w₂ n (c • h) = |c| * weightedLpNorm w₁ w₂ n h := by
  have hsum : 0 ≤ (|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n :=
    add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₁.le) n)
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₂.le) n)
  have hscale : (|(c • h) 0| / w₁) ^ n + (|(c • h) 1| / w₂) ^ n =
      |c| ^ n * ((|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n) := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc,
      Real.mul_rpow (abs_nonneg c) (div_nonneg (abs_nonneg _) _), hw₁.le, hw₂.le]
    ring
  rw [weightedLpNorm_apply, hscale,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) n) hsum,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hn.ne', Real.rpow_one,
    weightedLpNorm_apply]

private lemma norm_fin2_eq (h : EuclideanSpace ℝ (Fin 2)) :
    ‖h‖ = (|h 0| ^ (2 : ℝ) + |h 1| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two]

private lemma weightedLpNorm_const_weights {w n : ℝ} (hw : 0 < w) (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm w w n h = w⁻¹ * (|h 0| ^ n + |h 1| ^ n) ^ (1 / n) := by
  have h01 : 0 ≤ |h 0| ^ n + |h 1| ^ n :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) n) (Real.rpow_nonneg (abs_nonneg _) n)
  rw [weightedLpNorm_apply]
  have hstep : (|h 0| / w) ^ n + (|h 1| / w) ^ n = w⁻¹ ^ n * (|h 0| ^ n + |h 1| ^ n) := by
    rw [div_eq_inv_mul, div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hw.le) (abs_nonneg _),
      Real.mul_rpow (inv_nonneg.mpr hw.le) (abs_nonneg _), mul_add]
  rw [hstep, Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hw.le) n) h01,
    ← Real.rpow_mul (inv_nonneg.mpr hw.le), mul_one_div_cancel hn.ne', Real.rpow_one]

private lemma rpow_two_norm_le_lpn {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    min 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (a ^ n + b ^ n) ^ (1 / n) := by
  rcases le_or_gt n 2 with hn2 | h2n
  · have hge : 1 ≤ (2 : ℝ) ^ (1 / n - 1 / 2) :=
      Real.one_le_rpow one_le_two (sub_nonneg.mpr (one_div_le_one_div_of_le hn hn2))
    rw [min_eq_left hge, one_mul]
    exact Real.rpow_add_rpow_le ha hb hn hn2
  · have hle : (2 : ℝ) ^ (1 / n - 1 / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (sub_nonpos.mpr (one_div_le_one_div_of_le zero_lt_two h2n.le))
    rw [min_eq_right hle]
    have hmean : (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (n / 2) ≤
        (2 : ℝ) ^ (n / 2 - 1) * (a ^ n + b ^ n) := by
      have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
        (f := ![a ^ (2 : ℝ), b ^ (2 : ℝ)]) (p := n / 2) (by linarith)
        (fun i _ ↦ by fin_cases i <;> exact Real.rpow_nonneg (by assumption) _)
      simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      rwa [← Real.rpow_mul ha, ← Real.rpow_mul hb, show (2 : ℝ) * (n / 2) = n by ring] at h
    have hnn : 0 ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hmean (one_div_nonneg.mpr hn.le)
    rw [← Real.rpow_mul hnn, show (n / 2) * (1 / n) = 1 / 2 by field_simp [hn.ne'],
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (add_nonneg (Real.rpow_nonneg ha _)
        (Real.rpow_nonneg hb _)), ← Real.rpow_mul zero_le_two,
      show (n / 2 - 1) * (1 / n) = 1 / 2 - 1 / n by field_simp [hn.ne']] at hpow
    have hpos : 0 < (2 : ℝ) ^ (1 / n - 1 / 2) := Real.rpow_pos_of_pos zero_lt_two _
    calc
      (2 : ℝ) ^ (1 / n - 1 / 2) * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          (2 : ℝ) ^ (1 / n - 1 / 2) *
            ((2 : ℝ) ^ (1 / 2 - 1 / n) * (a ^ n + b ^ n) ^ (1 / n)) :=
        mul_le_mul_of_nonneg_left hpow hpos.le
      _ = ((2 : ℝ) ^ (1 / n - 1 / 2) * (2 : ℝ) ^ (1 / 2 - 1 / n)) *
            (a ^ n + b ^ n) ^ (1 / n) := by ring
      _ = (a ^ n + b ^ n) ^ (1 / n) := by
        rw [← Real.rpow_add zero_lt_two, show (1 / n - 1 / 2) + (1 / 2 - 1 / n) = 0 by ring,
          Real.rpow_zero, one_mul]

private lemma lpn_le_rpow_two_norm {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    (a ^ n + b ^ n) ^ (1 / n) ≤
      max 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rcases le_or_gt n 2 with hn2 | h2n
  · have hge : 1 ≤ (2 : ℝ) ^ (1 / n - 1 / 2) :=
      Real.one_le_rpow one_le_two (sub_nonneg.mpr (one_div_le_one_div_of_le hn hn2))
    rw [max_eq_right hge]
    have hmean :
        (a ^ n + b ^ n) ^ (2 / n) ≤ (2 : ℝ) ^ (2 / n - 1) * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) := by
      have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
        (f := ![a ^ n, b ^ n]) (p := 2 / n) (by rw [one_le_div hn]; exact hn2)
        (fun i _ ↦ by fin_cases i <;> exact Real.rpow_nonneg (by assumption) _)
      simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      rwa [← Real.rpow_mul ha, ← Real.rpow_mul hb,
        show n * (2 / n) = 2 by field_simp [hn.ne']] at h
    have hnn : 0 ≤ a ^ n + b ^ n := add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hmean (one_div_nonneg.mpr zero_le_two)
    rwa [← Real.rpow_mul hnn, show (2 / n) * (1 / 2) = 1 / n by field_simp [hn.ne'],
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (add_nonneg (Real.rpow_nonneg ha _)
        (Real.rpow_nonneg hb _)), ← Real.rpow_mul zero_le_two,
      show (2 / n - 1) * (1 / 2) = 1 / n - 1 / 2 by ring] at hpow
  · have hle : (2 : ℝ) ^ (1 / n - 1 / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (sub_nonpos.mpr (one_div_le_one_div_of_le zero_lt_two h2n.le))
    rw [max_eq_left hle, one_mul]
    exact Real.rpow_add_rpow_le ha hb zero_lt_two h2n.le

/-- Explicit lower equivalence bound between `weightedLpNorm w₁ w₂ n h` and the Euclidean norm
`‖h‖`, valid for all `0 < w₁, w₂, n`. -/
theorem mul_norm_le_weightedLpNorm {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    (max w₁ w₂)⁻¹ * min 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * ‖h‖ ≤ weightedLpNorm w₁ w₂ n h := by
  have hmax : 0 < max w₁ w₂ := lt_of_lt_of_le hw₁ (le_max_left w₁ w₂)
  have hw_le : weightedLpNorm (max w₁ w₂) (max w₁ w₂) n h ≤ weightedLpNorm w₁ w₂ n h := by
    refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hmax.le) n)
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hmax.le) n)) (add_le_add
        (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hmax.le)
          (div_le_div_of_nonneg_left (abs_nonneg _) hw₁ (le_max_left w₁ w₂)) hn.le)
        (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hmax.le)
          (div_le_div_of_nonneg_left (abs_nonneg _) hw₂ (le_max_right w₁ w₂)) hn.le))
      (one_div_nonneg.mpr hn.le)
  rw [weightedLpNorm_const_weights hmax hn h] at hw_le
  calc
    (max w₁ w₂)⁻¹ * min 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * ‖h‖ =
        (max w₁ w₂)⁻¹ * (min 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * ‖h‖) := by ring
    _ ≤ (max w₁ w₂)⁻¹ * (|h 0| ^ n + |h 1| ^ n) ^ (1 / n) := by
        gcongr; rw [norm_fin2_eq]
        exact rpow_two_norm_le_lpn (abs_nonneg _) (abs_nonneg _) hn
    _ ≤ weightedLpNorm w₁ w₂ n h := hw_le

/-- Explicit upper equivalence bound between `weightedLpNorm w₁ w₂ n h` and the Euclidean norm
`‖h‖`, valid for all `0 < w₁, w₂, n`. -/
theorem weightedLpNorm_le_mul_norm {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm w₁ w₂ n h ≤ (min w₁ w₂)⁻¹ * max 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * ‖h‖ := by
  have hmin : 0 < min w₁ w₂ := lt_min hw₁ hw₂
  have hw_le : weightedLpNorm w₁ w₂ n h ≤ weightedLpNorm (min w₁ w₂) (min w₁ w₂) n h := by
    refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₁.le) n)
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₂.le) n)) (add_le_add
        (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hw₁.le)
          (div_le_div_of_nonneg_left (abs_nonneg _) hmin (min_le_left w₁ w₂)) hn.le)
        (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hw₂.le)
          (div_le_div_of_nonneg_left (abs_nonneg _) hmin (min_le_right w₁ w₂)) hn.le))
      (one_div_nonneg.mpr hn.le)
  rw [weightedLpNorm_const_weights hmin hn h] at hw_le
  calc
    weightedLpNorm w₁ w₂ n h ≤ (min w₁ w₂)⁻¹ * (|h 0| ^ n + |h 1| ^ n) ^ (1 / n) := hw_le
    _ ≤ (min w₁ w₂)⁻¹ * (max 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * ‖h‖) := by
        gcongr; rw [norm_fin2_eq]
        exact lpn_le_rpow_two_norm (abs_nonneg _) (abs_nonneg _) hn
    _ = (min w₁ w₂)⁻¹ * max 1 ((2 : ℝ) ^ (1 / n - 1 / 2)) * ‖h‖ := by ring

/-- `weightedLpNorm w₁ w₂ n` is continuous for positive exponent `n`. -/
theorem continuous_weightedLpNorm (w₁ w₂ : ℝ) {n : ℝ} (hn : 0 < n) :
    Continuous (weightedLpNorm w₁ w₂ n) := by
  have hc0 : Continuous fun h : EuclideanSpace ℝ (Fin 2) ↦ (|h 0| / w₁) ^ n :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs.div_const w₁).rpow_const
      fun _ ↦ Or.inr hn.le
  have hc1 : Continuous fun h : EuclideanSpace ℝ (Fin 2) ↦ (|h 1| / w₂) ^ n :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs.div_const w₂).rpow_const
      fun _ ↦ Or.inr hn.le
  exact (hc0.add hc1).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hn.le)

/-- Triangle inequality (Minkowski's inequality) for `weightedLpNorm w₁ w₂ n` when `1 ≤ n`. -/
theorem weightedLpNorm_add_le {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 1 ≤ n)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm w₁ w₂ n (x + y) ≤ weightedLpNorm w₁ w₂ n x + weightedLpNorm w₁ w₂ n y := by
  let p : ℝ≥0∞ := ENNReal.ofReal n
  have hp1 : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hn⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hpt : p.toReal = n := ENNReal.toReal_ofReal hn_pos.le
  let embed : EuclideanSpace ℝ (Fin 2) → PiLp p (fun _ : Fin 2 ↦ ℝ) :=
    fun z ↦ WithLp.toLp p ![z 0 / w₁, z 1 / w₂]
  have hembed_norm : ∀ z, ‖embed z‖ = weightedLpNorm w₁ w₂ n z := by
    intro z
    rw [PiLp.norm_eq_sum (by rw [hpt]; exact hn_pos), hpt, Fin.sum_univ_two]
    simp only [embed, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, abs_div, abs_of_pos hw₁, abs_of_pos hw₂, weightedLpNorm_apply]
  have hembed_add : embed (x + y) = embed x + embed y := by
    ext i; fin_cases i <;> simp [embed, add_div]
  rw [← hembed_norm (x + y), hembed_add, ← hembed_norm x, ← hembed_norm y]
  exact norm_add_le (embed x) (embed y)

/-- For `1 ≤ n` and positive weights, `weightedLpNorm w₁ w₂ n` is convex on `ℝ²`. -/
theorem convexOn_weightedLpNorm {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ (weightedLpNorm w₁ w₂ n) := by
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    weightedLpNorm w₁ w₂ n (a • x + b • y) ≤
        weightedLpNorm w₁ w₂ n (a • x) + weightedLpNorm w₁ w₂ n (b • y) :=
      weightedLpNorm_add_le hw₁ hw₂ hn _ _
    _ = |a| * weightedLpNorm w₁ w₂ n x + |b| * weightedLpNorm w₁ w₂ n y := by
      rw [weightedLpNorm_smul hw₁ hw₂ hn_pos a x, weightedLpNorm_smul hw₁ hw₂ hn_pos b y]
    _ = a • weightedLpNorm w₁ w₂ n x + b • weightedLpNorm w₁ w₂ n y := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]; simp [smul_eq_mul]

/-- For `1 ≤ n` and positive weights, the unit sublevel set of the weighted $\ell^n$ model is
convex. -/
theorem convex_weightedLpSublevel {w₁ w₂ n : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hn : 1 ≤ n) :
    Convex ℝ {h : EuclideanSpace ℝ (Fin 2) | (|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n ≤ 1} := by
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hset : {h : EuclideanSpace ℝ (Fin 2) | (|h 0| / w₁) ^ n + (|h 1| / w₂) ^ n ≤ 1} =
      {h ∈ Set.univ | weightedLpNorm w₁ w₂ n h ≤ 1} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · rw [weightedLpNorm_apply]
      exact Real.rpow_le_one
        (add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₁.le) n)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hw₂.le) n)) hle
        (one_div_nonneg.mpr hn_pos.le)
    · rw [← weightedLpNorm_rpow hw₁ hw₂ hn_pos h]
      exact Real.rpow_le_one (weightedLpNorm_nonneg hw₁ hw₂ n h) hle hn_pos.le
  rw [hset]
  exact (convexOn_weightedLpNorm hw₁ hw₂ hn).convex_le 1

/-- For positive weights, the weighted $\ell^\infty$ box sublevel set is convex (`n = ∞` case). -/
theorem convex_weightedLinftySublevel {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    Convex ℝ {h : EuclideanSpace ℝ (Fin 2) | max (|h 0| / w₁) (|h 1| / w₂) ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, max_le_iff] at hx hy ⊢
  have hcoord (i : Fin 2) (wi : ℝ) (hwi : 0 < wi) (hxi : |x i| / wi ≤ 1) (hyi : |y i| / wi ≤ 1) :
      |(a • x + b • y) i| / wi ≤ 1 := by
    have htri : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      |(a • x + b • y) i| / wi ≤ (a * |x i| + b * |y i|) / wi :=
        div_le_div_of_nonneg_right htri hwi.le
      _ = a * (|x i| / wi) + b * (|y i| / wi) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hxi ha)
          (mul_le_mul_of_nonneg_left hyi hb)
      _ = 1 := by linarith
  exact ⟨hcoord 0 w₁ hw₁ hx.1 hy.1, hcoord 1 w₂ hw₂ hx.2 hy.2⟩

/-! ### 3. Weighted Hölder Inequality, Dual Map, and Closed-Form Functionals -/

/-- Closed-form anisotropic coenergy functional
`w_*(h) = (1 / 2) * (weightedLpNorm c₁ c₂ n h) ^ 2`. -/
noncomputable def exampleCoenergy (c₁ c₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (weightedLpNorm c₁ c₂ n h) ^ 2

/-- Definitional equation for `exampleCoenergy`. -/
theorem exampleCoenergy_def (c₁ c₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    exampleCoenergy c₁ c₂ n h = (1 / 2 : ℝ) * (weightedLpNorm c₁ c₂ n h) ^ 2 := rfl

/-- Evaluation lemma for `exampleCoenergy`. -/
@[simp, grind =]
theorem exampleCoenergy_apply (c₁ c₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    exampleCoenergy c₁ c₂ n h = (1 / 2 : ℝ) * (weightedLpNorm c₁ c₂ n h) ^ 2 := rfl

/-- Closed-form anisotropic energy functional
`w(b) = (1 / 2) * (weightedLpNorm c₁⁻¹ c₂⁻¹ p b) ^ 2`. -/
noncomputable def exampleEnergy (c₁ c₂ p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (weightedLpNorm c₁⁻¹ c₂⁻¹ p b) ^ 2

/-- Definitional equation for `exampleEnergy`. -/
theorem exampleEnergy_def (c₁ c₂ p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    exampleEnergy c₁ c₂ p b = (1 / 2 : ℝ) * (weightedLpNorm c₁⁻¹ c₂⁻¹ p b) ^ 2 := rfl

/-- Evaluation lemma for `exampleEnergy`. -/
@[simp, grind =]
theorem exampleEnergy_apply (c₁ c₂ p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    exampleEnergy c₁ c₂ p b = (1 / 2 : ℝ) * (weightedLpNorm c₁⁻¹ c₂⁻¹ p b) ^ 2 := rfl

/-- `exampleEnergy c₁ c₂ p` coincides with `exampleCoenergy c₁⁻¹ c₂⁻¹ p`. -/
theorem exampleEnergy_eq_exampleCoenergy (c₁ c₂ p : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    exampleEnergy c₁ c₂ p b = exampleCoenergy c₁⁻¹ c₂⁻¹ p b := rfl

/-- `exampleCoenergy` vanishes at `0` for positive exponent `n`. -/
theorem exampleCoenergy_zero {c₁ c₂ n : ℝ} (hn : 0 < n) : exampleCoenergy c₁ c₂ n 0 = 0 := by
  rw [exampleCoenergy_apply, weightedLpNorm_zero hn]
  norm_num

/-- `exampleEnergy` vanishes at `0` for positive exponent `p`. -/
theorem exampleEnergy_zero {c₁ c₂ p : ℝ} (hp : 0 < p) : exampleEnergy c₁ c₂ p 0 = 0 := by
  rw [exampleEnergy_apply, weightedLpNorm_zero hp]
  norm_num

/-- Explicit Legendre–Fenchel dual flux map `∇ w_*(h)` for `exampleCoenergy c₁ c₂ n`. -/
noncomputable def exampleDualFlux (c₁ c₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if h = 0 then 0
  else
    WithLp.toLp 2
      ![(weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 0 / c₁| ^ (n - 1) * Real.sign (h 0) / c₁,
        (weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 1 / c₂| ^ (n - 1) * Real.sign (h 1) / c₂]

/-- Definitional equation for `exampleDualFlux`. -/
theorem exampleDualFlux_def (c₁ c₂ n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    exampleDualFlux c₁ c₂ n h =
      if h = 0 then 0
      else
        WithLp.toLp 2
          ![(weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 0 / c₁| ^ (n - 1) * Real.sign (h 0) / c₁,
            (weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 1 / c₂| ^ (n - 1) * Real.sign (h 1) / c₂] :=
  rfl

/-- `exampleDualFlux` maps `0` to `0`. -/
@[simp]
theorem exampleDualFlux_zero (c₁ c₂ n : ℝ) : exampleDualFlux c₁ c₂ n 0 = 0 := by
  simp [exampleDualFlux]

/-- Away from `0`, `exampleDualFlux` evaluates to the explicit power-weighted vector. -/
theorem exampleDualFlux_of_ne_zero {c₁ c₂ n : ℝ} {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    exampleDualFlux c₁ c₂ n h =
      WithLp.toLp 2
        ![(weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 0 / c₁| ^ (n - 1) * Real.sign (h 0) / c₁,
          (weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 1 / c₂| ^ (n - 1) * Real.sign (h 1) / c₂] := by
  simp [exampleDualFlux, hh]

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma holder_conjugate_of_eq {n p : ℝ} (hn : 1 < n) (hp : p = n / (n - 1)) :
    n.HolderConjugate p :=
  (Real.holderConjugate_iff_eq_conjExponent hn).mpr hp

private lemma conj_exponent_symm {n p : ℝ} (hn : 1 < n) (hp : p = n / (n - 1)) :
    1 < p ∧ n = p / (p - 1) := by
  have hpq := holder_conjugate_of_eq hn hp
  exact ⟨hpq.symm.lt, hpq.symm.conjugate_eq⟩

private lemma exampleDualFlux_coord {c₁ c₂ n : ℝ} {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    (exampleDualFlux c₁ c₂ n h) 0 =
        (weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 0 / c₁| ^ (n - 1) * Real.sign (h 0) / c₁ ∧
      (exampleDualFlux c₁ c₂ n h) 1 =
        (weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |h 1 / c₂| ^ (n - 1) * Real.sign (h 1) / c₂ := by
  simp [exampleDualFlux, hh]

/-- Positive homogeneity of `exampleDualFlux` for `r ≥ 0` and positive parameters. -/
theorem exampleDualFlux_smul_of_nonneg {c₁ c₂ n : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n)
    {r : ℝ} (hr : 0 ≤ r) (h : EuclideanSpace ℝ (Fin 2)) :
    exampleDualFlux c₁ c₂ n (r • h) = r • exampleDualFlux c₁ c₂ n h := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hrh : r • h ≠ 0 := smul_ne_zero hr_pos.ne' hh
  have hN : weightedLpNorm c₁ c₂ n (r • h) = r * weightedLpNorm c₁ c₂ n h := by
    rw [weightedLpNorm_smul hc₁ hc₂ hn_pos r h, abs_of_pos hr_pos]
  have hN_nn : 0 ≤ weightedLpNorm c₁ c₂ n h := weightedLpNorm_nonneg hc₁ hc₂ n h
  have hcoord (x c : ℝ) :
      (weightedLpNorm c₁ c₂ n (r • h)) ^ (2 - n) * |(r * x) / c| ^ (n - 1) *
          Real.sign (r * x) / c =
        r * ((weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |x / c| ^ (n - 1) * Real.sign x / c) := by
    rw [hN, mul_div_assoc r x c, abs_mul, abs_of_pos hr_pos,
      Real.mul_rpow hr_pos.le (abs_nonneg _), Real.mul_rpow hr_pos.le hN_nn,
      sign_mul_of_pos hr_pos]
    have hpow : r ^ (2 - n) * r ^ (n - 1) = r := by
      rw [← Real.rpow_add hr_pos, show (2 - n) + (n - 1) = 1 by ring, Real.rpow_one]
    calc
      r ^ (2 - n) * (weightedLpNorm c₁ c₂ n h) ^ (2 - n) * (r ^ (n - 1) * |x / c| ^ (n - 1)) *
          Real.sign x / c =
          (r ^ (2 - n) * r ^ (n - 1)) *
            ((weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |x / c| ^ (n - 1) * Real.sign x / c) := by
        ring
      _ = r * ((weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |x / c| ^ (n - 1) *
            Real.sign x / c) := by rw [hpow]
  have hc1 := exampleDualFlux_coord (c₁ := c₁) (c₂ := c₂) (n := n) hrh
  have hc2 := exampleDualFlux_coord (c₁ := c₁) (c₂ := c₂) (n := n) hh
  ext i
  fin_cases i
  · simpa [hc1.1, hc2.1] using hcoord (h 0) c₁
  · simpa [hc1.2, hc2.2] using hcoord (h 1) c₂

/-- Weighted planar Hölder inequality pairing `weightedLpNorm c₁ c₂ n` and
`weightedLpNorm c₁⁻¹ c₂⁻¹ p` for conjugate exponents `1 < n`, `p = n / (n - 1)`. -/
theorem inner_le_weightedLpNorm_mul {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n)
    (hp : p = n / (n - 1)) (h b : EuclideanSpace ℝ (Fin 2)) :
    ⟪h, b⟫_ℝ ≤ weightedLpNorm c₁ c₂ n h * weightedLpNorm c₁⁻¹ c₂⁻¹ p b := by
  have hpq := holder_conjugate_of_eq hn hp
  have hinner : ⟪h, b⟫_ℝ = ∑ i : Fin 2, ![h 0 / c₁, h 1 / c₂] i * ![c₁ * b 0, c₂ * b 1] i := by
    rw [inner_fin2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hc₁.ne', hc₂.ne']
  have hhold := Real.inner_le_Lp_mul_Lq Finset.univ ![h 0 / c₁, h 1 / c₂] ![c₁ * b 0, c₂ * b 1] hpq
  rw [← hinner] at hhold
  refine hhold.trans_eq ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_div, abs_mul, abs_of_pos hc₁, abs_of_pos hc₂, weightedLpNorm_apply]
  congr 2; simp [div_eq_mul_inv, mul_comm]

/-- Fenchel–Young inequality between `exampleCoenergy` and `exampleEnergy`. -/
theorem inner_le_exampleCoenergy_add_exampleEnergy {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 1 < n) (hp : p = n / (n - 1)) (h b : EuclideanSpace ℝ (Fin 2)) :
    ⟪h, b⟫_ℝ ≤ exampleCoenergy c₁ c₂ n h + exampleEnergy c₁ c₂ p b := by
  have hmul := inner_le_weightedLpNorm_mul hc₁ hc₂ hn hp h b
  have hsq : weightedLpNorm c₁ c₂ n h * weightedLpNorm c₁⁻¹ c₂⁻¹ p b ≤
      (1 / 2 : ℝ) * (weightedLpNorm c₁ c₂ n h) ^ 2 +
        (1 / 2 : ℝ) * (weightedLpNorm c₁⁻¹ c₂⁻¹ p b) ^ 2 := by
    nlinarith [sq_nonneg (weightedLpNorm c₁ c₂ n h - weightedLpNorm c₁⁻¹ c₂⁻¹ p b)]
  exact hmul.trans (by simpa [exampleCoenergy, exampleEnergy] using hsq)

/-- The dual flux `exampleDualFlux c₁ c₂ n h` preserves the dual weighted norm:
`weightedLpNorm c₁⁻¹ c₂⁻¹ p (exampleDualFlux c₁ c₂ n h) = weightedLpNorm c₁ c₂ n h`. -/
theorem weightedLpNorm_dual_exampleDualFlux {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 1 < n) (hp : p = n / (n - 1)) (h : EuclideanSpace ℝ (Fin 2)) :
    weightedLpNorm c₁⁻¹ c₂⁻¹ p (exampleDualFlux c₁ c₂ n h) = weightedLpNorm c₁ c₂ n h := by
  have hpq := holder_conjugate_of_eq hn hp
  have hn_pos : 0 < n := hpq.pos
  have hp_pos : 0 < p := hpq.symm.pos
  rcases eq_or_ne h 0 with rfl | hh
  · rw [exampleDualFlux_zero, weightedLpNorm_zero hp_pos, weightedLpNorm_zero hn_pos]
  set N := weightedLpNorm c₁ c₂ n h
  have hN : 0 < N := (weightedLpNorm_pos_iff hc₁ hc₂ hn_pos).mpr hh
  have hcoord := exampleDualFlux_coord (c₁ := c₁) (c₂ := c₂) (n := n) hh
  have hterm (x c : ℝ) (hc : 0 < c) :
      (|N ^ (2 - n) * |x / c| ^ (n - 1) * Real.sign x / c| / c⁻¹) ^ p =
        N ^ ((2 - n) * p) * (|x| / c) ^ n := by
    have habs_val : |N ^ (2 - n) * |x / c| ^ (n - 1) * Real.sign x / c| / c⁻¹ =
        N ^ (2 - n) * (|x| / c) ^ (n - 1) * |Real.sign x| := by
      rw [div_inv_eq_mul, abs_div, abs_of_pos hc, div_mul_cancel₀ _ hc.ne', abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hN.le _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_div, abs_of_pos hc]
    rw [habs_val]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow (sub_pos.mpr hn).ne', Real.zero_rpow hn_pos.ne',
        Real.zero_rpow hp_pos.ne']
    · have hsign : |Real.sign x| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero x hx with hs | hs <;> simp [hs]
      rw [hsign, mul_one, Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg
        (div_nonneg (abs_nonneg _) hc.le) _), ← Real.rpow_mul hN.le,
        ← Real.rpow_mul (div_nonneg (abs_nonneg _) hc.le), hpq.sub_one_mul_conj]
  have hexp : (2 - n) * p + n = p := by
    have hmul : (n - 1) * p = n := hpq.sub_one_mul_conj
    linarith
  rw [weightedLpNorm_apply, hcoord.1, hcoord.2, hterm (h 0) c₁ hc₁, hterm (h 1) c₂ hc₂,
    ← mul_add, show (|h 0| / c₁) ^ n + (|h 1| / c₂) ^ n = N ^ n from
      (weightedLpNorm_rpow hc₁ hc₂ hn_pos h).symm,
    ← Real.rpow_add hN, hexp, ← Real.rpow_mul hN.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Pairing `h` with `exampleDualFlux c₁ c₂ n h` attains `(weightedLpNorm c₁ c₂ n h) ^ 2`. -/
theorem inner_exampleDualFlux {c₁ c₂ n : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    ⟪h, exampleDualFlux c₁ c₂ n h⟫_ℝ = (weightedLpNorm c₁ c₂ n h) ^ 2 := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  rcases eq_or_ne h 0 with rfl | hh
  · rw [exampleDualFlux_zero, inner_zero_right, weightedLpNorm_zero hn_pos]; norm_num
  set N := weightedLpNorm c₁ c₂ n h
  have hN : 0 < N := (weightedLpNorm_pos_iff hc₁ hc₂ hn_pos).mpr hh
  have hcoord := exampleDualFlux_coord (c₁ := c₁) (c₂ := c₂) (n := n) hh
  have hterm (x c : ℝ) (hc : 0 < c) :
      x * (N ^ (2 - n) * |x / c| ^ (n - 1) * Real.sign x / c) =
        N ^ (2 - n) * (|x| / c) ^ n := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow hn_pos.ne']
    · have hsign : x * Real.sign x = |x| := mul_sign x
      have hpos : 0 < |x| / c := div_pos (abs_pos.mpr hx) hc
      calc
        x * (N ^ (2 - n) * |x / c| ^ (n - 1) * Real.sign x / c) =
            N ^ (2 - n) * ((|x| / c) ^ (n - 1) * ((x * Real.sign x) / c)) := by
          rw [abs_div, abs_of_pos hc]; ring
        _ = N ^ (2 - n) * ((|x| / c) ^ (n - 1) * (|x| / c)) := by rw [hsign]
        _ = N ^ (2 - n) * (|x| / c) ^ n := by
          congr 1; nth_rw 2 [← Real.rpow_one (|x| / c)]
          rw [← Real.rpow_add hpos, sub_add_cancel]
  rw [inner_fin2, hcoord.1, hcoord.2, hterm (h 0) c₁ hc₁, hterm (h 1) c₂ hc₂, ← mul_add,
    show (|h 0| / c₁) ^ n + (|h 1| / c₂) ^ n = N ^ n from
      (weightedLpNorm_rpow hc₁ hc₂ hn_pos h).symm,
    ← Real.rpow_add hN, show (2 - n) + n = 2 by ring, Real.rpow_two]

private lemma young_eq_coord {n p A : ℝ} (hpq : n.HolderConjugate p) (hA : 0 < A)
    {x₀ x₁ y₀ y₁ : ℝ}
    (hx_sum : |x₀| ^ n + |x₁| ^ n = A ^ n)
    (hy_sum : |y₀| ^ p + |y₁| ^ p = A ^ p)
    (hinner : x₀ * y₀ + x₁ * y₁ = A ^ 2) :
    y₀ = A ^ (2 - n) * |x₀| ^ (n - 1) * Real.sign x₀ ∧
      y₁ = A ^ (2 - n) * |x₁| ^ (n - 1) * Real.sign x₁ := by
  have hnorm_sum (a b r : ℝ) (hs : |a| ^ r + |b| ^ r = A ^ r) :
      |a / A| ^ r + |b / A| ^ r = 1 := by
    simp only [abs_div, abs_of_pos hA, Real.div_rpow (abs_nonneg _) hA.le, ← add_div,
      hs, div_self (Real.rpow_pos_of_pos hA r).ne']
  have hu_sum := hnorm_sum x₀ x₁ n hx_sum
  have hv_sum := hnorm_sum y₀ y₁ p hy_sum
  have huv_sum : (x₀ / A) * (y₀ / A) + (x₁ / A) * (y₁ / A) = 1 := by
    calc
      (x₀ / A) * (y₀ / A) + (x₁ / A) * (y₁ / A) = (x₀ * y₀ + x₁ * y₁) / A ^ 2 := by ring
      _ = 1 := by rw [hinner, div_self (pow_pos hA 2).ne']
  have hy₀ := Real.young_inequality (x₀ / A) (y₀ / A) hpq
  have hy₁ := Real.young_inequality (x₁ / A) (y₁ / A) hpq
  have hsum_eq : (|x₀ / A| ^ n / n + |y₀ / A| ^ p / p) +
      (|x₁ / A| ^ n / n + |y₁ / A| ^ p / p) = 1 := by
    calc
      (|x₀ / A| ^ n / n + |y₀ / A| ^ p / p) + (|x₁ / A| ^ n / n + |y₁ / A| ^ p / p) =
          (|x₀ / A| ^ n + |x₁ / A| ^ n) / n + (|y₀ / A| ^ p + |y₁ / A| ^ p) / p := by ring
      _ = 1 / n + 1 / p := by rw [hu_sum, hv_sum]
      _ = 1 := by simpa using hpq.one_div_add_one_div
  have hsolve (x y : ℝ) (heq : (x / A) * (y / A) = |x / A| ^ n / n + |y / A| ^ p / p) :
      y = A ^ (2 - n) * |x| ^ (n - 1) * Real.sign x := by
    have hmul_le : (x / A) * (y / A) ≤ |x / A| * |y / A| := by rw [← abs_mul]; exact le_abs_self _
    have hyoung_abs := Real.young_inequality_of_nonneg (abs_nonneg (x / A)) (abs_nonneg (y / A)) hpq
    have heq_abs1 : (x / A) * (y / A) = |x / A| * |y / A| := by linarith
    have heq_abs2 : |x / A| * |y / A| = |x / A| ^ n / n + |y / A| ^ p / p := by linarith
    have hpow_eq := (Real.young_inequality_eq_iff_of_nonneg (abs_nonneg _) (abs_nonneg _) hpq).mp
      heq_abs2
    have hpow_abs : |y| ^ p = A ^ (p - n) * |x| ^ n := by
      rw [abs_div, abs_div, abs_of_pos hA, Real.div_rpow (abs_nonneg x) hA.le,
        Real.div_rpow (abs_nonneg y) hA.le, eq_comm,
        div_eq_div_iff (Real.rpow_pos_of_pos hA p).ne' (Real.rpow_pos_of_pos hA n).ne'] at hpow_eq
      refine mul_right_cancel₀ (Real.rpow_pos_of_pos hA n).ne' ?_
      calc
        |y| ^ p * A ^ n = |x| ^ n * A ^ p := hpow_eq
        _ = (A ^ (p - n) * |x| ^ n) * A ^ n := by
          rw [mul_comm (A ^ (p - n)), mul_assoc, ← Real.rpow_add hA, sub_add_cancel]
    have habs_y : |y| = A ^ (2 - n) * |x| ^ (n - 1) := by
      have h1 : |y| = (|y| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (abs_nonneg y), mul_one_div_cancel hpq.symm.ne_zero, Real.rpow_one]
      have he1 : (p - n) * (1 / p) = 2 - n := by
        calc
          (p - n) * (1 / p) = 1 - n / p := by field_simp [hpq.symm.ne_zero]
          _ = 1 - (n - 1) := by rw [hpq.div_conj_eq_sub_one]
          _ = 2 - n := by ring
      have he2 : n * (1 / p) = n - 1 := by rw [← hpq.div_conj_eq_sub_one]; ring
      rw [h1, hpow_abs,
        Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg (abs_nonneg x) _),
        ← Real.rpow_mul hA.le, ← Real.rpow_mul (abs_nonneg x), he1, he2]
    rcases eq_or_ne x 0 with rfl | hx
    · have hy0 : |y| = 0 := by simpa [Real.zero_rpow (sub_pos.mpr hpq.lt).ne'] using habs_y
      simp [abs_eq_zero.mp hy0]
    · have hy_pos : 0 < |y| := by
        rw [habs_y]
        exact mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)
      have hxy_pos : 0 < x * y := by
        have hpos : 0 < (x / A) * (y / A) := by
          rw [heq_abs1]
          exact mul_pos (abs_pos.mpr (div_ne_zero hx hA.ne'))
            (abs_pos.mpr (div_ne_zero (abs_pos.mp hy_pos) hA.ne'))
        have heq_mul : x * y = A ^ 2 * ((x / A) * (y / A)) := by field_simp [hA.ne']
        rw [heq_mul]; exact mul_pos (pow_pos hA 2) hpos
      have hy_sign : Real.sign y = Real.sign x := by
        rcases mul_pos_iff.mp hxy_pos with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
        · rw [Real.sign_of_pos hy', Real.sign_of_pos hx']
        · rw [Real.sign_of_neg hy', Real.sign_of_neg hx']
      calc
        y = |y| * Real.sign y := (abs_mul_sign y).symm
        _ = A ^ (2 - n) * |x| ^ (n - 1) * Real.sign x := by rw [habs_y, hy_sign]
  exact ⟨hsolve x₀ y₀ (by linarith), hsolve x₁ y₁ (by linarith)⟩

/-- Fenchel–Young equality characterization: `⟪h, b⟫_ℝ = w_*(h) + w(b)` if and only if
`b = exampleDualFlux c₁ c₂ n h`. -/
theorem inner_eq_exampleCoenergy_add_exampleEnergy_iff {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hn : 1 < n) (hp : p = n / (n - 1)) (h b : EuclideanSpace ℝ (Fin 2)) :
    ⟪h, b⟫_ℝ = exampleCoenergy c₁ c₂ n h + exampleEnergy c₁ c₂ p b ↔
      b = exampleDualFlux c₁ c₂ n h := by
  have hpq := holder_conjugate_of_eq hn hp
  have hn_pos : 0 < n := hpq.pos
  have hp_pos : 0 < p := hpq.symm.pos
  constructor
  · intro heq
    set A := weightedLpNorm c₁ c₂ n h
    set B := weightedLpNorm c₁⁻¹ c₂⁻¹ p b
    have hmul := inner_le_weightedLpNorm_mul hc₁ hc₂ hn hp h b
    have hAB_eq : A = B := by
      have hle : (A - B) ^ 2 ≤ 0 := by
        change ⟪h, b⟫_ℝ = (1 / 2 : ℝ) * A ^ 2 + (1 / 2 : ℝ) * B ^ 2 at heq
        linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rcases eq_or_ne h 0 with rfl | hh
    · have hB0 : weightedLpNorm c₁⁻¹ c₂⁻¹ p b = 0 := by
        have hA0 : A = 0 := weightedLpNorm_zero hn_pos
        exact hAB_eq.symm.trans hA0
      rw [(weightedLpNorm_eq_zero_iff (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) hp_pos).mp hB0,
        exampleDualFlux_zero]
    · have hA : 0 < A := (weightedLpNorm_pos_iff hc₁ hc₂ hn_pos).mpr hh
      have hx_sum : |h 0 / c₁| ^ n + |h 1 / c₂| ^ n = A ^ n := by
        rw [weightedLpNorm_rpow hc₁ hc₂ hn_pos h, abs_div, abs_div, abs_of_pos hc₁, abs_of_pos hc₂]
      have hy_sum : |c₁ * b 0| ^ p + |c₂ * b 1| ^ p = A ^ p := by
        rw [hAB_eq, weightedLpNorm_rpow (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) hp_pos b]
        simp [abs_mul, abs_of_pos hc₁, abs_of_pos hc₂, div_inv_eq_mul, mul_comm]
      have hinner : (h 0 / c₁) * (c₁ * b 0) + (h 1 / c₂) * (c₂ * b 1) = A ^ 2 := by
        have h' : (h 0 / c₁) * (c₁ * b 0) + (h 1 / c₂) * (c₂ * b 1) = ⟪h, b⟫_ℝ := by
          rw [inner_fin2]; field_simp [hc₁.ne', hc₂.ne']
        rw [h', heq, exampleCoenergy_apply, exampleEnergy_apply]
        change (1 / 2 : ℝ) * A ^ 2 + (1 / 2 : ℝ) * B ^ 2 = A ^ 2
        rw [← hAB_eq]; ring
      have hsol := young_eq_coord hpq hA hx_sum hy_sum hinner
      have hcoord := exampleDualFlux_coord (c₁ := c₁) (c₂ := c₂) (n := n) hh
      ext i
      fin_cases i <;> dsimp
      · rw [hcoord.1, ← sign_div_of_pos hc₁]
        calc
          b 0 = (c₁ * b 0) / c₁ := by field_simp [hc₁.ne']
          _ = A ^ (2 - n) * |h 0 / c₁| ^ (n - 1) * Real.sign (h 0 / c₁) / c₁ := by rw [hsol.1]
      · rw [hcoord.2, ← sign_div_of_pos hc₂]
        calc
          b 1 = (c₂ * b 1) / c₂ := by field_simp [hc₂.ne']
          _ = A ^ (2 - n) * |h 1 / c₂| ^ (n - 1) * Real.sign (h 1 / c₂) / c₂ := by rw [hsol.2]
  · rintro rfl
    rw [inner_exampleDualFlux hc₁ hc₂ hn h, exampleCoenergy_apply, exampleEnergy_apply,
      weightedLpNorm_dual_exampleDualFlux hc₁ hc₂ hn hp h]
    ring

/-- Inversion of the closed-form dual relation:
`b = exampleDualFlux c₁ c₂ n h ↔ h = exampleDualFlux c₁⁻¹ c₂⁻¹ p b`. -/
theorem eq_exampleDualFlux_iff {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n)
    (hp : p = n / (n - 1)) (h b : EuclideanSpace ℝ (Fin 2)) :
    b = exampleDualFlux c₁ c₂ n h ↔ h = exampleDualFlux c₁⁻¹ c₂⁻¹ p b := by
  have ⟨hp1, hn_conj⟩ := conj_exponent_symm hn hp
  rw [← inner_eq_exampleCoenergy_add_exampleEnergy_iff hc₁ hc₂ hn hp h b, real_inner_comm]
  have heq_symm :
      exampleCoenergy c₁ c₂ n h + exampleEnergy c₁ c₂ p b =
        exampleCoenergy c₁⁻¹ c₂⁻¹ p b + exampleEnergy c₁⁻¹ c₂⁻¹ n h := by
    simp only [exampleCoenergy, exampleEnergy, inv_inv]; ring
  rw [heq_symm]
  exact inner_eq_exampleCoenergy_add_exampleEnergy_iff (inv_pos.mpr hc₁) (inv_pos.mpr hc₂)
    hp1 hn_conj b h

/-- `exampleEnergy c₁ c₂ p` is the Legendre–Fenchel conjugate of `exampleCoenergy c₁ c₂ n`. -/
theorem fenchelConjugate_exampleCoenergy {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 1 < n) (hp : p = n / (n - 1)) (b : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun h ↦ (exampleCoenergy c₁ c₂ n h : EReal)) b = (exampleEnergy c₁ c₂ p b : EReal) := by
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le _ fun h ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [inner_le_exampleCoenergy_add_exampleEnergy hc₁ hc₂ hn hp h b]
  · let h₀ := exampleDualFlux c₁⁻¹ c₂⁻¹ p b
    have heq := (eq_exampleDualFlux_iff hc₁ hc₂ hn hp h₀ b).mpr rfl
    have hfy := (inner_eq_exampleCoenergy_add_exampleEnergy_iff hc₁ hc₂ hn hp h₀ b).mpr heq
    have hsub : ((exampleEnergy c₁ c₂ p b : ℝ) : EReal) =
        (innerₗ (EuclideanSpace ℝ (Fin 2)) h₀ b : EReal) -
          (exampleCoenergy c₁ c₂ n h₀ : EReal) := by
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; linarith
    rw [hsub]
    exact TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun h ↦ (exampleCoenergy c₁ c₂ n h : EReal)) h₀ b

/-- `exampleCoenergy c₁ c₂ n` is the Legendre–Fenchel conjugate of `exampleEnergy c₁ c₂ p`. -/
theorem fenchelConjugate_exampleEnergy {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 1 < n) (hp : p = n / (n - 1)) (h : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun b ↦ (exampleEnergy c₁ c₂ p b : EReal)) h = (exampleCoenergy c₁ c₂ n h : EReal) := by
  have ⟨hp1, hn_conj⟩ := conj_exponent_symm hn hp
  simpa [exampleEnergy_eq_exampleCoenergy, inv_inv] using
    fenchelConjugate_exampleCoenergy (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) hp1 hn_conj h

/-- Everywhere differentiability of `exampleCoenergy`: for all `h : EuclideanSpace ℝ (Fin 2)`
(including `h = 0`), `HasGradientAt (exampleCoenergy c₁ c₂ n) (exampleDualFlux c₁ c₂ n h) h`. -/
theorem hasGradientAt_exampleCoenergy {c₁ c₂ n : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 1 < n) (h : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (exampleCoenergy c₁ c₂ n) (exampleDualFlux c₁ c₂ n h) h := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  rcases eq_or_ne h 0 with rfl | hh
  · rw [exampleDualFlux_zero, hasGradientAt_iff_tendsto]
    set C := (min c₁ c₂)⁻¹ * max 1 ((2 : ℝ) ^ (1 / n - 1 / 2))
    have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * C ^ 2 * ‖x‖) 0 :=
      (continuous_const.mul continuous_norm).continuousAt
    have hlim : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * C ^ 2 * ‖x‖)
        (nhds 0) (nhds 0) := by simpa using hcont.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun x ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun x ↦ ?_
    simp only [sub_zero, exampleCoenergy_apply, weightedLpNorm_zero hn_pos, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, inner_zero_left, sub_zero,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_sq]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : (weightedLpNorm c₁ c₂ n x) ^ 2 ≤ (C * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (weightedLpNorm_nonneg hc₁ hc₂ n x)
          (weightedLpNorm_le_mul_norm hc₁ hc₂ hn_pos x) 2
      calc
        ‖x‖⁻¹ * ((1 / 2 : ℝ) * (weightedLpNorm c₁ c₂ n x) ^ 2) ≤
            ‖x‖⁻¹ * ((1 / 2 : ℝ) * (C * ‖x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
            (inv_nonneg.mpr hnorm_pos.le)
        _ = (1 / 2 : ℝ) * C ^ 2 * ‖x‖ := by field_simp [hnorm_pos.ne']
  · let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ absPow n (x 0 / c₁) + absPow n (x 1 / c₂)
    have hco_eq (x : EuclideanSpace ℝ (Fin 2)) :
        exampleCoenergy c₁ c₂ n x = (1 / 2 : ℝ) * (g x) ^ (2 / n) := by
      have hbase : 0 ≤ (|x 0| / c₁) ^ n + (|x 1| / c₂) ^ n :=
        add_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hc₁.le) n)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hc₂.le) n)
      have hg_eq : g x = (|x 0| / c₁) ^ n + (|x 1| / c₂) ^ n := by
        simp [g, absPow, abs_div, abs_of_pos hc₁, abs_of_pos hc₂]
      rw [exampleCoenergy_apply, weightedLpNorm_apply, hg_eq, ← Real.rpow_two,
        ← Real.rpow_mul hbase, show (1 / n : ℝ) * 2 = 2 / n by ring]
    have hg_pos : 0 < g h := by
      have hg_eq : g h = (weightedLpNorm c₁ c₂ n h) ^ n := by
        rw [weightedLpNorm_rpow hc₁ hc₂ hn_pos h]
        simp [g, absPow, abs_div, abs_of_pos hc₁, abs_of_pos hc₂]
      rw [hg_eq]; exact Real.rpow_pos_of_pos ((weightedLpNorm_pos_iff hc₁ hc₂ hn_pos).mpr hh) n
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := c₁⁻¹ • EuclideanSpace.proj 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := c₂⁻¹ • EuclideanSpace.proj 1
    have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / c₁) p₀ h :=
      p₀.hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun x ↦ by simp [p₀, div_eq_inv_mul])
    have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 / c₂) p₁ h :=
      p₁.hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun x ↦ by simp [p₁, div_eq_inv_mul])
    have hg₀ := (hasDerivAt_absPow hn (h 0 / c₁)).comp_hasFDerivAt h hp₀
    have hg₁ := (hasDerivAt_absPow hn (h 1 / c₂)).comp_hasFDerivAt h hp₁
    have houtr : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (2 / n))
        ((1 / 2 : ℝ) * ((2 / n) * (g h) ^ (2 / n - 1))) (g h) :=
      (Real.hasDerivAt_rpow_const (Or.inl hg_pos.ne')).const_mul (1 / 2 : ℝ)
    have hcomp := (houtr.comp_hasFDerivAt h (hg₀.add hg₁)).congr_of_eventuallyEq (.of_forall hco_eq)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    have hN_pow : (g h) ^ (2 / n - 1) = (weightedLpNorm c₁ c₂ n h) ^ (2 - n) := by
      have hg_eq : g h = (weightedLpNorm c₁ c₂ n h) ^ n := by
        rw [weightedLpNorm_rpow hc₁ hc₂ hn_pos h]
        simp [g, absPow, abs_div, abs_of_pos hc₁, abs_of_pos hc₂]
      rw [hg_eq, ← Real.rpow_mul (weightedLpNorm_nonneg hc₁ hc₂ n h),
        show n * (2 / n - 1) = 2 - n by field_simp [hn_pos.ne']]
    have hcoeff (x c : ℝ) (hc : 0 < c) :
        (1 / 2 : ℝ) * ((2 / n) * (g h) ^ (2 / n - 1)) * (absPowDeriv n (x / c) * c⁻¹) =
          (weightedLpNorm c₁ c₂ n h) ^ (2 - n) * |x / c| ^ (n - 1) * Real.sign x / c := by
      rw [hN_pow, absPowDeriv_apply, sign_div_of_pos hc]
      field_simp [hn_pos.ne', hc.ne']
    have hcoord := exampleDualFlux_coord (c₁ := c₁) (c₂ := c₂) (n := n) hh
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, inner_fin2, smul_apply, add_apply,
      smul_eq_mul, p₀, p₁, EuclideanSpace.coe_proj]
    have hc₀ := hcoeff (h 0) c₁ hc₁
    have hc₁' := hcoeff (h 1) c₂ hc₂
    rw [hcoord.1, hcoord.2]
    linear_combination v 0 * hc₀ + v 1 * hc₁'

/-- The gradient of `exampleCoenergy c₁ c₂ n` everywhere equals `exampleDualFlux c₁ c₂ n`. -/
theorem gradient_exampleCoenergy {c₁ c₂ n : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hn : 1 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    gradient (exampleCoenergy c₁ c₂ n) h = exampleDualFlux c₁ c₂ n h :=
  (hasGradientAt_exampleCoenergy hc₁ hc₂ hn h).gradient

/-- Everywhere differentiability of `exampleEnergy`: for all `b : EuclideanSpace ℝ (Fin 2)`,
`HasGradientAt (exampleEnergy c₁ c₂ p) (exampleDualFlux c₁⁻¹ c₂⁻¹ p b) b`. -/
theorem hasGradientAt_exampleEnergy {c₁ c₂ p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 1 < p)
    (b : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (exampleEnergy c₁ c₂ p) (exampleDualFlux c₁⁻¹ c₂⁻¹ p b) b :=
  hasGradientAt_exampleCoenergy (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) hp b

/-- The gradient of `exampleEnergy c₁ c₂ p` everywhere equals `exampleDualFlux c₁⁻¹ c₂⁻¹ p`. -/
theorem gradient_exampleEnergy {c₁ c₂ p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 1 < p)
    (b : EuclideanSpace ℝ (Fin 2)) :
    gradient (exampleEnergy c₁ c₂ p) b = exampleDualFlux c₁⁻¹ c₂⁻¹ p b :=
  (hasGradientAt_exampleEnergy hc₁ hc₂ hp b).gradient

/-! ### 4. Hard-Magnetization Direction Analysis -/

private lemma norm_sq_gradient_exampleEnergy_two {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1) :
    ‖gradient (exampleEnergy c₁ c₂ 2) b‖ ^ 2 = c₁ ^ 4 - (c₁ ^ 4 - c₂ ^ 4) * b 1 ^ 2 := by
  have hb_ne : b ≠ 0 := by intro h0; simp [h0] at hb
  rw [gradient_exampleEnergy hc₁ hc₂ one_lt_two b]
  have hcoord := exampleDualFlux_coord (c₁ := c₁⁻¹) (c₂ := c₂⁻¹) (n := 2) hb_ne
  have h0 : (exampleDualFlux c₁⁻¹ c₂⁻¹ 2 b) 0 = c₁ ^ 2 * b 0 := by
    rw [hcoord.1, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, one_mul,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_inv_eq_mul, div_inv_eq_mul,
      abs_mul, abs_of_pos hc₁]
    calc
      |b 0| * c₁ * Real.sign (b 0) * c₁ = c₁ * c₁ * (|b 0| * Real.sign (b 0)) := by ring
      _ = c₁ ^ 2 * b 0 := by rw [abs_mul_sign]; ring
  have h1 : (exampleDualFlux c₁⁻¹ c₂⁻¹ 2 b) 1 = c₂ ^ 2 * b 1 := by
    rw [hcoord.2, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, one_mul,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, div_inv_eq_mul, div_inv_eq_mul,
      abs_mul, abs_of_pos hc₂]
    calc
      |b 1| * c₂ * Real.sign (b 1) * c₂ = c₂ * c₂ * (|b 1| * Real.sign (b 1)) := by ring
      _ = c₂ ^ 2 * b 1 := by rw [abs_mul_sign]; ring
  have hbnorm : b 0 ^ 2 + b 1 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq b
    rw [hb, one_pow, Fin.sum_univ_two] at this
    exact this.symm
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
  linear_combination c₁ ^ 4 * hbnorm

/-- In the quadratic anisotropic model (`n = 2`, `0 < c₂ < c₁`), the field norm for any unit
flux induction `‖b‖ = 1` satisfies `‖∇ w(b)‖ ≤ c₁ ^ 2`. -/
theorem norm_gradient_exampleEnergy_two_le {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1) :
    ‖gradient (exampleEnergy c₁ c₂ 2) b‖ ≤ c₁ ^ 2 := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hsq : ‖gradient (exampleEnergy c₁ c₂ 2) b‖ ^ 2 ≤ (c₁ ^ 2) ^ 2 := by
    rw [norm_sq_gradient_exampleEnergy_two hc₁ hc₂ hb]
    have h4 : c₂ ^ 4 < c₁ ^ 4 := pow_lt_pow_left₀ hc hc₂.le (by norm_num)
    nlinarith [sq_nonneg (b 1)]
  exact le_of_sq_le_sq hsq (sq_nonneg c₁)

/-- In the quadratic anisotropic model (`n = 2`, `0 < c₂ < c₁`), maximum field strength
`‖∇ w(b)‖ = c₁ ^ 2` on the unit circle `‖b‖ = 1` occurs precisely along the transverse
principal axis `b 1 = 0`. -/
theorem norm_gradient_exampleEnergy_two_eq_iff {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1) :
    ‖gradient (exampleEnergy c₁ c₂ 2) b‖ = c₁ ^ 2 ↔ b 1 = 0 := by
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have h4 : 0 < c₁ ^ 4 - c₂ ^ 4 := sub_pos.mpr (pow_lt_pow_left₀ hc hc₂.le (by norm_num))
  rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg c₁),
    norm_sq_gradient_exampleEnergy_two hc₁ hc₂ hb]
  constructor
  · intro heq
    have hmul : (c₁ ^ 4 - c₂ ^ 4) * b 1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left h4.ne')
  · intro hb1; rw [hb1]; ring

private lemma exists_hard_direction_of_le {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 2 < n) (hp : p = n / (n - 1)) :
    ∃ b : EuclideanSpace ℝ (Fin 2), ‖b‖ = 1 ∧ b 0 ≠ 0 ∧ b 1 ≠ 0 ∧
      c₁ ^ 2 < ‖gradient (exampleEnergy c₁ c₂ p) b‖ := by
  have hn1 : 1 < n := lt_trans one_lt_two hn
  have ⟨hp1, _⟩ := conj_exponent_symm hn1 hp
  have hp_lt_two : p < 2 := by rw [hp, div_lt_iff₀ (sub_pos.mpr hn1)]; linarith
  have hp2 : 0 < 2 - p := sub_pos.mpr hp_lt_two
  have hα : 0 < 4 - 2 * p := by linarith
  set K : ℝ := (c₁ ^ (2 - p) * c₂ ^ p) ^ 2
  have hK : 0 < K := pow_pos (mul_pos (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _)) 2
  set t : ℝ := (K / c₁ ^ 4) ^ (1 / (4 - 2 * p))
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hK (pow_pos hc₁ 4)) _
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, t]
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = t := by simp [v]
  have hv_norm_sq : ‖v‖ ^ 2 = 1 + t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv0, hv1, one_pow]
  have hv_ne : v ≠ 0 := by intro h0; simp [h0] at hv0
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let b : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hb_norm : ‖b‖ = 1 := by simp [b, norm_smul, inv_mul_cancel₀ hv_norm.ne']
  refine ⟨b, hb_norm, by simp [b, hv0, hv_norm.ne'], by simp [b, hv1, hv_norm.ne', ht.ne'], ?_⟩
  rw [gradient_exampleEnergy hc₁ hc₂ hp1 b]
  have hdual_smul : exampleDualFlux c₁⁻¹ c₂⁻¹ p b = ‖v‖⁻¹ • exampleDualFlux c₁⁻¹ c₂⁻¹ p v :=
    exampleDualFlux_smul_of_nonneg (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) hp1
      (inv_nonneg.mpr hv_norm.le) v
  set M := weightedLpNorm c₁⁻¹ c₂⁻¹ p v
  have hM_gt : c₁ < M := by
    have hM_pow : M ^ p = c₁ ^ p + (c₂ * t) ^ p := by
      rw [weightedLpNorm_rpow (inv_pos.mpr hc₁) (inv_pos.mpr hc₂) (zero_lt_one.trans hp1) v,
        hv0, hv1]
      simp [abs_of_pos ht, div_inv_eq_mul, mul_comm]
    have hcp_lt : c₁ ^ p < M ^ p := by
      rw [hM_pow]; exact lt_add_of_pos_right _ (Real.rpow_pos_of_pos (mul_pos hc₂ ht) p)
    exact (Real.rpow_lt_rpow_iff hc₁.le (weightedLpNorm_nonneg (inv_pos.mpr hc₁)
      (inv_pos.mpr hc₂) p v) (zero_lt_one.trans hp1)).mp hcp_lt
  have hM2p : c₁ ^ (2 - p) < M ^ (2 - p) := Real.rpow_lt_rpow hc₁.le hM_gt hp2
  have hcoord := exampleDualFlux_coord (c₁ := c₁⁻¹) (c₂ := c₂⁻¹) (n := p) hv_ne
  have hflux0_gt : c₁ ^ 2 < (exampleDualFlux c₁⁻¹ c₂⁻¹ p v) 0 := by
    rw [hcoord.1, hv0, div_inv_eq_mul, div_inv_eq_mul, one_mul, abs_of_pos hc₁,
      Real.sign_one, mul_one]
    have hc1p : c₁ ^ (p - 1) * c₁ = c₁ ^ p := by
      nth_rw 2 [← Real.rpow_one c₁]; rw [← Real.rpow_add hc₁, sub_add_cancel]
    calc
      c₁ ^ 2 = c₁ ^ (2 - p) * c₁ ^ p := by rw [← Real.rpow_add hc₁, sub_add_cancel, Real.rpow_two]
      _ < M ^ (2 - p) * c₁ ^ p := mul_lt_mul_of_pos_right hM2p (Real.rpow_pos_of_pos hc₁ p)
      _ = M ^ (2 - p) * c₁ ^ (p - 1) * c₁ := by rw [← hc1p]; ring
  have hflux1_gt : c₁ ^ (2 - p) * c₂ ^ p * t ^ (p - 1) < (exampleDualFlux c₁⁻¹ c₂⁻¹ p v) 1 := by
    rw [hcoord.2, hv1, div_inv_eq_mul, div_inv_eq_mul, abs_mul, abs_of_pos ht, abs_of_pos hc₂,
      Real.sign_of_pos ht, mul_one]
    have hc2p : c₂ ^ (p - 1) * c₂ = c₂ ^ p := by
      nth_rw 2 [← Real.rpow_one c₂]; rw [← Real.rpow_add hc₂, sub_add_cancel]
    calc
      c₁ ^ (2 - p) * c₂ ^ p * t ^ (p - 1) = c₁ ^ (2 - p) * (c₂ ^ p * t ^ (p - 1)) := by ring
      _ < M ^ (2 - p) * (c₂ ^ p * t ^ (p - 1)) :=
        mul_lt_mul_of_pos_right hM2p
          (mul_pos (Real.rpow_pos_of_pos hc₂ p) (Real.rpow_pos_of_pos ht (p - 1)))
      _ = M ^ (2 - p) * (t * c₂) ^ (p - 1) * c₂ := by
        rw [Real.mul_rpow ht.le hc₂.le, ← hc2p]; ring
  have hsq1 : K * t ^ (2 * (p - 1)) = c₁ ^ 4 * t ^ 2 := by
    have ht_pow : t ^ (4 - 2 * p) = K / c₁ ^ 4 := by
      dsimp [t]
      rw [← Real.rpow_mul (div_nonneg hK.le (pow_pos hc₁ 4).le),
        one_div_mul_cancel hα.ne', Real.rpow_one]
    have ht_split : t ^ (2 : ℝ) = t ^ (4 - 2 * p) * t ^ (2 * (p - 1)) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc
      K * t ^ (2 * (p - 1)) = c₁ ^ 4 * (K / c₁ ^ 4) * t ^ (2 * (p - 1)) := by
        field_simp [hc₁.ne']
      _ = c₁ ^ 4 * (t ^ (4 - 2 * p) * t ^ (2 * (p - 1))) := by rw [ht_pow]; ring
      _ = c₁ ^ 4 * t ^ 2 := by rw [← ht_split, Real.rpow_two]
  have hv_flux_sq : c₁ ^ 4 * (1 + t ^ 2) < ‖exampleDualFlux c₁⁻¹ c₂⁻¹ p v‖ ^ 2 := by
    have h0_sq : (c₁ ^ 2) ^ 2 < ((exampleDualFlux c₁⁻¹ c₂⁻¹ p v) 0) ^ 2 :=
      pow_lt_pow_left₀ hflux0_gt (sq_nonneg c₁) two_ne_zero
    have h1_nn : 0 ≤ c₁ ^ (2 - p) * c₂ ^ p * t ^ (p - 1) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hc₁.le _) (Real.rpow_nonneg hc₂.le _))
        (Real.rpow_nonneg ht.le _)
    have h1_sq : (c₁ ^ (2 - p) * c₂ ^ p * t ^ (p - 1)) ^ 2 <
        ((exampleDualFlux c₁⁻¹ c₂⁻¹ p v) 1) ^ 2 :=
      pow_lt_pow_left₀ hflux1_gt h1_nn two_ne_zero
    have hK_eq : (c₁ ^ (2 - p) * c₂ ^ p * t ^ (p - 1)) ^ 2 = K * t ^ (2 * (p - 1)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (p - 1)) 2, ← Real.rpow_mul ht.le]
      simp only [K, Nat.cast_ofNat]; ring_nf
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith [h0_sq, h1_sq, hK_eq, hsq1]
  have hb_flux_sq : (c₁ ^ 2) ^ 2 < ‖exampleDualFlux c₁⁻¹ c₂⁻¹ p b‖ ^ 2 := by
    rw [hdual_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm), mul_pow,
      inv_pow, hv_norm_sq, ← div_eq_inv_mul, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    linarith [hv_flux_sq]
  exact (sq_lt_sq₀ (sq_nonneg c₁) (norm_nonneg _)).mp hb_flux_sq

/-- In the superquadratic coenergy regime (`2 < n`, equivalently `1 < p < 2` for `p = n / (n - 1)`),
there exists a unit magnetic flux vector `b` strictly off both principal axes whose corresponding
magnetic field strength exceeds the value along either principal axis. -/
theorem exists_hard_direction_exampleEnergy {c₁ c₂ n p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hn : 2 < n) (hp : p = n / (n - 1)) :
    ∃ b : EuclideanSpace ℝ (Fin 2), ‖b‖ = 1 ∧ b 0 ≠ 0 ∧ b 1 ≠ 0 ∧
      max (c₁ ^ 2) (c₂ ^ 2) < ‖gradient (exampleEnergy c₁ c₂ p) b‖ := by
  rcases le_or_gt c₂ c₁ with hle | hlt
  · obtain ⟨b, hb, hb0, hb1, hgt⟩ := exists_hard_direction_of_le hc₁ hc₂ hn hp
    exact ⟨b, hb, hb0, hb1, by rwa [max_eq_left (pow_le_pow_left₀ hc₂.le hle 2)]⟩
  · obtain ⟨b', hb', hb'0, hb'1, hgt'⟩ := exists_hard_direction_of_le hc₂ hc₁ hn hp
    let swapEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)
    let b := swapEquiv b'
    have hcomp_eq : exampleEnergy c₂ c₁ p = exampleEnergy c₁ c₂ p ∘ swapEquiv := by
      ext x
      simp only [Function.comp_apply, exampleEnergy_apply, weightedLpNorm_apply, swapEquiv,
        LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_swap,
        Fin.isValue]
      have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := rfl
      have hs1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := rfl
      rw [hs0, hs1, add_comm]
    have hgrad : gradient (exampleEnergy c₂ c₁ p) b' =
        swapEquiv.symm (gradient (exampleEnergy c₁ c₂ p) b) := by
      rw [hcomp_eq]
      exact TauCeti.gradient_comp_linearIsometryEquiv_right swapEquiv (exampleEnergy c₁ c₂ p) b'
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · simpa [b] using hb'
    · simpa [b, swapEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
        using hb'1
    · simpa [b, swapEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
        using hb'0
    · rw [max_eq_right (pow_le_pow_left₀ hc₁.le hlt.le 2)]
      simpa [hgrad] using hgt'

/-- Concrete witness for the off-axis hard-magnetization direction with parameters
`c₁ = 2`, `c₂ = 1`, `n = 13 / 3`, and conjugate exponent `p = 13 / 10`. -/
theorem exists_hard_direction_example1 :
    ∃ b : EuclideanSpace ℝ (Fin 2), ‖b‖ = 1 ∧ b 0 ≠ 0 ∧ b 1 ≠ 0 ∧
      (4 : ℝ) < ‖gradient (exampleEnergy 2 1 (13 / 10)) b‖ := by
  obtain ⟨b, hb, hb0, hb1, hgt⟩ := exists_hard_direction_exampleEnergy
    (c₁ := 2) (c₂ := 1) (n := 13 / 3) (p := 13 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨b, hb, hb0, hb1, lt_of_eq_of_lt (by norm_num) hgt⟩

end MagneticAnisotropy

end Papers.arxiv_2311_02380
