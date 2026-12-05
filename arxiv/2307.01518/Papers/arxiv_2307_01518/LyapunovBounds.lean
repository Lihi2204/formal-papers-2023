module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, "Exponential stability of
   Euler-Bernoulli beam under boundary controls in rotation and angular velocity",
   arXiv:2307.01518 (v1), https://arxiv.org/abs/2307.01518v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Papers.arxiv_2307_01518.EnergyDissipation

/-!
# Auxiliary Functional Derivative and Energy Equivalence Bounds (`Section 3`)

This module proves the differential identity for the auxiliary functional `𝒥(t)` (`Lemma-2`),
the one-dimensional Poincaré and boundary-slope inequalities `(14)` and `(17)`, and the two-sided
energy equivalence bounds `-β₀ ℰ(t) ≤ 𝒥(t) ≤ β₁ ℰ(t)` (`Lemma-3`) for `arXiv:2307.01518v1`.

## Main declarations

* `Papers.arxiv_2307_01518.auxFunctional_deriv`: time derivative `d𝒥(t)/dt` (`Lemma-2`, `(10)`).
* `Papers.arxiv_2307_01518.integral_sq_le_fourth_pow_second_deriv`: Poincaré inequality
  `∫₀^ℓ f² ≤ (ℓ⁴ / 4) ∫₀^ℓ (f'')²` for `f(0) = f(ℓ) = 0` (`(14)`).
* `Papers.arxiv_2307_01518.deriv_zero_sq_le_mul_integral_second_deriv`,
  `Papers.arxiv_2307_01518.deriv_right_sq_le_mul_integral_second_deriv`: boundary slope
  estimates `f'(0)² ≤ ℓ ∫₀^ℓ (f'')²` and `f'(ℓ)² ≤ ℓ ∫₀^ℓ (f'')²` (`(17)`).
* `Papers.arxiv_2307_01518.auxFunctional_lower_bound`,
  `Papers.arxiv_2307_01518.auxFunctional_upper_bound`: two-sided Lyapunov equivalence
  `-β₀ ℰ(t) ≤ 𝒥(t) ≤ β₁ ℰ(t)` (`Lemma-3`, `(11)`).

## Source correspondence

* Section 3: `Lemma-2` (`(9)`–`(10)`), Poincaré estimate `(14)`, boundary slope estimates `(17)`,
  `Lemma-3` (`(11)`–`(17)`), and `Remark-3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01518

open MeasureTheory Set Filter Function
open scoped Topology Interval

/-- **Lemma 2** (`Lemma-2`, `(10)`): Time derivative of the auxiliary functional `𝒥(t)` along a
regular solution of `(1)` for `t ∈ [0, T]`. -/
theorem auxFunctional_deriv {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (auxFunctional B u)
      (2 * (∫ x in (0 : ℝ)..B.len, B.mass x * (dt u x t) ^ 2) - 2 * totalEnergy B u t) t := by
  obtain ⟨hT, hu, hu₀, hu₁, hpde, hic, hbc⟩ := hsol
  let F₁ : ℝ → ℝ → ℝ := fun x s ↦ B.mass x * u x s * dt u x s
  have hF₁_cd : ContDiff ℝ 2 (uncurry F₁) := by
    have hm2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ B.mass p.1) := B.mass_contDiff.comp contDiff_fst
    have hu2 : ContDiff ℝ 2 (uncurry u) := hu.of_le (by decide)
    have hdt2 : ContDiff ℝ 2 (uncurry (dt u)) := (contDiff_dt hu).of_le (by decide)
    exact (hm2.mul hu2).mul hdt2
  have hd₁ := hasDerivAt_integral_of_contDiff B.len_pos.le hF₁_cd t
  have hF₁_pt : ∀ x, deriv (fun s ↦ F₁ x s) t =
      B.mass x * (dt u x t) ^ 2 + B.mass x * u x t * dtt u x t := by
    intro x
    have h1 : HasDerivAt (fun s ↦ u x s) (dt u x t) t :=
      ((contDiff_right hu x).differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ dt u x s) (dtt u x t) t :=
      ((contDiff_right (contDiff_dt hu) x).differentiable (by decide) t).hasDerivAt
    have h3 : HasDerivAt (fun s ↦ F₁ x s)
        ((B.mass x * dt u x t) * dt u x t + (B.mass x * u x t) * dtt u x t) t :=
      (h1.const_mul (B.mass x)).mul h2
    rw [h3.deriv]
    ring
  let F₂ : ℝ → ℝ → ℝ := fun x s ↦ B.damping x * (u x s) ^ 2
  have hF₂_cd : ContDiff ℝ 2 (uncurry F₂) := by
    have hμ2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ B.damping p.1) :=
      B.damping_contDiff.comp contDiff_fst
    have hu2 : ContDiff ℝ 2 (uncurry u) := hu.of_le (by decide)
    exact hμ2.mul (hu2.pow 2)
  have hd₂ := (hasDerivAt_integral_of_contDiff B.len_pos.le hF₂_cd t).const_mul (1 / 2 : ℝ)
  have hF₂_pt : ∀ x, deriv (fun s ↦ F₂ x s) t = 2 * (B.damping x * u x t * dt u x t) := by
    intro x
    have h1 : HasDerivAt (fun s ↦ u x s) (dt u x t) t :=
      ((contDiff_right hu x).differentiable (by decide) t).hasDerivAt
    have hsq : HasDerivAt (fun s ↦ (u x s) ^ 2) (2 * u x t * dt u x t) t := by
      simp_rw [sq]
      convert h1.mul h1 using 1; ring
    have h3 : HasDerivAt (fun s ↦ F₂ x s) (B.damping x * (2 * u x t * dt u x t)) t :=
      hsq.const_mul (B.damping x)
    rw [h3.deriv]
    ring
  have hbdL : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * B.kaLeft * (dx u 0 s) ^ 2)
      (B.kaLeft * dx u 0 t * dxt u 0 t) t := by
    have h1 : HasDerivAt (fun s ↦ dx u 0 s) (dxt u 0 t) t :=
      ((contDiff_right (contDiff_dx hu) 0).differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ (dx u 0 s) ^ 2) (2 * dx u 0 t * dxt u 0 t) t := by
      simp_rw [sq]
      convert h1.mul h1 using 1; ring
    convert h2.const_mul ((1 / 2 : ℝ) * B.kaLeft) using 1
    ring
  have hbdR : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * B.kaRight * (dx u B.len s) ^ 2)
      (B.kaRight * dx u B.len t * dxt u B.len t) t := by
    have h1 : HasDerivAt (fun s ↦ dx u B.len s) (dxt u B.len t) t :=
      ((contDiff_right (contDiff_dx hu) B.len).differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ (dx u B.len s) ^ 2) (2 * dx u B.len t * dxt u B.len t) t := by
      simp_rw [sq]
      convert h1.mul h1 using 1; ring
    convert h2.const_mul ((1 / 2 : ℝ) * B.kaRight) using 1
    ring
  have htot := ((hd₁.add hd₂).add hbdL).add hbdR
  have hw_cd : ContDiff ℝ 2 (fun x ↦ u x t) := (contDiff_left hu t).of_le (by decide)
  have hibp := integral_bending_operator_mul_test ⟨hT, hu, hu₀, hu₁, hpde, hic, hbc⟩ ht
    hw_cd (hbc t ht).1 (hbc t ht).2.2.1
  have hdw0 : deriv (fun x ↦ u x t) 0 = dx u 0 t := rfl
  have hdwL : deriv (fun x ↦ u x t) B.len = dx u B.len t := rfl
  have hddw : ∀ x, deriv (deriv (fun y ↦ u y t)) x = dxx u x t := fun _ ↦ rfl
  simp_rw [hdw0, hdwL, hddw] at hibp
  have hpde_int : (∫ x in (0 : ℝ)..B.len, B.mass x * u x t * dtt u x t) +
      (∫ x in (0 : ℝ)..B.len, B.damping x * u x t * dt u x t) =
      -(∫ x in (0 : ℝ)..B.len,
        deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * u x t) := by
    have h0 : (∫ x in (0 : ℝ)..B.len,
        (B.mass x * u x t * dtt u x t + B.damping x * u x t * dt u x t +
          deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * u x t)) = 0 := by
      trans (∫ x in (0 : ℝ)..B.len, (0 : ℝ))
      · refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le B.len_pos.le] at hx
        have hlin := hpde x hx t ht
        calc
          B.mass x * u x t * dtt u x t + B.damping x * u x t * dt u x t +
              deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * u x t
            = (B.mass x * dtt u x t + B.damping x * dt u x t +
                deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x) * u x t := by
              ring
          _ = 0 * u x t := by rw [hlin]
          _ = 0 := zero_mul _
      · exact intervalIntegral.integral_zero
    have hc1 : IntervalIntegrable (fun x ↦ B.mass x * u x t * dtt u x t) volume 0 B.len :=
      ((B.mass_contDiff.continuous.mul (contDiff_left hu t).continuous).mul
        (contDiff_left (contDiff_dtt hu) t).continuous).intervalIntegrable 0 B.len
    have hc2 : IntervalIntegrable (fun x ↦ B.damping x * u x t * dt u x t) volume 0 B.len :=
      ((B.damping_contDiff.continuous.mul (contDiff_left hu t).continuous).mul
        (contDiff_left (contDiff_dt hu) t).continuous).intervalIntegrable 0 B.len
    have hc3 : IntervalIntegrable
        (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * u x t)
        volume 0 B.len := by
      have hf2 : ContDiff ℝ 2 (fun z ↦ B.rigidity z * dxx u z t) :=
        B.rigidity_contDiff.mul (contDiff_left (contDiff_dxx hu) t)
      have hdd : Continuous (deriv (deriv (fun z ↦ B.rigidity z * dxx u z t))) :=
        (contDiff_deriv_one hf2).continuous_deriv le_rfl
      exact (hdd.mul (contDiff_left hu t).continuous).intervalIntegrable 0 B.len
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3,
      intervalIntegral.integral_add hc1 hc2] at h0
    linarith
  have hs1 : (∫ x in (0 : ℝ)..B.len, deriv (fun s ↦ F₁ x s) t) =
      (∫ x in (0 : ℝ)..B.len, B.mass x * (dt u x t) ^ 2) +
      (∫ x in (0 : ℝ)..B.len, B.mass x * u x t * dtt u x t) := by
    simp_rw [hF₁_pt]
    have hi1 : IntervalIntegrable (fun x ↦ B.mass x * (dt u x t) ^ 2) volume 0 B.len :=
      (B.mass_contDiff.continuous.mul
        ((contDiff_left (contDiff_dt hu) t).continuous.pow 2)).intervalIntegrable 0 B.len
    have hi2 : IntervalIntegrable (fun x ↦ B.mass x * u x t * dtt u x t) volume 0 B.len :=
      ((B.mass_contDiff.continuous.mul (contDiff_left hu t).continuous).mul
        (contDiff_left (contDiff_dtt hu) t).continuous).intervalIntegrable 0 B.len
    exact intervalIntegral.integral_add hi1 hi2
  have hs2 : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B.len, deriv (fun s ↦ F₂ x s) t) =
      ∫ x in (0 : ℝ)..B.len, B.damping x * u x t * dt u x t := by
    simp_rw [hF₂_pt]
    rw [intervalIntegral.integral_const_mul]
    ring
  have he_expand : 2 * totalEnergy B u t =
      (∫ x in (0 : ℝ)..B.len, B.mass x * (dt u x t) ^ 2) +
      (∫ x in (0 : ℝ)..B.len, B.rigidity x * (dxx u x t) ^ 2) +
      B.krLeft * (dx u 0 t) ^ 2 + B.krRight * (dx u B.len t) ^ 2 := by
    rw [totalEnergy_def]
    have hi1 : IntervalIntegrable (fun x ↦ B.mass x * (dt u x t) ^ 2) volume 0 B.len :=
      (B.mass_contDiff.continuous.mul
        ((contDiff_left (contDiff_dt hu) t).continuous.pow 2)).intervalIntegrable 0 B.len
    have hi2 : IntervalIntegrable (fun x ↦ B.rigidity x * (dxx u x t) ^ 2) volume 0 B.len :=
      (B.rigidity_contDiff.continuous.mul
        ((contDiff_left (contDiff_dxx hu) t).continuous.pow 2)).intervalIntegrable 0 B.len
    rw [intervalIntegral.integral_add hi1 hi2]
    ring
  convert htot using 1
  · ext s; rfl
  · rw [hs1, hs2]
    have hquad : ∀ x, B.rigidity x * dxx u x t * dxx u x t = B.rigidity x * (dxx u x t) ^ 2 :=
      fun x ↦ by ring
    simp_rw [hquad] at hibp
    linarith

/-- Cauchy-Schwarz inequality for continuous functions on `[a, b]`. -/
theorem integral_mul_sq_le_mul_integral_sq {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x * g x) ^ 2 ≤
      (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  let A := ∫ x in a..b, f x ^ 2
  let M := ∫ x in a..b, f x * g x
  let C := ∫ x in a..b, g x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A + 2 * c * M + C := by
    intro c
    have hnn : 0 ≤ ∫ x in a..b, (c * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hid : (∫ x in a..b, (c * f x + g x) ^ 2) = c ^ 2 * A + 2 * c * M + C := by
      have h1 : IntervalIntegrable (fun x ↦ c ^ 2 * f x ^ 2) volume a b :=
        (continuous_const.mul (hf.pow 2)).intervalIntegrable a b
      have h2 : IntervalIntegrable (fun x ↦ 2 * c * (f x * g x)) volume a b :=
        (continuous_const.mul (hf.mul hg)).intervalIntegrable a b
      have h3 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
        (hg.pow 2).intervalIntegrable a b
      have hpt : (∫ x in a..b, (c * f x + g x) ^ 2) =
          ∫ x in a..b, (c ^ 2 * f x ^ 2 + 2 * c * (f x * g x) + g x ^ 2) :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
      rw [hpt, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  rcases hA.eq_or_lt with hA0 | hApos
  · have hM0 : M = 0 := by
      by_contra hne
      have hspec := hquad (-(C + 1) / (2 * M))
      rw [← hA0, mul_zero, zero_add] at hspec
      have h2M : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 2 * (-(C + 1) / (2 * M)) * M + C = -1 := by
        field_simp
        ring
      linarith
    change M ^ 2 ≤ A * C
    rw [← hA0, hM0]
    norm_num
  · have hspec := hquad (-M / A)
    have hAne : A ≠ 0 := hApos.ne'
    have hcalc : (-M / A) ^ 2 * A + 2 * (-M / A) * M + C = (A * C - M ^ 2) / A := by
      field_simp
      ring
    rw [hcalc] at hspec
    have hnum : 0 ≤ A * C - M ^ 2 := by
      have := (div_nonneg_iff.1 hspec)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    linarith

/-- One-sided Poincaré inequality on `[a, b]` when `f a = 0`. -/
theorem integral_sq_le_half_sq_deriv_left {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hfa : f a = 0) :
    ∫ x in a..b, f x ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ x in a..b, (deriv f x) ^ 2 := by
  have hpt : ∀ x ∈ Icc a b, f x ^ 2 ≤ (x - a) * ∫ s in a..b, (deriv f s) ^ 2 := by
    intro x hx
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.contDiffOn) hx.1
    have hfx : f x = ∫ s in a..x, (1 : ℝ) * deriv f s := by
      simp_rw [one_mul]
      linarith
    have hcs := integral_mul_sq_le_mul_integral_sq hx.1
      (continuous_const (y := (1 : ℝ))) (hf.continuous_deriv le_rfl)
    rw [← hfx] at hcs
    have h1 : (∫ _ in a..x, (1 : ℝ) ^ 2) = x - a := by simp
    have hmono : (∫ s in a..x, (deriv f s) ^ 2) ≤ ∫ s in a..b, (deriv f s) ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ fun s ↦ sq_nonneg (deriv f s))
        (((hf.continuous_deriv le_rfl).pow 2).intervalIntegrable a b)
    rw [h1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hx.1))
  have hint_mono : (∫ x in a..b, f x ^ 2) ≤
      ∫ x in a..b, (x - a) * ∫ s in a..b, (deriv f s) ^ 2 := by
    apply intervalIntegral.integral_mono_on hab
      ((hf.continuous.pow 2).intervalIntegrable a b)
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a b)
    exact hpt
  have hlin : (∫ x in a..b, (x - a)) = (b - a) ^ 2 / 2 := by
    let g : ℝ → ℝ := fun x ↦ (x - a) ^ 2 / 2
    have hg : ContDiff ℝ 1 g := ((contDiff_id.sub contDiff_const).pow 2).div_const 2
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg.contDiffOn hab
    have hdg : ∀ x, deriv g x = x - a := by
      intro x
      have hd1 : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
      have hd2 : HasDerivAt (fun y ↦ (y - a) ^ 2) (2 * (x - a)) x := by
        simp_rw [sq]
        convert hd1.mul hd1 using 1; ring
      dsimp only [g]
      rw [(hd2.div_const 2).deriv]
      ring
    simp_rw [hdg] at hftc
    dsimp only [g] at hftc
    linarith
  rw [intervalIntegral.integral_mul_const, hlin] at hint_mono
  exact hint_mono

/-- One-sided Poincaré inequality on `[a, b]` when `f b = 0`. -/
theorem integral_sq_le_half_sq_deriv_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) (hfb : f b = 0) :
    ∫ x in a..b, f x ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ x in a..b, (deriv f x) ^ 2 := by
  have hpt : ∀ x ∈ Icc a b, f x ^ 2 ≤ (b - x) * ∫ s in a..b, (deriv f s) ^ 2 := by
    intro x hx
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.contDiffOn) hx.2
    have hfx : f x = -(∫ s in x..b, (1 : ℝ) * deriv f s) := by
      simp_rw [one_mul]
      linarith
    have hcs := integral_mul_sq_le_mul_integral_sq hx.2
      (continuous_const (y := (1 : ℝ))) (hf.continuous_deriv le_rfl)
    have hsq : f x ^ 2 = (∫ s in x..b, (1 : ℝ) * deriv f s) ^ 2 := by rw [hfx]; ring
    rw [← hsq] at hcs
    have h1 : (∫ _ in x..b, (1 : ℝ) ^ 2) = b - x := by simp
    have hmono : (∫ s in x..b, (deriv f s) ^ 2) ≤ ∫ s in a..b, (deriv f s) ^ 2 :=
      intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (ae_of_all _ fun s ↦ sq_nonneg (deriv f s))
        (((hf.continuous_deriv le_rfl).pow 2).intervalIntegrable a b)
    rw [h1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hx.2))
  have hint_mono : (∫ x in a..b, f x ^ 2) ≤
      ∫ x in a..b, (b - x) * ∫ s in a..b, (deriv f s) ^ 2 := by
    apply intervalIntegral.integral_mono_on hab
      ((hf.continuous.pow 2).intervalIntegrable a b)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable a b)
    exact hpt
  have hlin : (∫ x in a..b, (b - x)) = (b - a) ^ 2 / 2 := by
    let g : ℝ → ℝ := fun x ↦ -((b - x) ^ 2 / 2)
    have hg : ContDiff ℝ 1 g := (((contDiff_const.sub contDiff_id).pow 2).div_const 2).neg
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hg.contDiffOn hab
    have hdg : ∀ x, deriv g x = b - x := by
      intro x
      have hd1 : HasDerivAt (fun y ↦ b - y) (-1) x := (hasDerivAt_id x).const_sub b
      have hd2 : HasDerivAt (fun y ↦ (b - y) ^ 2) (-2 * (b - x)) x := by
        simp_rw [sq]
        convert hd1.mul hd1 using 1; ring
      have hd3 : HasDerivAt g (b - x) x := by
        convert (hd2.div_const 2).neg using 1
        ring
      exact hd3.deriv
    simp_rw [hdg] at hftc
    dsimp only [g] at hftc
    linarith
  rw [intervalIntegral.integral_mul_const, hlin] at hint_mono
  exact hint_mono

/-- **Poincaré-type inequality `(14)`** and **boundary slope bounds `(17)`**:
For `f ∈ C²(ℝ)` on `[0, ℓ]` (`ℓ > 0`) with `f(0) = f(ℓ) = 0`:
1. `∫₀^ℓ f(x)² dx ≤ (ℓ⁴ / 4) ∫₀^ℓ f''(x)² dx`,
2. `f'(0)² ≤ ℓ ∫₀^ℓ f''(x)² dx`,
3. `f'(ℓ)² ≤ ℓ ∫₀^ℓ f''(x)² dx`. -/
theorem fourth_order_poincare_and_slopes {f : ℝ → ℝ} {len : ℝ} (hlen : 0 < len)
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hfL : f len = 0) :
    (∫ x in (0 : ℝ)..len, f x ^ 2) ≤ (len ^ 4 / 4) * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 ∧
    (deriv f 0) ^ 2 ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 ∧
    (deriv f len) ^ 2 ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
  obtain ⟨x₀, hx₀, hdx₀⟩ := exists_deriv_eq_zero hlen hf.continuous.continuousOn (by rw [hf0, hfL])
  have hdf1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_one hf
  have hddf_cont : Continuous (deriv (deriv f)) := hdf1.continuous_deriv le_rfl
  have h1 := integral_sq_le_half_sq_deriv_right hx₀.1.le hdf1 hdx₀
  have h2 := integral_sq_le_half_sq_deriv_left hx₀.2.le hdf1 hdx₀
  have hsplit : (∫ x in (0 : ℝ)..len, (deriv f x) ^ 2) =
      (∫ x in (0 : ℝ)..x₀, (deriv f x) ^ 2) + (∫ x in x₀..len, (deriv f x) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hdf1.continuous.pow 2).intervalIntegrable 0 x₀)
      ((hdf1.continuous.pow 2).intervalIntegrable x₀ len)).symm
  have hsplit2 : (∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2) =
      (∫ x in (0 : ℝ)..x₀, (deriv (deriv f) x) ^ 2) +
      (∫ x in x₀..len, (deriv (deriv f) x) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hddf_cont.pow 2).intervalIntegrable 0 x₀)
      ((hddf_cont.pow 2).intervalIntegrable x₀ len)).symm
  have hA_nn : 0 ≤ ∫ x in (0 : ℝ)..x₀, (deriv (deriv f) x) ^ 2 :=
    intervalIntegral.integral_nonneg hx₀.1.le fun x _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∫ x in x₀..len, (deriv (deriv f) x) ^ 2 :=
    intervalIntegral.integral_nonneg hx₀.2.le fun x _ ↦ sq_nonneg _
  have hx₀_sq : (x₀ - 0) ^ 2 / 2 ≤ len ^ 2 / 2 := by
    have : x₀ ^ 2 ≤ len ^ 2 := sq_le_sq' (by linarith [hx₀.1]) hx₀.2.le
    linarith
  have hLx₀_sq : (len - x₀) ^ 2 / 2 ≤ len ^ 2 / 2 := by
    have : (len - x₀) ^ 2 ≤ len ^ 2 := sq_le_sq' (by linarith [hx₀.2]) (by linarith [hx₀.1])
    linarith
  have hderiv_sq : (∫ x in (0 : ℝ)..len, (deriv f x) ^ 2) ≤
      (len ^ 2 / 2) * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
    calc
      (∫ x in (0 : ℝ)..len, (deriv f x) ^ 2)
        = (∫ x in (0 : ℝ)..x₀, (deriv f x) ^ 2) + (∫ x in x₀..len, (deriv f x) ^ 2) := hsplit
      _ ≤ ((x₀ - 0) ^ 2 / 2) * (∫ x in (0 : ℝ)..x₀, (deriv (deriv f) x) ^ 2) +
            ((len - x₀) ^ 2 / 2) * (∫ x in x₀..len, (deriv (deriv f) x) ^ 2) := add_le_add h1 h2
      _ ≤ (len ^ 2 / 2) * (∫ x in (0 : ℝ)..x₀, (deriv (deriv f) x) ^ 2) +
            (len ^ 2 / 2) * (∫ x in x₀..len, (deriv (deriv f) x) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hx₀_sq hA_nn)
            (mul_le_mul_of_nonneg_right hLx₀_sq hB_nn)
      _ = (len ^ 2 / 2) * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
          rw [hsplit2]; ring
  have hpoinc0 := integral_sq_le_half_sq_deriv_left hlen.le (hf.of_le (by decide)) hf0
  have hpoinc : (∫ x in (0 : ℝ)..len, f x ^ 2) ≤
      (len ^ 4 / 4) * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
    have hhalf_nn : 0 ≤ (len - 0) ^ 2 / 2 := by positivity
    calc
      (∫ x in (0 : ℝ)..len, f x ^ 2)
        ≤ ((len - 0) ^ 2 / 2) * ∫ x in (0 : ℝ)..len, (deriv f x) ^ 2 := hpoinc0
      _ ≤ ((len - 0) ^ 2 / 2) * ((len ^ 2 / 2) * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2) :=
          mul_le_mul_of_nonneg_left hderiv_sq hhalf_nn
      _ = (len ^ 4 / 4) * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by ring
  have hsl0 : (deriv f 0) ^ 2 ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hdf1.contDiffOn hx₀.1.le
    have hval : deriv f 0 = -(∫ x in (0 : ℝ)..x₀, (1 : ℝ) * deriv (deriv f) x) := by
      simp_rw [one_mul]; linarith
    have hcs := integral_mul_sq_le_mul_integral_sq hx₀.1.le
      (continuous_const (y := (1 : ℝ))) hddf_cont
    have hsq : (deriv f 0) ^ 2 = (∫ x in (0 : ℝ)..x₀, (1 : ℝ) * deriv (deriv f) x) ^ 2 := by
      rw [hval]; ring
    rw [← hsq] at hcs
    have h1 : (∫ _ in (0 : ℝ)..x₀, (1 : ℝ) ^ 2) = x₀ := by simp
    rw [h1] at hcs
    calc
      (deriv f 0) ^ 2
        ≤ x₀ * ∫ x in (0 : ℝ)..x₀, (deriv (deriv f) x) ^ 2 := hcs
      _ ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
          have hle : (∫ x in (0 : ℝ)..x₀, (deriv (deriv f) x) ^ 2) ≤
              ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by linarith
          exact mul_le_mul hx₀.2.le hle hA_nn hlen.le
  have hslL : (deriv f len) ^ 2 ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
    have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc hdf1.contDiffOn hx₀.2.le
    have hval : deriv f len = ∫ x in x₀..len, (1 : ℝ) * deriv (deriv f) x := by
      simp_rw [one_mul]; linarith
    have hcs := integral_mul_sq_le_mul_integral_sq hx₀.2.le
      (continuous_const (y := (1 : ℝ))) hddf_cont
    rw [← hval] at hcs
    have h1 : (∫ _ in x₀..len, (1 : ℝ) ^ 2) = len - x₀ := by simp
    rw [h1] at hcs
    calc
      (deriv f len) ^ 2
        ≤ (len - x₀) * ∫ x in x₀..len, (deriv (deriv f) x) ^ 2 := hcs
      _ ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by
          have hle : (∫ x in x₀..len, (deriv (deriv f) x) ^ 2) ≤
              ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 := by linarith
          exact mul_le_mul (by linarith [hx₀.1]) hle hB_nn hlen.le
  exact ⟨hpoinc, hsl0, hslL⟩

/-- **Inequality `(14)`**: `∫₀^ℓ u(x, t)² dx ≤ (ℓ⁴ / 4) ∫₀^ℓ u_{xx}(x, t)² dx`. -/
theorem integral_sq_le_fourth_pow_second_deriv {f : ℝ → ℝ} {len : ℝ} (hlen : 0 < len)
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hfL : f len = 0) :
    (∫ x in (0 : ℝ)..len, f x ^ 2) ≤
      (len ^ 4 / 4) * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 :=
  (fourth_order_poincare_and_slopes hlen hf hf0 hfL).1

/-- **Inequality `(17)` (left endpoint)**: `f'(0)² ≤ ℓ ∫₀^ℓ f''(x)² dx`. -/
theorem deriv_zero_sq_le_mul_integral_second_deriv {f : ℝ → ℝ} {len : ℝ} (hlen : 0 < len)
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hfL : f len = 0) :
    (deriv f 0) ^ 2 ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 :=
  (fourth_order_poincare_and_slopes hlen hf hf0 hfL).2.1

/-- **Inequality `(17)` (right endpoint)**: `f'(ℓ)² ≤ ℓ ∫₀^ℓ f''(x)² dx`. -/
theorem deriv_right_sq_le_mul_integral_second_deriv {f : ℝ → ℝ} {len : ℝ} (hlen : 0 < len)
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hfL : f len = 0) :
    (deriv f len) ^ 2 ≤ len * ∫ x in (0 : ℝ)..len, (deriv (deriv f) x) ^ 2 :=
  (fourth_order_poincare_and_slopes hlen hf hf0 hfL).2.2

/-- **Lemma 3 (lower and upper bounds, `(11)`)**: Energy equivalence estimates
`-β₀ ℰ(t) ≤ 𝒥(t) ≤ β₁ ℰ(t)` along a regular solution of `(1)` for `t ∈ [0, T]`. -/
theorem auxFunctional_bounds {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    -betaZero B * totalEnergy B u t ≤ auxFunctional B u t ∧
      auxFunctional B u t ≤ betaOne B * totalEnergy B u t := by
  obtain ⟨_, hu, _, _, _, _, hbc⟩ := hsol
  have hf_cd : ContDiff ℝ 2 (fun x ↦ u x t) := (contDiff_left hu t).of_le (by decide)
  obtain ⟨hpoinc, hsl0, hslL⟩ :=
    fourth_order_poincare_and_slopes B.len_pos hf_cd (hbc t ht).1 (hbc t ht).2.2.1
  let K := ∫ x in (0 : ℝ)..B.len, B.mass x * (dt u x t) ^ 2
  let P := ∫ x in (0 : ℝ)..B.len, B.rigidity x * (dxx u x t) ^ 2
  let S := (1 / 2 : ℝ) * B.krLeft * (dx u 0 t) ^ 2 + (1 / 2 : ℝ) * B.krRight * (dx u B.len t) ^ 2
  have hK_nn : 0 ≤ K := intervalIntegral.integral_nonneg B.len_pos.le fun x hx ↦
    mul_nonneg (B.mass_nonneg hx) (sq_nonneg _)
  have hP_nn : 0 ≤ P := intervalIntegral.integral_nonneg B.len_pos.le fun x hx ↦
    mul_nonneg (B.rigidity_nonneg hx) (sq_nonneg _)
  have hS_nn : 0 ≤ S := rigid_motion_boundary_energy_nonneg B u t
  have hE_eq : totalEnergy B u t = (1 / 2 : ℝ) * K + (1 / 2 : ℝ) * P + S := by
    rw [totalEnergy_def]
    have hi1 : IntervalIntegrable (fun x ↦ B.mass x * (dt u x t) ^ 2) volume 0 B.len :=
      (B.mass_contDiff.continuous.mul
        ((contDiff_left (contDiff_dt hu) t).continuous.pow 2)).intervalIntegrable 0 B.len
    have hi2 : IntervalIntegrable (fun x ↦ B.rigidity x * (dxx u x t) ^ 2) volume 0 B.len :=
      (B.rigidity_contDiff.continuous.mul
        ((contDiff_left (contDiff_dxx hu) t).continuous.pow 2)).intervalIntegrable 0 B.len
    dsimp only [K, P, S]
    rw [intervalIntegral.integral_add hi1 hi2]
    ring
  have hdxx_le_P : (∫ x in (0 : ℝ)..B.len, (dxx u x t) ^ 2) ≤ (1 / B.rigidityMin) * P := by
    have hr0 : 0 < B.rigidityMin := B.rigidityMin_pos
    have hpt : (∫ x in (0 : ℝ)..B.len, (dxx u x t) ^ 2) ≤
        ∫ x in (0 : ℝ)..B.len, (1 / B.rigidityMin) * (B.rigidity x * (dxx u x t) ^ 2) := by
      apply intervalIntegral.integral_mono_on B.len_pos.le
        (((contDiff_left (contDiff_dxx hu) t).continuous.pow 2).intervalIntegrable 0 B.len)
        ((continuous_const.mul (B.rigidity_contDiff.continuous.mul
          ((contDiff_left (contDiff_dxx hu) t).continuous.pow 2))).intervalIntegrable 0 B.len)
      intro x hx
      have hrx := (B.rigidity_bounds x hx).1
      have hsq : 0 ≤ (dxx u x t) ^ 2 := sq_nonneg _
      have hmul : B.rigidityMin * (dxx u x t) ^ 2 ≤ B.rigidity x * (dxx u x t) ^ 2 :=
        mul_le_mul_of_nonneg_right hrx hsq
      calc
        (dxx u x t) ^ 2 = (1 / B.rigidityMin) * (B.rigidityMin * (dxx u x t) ^ 2) := by
          field_simp
        _ ≤ (1 / B.rigidityMin) * (B.rigidity x * (dxx u x t) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
    rwa [intervalIntegral.integral_const_mul] at hpt
  have hu_sq_P : (∫ x in (0 : ℝ)..B.len, (u x t) ^ 2) ≤
      (B.len ^ 4 / (4 * B.rigidityMin)) * P := by
    have hr0 := B.rigidityMin_pos
    calc
      (∫ x in (0 : ℝ)..B.len, (u x t) ^ 2)
        ≤ (B.len ^ 4 / 4) * ∫ x in (0 : ℝ)..B.len, (dxx u x t) ^ 2 := hpoinc
      _ ≤ (B.len ^ 4 / 4) * ((1 / B.rigidityMin) * P) :=
          mul_le_mul_of_nonneg_left hdxx_le_P (by positivity)
      _ = (B.len ^ 4 / (4 * B.rigidityMin)) * P := by ring
  have hmu_bound : (∫ x in (0 : ℝ)..B.len, B.mass x * (u x t) ^ 2) ≤
      (B.massMax * B.len ^ 4 / (4 * B.rigidityMin)) * P := by
    have h1 : (∫ x in (0 : ℝ)..B.len, B.mass x * (u x t) ^ 2) ≤
        ∫ x in (0 : ℝ)..B.len, B.massMax * (u x t) ^ 2 := by
      apply intervalIntegral.integral_mono_on B.len_pos.le
        ((B.mass_contDiff.continuous.mul ((contDiff_left hu t).continuous.pow 2)).intervalIntegrable
          0 B.len)
        ((continuous_const.mul ((contDiff_left hu t).continuous.pow 2)).intervalIntegrable 0 B.len)
      intro x hx
      exact mul_le_mul_of_nonneg_right (B.mass_bounds x hx).2 (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h1
    calc
      (∫ x in (0 : ℝ)..B.len, B.mass x * (u x t) ^ 2)
        ≤ B.massMax * ∫ x in (0 : ℝ)..B.len, (u x t) ^ 2 := h1
      _ ≤ B.massMax * ((B.len ^ 4 / (4 * B.rigidityMin)) * P) :=
          mul_le_mul_of_nonneg_left hu_sq_P B.massMax_pos.le
      _ = (B.massMax * B.len ^ 4 / (4 * B.rigidityMin)) * P := by ring
  let eps := betaZero B
  have heps_pos : 0 < eps := betaZero_pos B
  have heps_sq : eps ^ 2 = B.massMax * B.len ^ 4 / (4 * B.rigidityMin) := by
    dsimp only [eps]
    rw [betaZero_def]
    have hdiv_nn : 0 ≤ B.massMax / B.rigidityMin :=
      div_nonneg B.massMax_pos.le B.rigidityMin_pos.le
    calc
      ((B.len ^ 2 / 2) * Real.sqrt (B.massMax / B.rigidityMin)) ^ 2
        = (B.len ^ 4 / 4) * (Real.sqrt (B.massMax / B.rigidityMin)) ^ 2 := by ring
      _ = (B.len ^ 4 / 4) * (B.massMax / B.rigidityMin) := by rw [Real.sq_sqrt hdiv_nn]
      _ = B.massMax * B.len ^ 4 / (4 * B.rigidityMin) := by ring
  have hcross_abs : |∫ x in (0 : ℝ)..B.len, B.mass x * u x t * dt u x t| ≤
      (eps / 2) * (K + P) := by
    have hpt1 : (∫ x in (0 : ℝ)..B.len, B.mass x * u x t * dt u x t) ≤
        ∫ x in (0 : ℝ)..B.len, ((eps / 2) * (B.mass x * (dt u x t) ^ 2) +
          (1 / (2 * eps)) * (B.mass x * (u x t) ^ 2)) := by
      apply intervalIntegral.integral_mono_on B.len_pos.le
        (((B.mass_contDiff.continuous.mul (contDiff_left hu t).continuous).mul
          (contDiff_left (contDiff_dt hu) t).continuous).intervalIntegrable 0 B.len)
        (((continuous_const.mul (B.mass_contDiff.continuous.mul
          ((contDiff_left (contDiff_dt hu) t).continuous.pow 2))).add
          (continuous_const.mul (B.mass_contDiff.continuous.mul
          ((contDiff_left hu t).continuous.pow 2)))).intervalIntegrable 0 B.len)
      intro x hx
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      have hm_nn := B.mass_nonneg hx
      have hsq : 0 ≤ B.mass x * (eps * dt u x t - u x t) ^ 2 :=
        mul_nonneg hm_nn (sq_nonneg _)
      have heps_ne : eps ≠ 0 := heps_pos.ne'
      have hid : B.mass x * u x t * dt u x t =
          (eps / 2) * (B.mass x * (dt u x t) ^ 2) +
            (1 / (2 * eps)) * (B.mass x * (u x t) ^ 2) -
            (1 / (2 * eps)) * (B.mass x * (eps * dt u x t - u x t) ^ 2) := by
        field_simp
        ring
      have hrem : 0 ≤ (1 / (2 * eps)) * (B.mass x * (eps * dt u x t - u x t) ^ 2) :=
        mul_nonneg (by positivity) hsq
      linarith
    have hpt2 : -(∫ x in (0 : ℝ)..B.len, B.mass x * u x t * dt u x t) ≤
        ∫ x in (0 : ℝ)..B.len, ((eps / 2) * (B.mass x * (dt u x t) ^ 2) +
          (1 / (2 * eps)) * (B.mass x * (u x t) ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_mono_on B.len_pos.le
        ((((B.mass_contDiff.continuous.mul (contDiff_left hu t).continuous).mul
          (contDiff_left (contDiff_dt hu) t).continuous).neg).intervalIntegrable 0 B.len)
        (((continuous_const.mul (B.mass_contDiff.continuous.mul
          ((contDiff_left (contDiff_dt hu) t).continuous.pow 2))).add
          (continuous_const.mul (B.mass_contDiff.continuous.mul
          ((contDiff_left hu t).continuous.pow 2)))).intervalIntegrable 0 B.len)
      intro x hx
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
      have hm_nn := B.mass_nonneg hx
      have hsq : 0 ≤ B.mass x * (eps * dt u x t + u x t) ^ 2 :=
        mul_nonneg hm_nn (sq_nonneg _)
      have heps_ne : eps ≠ 0 := heps_pos.ne'
      have hid : -(B.mass x * u x t * dt u x t) =
          (eps / 2) * (B.mass x * (dt u x t) ^ 2) +
            (1 / (2 * eps)) * (B.mass x * (u x t) ^ 2) -
            (1 / (2 * eps)) * (B.mass x * (eps * dt u x t + u x t) ^ 2) := by
        field_simp
        ring
      have hrem : 0 ≤ (1 / (2 * eps)) * (B.mass x * (eps * dt u x t + u x t) ^ 2) :=
        mul_nonneg (by positivity) hsq
      linarith
    have hiA : IntervalIntegrable (fun x ↦ (eps / 2) * (B.mass x * (dt u x t) ^ 2))
        volume 0 B.len :=
      (continuous_const.mul (B.mass_contDiff.continuous.mul
        ((contDiff_left (contDiff_dt hu) t).continuous.pow 2))).intervalIntegrable 0 B.len
    have hiB : IntervalIntegrable (fun x ↦ (1 / (2 * eps)) * (B.mass x * (u x t) ^ 2))
        volume 0 B.len :=
      (continuous_const.mul (B.mass_contDiff.continuous.mul
        ((contDiff_left hu t).continuous.pow 2))).intervalIntegrable 0 B.len
    have hsum_eval : (∫ x in (0 : ℝ)..B.len, ((eps / 2) * (B.mass x * (dt u x t) ^ 2) +
          (1 / (2 * eps)) * (B.mass x * (u x t) ^ 2))) ≤ (eps / 2) * (K + P) := by
      rw [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have hterm2 : (1 / (2 * eps)) * (∫ x in (0 : ℝ)..B.len, B.mass x * (u x t) ^ 2) ≤
          (eps / 2) * P := by
        calc
          (1 / (2 * eps)) * (∫ x in (0 : ℝ)..B.len, B.mass x * (u x t) ^ 2)
            ≤ (1 / (2 * eps)) * ((B.massMax * B.len ^ 4 / (4 * B.rigidityMin)) * P) :=
              mul_le_mul_of_nonneg_left hmu_bound (by positivity)
          _ = (1 / (2 * eps)) * (eps ^ 2 * P) := by rw [heps_sq]
          _ = (eps / 2) * P := by field_simp [heps_pos.ne']
      dsimp only [K]
      linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hlower : -betaZero B * totalEnergy B u t ≤ auxFunctional B u t := by
    have h1 := (abs_le.1 hcross_abs).1
    have hdamp_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..B.len, B.damping x * (u x t) ^ 2 := by
      apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg B.len_pos.le
      intro x hx
      exact mul_nonneg (B.damping_nonneg hx) (sq_nonneg _)
    have hkaL_nn : 0 ≤ (1 / 2 : ℝ) * B.kaLeft * (dx u 0 t) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) B.kaLeft_nonneg) (sq_nonneg _)
    have hkaR_nn : 0 ≤ (1 / 2 : ℝ) * B.kaRight * (dx u B.len t) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) B.kaRight_nonneg) (sq_nonneg _)
    rw [auxFunctional_def, hE_eq]
    have hβ0_nn : 0 ≤ betaZero B := (betaZero_pos B).le
    have hS_term : 0 ≤ betaZero B * S := mul_nonneg hβ0_nn hS_nn
    dsimp only [eps] at h1
    linarith
  have hdamp_bound : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B.len, B.damping x * (u x t) ^ 2) ≤
      (B.dampingMax * B.len ^ 4 / (8 * B.rigidityMin)) * P := by
    have h1 : (∫ x in (0 : ℝ)..B.len, B.damping x * (u x t) ^ 2) ≤
        ∫ x in (0 : ℝ)..B.len, B.dampingMax * (u x t) ^ 2 := by
      apply intervalIntegral.integral_mono_on B.len_pos.le
        ((B.damping_contDiff.continuous.mul
          ((contDiff_left hu t).continuous.pow 2)).intervalIntegrable 0 B.len)
        ((continuous_const.mul ((contDiff_left hu t).continuous.pow 2)).intervalIntegrable 0 B.len)
      intro x hx
      exact mul_le_mul_of_nonneg_right (B.damping_bounds x hx).2 (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h1
    calc
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B.len, B.damping x * (u x t) ^ 2)
        ≤ (1 / 2 : ℝ) * (B.dampingMax * ∫ x in (0 : ℝ)..B.len, (u x t) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (B.dampingMax * ((B.len ^ 4 / (4 * B.rigidityMin)) * P)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_sq_P B.dampingMax_nonneg) (by norm_num)
      _ = (B.dampingMax * B.len ^ 4 / (8 * B.rigidityMin)) * P := by ring
  have hbL_bound : (1 / 2 : ℝ) * B.kaLeft * (dx u 0 t) ^ 2 ≤
      (B.len * B.kaLeft / (2 * B.rigidityMin)) * P := by
    have hr0 := B.rigidityMin_pos
    have hkal := B.kaLeft_nonneg
    have hlen := B.len_pos
    calc
      (1 / 2 : ℝ) * B.kaLeft * (dx u 0 t) ^ 2
        ≤ (1 / 2 : ℝ) * B.kaLeft * (B.len * ∫ x in (0 : ℝ)..B.len, (dxx u x t) ^ 2) :=
          mul_le_mul_of_nonneg_left hsl0 (by positivity)
      _ ≤ (1 / 2 : ℝ) * B.kaLeft * (B.len * ((1 / B.rigidityMin) * P)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdxx_le_P hlen.le) (by positivity)
      _ = (B.len * B.kaLeft / (2 * B.rigidityMin)) * P := by ring
  have hbR_bound : (1 / 2 : ℝ) * B.kaRight * (dx u B.len t) ^ 2 ≤
      (B.len * B.kaRight / (2 * B.rigidityMin)) * P := by
    have hr0 := B.rigidityMin_pos
    have hkar := B.kaRight_nonneg
    have hlen := B.len_pos
    calc
      (1 / 2 : ℝ) * B.kaRight * (dx u B.len t) ^ 2
        ≤ (1 / 2 : ℝ) * B.kaRight * (B.len * ∫ x in (0 : ℝ)..B.len, (dxx u x t) ^ 2) :=
          mul_le_mul_of_nonneg_left hslL (by positivity)
      _ ≤ (1 / 2 : ℝ) * B.kaRight * (B.len * ((1 / B.rigidityMin) * P)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdxx_le_P hlen.le) (by positivity)
      _ = (B.len * B.kaRight / (2 * B.rigidityMin)) * P := by ring
  have hbetaOne_expand : betaOne B =
      betaZero B + B.dampingMax * B.len ^ 4 / (2 * B.rigidityMin) +
        B.len * (B.kaLeft + B.kaRight) / B.rigidityMin := by
    rw [betaOne_def, betaZero_def]
    have hm1 := B.massMax_pos
    have hr0 := B.rigidityMin_pos
    have hlen := B.len_pos
    have hsqrt_prod :
        Real.sqrt (B.massMax / B.rigidityMin) * (1 / Real.sqrt (B.massMax * B.rigidityMin)) =
          1 / B.rigidityMin := by
      rw [Real.sqrt_div hm1.le B.rigidityMin, Real.sqrt_mul hm1.le B.rigidityMin]
      have hsm : Real.sqrt B.massMax ≠ 0 := (Real.sqrt_pos.2 hm1).ne'
      have hsr : Real.sqrt B.rigidityMin ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
      have hsr_sq : Real.sqrt B.rigidityMin * Real.sqrt B.rigidityMin = B.rigidityMin :=
        Real.mul_self_sqrt hr0.le
      calc
        Real.sqrt B.massMax / Real.sqrt B.rigidityMin *
            (1 / (Real.sqrt B.massMax * Real.sqrt B.rigidityMin))
          = 1 / (Real.sqrt B.rigidityMin * Real.sqrt B.rigidityMin) := by
              field_simp
        _ = 1 / B.rigidityMin := by rw [hsr_sq]
    have hlen_ne : B.len ≠ 0 := hlen.ne'
    have hr0_ne : B.rigidityMin ≠ 0 := hr0.ne'
    calc
      (B.len ^ 2 / 2) * Real.sqrt (B.massMax / B.rigidityMin) *
          (1 + 1 / Real.sqrt (B.massMax * B.rigidityMin) *
            (B.len ^ 2 * B.dampingMax + 2 / B.len * (B.kaLeft + B.kaRight)))
        = (B.len ^ 2 / 2) * Real.sqrt (B.massMax / B.rigidityMin) +
            (B.len ^ 2 / 2) *
              (Real.sqrt (B.massMax / B.rigidityMin) *
                (1 / Real.sqrt (B.massMax * B.rigidityMin))) *
              (B.len ^ 2 * B.dampingMax + 2 / B.len * (B.kaLeft + B.kaRight)) := by ring
      _ = (B.len ^ 2 / 2) * Real.sqrt (B.massMax / B.rigidityMin) +
            (B.len ^ 2 / 2) * (1 / B.rigidityMin) *
              (B.len ^ 2 * B.dampingMax + 2 / B.len * (B.kaLeft + B.kaRight)) := by
            rw [hsqrt_prod]
      _ = (B.len ^ 2 / 2) * Real.sqrt (B.massMax / B.rigidityMin) +
            B.dampingMax * B.len ^ 4 / (2 * B.rigidityMin) +
            B.len * (B.kaLeft + B.kaRight) / B.rigidityMin := by
            field_simp
            ring
  have hupper : auxFunctional B u t ≤ betaOne B * totalEnergy B u t := by
    have h2 := (abs_le.1 hcross_abs).2
    rw [auxFunctional_def, hE_eq, hbetaOne_expand]
    have hS_term : 0 ≤ (betaZero B + B.dampingMax * B.len ^ 4 / (2 * B.rigidityMin) +
        B.len * (B.kaLeft + B.kaRight) / B.rigidityMin) * S := by
      rw [← hbetaOne_expand]
      exact mul_nonneg (betaOne_pos B).le hS_nn
    have hK_extra : 0 ≤ (1 / 2 : ℝ) * (B.dampingMax * B.len ^ 4 / (2 * B.rigidityMin) +
        B.len * (B.kaLeft + B.kaRight) / B.rigidityMin) * K := by
      have hμ := B.dampingMax_nonneg
      have hkal := B.kaLeft_nonneg
      have hkar := B.kaRight_nonneg
      have hlen := B.len_pos
      have hr0 := B.rigidityMin_pos
      positivity
    have hP_extra : 0 ≤ (B.dampingMax * B.len ^ 4 / (8 * B.rigidityMin)) * P := by
      have hμ := B.dampingMax_nonneg
      have hlen := B.len_pos
      have hr0 := B.rigidityMin_pos
      positivity
    have hdist : (betaZero B + B.dampingMax * B.len ^ 4 / (2 * B.rigidityMin) +
        B.len * (B.kaLeft + B.kaRight) / B.rigidityMin) * ((1 / 2 : ℝ) * K + (1 / 2 : ℝ) * P + S) =
        (betaZero B / 2) * (K + P) +
        (B.dampingMax * B.len ^ 4 / (8 * B.rigidityMin)) * P +
        (B.dampingMax * B.len ^ 4 / (8 * B.rigidityMin)) * P +
        (B.len * B.kaLeft / (2 * B.rigidityMin)) * P +
        (B.len * B.kaRight / (2 * B.rigidityMin)) * P +
        (1 / 2 : ℝ) * (B.dampingMax * B.len ^ 4 / (2 * B.rigidityMin) +
          B.len * (B.kaLeft + B.kaRight) / B.rigidityMin) * K +
        (betaZero B + B.dampingMax * B.len ^ 4 / (2 * B.rigidityMin) +
          B.len * (B.kaLeft + B.kaRight) / B.rigidityMin) * S := by ring
    dsimp only [eps] at h2
    linarith
  exact ⟨hlower, hupper⟩

/-- **Lemma 3 (lower bound)**: `-β₀ ℰ(t) ≤ 𝒥(t)` for all `t ∈ [0, T]`. -/
theorem auxFunctional_lower_bound {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    -betaZero B * totalEnergy B u t ≤ auxFunctional B u t :=
  (auxFunctional_bounds hsol ht).1

/-- **Lemma 3 (upper bound)**: `𝒥(t) ≤ β₁ ℰ(t)` for all `t ∈ [0, T]`. -/
theorem auxFunctional_upper_bound {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    auxFunctional B u t ≤ betaOne B * totalEnergy B u t :=
  (auxFunctional_bounds hsol ht).2

end Papers.arxiv_2307_01518
