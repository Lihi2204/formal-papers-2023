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

public import Papers.arxiv_2307_01518.EulerBernoulliBeam

/-!
# Energy Identity and Dissipation Rate (`Section 2`)

This module proves the spatial integration-by-parts identity for the fourth-order Euler-Bernoulli
bending operator `(r(x) u_{xx})_{xx}`, the time derivative of total energy (`Lemma-1`), the
energy balance identity (`Theorem-1`), and energy dissipation (`Corollary-1`) for
`arXiv:2307.01518v1`.

## Main declarations

* `Papers.arxiv_2307_01518.integral_bending_operator_mul_test`: spatial integration by parts
  incorporating the rotational spring and angular-velocity damper boundary conditions `(1)`.
* `Papers.arxiv_2307_01518.energy_deriv`: time derivative `dℰ(t)/dt` (`Lemma-1`, `(7)`).
* `Papers.arxiv_2307_01518.energy_identity`: integral energy balance (`Theorem-1`, `(3)`).
* `Papers.arxiv_2307_01518.energy_dissipative`: energy dissipation `ℰ(t) ≤ ℰ(0)` (`Corollary-1`,
  `(8)`).
* `Papers.arxiv_2307_01518.rigid_motion_boundary_energy_nonneg`: non-negativity of boundary spring
  energy (`Remark-1`, `Remark-2`).

## Source correspondence

* Section 2: `Theorem-1` (`(3)`–`(6)`), `Remark-1`, `Remark-2`, `Lemma-1` (`(7)`), `Corollary-1`
  (`(8)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01518

open MeasureTheory Set Filter Function
open scoped Topology Interval

/-- Twice integration by parts on `[0, B.len]` for the fourth-order bending operator
`∂_x^2 (r(x) u_{xx}(x, t))` paired with a `C²` test function `w` vanishing at `0` and `B.len`,
incorporating the boundary conditions `(1)` at `x = 0` and `x = B.len`. -/
theorem integral_bending_operator_mul_test {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hw0 : w 0 = 0) (hwL : w B.len = 0) :
    (∫ x in (0 : ℝ)..B.len,
      deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * w x) =
    (∫ x in (0 : ℝ)..B.len, B.rigidity x * dxx u x t * deriv (deriv w) x) +
      (B.krLeft * dx u 0 t + B.kaLeft * dxt u 0 t) * deriv w 0 +
      (B.krRight * dx u B.len t + B.kaRight * dxt u B.len t) * deriv w B.len := by
  obtain ⟨_, hu, _, _, _, _, hbc⟩ := hsol
  obtain ⟨_, hbcL, _, hbcR⟩ := hbc t ht
  let f : ℝ → ℝ := fun x ↦ B.rigidity x * dxx u x t
  have hf2 : ContDiff ℝ 2 f :=
    B.rigidity_contDiff.mul (contDiff_left (contDiff_dxx hu) t)
  have hf1 : ContDiff ℝ 1 f := hf2.of_le (by decide)
  have hdf1 : ContDiff ℝ 1 (deriv f) := contDiff_deriv_one hf2
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by decide)
  have hdw1 : ContDiff ℝ 1 (deriv w) := contDiff_deriv_one hw
  have hibp1 := integral_mul_deriv_of_contDiff B.len_pos.le hw1 hdf1
  have hibp2 := integral_mul_deriv_of_contDiff B.len_pos.le hdw1 hf1
  have hcomm1 : (∫ x in (0 : ℝ)..B.len, deriv (deriv f) x * w x) =
      ∫ x in (0 : ℝ)..B.len, w x * deriv (deriv f) x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hcomm2 : (∫ x in (0 : ℝ)..B.len, deriv w x * deriv f x) =
      deriv w B.len * f B.len - deriv w 0 * f 0 -
        ∫ x in (0 : ℝ)..B.len, f x * deriv (deriv w) x := by
    rw [hibp2]
    have hcomm3 : (∫ x in (0 : ℝ)..B.len, deriv (deriv w) x * f x) =
        ∫ x in (0 : ℝ)..B.len, f x * deriv (deriv w) x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcomm3]
  have hmom0 : f 0 = B.krLeft * dx u 0 t + B.kaLeft * dxt u 0 t := by
    rw [bendingMoment_def] at hbcL
    dsimp only [f]
    linarith
  have hmomL : f B.len = -(B.krRight * dx u B.len t + B.kaRight * dxt u B.len t) := by
    rw [bendingMoment_def] at hbcR
    dsimp only [f]
    linarith
  calc
    (∫ x in (0 : ℝ)..B.len, deriv (deriv f) x * w x)
      = ∫ x in (0 : ℝ)..B.len, w x * deriv (deriv f) x := hcomm1
    _ = w B.len * deriv f B.len - w 0 * deriv f 0 -
          ∫ x in (0 : ℝ)..B.len, deriv w x * deriv f x := hibp1
    _ = -(∫ x in (0 : ℝ)..B.len, deriv w x * deriv f x) := by rw [hwL, hw0]; ring
    _ = (∫ x in (0 : ℝ)..B.len, f x * deriv (deriv w) x) +
          deriv w 0 * f 0 - deriv w B.len * f B.len := by rw [hcomm2]; ring
    _ = (∫ x in (0 : ℝ)..B.len, B.rigidity x * dxx u x t * deriv (deriv w) x) +
          (B.krLeft * dx u 0 t + B.kaLeft * dxt u 0 t) * deriv w 0 +
          (B.krRight * dx u B.len t + B.kaRight * dxt u B.len t) * deriv w B.len := by
        rw [hmom0, hmomL]
        dsimp only [f]
        ring

/-- **Lemma 1** (`Lemma-1`, `(7)`): Time derivative of the total energy `ℰ(t)` along a regular
solution of `(1)` for `t ∈ [0, T]`. -/
theorem energy_deriv {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (totalEnergy B u)
      (-(∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x t) ^ 2) -
        B.kaLeft * (dxt u 0 t) ^ 2 -
        B.kaRight * (dxt u B.len t) ^ 2) t := by
  obtain ⟨hT, hu, hu₀, hu₁, hpde, hic, hbc⟩ := hsol
  let F : ℝ → ℝ → ℝ := fun x s ↦ B.mass x * (dt u x s) ^ 2 + B.rigidity x * (dxx u x s) ^ 2
  have hF_cd : ContDiff ℝ 2 (uncurry F) := by
    have hm2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ B.mass p.1) := B.mass_contDiff.comp contDiff_fst
    have hr2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ B.rigidity p.1) :=
      B.rigidity_contDiff.comp contDiff_fst
    have hdt2 : ContDiff ℝ 2 (uncurry (dt u)) := (contDiff_dt hu).of_le (by decide)
    have hdxx2 : ContDiff ℝ 2 (uncurry (dxx u)) := contDiff_dxx hu
    exact (hm2.mul (hdt2.pow 2)).add (hr2.mul (hdxx2.pow 2))
  have hint_deriv := hasDerivAt_integral_of_contDiff B.len_pos.le hF_cd t
  have hF_pt : ∀ x, deriv (fun s ↦ F x s) t =
      2 * (B.mass x * dt u x t * dtt u x t + B.rigidity x * dxx u x t * dxxt u x t) := by
    intro x
    have h1 : HasDerivAt (fun s ↦ dt u x s) (dtt u x t) t :=
      ((contDiff_right (contDiff_dt hu) x).differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ dxx u x s) (dxxt u x t) t :=
      ((contDiff_right (contDiff_dxx hu) x).differentiable (by decide) t).hasDerivAt
    have hsq1 : HasDerivAt (fun s ↦ (dt u x s) ^ 2) (2 * dt u x t * dtt u x t) t := by
      simp_rw [sq]
      convert h1.mul h1 using 1; ring
    have hsq2 : HasDerivAt (fun s ↦ (dxx u x s) ^ 2) (2 * dxx u x t * dxxt u x t) t := by
      simp_rw [sq]
      convert h2.mul h2 using 1; ring
    have h3 : HasDerivAt (fun s ↦ F x s)
        (B.mass x * (2 * dt u x t * dtt u x t) + B.rigidity x * (2 * dxx u x t * dxxt u x t)) t :=
      (hsq1.const_mul (B.mass x)).add (hsq2.const_mul (B.rigidity x))
    rw [h3.deriv]
    ring
  have hbdL : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * B.krLeft * (dx u 0 s) ^ 2)
      (B.krLeft * dx u 0 t * dxt u 0 t) t := by
    have h1 : HasDerivAt (fun s ↦ dx u 0 s) (dxt u 0 t) t :=
      ((contDiff_right (contDiff_dx hu) 0).differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ (dx u 0 s) ^ 2) (2 * dx u 0 t * dxt u 0 t) t := by
      simp_rw [sq]
      convert h1.mul h1 using 1; ring
    convert h2.const_mul ((1 / 2 : ℝ) * B.krLeft) using 1
    ring
  have hbdR : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * B.krRight * (dx u B.len s) ^ 2)
      (B.krRight * dx u B.len t * dxt u B.len t) t := by
    have h1 : HasDerivAt (fun s ↦ dx u B.len s) (dxt u B.len t) t :=
      ((contDiff_right (contDiff_dx hu) B.len).differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ (dx u B.len s) ^ 2) (2 * dx u B.len t * dxt u B.len t) t := by
      simp_rw [sq]
      convert h1.mul h1 using 1; ring
    convert h2.const_mul ((1 / 2 : ℝ) * B.krRight) using 1
    ring
  have htot_deriv := ((hint_deriv.const_mul (1 / 2 : ℝ)).add hbdL).add hbdR
  have hw_cd : ContDiff ℝ 2 (fun x ↦ dt u x t) :=
    (contDiff_left (contDiff_dt hu) t).of_le (by decide)
  have hw0 : dt u 0 t = 0 :=
    deriv_eq_zero_of_eq_zero_on_Icc hT ((contDiff_right hu 0).of_le (by decide))
      (fun s hs ↦ (hbc s hs).1) ht
  have hwL : dt u B.len t = 0 :=
    deriv_eq_zero_of_eq_zero_on_Icc hT ((contDiff_right hu B.len).of_le (by decide))
      (fun s hs ↦ (hbc s hs).2.2.1) ht
  have hibp := integral_bending_operator_mul_test ⟨hT, hu, hu₀, hu₁, hpde, hic, hbc⟩ ht
    hw_cd hw0 hwL
  have hdw0 : deriv (fun x ↦ dt u x t) 0 = dxt u 0 t := deriv_dt_eq_dxt hu 0 t
  have hdwL : deriv (fun x ↦ dt u x t) B.len = dxt u B.len t := deriv_dt_eq_dxt hu B.len t
  have hddw : ∀ x, deriv (deriv (fun y ↦ dt u y t)) x = dxxt u x t := by
    intro x
    have heq : deriv (fun y ↦ dt u y t) = fun y ↦ dxt u y t := by
      ext y; exact deriv_dt_eq_dxt hu y t
    rw [heq]
    exact deriv_dxt_eq_dxxt hu x t
  simp_rw [hdw0, hdwL, hddw] at hibp
  have hpde_int : (∫ x in (0 : ℝ)..B.len, B.mass x * dt u x t * dtt u x t) =
      -(∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x t) ^ 2) -
      (∫ x in (0 : ℝ)..B.len,
        deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * dt u x t) := by
    have h0 : (∫ x in (0 : ℝ)..B.len,
        (B.mass x * dt u x t * dtt u x t + B.damping x * (dt u x t) ^ 2 +
          deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * dt u x t)) = 0 := by
      trans (∫ x in (0 : ℝ)..B.len, (0 : ℝ))
      · refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le B.len_pos.le] at hx
        have hlin := hpde x hx t ht
        calc
          B.mass x * dt u x t * dtt u x t + B.damping x * (dt u x t) ^ 2 +
              deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * dt u x t
            = (B.mass x * dtt u x t + B.damping x * dt u x t +
                deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x) * dt u x t := by
              ring
          _ = 0 * dt u x t := by rw [hlin]
          _ = 0 := zero_mul _
      · exact intervalIntegral.integral_zero
    have hc1 : IntervalIntegrable (fun x ↦ B.mass x * dt u x t * dtt u x t) volume 0 B.len :=
      ((B.mass_contDiff.continuous.mul (contDiff_left (contDiff_dt hu) t).continuous).mul
        (contDiff_left (contDiff_dtt hu) t).continuous).intervalIntegrable 0 B.len
    have hc2 : IntervalIntegrable (fun x ↦ B.damping x * (dt u x t) ^ 2) volume 0 B.len :=
      (B.damping_contDiff.continuous.mul
        ((contDiff_left (contDiff_dt hu) t).continuous.pow 2)).intervalIntegrable 0 B.len
    have hc3 : IntervalIntegrable
        (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ B.rigidity z * dxx u z t) y) x * dt u x t)
        volume 0 B.len := by
      have hf2 : ContDiff ℝ 2 (fun z ↦ B.rigidity z * dxx u z t) :=
        B.rigidity_contDiff.mul (contDiff_left (contDiff_dxx hu) t)
      have hdd : Continuous (deriv (deriv (fun z ↦ B.rigidity z * dxx u z t))) :=
        (contDiff_deriv_one hf2).continuous_deriv le_rfl
      exact (hdd.mul (contDiff_left (contDiff_dt hu) t).continuous).intervalIntegrable 0 B.len
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3,
      intervalIntegral.integral_add hc1 hc2] at h0
    linarith
  have hint_simp : (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..B.len, deriv (fun s ↦ F x s) t) =
      (∫ x in (0 : ℝ)..B.len, B.mass x * dt u x t * dtt u x t) +
      (∫ x in (0 : ℝ)..B.len, B.rigidity x * dxx u x t * dxxt u x t) := by
    simp_rw [hF_pt]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun x ↦ B.mass x * dt u x t * dtt u x t) volume 0 B.len :=
      ((B.mass_contDiff.continuous.mul (contDiff_left (contDiff_dt hu) t).continuous).mul
        (contDiff_left (contDiff_dtt hu) t).continuous).intervalIntegrable 0 B.len
    have hi2 : IntervalIntegrable (fun x ↦ B.rigidity x * dxx u x t * dxxt u x t)
        volume 0 B.len :=
      ((B.rigidity_contDiff.continuous.mul (contDiff_left (contDiff_dxx hu) t).continuous).mul
        (contDiff_left (contDiff_dxxt hu) t).continuous).intervalIntegrable 0 B.len
    rw [intervalIntegral.integral_add hi1 hi2]
    ring
  convert htot_deriv using 1
  · ext s; rfl
  · rw [hint_simp, hpde_int, hibp]
    ring

/-- At `t = 0`, `totalEnergy B u 0` coincides with `initialEnergy B u₀ u₁` given in `(5)`. -/
theorem totalEnergy_zero {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u) :
    totalEnergy B u 0 = initialEnergy B u₀ u₁ := by
  obtain ⟨_, hu, hu₀, _, _, hic, _⟩ := hsol
  have hdx_eq : ∀ x ∈ Icc 0 B.len, dx u x 0 = deriv u₀ x := by
    have hIoo : ∀ x ∈ Ioo 0 B.len, dx u x 0 = deriv u₀ x := by
      intro x hx
      have hev : (fun y ↦ u y 0) =ᶠ[𝓝 x] u₀ := by
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
        exact (hic y hy).1
      exact hev.deriv_eq
    intro x hx
    have hclos : x ∈ closure (Ioo 0 B.len) := by
      rw [closure_Ioo B.len_pos.ne]
      exact hx
    exact Set.EqOn.closure hIoo
      ((contDiff_left (contDiff_dx hu) 0).continuous)
      (hu₀.continuous_deriv (by decide)) hclos
  have hdxx_eq : ∀ x ∈ Icc 0 B.len, dxx u x 0 = deriv (deriv u₀) x := by
    have hIoo : ∀ x ∈ Ioo 0 B.len, dxx u x 0 = deriv (deriv u₀) x := by
      intro x hx
      have hev : (fun y ↦ dx u y 0) =ᶠ[𝓝 x] deriv u₀ := by
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
        exact hdx_eq y hy
      exact hev.deriv_eq
    intro x hx
    have hclos : x ∈ closure (Ioo 0 B.len) := by
      rw [closure_Ioo B.len_pos.ne]
      exact hx
    exact Set.EqOn.closure hIoo
      ((contDiff_left (contDiff_dxx hu) 0).continuous)
      ((contDiff_deriv_one hu₀).continuous_deriv le_rfl) hclos
  rw [totalEnergy_def, initialEnergy_def]
  have hint_eq : (∫ x in (0 : ℝ)..B.len,
      (B.mass x * (dt u x 0) ^ 2 + B.rigidity x * (dxx u x 0) ^ 2)) =
      ∫ x in (0 : ℝ)..B.len,
        (B.mass x * (u₁ x) ^ 2 + B.rigidity x * (deriv (deriv u₀) x) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le B.len_pos.le] at hx
    rw [(hic x hx).2, hdxx_eq x hx]
  have h0 : (0 : ℝ) ∈ Icc 0 B.len := ⟨le_rfl, B.len_pos.le⟩
  have hL : B.len ∈ Icc 0 B.len := ⟨B.len_pos.le, le_rfl⟩
  rw [hint_eq, hdx_eq 0 h0, hdx_eq B.len hL]

/-- **Theorem 1** (`Theorem-1`, `(3)`) and **Corollary 1** (`Corollary-1`, `(8)`):
Integral energy balance for the Euler-Bernoulli beam `(1)` on `[0, T]`. -/
theorem energy_identity {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalEnergy B u t +
      (∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2) =
    initialEnergy B u₀ u₁ -
      B.kaLeft * (∫ τ in (0 : ℝ)..t, (dxt u 0 τ) ^ 2) -
      B.kaRight * (∫ τ in (0 : ℝ)..t, (dxt u B.len τ) ^ 2) := by
  have hu : ContDiff ℝ 4 (uncurry u) := hsol.2.1
  let D : ℝ → ℝ := fun τ ↦
    -(∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2) -
      B.kaLeft * (dxt u 0 τ) ^ 2 -
      B.kaRight * (dxt u B.len τ) ^ 2
  have hint_cont : Continuous (fun τ ↦ ∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2) := by
    have hF_cd : ContDiff ℝ 2 (uncurry (fun τ x ↦ B.damping x * (dt u x τ) ^ 2)) := by
      have hμ2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ B.damping p.2) :=
        B.damping_contDiff.comp contDiff_snd
      have hdt_swap : ContDiff ℝ 2 (uncurry (fun τ x ↦ dt u x τ)) :=
        ((contDiff_dt hu).of_le (by decide)).comp (contDiff_snd.prodMk contDiff_fst)
      exact hμ2.mul (hdt_swap.pow 2)
    have hc := (ContDiff.parametric_integral (μ := volume) (k := Icc 0 B.len) (s₀ := Ioc 0 B.len)
      isCompact_Icc Ioc_subset_Icc_self (by simp) hF_cd).continuous
    have heq_int : (fun τ ↦ ∫ x in Ioc 0 B.len, B.damping x * (dt u x τ) ^ 2) =
        fun τ ↦ ∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2 := by
      ext τ; rw [intervalIntegral.integral_of_le B.len_pos.le]
    rwa [heq_int] at hc
  have hD_cont : Continuous D := by
    dsimp only [D]
    have hb0 : Continuous (fun τ ↦ B.kaLeft * (dxt u 0 τ) ^ 2) :=
      continuous_const.mul ((contDiff_right (contDiff_dxt hu) 0).continuous.pow 2)
    have hbL : Continuous (fun τ ↦ B.kaRight * (dxt u B.len τ) ^ 2) :=
      continuous_const.mul ((contDiff_right (contDiff_dxt hu) B.len).continuous.pow 2)
    exact (hint_cont.neg.sub hb0).sub hbL
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (f := totalEnergy B u) (f' := D)
    (fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht.1] at hτ
      exact energy_deriv hsol ⟨hτ.1, hτ.2.trans ht.2⟩)
    (hD_cont.intervalIntegrable 0 t)
  have hi1 : IntervalIntegrable
      (fun τ ↦ ∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2) volume 0 t :=
    hint_cont.intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun τ ↦ B.kaLeft * (dxt u 0 τ) ^ 2) volume 0 t :=
    (continuous_const.mul
      ((contDiff_right (contDiff_dxt hu) 0).continuous.pow 2)).intervalIntegrable 0 t
  have hi3 : IntervalIntegrable (fun τ ↦ B.kaRight * (dxt u B.len τ) ^ 2) volume 0 t :=
    (continuous_const.mul
      ((contDiff_right (contDiff_dxt hu) B.len).continuous.pow 2)).intervalIntegrable 0 t
  have hD_expand : (∫ τ in (0 : ℝ)..t, D τ) =
      -(∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2) -
      B.kaLeft * (∫ τ in (0 : ℝ)..t, (dxt u 0 τ) ^ 2) -
      B.kaRight * (∫ τ in (0 : ℝ)..t, (dxt u B.len τ) ^ 2) := by
    calc
      (∫ τ in (0 : ℝ)..t, D τ)
        = ∫ τ in (0 : ℝ)..t,
            ((-(∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2)) -
              B.kaLeft * (dxt u 0 τ) ^ 2 - B.kaRight * (dxt u B.len τ) ^ 2) := rfl
      _ = (∫ τ in (0 : ℝ)..t,
            ((-(∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2)) -
              B.kaLeft * (dxt u 0 τ) ^ 2)) -
            (∫ τ in (0 : ℝ)..t, B.kaRight * (dxt u B.len τ) ^ 2) :=
          intervalIntegral.integral_sub (hi1.neg.sub hi2) hi3
      _ = (∫ τ in (0 : ℝ)..t, -(∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2)) -
            (∫ τ in (0 : ℝ)..t, B.kaLeft * (dxt u 0 τ) ^ 2) -
            (∫ τ in (0 : ℝ)..t, B.kaRight * (dxt u B.len τ) ^ 2) := by
          rw [intervalIntegral.integral_sub
            (f := fun τ ↦ -(∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2))
            (g := fun τ ↦ B.kaLeft * (dxt u 0 τ) ^ 2) hi1.neg hi2]
      _ = -(∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2) -
            B.kaLeft * (∫ τ in (0 : ℝ)..t, (dxt u 0 τ) ^ 2) -
            B.kaRight * (∫ τ in (0 : ℝ)..t, (dxt u B.len τ) ^ 2) := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
  rw [hD_expand, totalEnergy_zero hsol] at hftc
  linarith

/-- **Corollary 1** (`Corollary-1`, `(8)`): Energy dissipation `ℰ(t) ≤ ℰ(0)` on `[0, T]`. -/
theorem energy_dissipative {B : EulerBernoulliBeam} {T : ℝ}
    {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hsol : IsBeamSolution B T u₀ u₁ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    totalEnergy B u t ≤ initialEnergy B u₀ u₁ := by
  have hid := energy_identity hsol ht
  have h1 : 0 ≤ ∫ τ in (0 : ℝ)..t,
      ∫ x in (0 : ℝ)..B.len, B.damping x * (dt u x τ) ^ 2 := by
    apply intervalIntegral.integral_nonneg ht.1
    intro τ _
    apply intervalIntegral.integral_nonneg B.len_pos.le
    intro x hx
    have hμ := B.damping_nonneg hx
    positivity
  have h2 : 0 ≤ B.kaLeft * (∫ τ in (0 : ℝ)..t, (dxt u 0 τ) ^ 2) := by
    apply mul_nonneg B.kaLeft_nonneg
    apply intervalIntegral.integral_nonneg ht.1
    intro τ _; exact sq_nonneg _
  have h3 : 0 ≤ B.kaRight * (∫ τ in (0 : ℝ)..t, (dxt u B.len τ) ^ 2) := by
    apply mul_nonneg B.kaRight_nonneg
    apply intervalIntegral.integral_nonneg ht.1
    intro τ _; exact sq_nonneg _
  linarith

/-- **Remarks 1 & 2** (`Remark-1`, `Remark-2`): The boundary spring energy contribution
`(1/2) k_r⁻ u_x(0, t)² + (1/2) k_r⁺ u_x(ℓ, t)²` is non-negative. -/
theorem rigid_motion_boundary_energy_nonneg (B : EulerBernoulliBeam) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ (1 / 2 : ℝ) * B.krLeft * (dx u 0 t) ^ 2 +
      (1 / 2 : ℝ) * B.krRight * (dx u B.len t) ^ 2 := by
  have h1 : 0 ≤ (1 / 2 : ℝ) * B.krLeft * (dx u 0 t) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) B.krLeft_nonneg) (sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * B.krRight * (dx u B.len t) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) B.krRight_nonneg) (sq_nonneg _)
  linarith

end Papers.arxiv_2307_01518
