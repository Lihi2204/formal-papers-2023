module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v3 (2023), https://arxiv.org/abs/2304.00526v3. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00526.Defs

import Papers.arxiv_2304_00526.LaplaceUniqueness
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fractional Integrals of Conditional Stable Densities and Scaling Laws

This module formalizes Section 3 (Main Contribution, Part 1: fractional integrals of conditional
stable densities, Proposition 1, and Proposition 2) of Nomvelo Karabo Sibisi,
*Stable Densities, Fractional Integrals and the Mittag-Leffler Function* (`arXiv:2304.00526v3`).
For $\alpha = 1$ and $\nu > 0$, the fractional integral $\{I_+^\nu f_{\alpha=1}(\cdot \mid t)\}(x)$
is defined using the open-endpoint convention $t < x$ (agreeing almost everywhere and in all
integrals with $t \le x$ while avoiding the singularity of $(x - t)^{\nu - 1}$ at $x = t$ when
$0 < \nu < 1$).

## Main declarations

- **Fractional integral of the conditional stable density**: `rlStable`, `rlStable_of_lt_one`,
  `rlStable_zero_order`, `rlStable_eq_rlIntegralMeasure`, `rlStable_one`, `rlStable_nonneg`,
  `rlStable_of_nonpos`, `rlStable_zero_right`, `continuousOn_rlStable_Ici`,
  `integrableOn_exp_neg_mul_rlStable`, and `laplace_rlStable`.
- **Scaling and joint measurability**: `rlStable_scale` (Proposition 1), `rlStable_mul_rpow_eq`,
  and `measurable_uncurry_rlStable`.
- **Three- and four-parameter scaling identities** (Proposition 2):
  `rlStable_scale_threeParam`, `rlStable_scale_zero_order`,
  `mul_oneSidedStableDensity_eq_rlStable`, and `rlStable_scale_fourParam`.

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{eq:RLstable}`, `\label{eq:RLstable1}`: `rlStable`,
    `rlStable_eq_rlIntegralMeasure`, `laplace_rlStable`, `rlStable_one`.
  - `\label{prop:RLstable}`: `rlStable_scale`, `rlStable_mul_rpow_eq`.
  - `\label{prop:RLstable1}`, `\label{eq:RLstable4par}`: `rlStable_scale_threeParam`,
    `rlStable_scale_zero_order`, `mul_oneSidedStableDensity_eq_rlStable`,
    `rlStable_scale_fourParam`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Fractional Integral of the Conditional Stable Density -/

/-- Riemann–Liouville fractional integral $\{I_+^\nu f_\alpha(\cdot \mid t)\}(x)$ of the
conditional one-sided $\alpha$-stable density for $0 < \alpha \le 1$, using `rlIntegral` for
$\alpha < 1$ and the Dirac-measure formula `rlIntegralMeasure ν (Measure.dirac t)` for
$\alpha \ge 1$. -/
noncomputable def rlStable (α ν t x : ℝ) : ℝ :=
  if α < 1 then rlIntegral ν (oneSidedStableDensity α t) x
  else rlIntegralMeasure ν (Measure.dirac t) x

/-- Definitional unfolding of `rlStable`. -/
lemma rlStable_def (α ν t x : ℝ) :
    rlStable α ν t x =
      if α < 1 then rlIntegral ν (oneSidedStableDensity α t) x
      else rlIntegralMeasure ν (Measure.dirac t) x := rfl

@[simp, grind =]
lemma rlStable_of_lt_one {α : ℝ} (hα : α < 1) (ν t x : ℝ) :
    rlStable α ν t x = rlIntegral ν (oneSidedStableDensity α t) x := by
  rw [rlStable_def, ite_eq_left hα]

@[grind =]
lemma rlStable_zero_order {α : ℝ} (hα : α < 1) (t x : ℝ) :
    rlStable α 0 t x = oneSidedStableDensity α t x := by
  rw [rlStable_of_lt_one hα, rlIntegral_zero]

/-- For $0 < \alpha \le 1$, $\nu > 0$, and $t > 0$, `rlStable α ν t x` coincides with the
measure-valued Riemann–Liouville fractional integral of `oneSidedStableMeasure α t`. -/
theorem rlStable_eq_rlIntegralMeasure {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    rlStable α ν t x = rlIntegralMeasure ν (oneSidedStableMeasure α t) x := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [rlStable_def, ite_eq_right (lt_irrefl 1), oneSidedStableMeasure_one]
  · rw [rlStable_of_lt_one hlt, oneSidedStableMeasure_eq_withDensity hα0 hlt ht,
      rlIntegralMeasure_withDensity hν (measurable_oneSidedStableDensity α t)
        (oneSidedStableDensity_nonneg α t)]

/-- Boundary formula at $\alpha = 1$: for $\nu > 0$ and $t > 0$,
`rlStable 1 ν t x = if t < x then (x - t) ^ (ν - 1) / Real.Gamma ν else 0`. -/
theorem rlStable_one {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    rlStable 1 ν t x = if t < x then (x - t) ^ (ν - 1) / Real.Gamma ν else 0 := by
  rw [rlStable_def, ite_eq_right (lt_irrefl 1), rlIntegralMeasure_dirac hν ht]

/-- Pointwise nonnegativity of `rlStable α ν t x` for $0 < \alpha \le 1$, $\nu \ge 0$ (with
$\nu > 0$ when $\alpha = 1$), and $t > 0$. -/
theorem rlStable_nonneg {α ν t : ℝ} (hα1 : α ≤ 1) (hν : 0 ≤ ν) (hαν : α = 1 → 0 < ν)
    (ht : 0 < t) (x : ℝ) : 0 ≤ rlStable α ν t x := by
  rcases hα1.eq_or_lt with rfl | hlt
  · have hνpos : 0 < ν := hαν rfl
    rw [rlStable_one hνpos ht]
    split_ifs with htx
    · exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr htx).le _) (Real.Gamma_pos_of_pos hνpos).le
    · exact le_rfl
  · rw [rlStable_of_lt_one hlt]
    exact rlIntegral_nonneg hν (fun u _ ↦ oneSidedStableDensity_nonneg α t u)
      (fun _ ↦ oneSidedStableDensity_nonneg α t x)

/-- Vanishing of `rlStable α ν t x` for $x \le 0$ when $0 < \alpha \le 1$, $\nu \ge 0$, and
$t > 0$. -/
theorem rlStable_of_nonpos {α ν t x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (ht : 0 < t) (hx : x ≤ 0) : rlStable α ν t x = 0 := by
  rcases hα1.eq_or_lt with rfl | hlt
  · have hnot : t ∉ Ioo (0 : ℝ) x := fun h ↦ lt_asymm (hx.trans_lt ht) h.2
    rw [rlStable_def, ite_eq_right (lt_irrefl 1), rlIntegralMeasure_def,
      ← integral_indicator measurableSet_Ioo, integral_dirac]
    simp [hnot]
  · rcases hν.eq_or_lt with rfl | hνpos
    · rw [rlStable_zero_order hlt]
      exact oneSidedStableDensity_of_nonpos_right hα0 hlt t hx
    · rw [rlStable_of_lt_one hlt]
      exact rlIntegral_of_nonpos_of_pos hνpos hx _

@[simp, grind =]
lemma rlStable_zero_right {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν) (ht : 0 < t) :
    rlStable α ν t 0 = 0 :=
  rlStable_of_nonpos hα0 hα1 hν ht le_rfl

/-- Continuity of `rlStable α ν t` on $[0, \infty)$ for $\alpha < 1$ and $\nu \ge 0$. -/
theorem continuousOn_rlStable_Ici {α ν : ℝ} (hα1 : α < 1) (hν : 0 ≤ ν) (t : ℝ) :
    ContinuousOn (rlStable α ν t) (Ici (0 : ℝ)) := by
  have hfun : rlStable α ν t = rlIntegral ν (oneSidedStableDensity α t) :=
    funext (rlStable_of_lt_one hα1 ν t)
  rw [hfun]
  intro x hx
  have hcont_b : ContinuousOn (rlIntegral ν (oneSidedStableDensity α t)) (Icc 0 (x + 1)) :=
    continuousOn_rlIntegral hν (by linarith [mem_Ici.mp hx])
      (continuous_oneSidedStableDensity α t).continuousOn
  have hmem : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici (0 : ℝ)] x := by
    refine mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith), ?_⟩
    intro y hy
    exact ⟨mem_Ici.mp hy.2, (mem_Iio.mp hy.1).le⟩
  exact (hcont_b x ⟨mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma integrableOn_exp_neg_mul_rlStable_one {ν t s : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * rlStable 1 ν t x) (Ioi (0 : ℝ)) volume := by
  have hbase : IntegrableOn
      (fun v : ℝ ↦ (Real.exp (-(s * t)) / Real.Gamma ν) * (v ^ (ν - 1) * Real.exp (-(s * v))))
      (Ioi (0 : ℝ)) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hν hs).const_mul _
  have hshift := ((integrable_indicator_iff measurableSet_Ioi).mpr hbase).comp_add_right (-t)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hshift.congr (ae_of_all _ fun x ↦ ?_)
  by_cases htx : t < x
  · have hx0 : 0 < x := ht.trans htx
    have hxt : 0 < x + -t := by linarith
    simp only [indicator_of_mem (mem_Ioi.mpr hxt), indicator_of_mem (mem_Ioi.mpr hx0),
      rlStable_one hν ht, ite_eq_left htx]
    have hexp : Real.exp (-(s * t)) * Real.exp (-(s * (x + -t))) = Real.exp (-(s * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsub : x + -t = x - t := by ring
    rw [hsub] at hexp ⊢
    calc Real.exp (-(s * t)) / Real.Gamma ν * ((x - t) ^ (ν - 1) * Real.exp (-(s * (x - t))))
        = (Real.exp (-(s * t)) * Real.exp (-(s * (x - t)))) *
            ((x - t) ^ (ν - 1) / Real.Gamma ν) := by ring
      _ = Real.exp (-(s * x)) * ((x - t) ^ (ν - 1) / Real.Gamma ν) := by rw [hexp]
  · have hxt : ¬ 0 < x + -t := by linarith
    by_cases hx0 : 0 < x
    · simp [mem_Ioi, hxt, hx0, rlStable_one hν ht, htx]
    · simp [mem_Ioi, hxt, hx0]

/-- Exponential integrability of `rlStable α ν t` on $(0, \infty)$ for $\alpha \le 1$,
$\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $t > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_rlStable {α ν t s : ℝ} (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (ht : 0 < t) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * rlStable α ν t x) (Ioi (0 : ℝ)) volume := by
  rcases hα1.eq_or_lt with rfl | hlt
  · exact integrableOn_exp_neg_mul_rlStable_one (hαν rfl) ht hs
  · have hfun : (fun x : ℝ ↦ Real.exp (-(s * x)) * rlStable α ν t x) =
        fun x ↦ Real.exp (-(s * x)) * rlIntegral ν (oneSidedStableDensity α t) x :=
      funext fun x ↦ by rw [rlStable_of_lt_one hlt]
    rw [hfun]
    exact integrableOn_exp_neg_mul_rlIntegral hν hs
      (integrableOn_exp_neg_mul_oneSidedStableDensity hs.le)

/-- Exact Laplace transform of `rlStable α ν t`: for $0 < \alpha \le 1$, $\nu \ge 0$ (with
$\nu > 0$ when $\alpha = 1$), $t > 0$, and $s > 0$,
$\int_0^\infty e^{-sx} \{I_+^\nu f_\alpha(\cdot \mid t)\}(x)\,dx = s^{-\nu} e^{-t s^\alpha}$. -/
theorem laplace_rlStable {α ν t s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (ht : 0 < t) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlStable α ν t x =
      s ^ (-ν) * Real.exp (-(t * s ^ α)) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · have hνpos : 0 < ν := hαν rfl
    have hG : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hνpos).ne'
    have hind : (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-(s * x)) * rlStable 1 ν t x) =
        fun x ↦ (Ioi (0 : ℝ)).indicator
          (fun v ↦ (Real.exp (-(s * t)) / Real.Gamma ν) *
            (v ^ (ν - 1) * Real.exp (-(s * v)))) (x + -t) := by
      ext x
      by_cases htx : t < x
      · have hx0 : 0 < x := ht.trans htx
        have hxt : 0 < x + -t := by linarith
        simp only [indicator_of_mem (mem_Ioi.mpr hx0), indicator_of_mem (mem_Ioi.mpr hxt),
          rlStable_one hνpos ht, ite_eq_left htx]
        have hexp : Real.exp (-(s * t)) * Real.exp (-(s * (x + -t))) = Real.exp (-(s * x)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hsub : x + -t = x - t := by ring
        rw [hsub] at hexp ⊢
        calc Real.exp (-(s * x)) * ((x - t) ^ (ν - 1) / Real.Gamma ν)
            = (Real.exp (-(s * t)) * Real.exp (-(s * (x - t)))) *
                ((x - t) ^ (ν - 1) / Real.Gamma ν) := by rw [hexp]
          _ = Real.exp (-(s * t)) / Real.Gamma ν *
                ((x - t) ^ (ν - 1) * Real.exp (-(s * (x - t)))) := by ring
      · have hxt : ¬ 0 < x + -t := by linarith
        by_cases hx0 : 0 < x
        · simp [mem_Ioi, htx, hx0, hxt, rlStable_one hνpos ht]
        · simp [mem_Ioi, hx0, hxt]
    rw [← integral_indicator measurableSet_Ioi, hind,
      integral_add_right_eq_self (fun v ↦ (Ioi (0 : ℝ)).indicator
        (fun v ↦ (Real.exp (-(s * t)) / Real.Gamma ν) * (v ^ (ν - 1) * Real.exp (-(s * v)))) v)
        (-t),
      integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_Ioi_gamma hνpos hs, Real.rpow_one, mul_comm s t]
    field_simp [hG]
  · have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlStable α ν t x =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlIntegral ν (oneSidedStableDensity α t) x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [rlStable_of_lt_one hlt]
    rw [hcongr, laplace_rlIntegral hν hs (integrableOn_exp_neg_mul_oneSidedStableDensity hs.le),
      laplace_oneSidedStableDensity hα0 hlt ht hs.le]

/-! ### 2. Scaling Law (Proposition 1) and Joint Measurability -/

/-- **Scaling identity for fractional integrals of stable densities**: for $0 < \alpha \le 1$,
$\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$), $t > 0$, and $x \ge 0$,
$\{I_+^\nu f_\alpha(\cdot \mid t)\}(x) =
t^{(\nu - 1)/\alpha} \{I_+^\nu f_\alpha(\cdot \mid 1)\}(x t^{-1/\alpha})$. -/
theorem rlStable_scale {α ν t x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (ht : 0 < t) (hx : 0 ≤ x) :
    rlStable α ν t x = t ^ ((ν - 1) / α) * rlStable α ν 1 (x * t ^ (-(1 / α))) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · have hνpos : 0 < ν := hαν rfl
    rw [rlStable_one hνpos ht, rlStable_one hνpos one_pos]
    have hpow1 : t ^ (-(1 / (1 : ℝ))) = t⁻¹ := by simp [Real.rpow_neg_one]
    have hpow2 : t ^ ((ν - 1) / (1 : ℝ)) = t ^ (ν - 1) := by simp
    rw [hpow1, hpow2]
    have hiff : t < x ↔ 1 < x * t⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div ht]
    by_cases htx : t < x
    · have h1 : 1 < x * t⁻¹ := hiff.mp htx
      rw [ite_eq_left htx, ite_eq_left h1]
      have hfactor : x - t = t * (x * t⁻¹ - 1) := by field_simp [ht.ne']
      rw [hfactor, Real.mul_rpow ht.le (sub_pos.mpr h1).le, mul_div_assoc]
    · have h1 : ¬ 1 < x * t⁻¹ := fun h ↦ htx (hiff.mpr h)
      rw [ite_eq_right htx, ite_eq_right h1, mul_zero]
  · rcases hν.eq_or_lt with rfl | hνpos
    · rw [rlStable_zero_order hlt, rlStable_zero_order hlt,
        oneSidedStableDensity_eq_scale hα0 hlt ht x, zero_sub, neg_div, mul_comm]
    · set c : ℝ := t ^ (1 / α)
      have hc : 0 < c := Real.rpow_pos_of_pos ht _
      have hcinv : t ^ (-(1 / α)) = c⁻¹ := by
        dsimp only [c]
        rw [Real.rpow_neg ht.le]
      have hcpow : c ^ (ν - 1) = t ^ ((ν - 1) / α) := by
        dsimp only [c]
        rw [← Real.rpow_mul ht.le]
        congr 1
        ring
      rw [rlStable_of_lt_one hlt, rlStable_of_lt_one hlt,
        rlIntegral_of_pos hνpos, rlIntegral_of_pos hνpos,
        riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, hcinv]
      have hsub1 : ∫ u in Ioo (0 : ℝ) x,
          ((x - u) ^ (ν - 1) / Real.Gamma ν) • oneSidedStableDensity α t u =
          ∫ u in (0 : ℝ)..x,
            ((x - u) ^ (ν - 1) / Real.Gamma ν) *
              (oneSidedStableDensity α 1 (u * c⁻¹) * c⁻¹) := by
        rw [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        rw [smul_eq_mul, oneSidedStableDensity_eq_scale hα0 hlt ht u, hcinv]
      have hchg := intervalIntegral.integral_comp_mul_right
        (fun y : ℝ ↦ ((x - y * c) ^ (ν - 1) / Real.Gamma ν) * oneSidedStableDensity α 1 y)
        (a := (0 : ℝ)) (b := x) (inv_ne_zero hc.ne')
      simp only [zero_mul, inv_inv, smul_eq_mul] at hchg
      have hcongr_chg : ∫ u in (0 : ℝ)..x,
          ((x - u) ^ (ν - 1) / Real.Gamma ν) * (oneSidedStableDensity α 1 (u * c⁻¹) * c⁻¹) =
          c⁻¹ * ∫ u in (0 : ℝ)..x,
            ((x - u * c⁻¹ * c) ^ (ν - 1) / Real.Gamma ν) *
              oneSidedStableDensity α 1 (u * c⁻¹) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
        ring
      have hstep : ∫ y in (0 : ℝ)..(x * c⁻¹),
          ((x - y * c) ^ (ν - 1) / Real.Gamma ν) * oneSidedStableDensity α 1 y =
          t ^ ((ν - 1) / α) * ∫ y in Ioo (0 : ℝ) (x * c⁻¹),
            ((x * c⁻¹ - y) ^ (ν - 1) / Real.Gamma ν) • oneSidedStableDensity α 1 y := by
        rw [intervalIntegral.integral_of_le (mul_nonneg hx (inv_nonneg.mpr hc.le)),
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hpos_diff : 0 < x * c⁻¹ - y := sub_pos.mpr hy.2
        have hfact : x - y * c = c * (x * c⁻¹ - y) := by field_simp [hc.ne']
        rw [hfact, Real.mul_rpow hc.le hpos_diff.le, hcpow, smul_eq_mul]
        ring
      rw [hsub1, hcongr_chg, hchg, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, hstep]

/-- Rescaled form of `rlStable_scale`: for $0 < \alpha \le 1$, $\nu \ge 0$ (with $\nu > 0$ when
$\alpha = 1$), $x > 0$, and $t > 0$,
$\{I_+^\nu f_\alpha(\cdot \mid x^\alpha t)\}(x) =
(x^\alpha)^{(\nu - 1)/\alpha} \{I_+^\nu f_\alpha(\cdot \mid t)\}(1)$. -/
theorem rlStable_mul_rpow_eq {α ν x t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) (hx : 0 < x) (ht : 0 < t) :
    rlStable α ν (x ^ α * t) x = (x ^ α) ^ ((ν - 1) / α) * rlStable α ν t 1 := by
  have hc : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hct : 0 < x ^ α * t := mul_pos hc ht
  have hcx : x * (x ^ α) ^ (-(1 / α)) = 1 := by
    rw [← Real.rpow_mul hx.le, mul_neg, mul_one_div_cancel hα0.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ hx.ne']
  rw [rlStable_scale hα0 hα1 hν hαν hct hx.le, rlStable_scale hα0 hα1 hν hαν ht zero_le_one,
    Real.mul_rpow hc.le ht.le, Real.mul_rpow hc.le ht.le, ← mul_assoc x, hcx, mul_assoc]

/-- Joint measurability of `rlStable α ν` on $(0, \infty) \times (0, \infty)$ (extended by $0$
outside) for $0 < \alpha \le 1$ and $\nu \ge 0$ (with $\nu > 0$ when $\alpha = 1$). -/
theorem measurable_uncurry_rlStable {α ν : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν : 0 ≤ ν)
    (hαν : α = 1 → 0 < ν) :
    Measurable (fun p : ℝ × ℝ ↦
      if 0 < p.1 ∧ 0 < p.2 then rlStable α ν p.1 p.2 else 0) := by
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  rcases hα1.eq_or_lt with rfl | hlt
  · have heq : (fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then rlStable 1 ν p.1 p.2 else 0) =
        fun p : ℝ × ℝ ↦
          if 0 < p.1 ∧ 0 < p.2 then
            (if p.1 < p.2 then (p.2 - p.1) ^ (ν - 1) / Real.Gamma ν else 0)
          else 0 := by
      ext p
      by_cases hp : 0 < p.1 ∧ 0 < p.2
      · rw [ite_eq_left hp, ite_eq_left hp, rlStable_one (hαν rfl) hp.1]
      · rw [ite_eq_right hp, ite_eq_right hp]
    rw [heq]
    refine Measurable.ite hopen.measurableSet ?_ measurable_const
    refine Measurable.ite (isOpen_lt continuous_fst continuous_snd).measurableSet
      ?_ measurable_const
    exact ((measurable_snd.sub measurable_fst).pow_const (ν - 1)).div_const _
  · have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ p.1 ^ ((ν - 1) / α) * rlStable α ν 1 (p.2 * p.1 ^ (-(1 / α))))
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ ((ν - 1) / α))
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
        continuousOn_fst.rpow_const fun p hp ↦ Or.inl hp.1.ne'
      have harg : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * p.1 ^ (-(1 / α)))
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
        continuousOn_snd.mul (continuousOn_fst.rpow_const fun p hp ↦ Or.inl hp.1.ne')
      have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.2 * p.1 ^ (-(1 / α)))
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (Ici (0 : ℝ)) := fun p hp ↦
        mul_nonneg hp.2.le (Real.rpow_nonneg hp.1.le _)
      exact h1.mul ((continuousOn_rlStable_Ici hlt hν 1).comp harg hmaps)
    have heq : (fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then rlStable α ν p.1 p.2 else 0) =
        Set.piecewise {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
          (fun p : ℝ × ℝ ↦ p.1 ^ ((ν - 1) / α) * rlStable α ν 1 (p.2 * p.1 ^ (-(1 / α))))
          (fun _ ↦ (0 : ℝ)) := by
      ext p
      by_cases hp : 0 < p.1 ∧ 0 < p.2
      · simp only [Set.piecewise, mem_ofPred_eq]
        rw [ite_eq_left hp, ite_eq_left hp]
        exact rlStable_scale hα0 hlt.le hν hαν hp.1 hp.2.le
      · simp only [Set.piecewise, mem_ofPred_eq]
        rw [ite_eq_right hp, ite_eq_right hp]
    rw [heq]
    exact hcont.measurable_piecewise continuous_zero.continuousOn hopen.measurableSet

/-! ### 3. Proposition 2: Three- and Four-Parameter Scaling and Laplace Differentiation -/

/-- Three-parameter scaling identity (`eq:RLstable3par`): for $0 < \alpha \le 1$,
$\alpha \gamma \le \beta$ (strict when $\alpha = 1$), $t > 0$, and $x \ge 0$,
$t^\gamma \{I_+^{\beta - \alpha \gamma} f_\alpha(\cdot \mid t)\}(x) =
t^{(\beta - 1)/\alpha} \{I_+^{\beta - \alpha \gamma} f_\alpha(\cdot \mid 1)\}(x t^{-1/\alpha})$.
-/
theorem rlStable_scale_threeParam {α β γ t x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (ht : 0 < t) (hx : 0 ≤ x) :
    t ^ γ * rlStable α (β - α * γ) t x =
      t ^ ((β - 1) / α) * rlStable α (β - α * γ) 1 (x * t ^ (-(1 / α))) := by
  rw [rlStable_scale hα0 hα1 (sub_nonneg.mpr hβ) (fun h ↦ sub_pos.mpr (hαβ h)) ht hx,
    ← mul_assoc, ← Real.rpow_add ht]
  congr 2
  field_simp [hα0.ne']
  ring

/-- Zero-order specialization of Proposition 2 (`eq:RLstable3par0`): for $0 < \alpha < 1$,
$t > 0$, and $x \ge 0$,
$\{I_+^0 f_\alpha(\cdot \mid t)\}(x) = f_\alpha(x t^{-1/\alpha} \mid 1) t^{-1/\alpha}$. -/
theorem rlStable_scale_zero_order {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    rlStable α 0 t x = oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ (-(1 / α)) := by
  rw [rlStable_zero_order hα1, oneSidedStableDensity_eq_scale hα0 hα1 ht x]

/-- Key identity of Proposition 2 (`eq:RLstable3par1`): for $0 < \alpha < 1$, $t > 0$, and
$x \ge 0$,
$x f_\alpha(x \mid t) = \alpha t \{I_+^{1 - \alpha} f_\alpha(\cdot \mid t)\}(x) =
\alpha \{I_+^{1 - \alpha} f_\alpha(\cdot \mid 1)\}(x t^{-1/\alpha})$. -/
theorem mul_oneSidedStableDensity_eq_rlStable {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    x * oneSidedStableDensity α t x = α * t * rlStable α (1 - α) t x ∧
      α * t * rlStable α (1 - α) t x = α * rlStable α (1 - α) 1 (x * t ^ (-(1 / α))) := by
  have hsecond :
      α * t * rlStable α (1 - α) t x = α * rlStable α (1 - α) 1 (x * t ^ (-(1 / α))) := by
    have hsc := rlStable_scale_threeParam (α := α) (β := 1) (γ := 1) (t := t) (x := x)
      hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) ht hx
    simp only [mul_one, Real.rpow_one, sub_self, zero_div, Real.rpow_zero, one_mul] at hsc
    rw [mul_assoc, hsc]
  refine ⟨?_, hsecond⟩
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [rlStable_zero_right hα0 hα1.le (by linarith : 0 ≤ 1 - α) ht]
  · have hcont_l : ContinuousOn (fun y : ℝ ↦ y * oneSidedStableDensity α t y) (Ioi (0 : ℝ)) :=
      (continuous_id.mul (continuous_oneSidedStableDensity α t)).continuousOn
    have hcont_r : ContinuousOn (fun y : ℝ ↦ α * t * rlStable α (1 - α) t y) (Ioi (0 : ℝ)) :=
      continuousOn_const.mul
        ((continuousOn_rlStable_Ici hα1 (by linarith : 0 ≤ 1 - α) t).mono Ioi_subset_Ici_self)
    have hderiv_all : ∀ s > 0,
        IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y)) * (y * oneSidedStableDensity α t y))
          (Ioi (0 : ℝ)) volume ∧
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * (y * oneSidedStableDensity α t y) =
          α * t * (s ^ (-(1 - α)) * Real.exp (-(t * s ^ α))) := fun s hs ↦ by
      have hd := hasDerivAt_laplace_of_nonneg
        (f := oneSidedStableDensity α t)
        (fun y _ ↦ oneSidedStableDensity_nonneg α t y)
        (fun u hu ↦ integrableOn_exp_neg_mul_oneSidedStableDensity hu.le) hs
      have hcongr : (fun u : ℝ ↦ ∫ y in Ioi (0 : ℝ),
          Real.exp (-(u * y)) * oneSidedStableDensity α t y) =ᶠ[𝓝 s]
          fun u : ℝ ↦ Real.exp (-(t * u ^ α)) := by
        filter_upwards [Ioi_mem_nhds hs] with u (hu : 0 < u)
        exact laplace_oneSidedStableDensity hα0 hα1 ht hu.le
      have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(t * u ^ α)))
          (Real.exp (-(t * s ^ α)) * -(t * (α * s ^ (α - 1)))) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ α) (α * s ^ (α - 1)) s := by
          simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')
        exact ((h1.const_mul t).neg).exp
      have hd_eq : -(∫ y in Ioi (0 : ℝ),
            Real.exp (-(s * y)) * (y * oneSidedStableDensity α t y)) =
          Real.exp (-(t * s ^ α)) * -(t * (α * s ^ (α - 1))) :=
        (hd.2.congr_of_eventuallyEq hcongr.symm).unique hd_exp
      refine ⟨hd.1, ?_⟩
      have hpow : -(1 - α) = α - 1 := by ring
      rw [hpow]
      linarith
    have hint_l := (hderiv_all 1 one_pos).1
    have hint_r : IntegrableOn
        (fun y : ℝ ↦ Real.exp (-(1 * y)) * (α * t * rlStable α (1 - α) t y))
        (Ioi (0 : ℝ)) volume := by
      have hbase : IntegrableOn
          (fun y : ℝ ↦ (α * t) * (Real.exp (-(1 * y)) * rlStable α (1 - α) t y))
          (Ioi (0 : ℝ)) volume :=
        (integrableOn_exp_neg_mul_rlStable hα1.le (by linarith : 0 ≤ 1 - α)
          (fun h ↦ absurd h hα1.ne) ht one_pos).const_mul (α * t)
      exact hbase.congr_fun (fun y _ ↦ by dsimp only; ring) measurableSet_Ioi
    have hlap : ∀ s ≥ (1 : ℝ),
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * (y * oneSidedStableDensity α t y) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * (α * t * rlStable α (1 - α) t y) := by
      intro s hs
      have hspos : 0 < s := by linarith
      have hr : ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * (α * t * rlStable α (1 - α) t y) =
          α * t * ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * rlStable α (1 - α) t y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
      rw [hr, (hderiv_all s hspos).2,
        laplace_rlStable hα0 hα1.le (by linarith : 0 ≤ 1 - α)
          (fun h ↦ absurd h hα1.ne) ht hspos]
    exact eqOn_Ioi_of_laplace_eq_of_nonneg hcont_l hcont_r
      (fun y hy ↦ mul_nonneg (mem_Ioi.mp hy).le (oneSidedStableDensity_nonneg α t y))
      (fun y _ ↦ mul_nonneg (mul_nonneg hα0.le ht.le)
        (rlStable_nonneg hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) ht y))
      hint_l hint_r hlap hx_pos

/-- Four-parameter scaling identity (`eq:RLstable4par`): for $0 < \alpha \le 1$,
$\alpha \gamma \le \beta$ (strict when $\alpha = 1$), any $\theta \in \mathbb{R}$, $t > 0$, and
$x \ge 0$,
$t^{\gamma + \theta / \alpha} \{I_+^{\beta - \alpha \gamma} f_\alpha(\cdot \mid t)\}(x) =
t^{(\beta + \theta - 1)/\alpha}
\{I_+^{\beta - \alpha \gamma} f_\alpha(\cdot \mid 1)\}(x t^{-1/\alpha})$. -/
theorem rlStable_scale_fourParam {α β γ θ t x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (ht : 0 < t) (hx : 0 ≤ x) :
    t ^ (γ + θ / α) * rlStable α (β - α * γ) t x =
      t ^ ((β + θ - 1) / α) * rlStable α (β - α * γ) 1 (x * t ^ (-(1 / α))) := by
  have h := rlStable_scale_threeParam hα0 hα1 hβ hαβ ht hx
  have hmul := congrArg (t ^ (θ / α) * ·) h
  change t ^ (θ / α) * (t ^ γ * rlStable α (β - α * γ) t x) =
      t ^ (θ / α) * (t ^ ((β - 1) / α) * rlStable α (β - α * γ) 1 (x * t ^ (-(1 / α)))) at hmul
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add ht, ← Real.rpow_add ht] at hmul
  have he1 : θ / α + γ = γ + θ / α := by ring
  have he2 : θ / α + (β - 1) / α = (β + θ - 1) / α := by ring
  rwa [he1, he2] at hmul

end Papers.arxiv_2304_00526
