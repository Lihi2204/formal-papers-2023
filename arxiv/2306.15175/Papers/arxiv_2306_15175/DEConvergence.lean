module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SincStrip
public import Papers.arxiv_2306_15175.DEHolomorphic
public import Papers.arxiv_2306_15175.DESincApprox

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Convergence Theorems for Double-Exponential Sinc Approximation

This module proves the Double-Exponential (DE) Sinc discretization lemma and the full
DE-Sinc convergence theorems (without and with boundary treatment) of Okayama, Hara, and Goto
(`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`) on `deDomainHol` under standard Lean axioms:

* `de_discretization_error` (`\label{lem:discretization}`, Okayama 2018, Lemma 4.16):
  contour-integral strip discretization bound via `Approximation.norm_sub_deSincInf_le_of_strip`.
* `thm_deSinc_with_constant`, `thm_deSinc_with_constant_sSup`,
  `thm_deSinc_with_constant_eq_Cast` (`\label{thm:DE-Sinc-with-constant}`, `\label{eq:Cast}`):
  explicit-constant DE-Sinc convergence bounds combining `de_discretization_error`,
  `deSinc_truncation_tsum_bound`, and `deSinc_const_reduction_exact`.
* `thm_deSinc`, `thm_deSinc_sSup` (`\label{thm:DE-Sinc}`): existential-constant DE-Sinc
  convergence theorems.
* `thm_deSinc_boundary_naive`, `thm_deSinc_boundary_naive_sSup` (`\label{thm:naive}`),
  `thm_deSinc_boundary`, `thm_deSinc_boundary_sSup` (`\label{thm:DE-Sinc-boundary}`):
  boundary-treatment DE-Sinc convergence theorems under assumptions on `boundarySub`.
* `thm_deSinc_boundary_hoelder`, `thm_deSinc_boundary_hoelder_sSup`: Hölder-hypothesis
  boundary-treatment DE-Sinc convergence theorems using `boundarySub_bound_of_mem_deDomainHol`.
* `deSincApprox_exp_neg_mul_witness`: positive non-vacuity witness `z ↦ z * exp (-z)` verifying
  all hypotheses and conclusions of `thm_deSinc_with_constant` and `thm_deSinc`.
-/

public section

open Complex Real Set Filter Topology MeasureTheory

namespace Papers.arxiv_2306_15175

/-! ### 1. Strip, Integrability, and Grid-Summability Helpers -/

private theorem cos_pi_half_sin_pos_and_le {d y : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hy : |y| ≤ d) :
    0 < Real.cos ((Real.pi / 2) * Real.sin d) ∧
      Real.cos ((Real.pi / 2) * Real.sin d) ≤ Real.cos ((Real.pi / 2) * Real.sin y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsd0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsd1 : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith) le_rfl hd
  have hcos_d_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [hpi, hsd0], by nlinarith only [hpi, hsd1]⟩
  have hsy_le : |Real.sin y| ≤ Real.sin d := by
    have h1 : Real.sin |y| ≤ Real.sin d :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (x := |y|) (y := d)
        (by linarith [abs_nonneg y, hpi]) hd.le hy
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at h1 hy
      rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy, hd, hpi]))]
    · rw [abs_of_nonpos hy0, Real.sin_neg] at h1
      rwa [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hy0
        (by linarith [abs_of_nonpos hy0, hy, hd, hpi]))]
  refine ⟨hcos_d_pos, ?_⟩
  rw [← Real.cos_abs ((Real.pi / 2) * Real.sin y)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith only [hpi, hsd1]) ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  nlinarith only [hpi, hsy_le]

private theorem cos_pos_and_le {d y : ℝ} (hd : d < Real.pi / 2) (hy : |y| ≤ d) :
    0 < Real.cos d ∧ Real.cos d ≤ Real.cos y := by
  have hd_nn : 0 ≤ d := (abs_nonneg y).trans hy
  have hcos_pos : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  refine ⟨hcos_pos, ?_⟩
  rw [← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]) hy

private theorem one_add_exp_neg_mul_one_add_exp_ge (a : ℝ) :
    Real.exp |a| ≤ (1 + Real.exp (-a)) * (1 + Real.exp a) := by
  have h1 : 0 < Real.exp (-a) := Real.exp_pos (-a)
  have h2 : 0 < Real.exp a := Real.exp_pos a
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]; nlinarith only [h1, h2]
  · rw [abs_of_nonpos ha]; nlinarith only [h1, h2]

private theorem cosh_le_one_add_abs_sinh (x : ℝ) :
    Real.cosh x ≤ 1 + |Real.sinh x| := by
  have hsq : Real.cosh x ^ 2 ≤ (1 + |Real.sinh x|) ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq x
    have ha : |Real.sinh x| ^ 2 = Real.sinh x ^ 2 := sq_abs _
    nlinarith only [h, ha, abs_nonneg (Real.sinh x)]
  nlinarith only [hsq, Real.cosh_pos x, abs_nonneg (Real.sinh x)]

private theorem abs_le_abs_sinh (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
    exact Real.self_le_sinh_iff.mpr hx
  · rw [abs_of_nonpos hx, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), ← Real.sinh_neg]
    exact Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hx)

private theorem one_add_mul_exp_neg_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    (1 + u) * Real.exp (-c * u) ≤ 1 + 1 / c := by
  have hcu : c * u + 1 ≤ Real.exp (c * u) := Real.add_one_le_exp (c * u)
  have hexp_mul : Real.exp (c * u) * Real.exp (-c * u) = 1 := by
    rw [← Real.exp_add, show c * u + -c * u = 0 by ring, Real.exp_zero]
  have h1 : Real.exp (-c * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hu)
  have h2 : c * (u * Real.exp (-c * u)) ≤ 1 := by
    have hle : c * u * Real.exp (-c * u) ≤ Real.exp (c * u) * Real.exp (-c * u) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    nlinarith only [hle, hexp_mul]
  have h3 : u * Real.exp (-c * u) ≤ 1 / c := (le_div_iff₀ hc).mpr (by linarith)
  linarith

private theorem deTransformHol_strip_pointwise {f : ℂ → ℂ} {d cDagger μ : ℝ}
    (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ)
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ)
    {x y : ℝ} (hy : |y| < d) :
    ‖f (deTransformHol ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      cDagger * (Real.pi / (Real.cos ((Real.pi / 2) * Real.sin y) ^ 2 * Real.cos y)) ^ μ *
        Real.cosh x ^ μ * Real.exp (-Real.pi * μ * |Real.sinh x| * Real.cos y) := by
  let ζ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hy_pi : |y| < Real.pi / 2 := hy.trans hd
  have hζ_mem : ζ ∈ stripDomain d := by
    rw [mem_stripDomain_iff]
    simpa [ζ] using hy
  have hz_mem : deTransformHol ζ ∈ deDomainHol d := mem_deDomainHol_iff.mpr ⟨ζ, hζ_mem, rfl⟩
  have hcosy : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hy_pi], by linarith [abs_lt.mp hy_pi]⟩
  have hsy_lt : |Real.sin y| < 1 := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy_pi
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos]))]
      simpa [Real.sin_pi_div_two] using
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := y) (by linarith [Real.pi_pos]) le_rfl hy_pi
    · rw [abs_of_nonpos hy0] at hy_pi
      rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hy0
        (by linarith [Real.pi_pos])), ← Real.sin_neg]
      simpa [Real.sin_pi_div_two] using
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := -y) (by linarith [Real.pi_pos]) le_rfl hy_pi
  have hφ_abs : |(Real.pi / 2) * Real.sin y| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    nlinarith only [Real.pi_pos, hsy_lt]
  have hcosφ : 0 < Real.cos ((Real.pi / 2) * Real.sin y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hφ_abs], by linarith [abs_lt.mp hφ_abs]⟩
  set cφ : ℝ := Real.cos ((Real.pi / 2) * Real.sin y)
  set cy : ℝ := Real.cos y
  set a : ℝ := Real.pi * Real.sinh x * Real.cos y
  have hde_le : ‖deTransformHol ζ‖ ≤
      (1 / (cφ * cy)) * (Real.pi * Real.cosh x / (1 + Real.exp (-a))) := by
    have h0 := norm_deTransformHol_le (x := x) hy_pi
    have ha_neg : -Real.pi * Real.sinh x * Real.cos y = -a := by dsimp [a]; ring
    rw [ha_neg] at h0
    dsimp only [ζ, cφ, cy]
    exact h0
  have hexp_le : ‖Complex.exp (-deTransformHol ζ)‖ ≤ 1 / ((1 + Real.exp a) * cφ) := by
    have hζ_im : |ζ.im| < Real.pi / 2 := by simpa [ζ] using hy_pi
    rw [exp_neg_deTransformHol hζ_im]
    exact norm_inv_one_add_exp_pi_sinh_le hy_pi
  have ha_abs : |a| = Real.pi * |Real.sinh x| * cy := by
    dsimp [a, cy]
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hcosy]
  have hden_ge : Real.exp |a| ≤ (1 + Real.exp (-a)) * (1 + Real.exp a) :=
    one_add_exp_neg_mul_one_add_exp_ge a
  have hprod_le : ‖deTransformHol ζ‖ * ‖Complex.exp (-deTransformHol ζ)‖ ≤
      (Real.pi / (cφ ^ 2 * cy)) * Real.cosh x * Real.exp (-Real.pi * |Real.sinh x| * cy) := by
    have h1 : ‖deTransformHol ζ‖ * ‖Complex.exp (-deTransformHol ζ)‖ ≤
        ((1 / (cφ * cy)) * (Real.pi * Real.cosh x / (1 + Real.exp (-a)))) *
          (1 / ((1 + Real.exp a) * cφ)) :=
      mul_le_mul hde_le hexp_le (norm_nonneg _) (by positivity)
    have h2 : ((1 / (cφ * cy)) * (Real.pi * Real.cosh x / (1 + Real.exp (-a)))) *
          (1 / ((1 + Real.exp a) * cφ)) =
        (Real.pi * Real.cosh x) / (cφ ^ 2 * cy * ((1 + Real.exp (-a)) * (1 + Real.exp a))) := by
      have h1a : 1 + Real.exp (-a) ≠ 0 := by positivity
      have h2a : 1 + Real.exp a ≠ 0 := by positivity
      field_simp [cφ, cy, hcosφ.ne', hcosy.ne', h1a, h2a]
    have h3 : (Real.pi * Real.cosh x) / (cφ ^ 2 * cy * ((1 + Real.exp (-a)) * (1 + Real.exp a))) ≤
        (Real.pi * Real.cosh x) / (cφ ^ 2 * cy * Real.exp |a|) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have h4 : (Real.pi * Real.cosh x) / (cφ ^ 2 * cy * Real.exp |a|) =
        (Real.pi / (cφ ^ 2 * cy)) * Real.cosh x * Real.exp (-Real.pi * |Real.sinh x| * cy) := by
      rw [ha_abs, show -Real.pi * |Real.sinh x| * cy = -(Real.pi * |Real.sinh x| * cy) by ring,
        Real.exp_neg]
      field_simp [cφ, cy, hcosφ.ne', hcosy.ne', (Real.exp_pos _).ne']
    exact h1.trans (h2.le.trans (h3.trans h4.le))
  have hpow := Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hprod_le hμ0.le
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.mul_rpow (by positivity) (Real.cosh_pos x).le,
    ← Real.exp_mul] at hpow
  have hbound := hf_bound (deTransformHol ζ) hz_mem
  have hrhs : cDagger * (‖deTransformHol ζ‖ ^ μ * ‖Complex.exp (-deTransformHol ζ)‖ ^ μ) =
      cDagger * ‖deTransformHol ζ‖ ^ μ * ‖Complex.exp (-deTransformHol ζ)‖ ^ μ := by ring
  have hexp_eq : (-Real.pi * |Real.sinh x| * cy) * μ =
      -Real.pi * μ * |Real.sinh x| * cy := by ring
  rw [hexp_eq] at hpow
  calc ‖f (deTransformHol ζ)‖
      ≤ cDagger * ‖deTransformHol ζ‖ ^ μ * ‖Complex.exp (-deTransformHol ζ)‖ ^ μ := hbound
    _ = cDagger * (‖deTransformHol ζ‖ ^ μ * ‖Complex.exp (-deTransformHol ζ)‖ ^ μ) := hrhs.symm
    _ ≤ cDagger * ((Real.pi / (cφ ^ 2 * cy)) ^ μ * Real.cosh x ^ μ *
          Real.exp (-Real.pi * μ * |Real.sinh x| * cy)) :=
        mul_le_mul_of_nonneg_left hpow hc.le
    _ = cDagger * (Real.pi / (cφ ^ 2 * cy)) ^ μ * Real.cosh x ^ μ *
          Real.exp (-Real.pi * μ * |Real.sinh x| * cy) := by ring

private theorem deTransformHol_grid_summable {f : ℂ → ℂ} {d cDagger μ h : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hh : 0 < h)
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    Summable (fun k : ℤ ↦ ‖f (deTransformHol ((k * h : ℝ) : ℂ))‖) := by
  set c : ℝ := Real.pi * μ
  have hc_pos : 0 < c := by positivity
  have hc2_pos : 0 < c / 2 := by positivity
  set C₀ : ℝ := cDagger * Real.pi ^ μ * (1 + 1 / (c / 2))
  have hreal_bound : ∀ x : ℝ,
      ‖f (deTransformHol (x : ℂ))‖ ≤ C₀ * Real.exp (-(c / 2) * |x|) := by
    intro x
    have hpt := deTransformHol_strip_pointwise hd hc hμ0 hf_bound (x := x) (y := 0)
      (by simpa using hd0)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.sin_zero, mul_zero,
      Real.cos_zero, one_pow, mul_one, div_one] at hpt
    have hcosh_pow : Real.cosh x ^ μ ≤ 1 + |Real.sinh x| :=
      (Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) hμ1).trans
        (by simpa using cosh_le_one_add_abs_sinh x)
    have hexp_split : Real.exp (-c * |Real.sinh x|) =
        Real.exp (-(c / 2) * |Real.sinh x|) * Real.exp (-(c / 2) * |Real.sinh x|) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := one_add_mul_exp_neg_le hc2_pos (abs_nonneg (Real.sinh x))
    have h2 : Real.exp (-(c / 2) * |Real.sinh x|) ≤ Real.exp (-(c / 2) * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (abs_le_abs_sinh x) (by linarith))
    calc ‖f (deTransformHol (x : ℂ))‖
        ≤ cDagger * Real.pi ^ μ * Real.cosh x ^ μ * Real.exp (-c * |Real.sinh x|) := by
          simpa [c, mul_assoc] using hpt
      _ ≤ cDagger * Real.pi ^ μ * ((1 + |Real.sinh x|) * Real.exp (-c * |Real.sinh x|)) := by
          rw [mul_assoc (cDagger * Real.pi ^ μ)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcosh_pow (Real.exp_pos _).le) (by positivity)
      _ = cDagger * Real.pi ^ μ *
            (((1 + |Real.sinh x|) * Real.exp (-(c / 2) * |Real.sinh x|)) *
              Real.exp (-(c / 2) * |Real.sinh x|)) := by
          rw [hexp_split]; ring_nf
      _ ≤ cDagger * Real.pi ^ μ * ((1 + 1 / (c / 2)) * Real.exp (-(c / 2) * |x|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = C₀ * Real.exp (-(c / 2) * |x|) := by dsimp [C₀]; ring
  have hsum_nat : ∀ a : ℝ, 0 < a → Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) := by
    intro a ha
    refine (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have ha_pos : 0 < (c / 2) * h := mul_pos hc2_pos hh
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hsum_nat ((c / 2) * h) ha_pos).mul_left C₀)
    have hle := hreal_bound ((n : ℝ) * h)
    have habs : |((n : ℝ) * h)| = (n : ℝ) * h :=
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hh.le)
    rw [habs] at hle
    refine hle.trans_eq ?_
    congr 1; congr 1; ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hsum_nat ((c / 2) * h) ha_pos).mul_left (C₀ * Real.exp (-((c / 2) * h))))
    have hle := hreal_bound (-(((n : ℝ) + 1) * h))
    have habs : |-(((n : ℝ) + 1) * h)| = ((n : ℝ) + 1) * h := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hh.le)]
    rw [habs] at hle
    have hcast : (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -(((n : ℝ) + 1) * h) := by push_cast; ring
    rw [hcast]
    refine hle.trans_eq ?_
    rw [show -(c / 2) * (((n : ℝ) + 1) * h) = -((c / 2) * h) + -((c / 2) * h) * (n : ℝ) by ring,
      Real.exp_add]
    ring

private theorem deTransformHol_strip_bounded {f : ℂ → ℂ} {d cDagger μ b : ℝ}
    (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hb : b ∈ Set.Ioo 0 d)
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖f (deTransformHol ζ)‖ ≤ M := by
  have hb_pi : b < Real.pi / 2 := hb.2.trans hd
  have hcφ_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin b) :=
    (cos_pi_half_sin_pos_and_le hb.1 hb_pi (by rw [abs_of_pos hb.1])).1
  have hcb_pos : 0 < Real.cos b :=
    (cos_pos_and_le hb_pi (by rw [abs_of_pos hb.1])).1
  have hc_pos : 0 < Real.pi * μ * Real.cos b := by positivity
  let M : ℝ :=
    cDagger * (Real.pi / (Real.cos ((Real.pi / 2) * Real.sin b) ^ 2 * Real.cos b)) ^ μ *
      (1 + 1 / (Real.pi * μ * Real.cos b))
  refine ⟨M, fun ζ hζ ↦ ?_⟩
  have hζd : |ζ.im| < d := hζ.trans_lt hb.2
  have hpt := deTransformHol_strip_pointwise hd hc hμ0 hf_bound (x := ζ.re) (y := ζ.im) hζd
  rw [Complex.re_add_im ζ] at hpt
  have hcφ_le :
      Real.cos ((Real.pi / 2) * Real.sin b) ≤ Real.cos ((Real.pi / 2) * Real.sin ζ.im) :=
    (cos_pi_half_sin_pos_and_le hb.1 hb_pi hζ).2
  have hcb_le : Real.cos b ≤ Real.cos ζ.im := (cos_pos_and_le hb_pi hζ).2
  have hcos_im_pos : 0 < Real.cos ζ.im := hcb_pos.trans_le hcb_le
  have hden_le : Real.cos ((Real.pi / 2) * Real.sin b) ^ 2 * Real.cos b ≤
      Real.cos ((Real.pi / 2) * Real.sin ζ.im) ^ 2 * Real.cos ζ.im :=
    mul_le_mul (pow_le_pow_left₀ hcφ_pos.le hcφ_le 2) hcb_le hcb_pos.le (by positivity)
  have hfac_le : (Real.pi / (Real.cos ((Real.pi / 2) * Real.sin ζ.im) ^ 2 * Real.cos ζ.im)) ^ μ ≤
      (Real.pi / (Real.cos ((Real.pi / 2) * Real.sin b) ^ 2 * Real.cos b)) ^ μ :=
    Real.rpow_le_rpow (div_nonneg Real.pi_pos.le (mul_nonneg (sq_nonneg _) hcos_im_pos.le))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden_le) hμ0.le
  have hcosh_le : Real.cosh ζ.re ^ μ ≤ 1 + |Real.sinh ζ.re| :=
    (Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh ζ.re) hμ1).trans
      (by simpa using cosh_le_one_add_abs_sinh ζ.re)
  have hexp_le : Real.exp (-Real.pi * μ * |Real.sinh ζ.re| * Real.cos ζ.im) ≤
      Real.exp (-(Real.pi * μ * Real.cos b) * |Real.sinh ζ.re|) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul :=
      mul_le_mul_of_nonneg_left hcb_le (by positivity : 0 ≤ Real.pi * μ * |Real.sinh ζ.re|)
    linarith
  have h1 := one_add_mul_exp_neg_le hc_pos (abs_nonneg (Real.sinh ζ.re))
  calc ‖f (deTransformHol ζ)‖
      ≤ cDagger * (Real.pi / (Real.cos ((Real.pi / 2) * Real.sin ζ.im) ^ 2 * Real.cos ζ.im)) ^ μ *
          Real.cosh ζ.re ^ μ * Real.exp (-Real.pi * μ * |Real.sinh ζ.re| * Real.cos ζ.im) := hpt
    _ ≤ cDagger * (Real.pi / (Real.cos ((Real.pi / 2) * Real.sin b) ^ 2 * Real.cos b)) ^ μ *
          ((1 + |Real.sinh ζ.re|) *
            Real.exp (-(Real.pi * μ * Real.cos b) * |Real.sinh ζ.re|)) := by
        rw [mul_assoc (cDagger * _)]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfac_le hc.le)
          (mul_le_mul hcosh_le hexp_le (Real.exp_pos _).le (by positivity))
          (by positivity) (by positivity)
    _ ≤ M := mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem integrable_cosh_mul_exp_neg_abs_sinh {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * |Real.sinh t|)) ∧
      ∫ t : ℝ, Real.cosh t * Real.exp (-c * |Real.sinh t|) ≤ 2 / c := by
  let g : ℝ → ℝ := fun t ↦ -(Real.exp (-c * Real.sinh t) / c)
  let g' : ℝ → ℝ := fun t ↦ Real.cosh t * Real.exp (-c * Real.sinh t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * Real.sinh s))
        (Real.exp (-c * Real.sinh t) * (-c * Real.cosh t)) t :=
      ((Real.hasDerivAt_sinh t).const_mul (-c)).exp
    convert (h1.div_const c).neg using 1
    dsimp [g']; field_simp [hc.ne']
  have hg'_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g' t := fun t _ ↦ by dsimp [g']; positivity
  have hsinh_top : Tendsto Real.sinh atTop atTop :=
    tendsto_atTop_mono' atTop
      (eventually_ge_atTop 0 |>.mono fun _ ht ↦ Real.self_le_sinh_iff.mpr ht) tendsto_id
  have hlim : Tendsto g atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -c * Real.sinh t) atTop atBot := by
      have h1 := tendsto_neg_atTop_atBot.comp (hsinh_top.const_mul_atTop hc)
      exact h1.congr fun t ↦ (neg_mul c (Real.sinh t)).symm
    simpa [g] using ((Real.tendsto_exp_atBot.comp harg).div_const c).neg
  have hg'_int : IntegrableOn g' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nn hlim
  have hg'_val : ∫ t in Set.Ioi (0 : ℝ), g' t = 1 / c := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int hlim]
    simp [g]
  let H : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator g'
  have hH_int : Integrable H :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hg'_int)
  have hH_val : ∫ t : ℝ, H t = 1 / c := by
    rw [integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm, hg'_val]
  have hdom : ∀ t : ℝ, Real.cosh t * Real.exp (-c * |Real.sinh t|) ≤ H t + H (-t) := by
    intro t
    rcases le_total 0 t with ht | ht
    · have hsh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
      have hHt : H t = g' t := Set.indicator_of_mem (ht : t ∈ Set.Ici 0) g'
      rw [abs_of_nonneg hsh]
      change g' t ≤ H t + H (-t)
      rw [hHt]
      linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
        (fun s _ ↦ show 0 ≤ g' s by dsimp [g']; positivity) (-t)]
    · have hsh : Real.sinh t ≤ 0 := Real.sinh_nonpos_iff.mpr ht
      have hHnt : H (-t) = g' (-t) :=
        Set.indicator_of_mem (neg_nonneg.mpr ht : -t ∈ Set.Ici 0) g'
      have heq : Real.cosh t * Real.exp (-c * |Real.sinh t|) = g' (-t) := by
        dsimp [g']
        rw [abs_of_nonpos hsh, Real.cosh_neg, Real.sinh_neg]
      rw [heq, hHnt]
      linarith [Set.indicator_nonneg (s := Set.Ici (0 : ℝ))
        (fun s _ ↦ show 0 ≤ g' s by dsimp [g']; positivity) t]
  have hint : Integrable (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * |Real.sinh t|)) :=
    (hH_int.add hH_int.comp_neg).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hdom t)
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, Real.cosh t * Real.exp (-c * |Real.sinh t|)
      ≤ ∫ t : ℝ, (H t + H (-t)) := integral_mono hint (hH_int.add hH_int.comp_neg) hdom
    _ = (∫ t : ℝ, H t) + ∫ t : ℝ, H (-t) := integral_add hH_int hH_int.comp_neg
    _ = 1 / c + 1 / c := by rw [integral_neg_eq_self H, hH_val]
    _ = 2 / c := by ring

private theorem deTransformHol_horiz_integrable_and_bound {f : ℂ → ℂ} {d cDagger μ b y : ℝ}
    (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hb : b ∈ Set.Ioo 0 d) (hy : |y| = b)
    (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    Integrable (fun t : ℝ ↦ f (deTransformHol ((t : ℂ) + (y : ℂ) * Complex.I))) ∧
      ∫ t : ℝ, ‖f (deTransformHol ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        (2 * cDagger * Real.pi ^ (μ - 1)) /
          (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)) := by
  have hb_pi : b < Real.pi / 2 := hb.2.trans hd
  have hcφ_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin b) :=
    (cos_pi_half_sin_pos_and_le hb.1 hb_pi (by rw [abs_of_pos hb.1])).1
  have hcb_pos : 0 < Real.cos b :=
    (cos_pos_and_le hb_pi (by rw [abs_of_pos hb.1])).1
  have hcos_eq1 :
      Real.cos ((Real.pi / 2) * Real.sin y) = Real.cos ((Real.pi / 2) * Real.sin b) := by
    rcases (abs_eq hb.1.le).mp hy with rfl | rfl
    · rfl
    · rw [Real.sin_neg, mul_neg, Real.cos_neg]
  have hcos_eq2 : Real.cos y = Real.cos b := by rw [← Real.cos_abs y, hy]
  let c : ℝ := Real.pi * μ * Real.cos b
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let Cb : ℝ := cDagger * (Real.pi / (Real.cos ((Real.pi / 2) * Real.sin b) ^ 2 * Real.cos b)) ^ μ
  have hCb_nn : 0 ≤ Cb := by dsimp [Cb]; positivity
  obtain ⟨hint_exp, hint_exp_le⟩ := integrable_cosh_mul_exp_neg_abs_sinh hc_pos
  have hdom : ∀ t : ℝ,
      ‖f (deTransformHol ((t : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        Cb * (Real.cosh t * Real.exp (-c * |Real.sinh t|)) := by
    intro t
    have hpt := deTransformHol_strip_pointwise hd hc hμ0 hf_bound (x := t) (y := y)
      (hy.symm ▸ hb.2)
    rw [hcos_eq1, hcos_eq2] at hpt
    have hcosh_le : Real.cosh t ^ μ ≤ Real.cosh t := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh t) hμ1
    calc ‖f (deTransformHol ((t : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ Cb * Real.cosh t ^ μ * Real.exp (-c * |Real.sinh t|) := by
          have hexp_arg : -Real.pi * μ * |Real.sinh t| * Real.cos b = -c * |Real.sinh t| := by
            dsimp [c]; ring
          rw [hexp_arg] at hpt
          exact hpt
      _ ≤ Cb * (Real.cosh t * Real.exp (-c * |Real.sinh t|)) := by
          rw [mul_assoc Cb]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcosh_le (Real.exp_pos _).le) hCb_nn
  have hcont : Continuous (fun t : ℝ ↦ f (deTransformHol ((t : ℂ) + (y : ℂ) * Complex.I))) := by
    refine hf_diff.continuousOn.comp_continuous ?_ fun t ↦ mem_deDomainHol_iff.mpr
      ⟨(t : ℂ) + (y : ℂ) * Complex.I, ?_, rfl⟩
    · refine (differentiableOn_deTransformHol_strip hd.le).continuousOn.comp_continuous
        (by fun_prop) fun t ↦ ?_
      rw [mem_stripDomain_iff]
      simpa [hy] using hb.2
    · rw [mem_stripDomain_iff]
      simpa [hy] using hb.2
  have hint : Integrable (fun t : ℝ ↦ f (deTransformHol ((t : ℂ) + (y : ℂ) * Complex.I))) :=
    (hint_exp.const_mul Cb).mono' hcont.aestronglyMeasurable (ae_of_all _ hdom)
  refine ⟨hint, ?_⟩
  have hint_mono := integral_mono hint.norm (hint_exp.const_mul Cb) hdom
  rw [integral_const_mul] at hint_mono
  have hfac_rew : Cb * (2 / c) =
      (2 * cDagger * Real.pi ^ (μ - 1)) /
        (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)) := by
    have hcφ2 : Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 : ℝ) =
        Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 : ℕ) := Real.rpow_two _
    have hc_pow : (Real.cos ((Real.pi / 2) * Real.sin b) ^ 2 * Real.cos b) ^ μ =
        Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ μ := by
      rw [Real.mul_rpow (by positivity) hcb_pos.le, ← hcφ2, ← Real.rpow_mul hcφ_pos.le]
    have hcb_add : Real.cos b * Real.cos b ^ μ = Real.cos b ^ (1 + μ) := by
      rw [add_comm, Real.rpow_add hcb_pos, Real.rpow_one, mul_comm]
    have hpi_sub : Real.pi ^ μ / Real.pi = Real.pi ^ (μ - 1) := by
      rw [Real.rpow_sub_one Real.pi_ne_zero]
    dsimp [Cb, c]
    rw [Real.div_rpow Real.pi_pos.le (by positivity), hc_pow]
    have hc1 : Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) ≠ 0 :=
      (Real.rpow_pos_of_pos hcφ_pos _).ne'
    have hc2 : Real.cos b ^ μ ≠ 0 := (Real.rpow_pos_of_pos hcb_pos _).ne'
    calc cDagger * (Real.pi ^ μ / (Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) *
            Real.cos b ^ μ)) * (2 / (Real.pi * μ * Real.cos b))
        = (2 * cDagger * (Real.pi ^ μ / Real.pi)) /
            (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) *
              (Real.cos b * Real.cos b ^ μ)) := by
          field_simp [Real.pi_ne_zero, hμ0.ne', hcb_pos.ne', hc1, hc2]
      _ = (2 * cDagger * Real.pi ^ (μ - 1)) /
            (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)) := by
          rw [hpi_sub, hcb_add]
  calc ∫ t : ℝ, ‖f (deTransformHol ((t : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ Cb * ∫ t : ℝ, Real.cosh t * Real.exp (-c * |Real.sinh t|) := hint_mono
    _ ≤ Cb * (2 / c) := mul_le_mul_of_nonneg_left hint_exp_le hCb_nn
    _ = (2 * cDagger * Real.pi ^ (μ - 1)) /
          (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)) := hfac_rew

/-! ### 2. Discretization Error Lemma (`\label{lem:discretization}`) -/

/-- Double-Exponential Sinc discretization error bound on `deDomainHol d`
(`\label{lem:discretization}`, Okayama 2018, Lemma 4.16). -/
theorem de_discretization_error {f : ℂ → ℂ} {d cDagger μ h : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hh : 0 < h) (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ)
    {t : ℝ} (ht : 0 < t) :
    ‖f (t : ℂ) - Approximation.deSincInf (fun ζ ↦ f (deTransformHol ζ)) h (deInv t)‖ ≤
      (4 * cDagger * Real.exp (-Real.pi * d / h)) /
        (Real.pi ^ (2 - μ) * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
          Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) := by
  let F : ℂ → ℂ := fun ζ ↦ f (deTransformHol ζ)
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} :=
    hf_diff.comp (differentiableOn_deTransformHol_strip hd.le)
      fun ζ hζ ↦ mem_deDomainHol_iff.mpr ⟨ζ, hζ, rfl⟩
  have hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖) :=
    deTransformHol_grid_summable hd0 hd hc hμ0 hμ1 hh hf_bound
  let g : ℝ → ℝ := fun b ↦
    (4 * cDagger * Real.exp (-Real.pi * b / h)) /
      (Real.pi ^ (2 - μ) * b * μ * (1 - Real.exp (-2 * Real.pi * b / h)) *
        Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ))
  have hFt : F (deInv t : ℂ) = f (t : ℂ) := by
    dsimp [F]
    rw [deTransformHol_ofReal, deTransform_deInv ht]
  have hb_bound : ∀ b ∈ Set.Ioo 0 d,
      ‖f (t : ℂ) - Approximation.deSincInf F h (deInv t)‖ ≤ g b := by
    intro b hb
    have hF_bdd := deTransformHol_strip_bounded hd hc hμ0 hμ1 hb hf_bound
    have hbot := deTransformHol_horiz_integrable_and_bound hd hc hμ0 hμ1 hb
      (y := -b) (by rw [abs_neg, abs_of_pos hb.1]) hf_diff hf_bound
    have htop := deTransformHol_horiz_integrable_and_bound hd hc hμ0 hμ1 hb
      (y := b) (abs_of_pos hb.1) hf_diff hf_bound
    have hF_bot : Integrable (fun s : ℝ ↦ F ((s : ℂ) - (b : ℂ) * Complex.I)) := by
      refine hbot.1.congr (ae_of_all _ fun s ↦ ?_)
      exact congrArg F (by push_cast; ring)
    have hF_top : Integrable (fun s : ℝ ↦ F ((s : ℂ) + (b : ℂ) * Complex.I)) := htop.1
    have hstrip := Approximation.norm_sub_deSincInf_le_of_strip hh hb hF_diff hF_sum hF_bdd
      hF_bot hF_top (deInv t)
    rw [hFt] at hstrip
    have hbot_int : ∫ s : ℝ, ‖F ((s : ℂ) - (b : ℂ) * Complex.I)‖ =
        ∫ s : ℝ, ‖f (deTransformHol ((s : ℂ) + ((-b : ℝ) : ℂ) * Complex.I))‖ := by
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      exact congrArg (fun ζ ↦ ‖f (deTransformHol ζ)‖) (by push_cast; ring)
    have hsum_int :
        (∫ s : ℝ, ‖F ((s : ℂ) - (b : ℂ) * Complex.I)‖) +
          (∫ s : ℝ, ‖F ((s : ℂ) + (b : ℂ) * Complex.I)‖) ≤
          2 * ((2 * cDagger * Real.pi ^ (μ - 1)) /
            (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ))) := by
      rw [hbot_int]
      linarith [hbot.2, htop.2]
    have hpre_nn : 0 ≤ Real.exp (-Real.pi * b / h) /
        (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h))) := by
      have h1m : 0 < 1 - Real.exp (-2 * Real.pi * b / h) := by
        have hlt : Real.exp (-2 * Real.pi * b / h) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hb.1]) hh)
        linarith
      exact div_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg Real.pi_pos.le hb.1.le) h1m.le)
    have hb_pi : b < Real.pi / 2 := hb.2.trans hd
    have hcφ_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin b) :=
      (cos_pi_half_sin_pos_and_le hb.1 hb_pi (by rw [abs_of_pos hb.1])).1
    have hcb_pos : 0 < Real.cos b := (cos_pos_and_le hb_pi (by rw [abs_of_pos hb.1])).1
    have h1m_ne : 1 - Real.exp (-2 * Real.pi * b / h) ≠ 0 := by
      have hlt : Real.exp (-2 * Real.pi * b / h) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hb.1]) hh)
      linarith
    have hcφ_ne : Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) ≠ 0 :=
      (Real.rpow_pos_of_pos hcφ_pos _).ne'
    have hcb_ne : Real.cos b ^ (1 + μ) ≠ 0 := (Real.rpow_pos_of_pos hcb_pos _).ne'
    have hpi_sub : Real.pi ^ (μ - 1) / Real.pi = Real.pi ^ (μ - 2) := by
      rw [← Real.rpow_sub_one Real.pi_ne_zero]
      ring_nf
    have hpi_inv : (Real.pi ^ (2 - μ))⁻¹ = Real.pi ^ (μ - 2) := by
      rw [← Real.rpow_neg Real.pi_pos.le, neg_sub]
    have halg : (Real.exp (-Real.pi * b / h) /
          (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
          (2 * ((2 * cDagger * Real.pi ^ (μ - 1)) /
            (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)))) =
        g b := by
      dsimp [g]
      rw [← hpi_inv] at hpi_sub
      have hpi_pow_ne : Real.pi ^ (2 - μ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      calc (Real.exp (-Real.pi * b / h) /
              (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h)))) *
            (2 * ((2 * cDagger * Real.pi ^ (μ - 1)) /
              (μ * Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ))))
          = (4 * cDagger * Real.exp (-Real.pi * b / h) * (Real.pi ^ (μ - 1) / Real.pi)) /
              (b * μ * (1 - Real.exp (-2 * Real.pi * b / h)) *
                Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)) := by
            field_simp [Real.pi_ne_zero, hb.1.ne', h1m_ne, hμ0.ne', hcφ_ne, hcb_ne]
            ring
        _ = (4 * cDagger * Real.exp (-Real.pi * b / h)) /
              (Real.pi ^ (2 - μ) * b * μ * (1 - Real.exp (-2 * Real.pi * b / h)) *
                Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)) := by
            rw [hpi_sub]
            field_simp [hpi_pow_ne, hb.1.ne', h1m_ne, hμ0.ne', hcφ_ne, hcb_ne]
    exact hstrip.trans ((mul_le_mul_of_nonneg_left hsum_int hpre_nn).trans_eq halg)
  have hcosdφ_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    (cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_of_pos hd0])).1
  have hcosd_pos : 0 < Real.cos d := (cos_pos_and_le hd (by rw [abs_of_pos hd0])).1
  have hcont : ContinuousAt g d := by
    have hnum : ContinuousAt (fun b : ℝ ↦ 4 * cDagger * Real.exp (-Real.pi * b / h)) d :=
      Continuous.continuousAt (by fun_prop)
    have h1m : ContinuousAt (fun b : ℝ ↦ 1 - Real.exp (-2 * Real.pi * b / h)) d :=
      Continuous.continuousAt (by fun_prop)
    have hc1 : ContinuousAt (fun b : ℝ ↦ Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ)) d :=
      (Continuous.continuousAt (by fun_prop)).rpow_const (Or.inl hcosdφ_pos.ne')
    have hc2 : ContinuousAt (fun b : ℝ ↦ Real.cos b ^ (1 + μ)) d :=
      (Continuous.continuousAt (by fun_prop)).rpow_const (Or.inl hcosd_pos.ne')
    have hden : ContinuousAt (fun b : ℝ ↦
        Real.pi ^ (2 - μ) * b * μ * (1 - Real.exp (-2 * Real.pi * b / h)) *
          Real.cos ((Real.pi / 2) * Real.sin b) ^ (2 * μ) * Real.cos b ^ (1 + μ)) d :=
      (((((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul h1m).mul hc1).mul
        hc2)
    have h1m_ne : 1 - Real.exp (-2 * Real.pi * d / h) ≠ 0 := by
      have hlt : Real.exp (-2 * Real.pi * d / h) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hh)
      linarith
    have hden_ne : Real.pi ^ (2 - μ) * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Real.rpow_pos_of_pos Real.pi_pos _).ne' hd0.ne') hμ0.ne') h1m_ne)
        (Real.rpow_pos_of_pos hcosdφ_pos _).ne') (Real.rpow_pos_of_pos hcosd_pos _).ne'
    exact hnum.div hden hden_ne
  have hlim : Tendsto g (𝓝[<] d) (𝓝 (g d)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ b in 𝓝[<] d,
      ‖f (t : ℂ) - Approximation.deSincInf F h (deInv t)‖ ≤ g b :=
    eventually_of_mem (Ioo_mem_nhdsLT hd0) hb_bound
  exact ge_of_tendsto hlim hev

/-! ### 3. Splitting Helper and Explicit-Constant DE-Sinc Convergence Theorems -/

private theorem tendsto_sum_symmetricIcc {α : Type*} [NormedAddCommGroup α] {a : ℤ → α}
    (ha : Summable a) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), a k) atTop (𝓝 (∑' k : ℤ, a k)) := by
  have hIcc : Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun K hK k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hnat : k.natAbs ≤ K := (Finset.le_sup hk).trans hK
    omega
  exact ha.hasSum.comp hIcc

private theorem deSincInf_eq_deSincApprox_add_tails (f : ℂ → ℂ) (n : ℕ) {h : ℝ} (t : ℝ)
    (hsum : Summable (fun k : ℤ ↦ ‖f (deTransformHol ((k * h : ℝ) : ℂ))‖)) :
    Approximation.deSincInf (fun ζ ↦ f (deTransformHol ζ)) h (deInv t) =
      deSincApprox f n h t +
        ((∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
            (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)) +
          (∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
            (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ))) := by
  let a : ℤ → ℂ := fun k ↦
    f (deTransform ((k : ℝ) * h)) * (sincBasis k h (deInv t) : ℂ)
  have ha_eq : (fun k : ℤ ↦
      f (deTransformHol ((k * h : ℝ) : ℂ)) *
        (Approximation.normSinc ((deInv t - k * h) / h) : ℂ)) = a := by
    ext k
    have hsinc : Approximation.normSinc ((deInv t - (k : ℝ) * h) / h) =
        sincBasis k h (deInv t) := by
      rw [Approximation.normSinc_def, sincBasis_def, mul_div_assoc]
    rw [deTransformHol_ofReal, hsinc]
  have ha_sum : Summable a := by
    rw [← ha_eq]
    exact Approximation.summable_deSincInf_of_summable_norm
      (F := fun ζ ↦ f (deTransformHol ζ)) hsum (deInv t)
  have hneg_sum : Summable (fun k : ℕ ↦ a (-((n + 1 + k : ℕ) : ℤ))) :=
    ha_sum.comp_injective fun k₁ k₂ h ↦ by omega
  have hpos_sum : Summable (fun k : ℕ ↦ a ((n + 1 + k : ℕ) : ℤ)) :=
    ha_sum.comp_injective fun k₁ k₂ h ↦ by omega
  have hsplit_K : ∀ K : ℕ, n ≤ K →
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), a k =
        (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a j) +
          ((∑ k ∈ Finset.range (K - n), a (-((n + 1 + k : ℕ) : ℤ))) +
            (∑ k ∈ Finset.range (K - n), a ((n + 1 + k : ℕ) : ℤ))) := by
    intro K hK
    have hsplit1 : Finset.Icc (-(K : ℤ)) (K : ℤ) =
        Finset.Icc (-(K : ℤ)) (n : ℤ) ∪ Finset.Icc ((n : ℤ) + 1) (K : ℤ) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj1 :
        Disjoint (Finset.Icc (-(K : ℤ)) (n : ℤ)) (Finset.Icc ((n : ℤ) + 1) (K : ℤ)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2
      omega
    have hsplit2 : Finset.Icc (-(K : ℤ)) (n : ℤ) =
        Finset.Icc (-(K : ℤ)) (-(n : ℤ) - 1) ∪ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj2 :
        Disjoint (Finset.Icc (-(K : ℤ)) (-(n : ℤ) - 1)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2
      omega
    have hneg_eq : ∑ j ∈ Finset.Icc (-(K : ℤ)) (-(n : ℤ) - 1), a j =
        ∑ k ∈ Finset.range (K - n), a (-((n + 1 + k : ℕ) : ℤ)) := by
      refine Finset.sum_bij (fun (j : ℤ) _ ↦ (-j - ((n : ℤ) + 1)).toNat) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨-((n + 1 + k : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
    have hpos_eq : ∑ j ∈ Finset.Icc ((n : ℤ) + 1) (K : ℤ), a j =
        ∑ k ∈ Finset.range (K - n), a ((n + 1 + k : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun (j : ℤ) _ ↦ (j - ((n : ℤ) + 1)).toNat) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨((n + 1 + k : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2, hneg_eq, hpos_eq]
    ring
  have hsub_top : Tendsto (fun K : ℕ ↦ K - n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    exact ⟨M + n, fun K hK ↦ by omega⟩
  have hlim_rhs : Tendsto (fun K : ℕ ↦
      (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a j) +
        ((∑ k ∈ Finset.range (K - n), a (-((n + 1 + k : ℕ) : ℤ))) +
          (∑ k ∈ Finset.range (K - n), a ((n + 1 + k : ℕ) : ℤ))))
      atTop
      (𝓝 ((∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a j) +
        ((∑' k : ℕ, a (-((n + 1 + k : ℕ) : ℤ))) +
          (∑' k : ℕ, a ((n + 1 + k : ℕ) : ℤ))))) :=
    tendsto_const_nhds.add
      ((hneg_sum.hasSum.tendsto_sum_nat.comp hsub_top).add
        (hpos_sum.hasSum.tendsto_sum_nat.comp hsub_top))
  have hev : ∀ᶠ K : ℕ in atTop,
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), a k =
        (∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a j) +
          ((∑ k ∈ Finset.range (K - n), a (-((n + 1 + k : ℕ) : ℤ))) +
            (∑ k ∈ Finset.range (K - n), a ((n + 1 + k : ℕ) : ℤ))) :=
    (eventually_ge_atTop n).mono hsplit_K
  have htsum_split := tendsto_nhds_unique
    ((tendsto_sum_symmetricIcc ha_sum).congr' hev) hlim_rhs
  rw [Approximation.deSincInf_def, ha_eq, htsum_split]
  have hmid : ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a j = deSincApprox f n h t := rfl
  have htail_neg : (∑' k : ℕ, a (-((n + 1 + k : ℕ) : ℤ))) =
      ∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ) := by
    refine tsum_congr fun k ↦ ?_
    dsimp [a]
    push_cast
    rfl
  have htail_pos : (∑' k : ℕ, a ((n + 1 + k : ℕ) : ℤ)) =
      ∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
        (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ) := by
    refine tsum_congr fun k ↦ ?_
    dsimp [a]
    push_cast
    rfl
  rw [hmid, htail_neg, htail_pos]

private theorem deSincConstExact_pos {cDagger d μ : ℝ}
    (hc : 0 < cDagger) (hd0 : 0 < d) (hd : d < Real.pi / 2) (hμ0 : 0 < μ) :
    0 < deSincConstExact cDagger d μ := by
  have hcosdφ : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    (cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_of_pos hd0])).1
  have hcosd : 0 < Real.cos d := (cos_pos_and_le hd (by rw [abs_of_pos hd0])).1
  have hars : 0 < Real.arsinh (d / μ) := Real.arsinh_pos_iff.mpr (by positivity)
  have h1m : 0 < 1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) := by
    have hlt : Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hars)
    linarith
  rw [deSincConstExact_def]
  positivity

/-- Explicit-constant DE-Sinc convergence theorem (`\label{thm:DE-Sinc-with-constant}`):
pointwise bound on `(0, ∞)` using `deSincConstExact`. -/
theorem thm_deSinc_with_constant {f : ℂ → ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ‖f (t : ℂ) - deSincApprox f n (deStep d μ n) t‖ ≤
      deSincConstExact cDagger d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  let h : ℝ := deStep d μ n
  have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hdisc := de_discretization_error hd0 hd hc hμ0 hμ1 hh hf_diff hf_bound ht
  have hf_real : ∀ x : ℝ,
      ‖f (deTransform x)‖ ≤ cDagger * |deTransform x| ^ μ * |Real.exp (-deTransform x)| ^ μ := by
    intro x
    have hx_mem : (deTransform x : ℂ) ∈ deDomainHol d :=
      mem_deDomainHol_iff.mpr ⟨(x : ℂ),
        by rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]; exact hd0,
        deTransformHol_ofReal x⟩
    have h1 := hf_bound (deTransform x : ℂ) hx_mem
    have hn1 : ‖(deTransform x : ℂ)‖ = |deTransform x| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hn2 : ‖Complex.exp (-(deTransform x : ℂ))‖ = |Real.exp (-deTransform x)| := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs]
    rwa [hn1, hn2] at h1
  have htrunc := deSinc_truncation_tsum_bound hc hμ0 hμ1 hh n t hf_real
  have hsum : Summable (fun k : ℤ ↦ ‖f (deTransformHol ((k * h : ℝ) : ℂ))‖) :=
    deTransformHol_grid_summable hd0 hd hc hμ0 hμ1 hh hf_bound
  have hsplit := deSincInf_eq_deSincApprox_add_tails f n t hsum
  have hdiff_eq : f (t : ℂ) - deSincApprox f n h t =
      (f (t : ℂ) - Approximation.deSincInf (fun ζ ↦ f (deTransformHol ζ)) h (deInv t)) +
        ((∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
            (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)) +
          (∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
            (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ))) := by
    rw [hsplit]
    ring
  have hred := deSinc_const_reduction_exact hd0 hd hμ0 hμ1 hc hn
  calc ‖f (t : ℂ) - deSincApprox f n h t‖
      ≤ ‖f (t : ℂ) - Approximation.deSincInf (fun ζ ↦ f (deTransformHol ζ)) h (deInv t)‖ +
          ‖(∑' k : ℕ, f (deTransform (-((n + 1 + k : ℕ) : ℝ) * h)) *
              (sincBasis (-((n + 1 + k : ℕ) : ℤ)) h (deInv t) : ℂ)) +
            (∑' k : ℕ, f (deTransform (((n + 1 + k : ℕ) : ℝ) * h)) *
              (sincBasis ((n + 1 + k : ℕ) : ℤ) h (deInv t) : ℂ))‖ := by
          rw [hdiff_eq]
          exact norm_add_le _ _
    _ ≤ (4 * cDagger * Real.exp (-Real.pi * d / h)) /
          (Real.pi ^ (2 - μ) * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
            Real.cos ((Real.pi / 2) * Real.sin d) ^ (2 * μ) * Real.cos d ^ (1 + μ)) +
        (2 * cDagger * Real.pi ^ (μ - 1) * Real.exp (-Real.pi * μ * Real.sinh ((n : ℝ) * h))) /
          (μ * h * Real.cosh ((n : ℝ) * h) ^ (1 - μ)) := add_le_add hdisc htrunc
    _ ≤ deSincConstExact cDagger d μ *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := hred

/-- Supremum form of `thm_deSinc_with_constant` over `t ∈ Set.Ioi (0 : ℝ)`
(`\label{thm:DE-Sinc-with-constant}`). -/
theorem thm_deSinc_with_constant_sSup {f : ℂ → ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ)
    {n : ℕ} (hn : 1 ≤ n) :
    sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
        ‖f (t.1 : ℂ) - deSincApprox f n (deStep d μ n) t.1‖) ≤
      deSincConstExact cDagger d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  refine csSup_le ⟨_, ⟨⟨1, Set.mem_Ioi.mpr zero_lt_one⟩, rfl⟩⟩ ?_
  rintro y ⟨⟨t, ht⟩, rfl⟩
  exact thm_deSinc_with_constant hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn ht

/-- Explicit-constant DE-Sinc convergence theorem using the printed formula `deSincConst`
(`\label{eq:Cast}`) under the side condition `1 ≤ d / μ`. -/
theorem thm_deSinc_with_constant_eq_Cast {f : ℂ → ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hdμ : 1 ≤ d / μ)
    (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ‖f (t : ℂ) - deSincApprox f n (deStep d μ n) t‖ ≤
      deSincConst cDagger d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  (thm_deSinc_with_constant hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn ht).trans
    (mul_le_mul_of_nonneg_right
      (deSincConstExact_le_deSincConst hd0 hμ0 hμ1 hc hdμ)
      (Real.exp_pos _).le)

/-! ### 4. Existential-Constant DE-Sinc Convergence Theorems (`\label{thm:DE-Sinc}`) -/

/-- Existential-constant DE-Sinc convergence theorem (`\label{thm:DE-Sinc}`): pointwise bound
with a positive constant `C` independent of `n` and `t`. -/
theorem thm_deSinc {f : ℂ → ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖f (t : ℂ) - deSincApprox f n (deStep d μ n) t‖ ≤
        C * Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  ⟨deSincConstExact cDagger d μ, deSincConstExact_pos hc hd0 hd hμ0,
    fun _ hn _ ht ↦ thm_deSinc_with_constant hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn ht⟩

/-- Supremum form of `thm_deSinc` over `t ∈ Set.Ioi (0 : ℝ)` (`\label{thm:DE-Sinc}`). -/
theorem thm_deSinc_sSup {f : ℂ → ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d, ‖f z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖f (t.1 : ℂ) - deSincApprox f n (deStep d μ n) t.1‖) ≤
        C * Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  ⟨deSincConstExact cDagger d μ, deSincConstExact_pos hc hd0 hd hμ0,
    fun _ hn ↦ thm_deSinc_with_constant_sSup hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn⟩

/-! ### 5. Boundary-Treatment DE-Sinc Convergence Theorems (`\label{thm:naive}`,
`\label{thm:DE-Sinc-boundary}`) -/

/-- Explicit-constant DE-Sinc convergence theorem with boundary treatment under assumptions on
`boundarySub tildeF p q` (`\label{thm:naive}`). -/
theorem thm_deSinc_boundary_naive {tildeF : ℂ → ℂ} {p q : ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖boundarySub tildeF p q z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ‖tildeF (t : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t‖ ≤
      deSincConstExact cDagger d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  have heq : tildeF (t : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t =
      boundarySub tildeF p q (t : ℂ) -
        deSincApprox (boundarySub tildeF p q) n (deStep d μ n) t := by
    rw [deSincBoundaryApprox_eq_add_deSincApprox, boundarySub_def]
    ring
  rw [heq]
  exact thm_deSinc_with_constant hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn ht

/-- Supremum form of `thm_deSinc_boundary_naive` over `t ∈ Set.Ioi (0 : ℝ)`
(`\label{thm:naive}`). -/
theorem thm_deSinc_boundary_naive_sSup {tildeF : ℂ → ℂ} {p q : ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖boundarySub tildeF p q z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ)
    {n : ℕ} (hn : 1 ≤ n) :
    sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
        ‖tildeF (t.1 : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t.1‖) ≤
      deSincConstExact cDagger d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  refine csSup_le ⟨_, ⟨⟨1, Set.mem_Ioi.mpr zero_lt_one⟩, rfl⟩⟩ ?_
  rintro y ⟨⟨t, ht⟩, rfl⟩
  exact thm_deSinc_boundary_naive hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn ht

/-- Existential-constant DE-Sinc convergence theorem with boundary treatment under assumptions
on `boundarySub tildeF p q` (`\label{thm:DE-Sinc-boundary}`). -/
theorem thm_deSinc_boundary {tildeF : ℂ → ℂ} {p q : ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖boundarySub tildeF p q z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖tildeF (t : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t‖ ≤
        C * Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  ⟨deSincConstExact cDagger d μ, deSincConstExact_pos hc hd0 hd hμ0,
    fun _ hn _ ht ↦ thm_deSinc_boundary_naive hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn ht⟩

/-- Supremum form of `thm_deSinc_boundary` over `t ∈ Set.Ioi (0 : ℝ)`
(`\label{thm:DE-Sinc-boundary}`). -/
theorem thm_deSinc_boundary_sSup {tildeF : ℂ → ℂ} {p q : ℂ} {d cDagger μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hf_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖boundarySub tildeF p q z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖tildeF (t.1 : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t.1‖) ≤
        C * Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  ⟨deSincConstExact cDagger d μ, deSincConstExact_pos hc hd0 hd hμ0,
    fun _ hn ↦ thm_deSinc_boundary_naive_sSup hd0 hd hc hμ0 hμ1 hf_diff hf_bound hn⟩

/-! ### 6. Hölder-Hypothesis Boundary-Treatment Convergence Theorems -/

/-- Boundary-treatment DE-Sinc convergence theorem under analyticity and endpoint Hölder bounds
directly on `tildeF` over `deDomainHol d`. -/
theorem thm_deSinc_boundary_hoelder {tildeF : ℂ → ℂ} {p q : ℂ} {d H μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hH : 0 < H) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (htildeF_diff : DifferentiableOn ℂ tildeF (deDomainHol d))
    (hq : ∀ z ∈ deDomainHol d, ‖tildeF z - q‖ ≤ H * ‖z‖ ^ μ)
    (hp : ∀ z ∈ deDomainHol d, ‖tildeF z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ μ)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ‖tildeF (t : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t‖ ≤
      (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
        ((cD d / Real.log (1 + cD d)) ^ μ + 1) *
        deSincConstExact 1 d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  have hinterp_diff : Differentiable ℂ (boundaryInterp p q) := by
    have hfun : boundaryInterp p q =
        fun z : ℂ ↦ (q + p * (Complex.exp z - 1)) / Complex.exp z :=
      funext (boundaryInterp_def p q)
    rw [hfun]
    exact ((differentiable_const q).add
      ((differentiable_const p).mul
        (Complex.differentiable_exp.sub (differentiable_const 1)))).div
      Complex.differentiable_exp Complex.exp_ne_zero
  have hf_diff : DifferentiableOn ℂ (boundarySub tildeF p q) (deDomainHol d) := by
    have hfun : boundarySub tildeF p q = fun z : ℂ ↦ tildeF z - boundaryInterp p q z :=
      funext (boundarySub_def tildeF p q)
    rw [hfun]
    exact htildeF_diff.sub hinterp_diff.differentiableOn
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    (cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_of_pos hd0])).1
  have hcD_pos : 0 < cD d / Real.log (1 + cD d) := by
    have hc1 : 1 < cD d := by rw [cD_def]; linarith [one_div_pos.mpr hcos_pos]
    exact div_pos (by linarith) (Real.log_pos (by linarith))
  let cDagger : ℝ := H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ) *
    ((cD d / Real.log (1 + cD d)) ^ μ + 1)
  have hcDagger_pos : 0 < cDagger := by dsimp [cDagger]; positivity
  have hf_bound : ∀ z ∈ deDomainHol d,
      ‖boundarySub tildeF p q z‖ ≤ cDagger * ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ :=
    fun z hz ↦ boundarySub_bound_of_mem_deDomainHol hd0 hd hH hμ0 hμ1 hq hp hz
  exact deSincBoundaryApprox_error_reduction tildeF p q d H μ n t
    (thm_deSinc_with_constant hd0 hd hcDagger_pos hμ0 hμ1 hf_diff hf_bound hn ht)

/-- Supremum form of `thm_deSinc_boundary_hoelder` over `t ∈ Set.Ioi (0 : ℝ)`. -/
theorem thm_deSinc_boundary_hoelder_sSup {tildeF : ℂ → ℂ} {p q : ℂ} {d H μ : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hH : 0 < H) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (htildeF_diff : DifferentiableOn ℂ tildeF (deDomainHol d))
    (hq : ∀ z ∈ deDomainHol d, ‖tildeF z - q‖ ≤ H * ‖z‖ ^ μ)
    (hp : ∀ z ∈ deDomainHol d, ‖tildeF z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ μ)
    {n : ℕ} (hn : 1 ≤ n) :
    sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
        ‖tildeF (t.1 : ℂ) - deSincBoundaryApprox tildeF p q n (deStep d μ n) t.1‖) ≤
      (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
        ((cD d / Real.log (1 + cD d)) ^ μ + 1) *
        deSincConstExact 1 d μ *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  refine csSup_le ⟨_, ⟨⟨1, Set.mem_Ioi.mpr zero_lt_one⟩, rfl⟩⟩ ?_
  rintro y ⟨⟨t, ht⟩, rfl⟩
  exact thm_deSinc_boundary_hoelder hd0 hd hH hμ0 hμ1 htildeF_diff hq hp hn ht

/-! ### 7. Positive Non-Vacuity Witness -/

/-- Positive non-vacuity witness `f z = z * exp (-z)` with `d = 1 / 2`, `μ = 1`, `cDagger = 1`,
verifying all hypotheses and convergence conclusions of `thm_deSinc_with_constant` and
`thm_deSinc`. -/
theorem deSincApprox_exp_neg_mul_witness :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < Real.pi / 2 ∧
      0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ z * Complex.exp (-z)) (deDomainHol (1 / 2)) ∧
      (∀ z ∈ deDomainHol (1 / 2),
        ‖z * Complex.exp (-z)‖ ≤ 1 * ‖z‖ ^ (1 : ℝ) * ‖Complex.exp (-z)‖ ^ (1 : ℝ))) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ}, 0 < t →
      ‖(t : ℂ) * Complex.exp (-(t : ℂ)) -
          deSincApprox (fun z : ℂ ↦ z * Complex.exp (-z)) n (deStep (1 / 2) 1 n) t‖ ≤
        deSincConstExact 1 (1 / 2) 1 *
          Real.exp (-Real.pi * (1 / 2) * (n : ℝ) / Real.arsinh ((1 / 2) * (n : ℝ) / 1))) ∧
    (∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖(t : ℂ) * Complex.exp (-(t : ℂ)) -
          deSincApprox (fun z : ℂ ↦ z * Complex.exp (-z)) n (deStep (1 / 2) 1 n) t‖ ≤
        C * Real.exp (-Real.pi * (1 / 2) * (n : ℝ) / Real.arsinh ((1 / 2) * (n : ℝ) / 1))) := by
  have hd0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hd : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * Complex.exp (-z)) (deDomainHol (1 / 2)) :=
    (differentiable_id.mul (Complex.differentiable_exp.comp differentiable_neg)).differentiableOn
  have hf_bound : ∀ z ∈ deDomainHol (1 / 2),
      ‖z * Complex.exp (-z)‖ ≤ 1 * ‖z‖ ^ (1 : ℝ) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) := by
    intro z _
    simp [Real.rpow_one]
  refine ⟨⟨hd0, hd, zero_lt_one, le_rfl, hf_diff, hf_bound⟩, ?_, ?_⟩
  · intro n hn t ht
    exact thm_deSinc_with_constant hd0 hd zero_lt_one zero_lt_one le_rfl hf_diff hf_bound hn ht
  · exact thm_deSinc hd0 hd zero_lt_one zero_lt_one le_rfl hf_diff hf_bound

end Papers.arxiv_2306_15175
