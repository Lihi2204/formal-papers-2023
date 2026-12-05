/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Adrián Llinares, Dragan
   Vukotić, "Korenblum's principle for Bergman spaces with radial weights", arXiv:2307.14699,
   https://arxiv.org/abs/2307.14699, DOI: https://doi.org/10.1007/s40315-024-00543-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14699.AnnulusUniversalBound
public import Papers.arxiv_2307_14699.WeightedBergman

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2307_14699.RadiusUpperBound
import Papers.arxiv_2307_14699.SmallExpCounterexample
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Korenblum Domination Principle for Large Exponents (`p ≥ 1`)

Proves the Korenblum domination principle on `Papers.arxiv_2307_14699.WeightedBergmanSpace p w`
for every exponent `p ≥ 1` and every radial weight `w`, together with the universal radius bounds
`0 < korenblumRadius p w < 1`.

## Main declarations

* `Papers.arxiv_2307_14699.elem_rpow_double_ineq`: elementary double inequality
  `p * y ^ (p - 1) * (x - y) ≤ x ^ p - y ^ p ≤ p * x ^ (p - 1) * (x - y)` for `1 ≤ p` and
  `0 ≤ x, y`.
* `Papers.arxiv_2307_14699.korenblum_annulus_integral_ineq`: integrated annulus comparison
  inequality relating `∫_{|z| < c} (‖f‖^p - ‖g‖^p) w` and `∫_{c < |z| < 1} (‖g‖^p - ‖f‖^p) w`
  using `Papers.arxiv_2307_14699.annulusUnivBound`.
* `Papers.arxiv_2307_14699.exists_radius_integral_le_annulusUnivBound`: existence of a
  universal radius `c ∈ (0, 1)` for which
  `∫_0^c 2 r w(r) dr ≤ ∫_c^1 ρ w(ρ) / annulusUnivBound ρ c dρ`.
* `Papers.arxiv_2307_14699.holdsKorenblumPrinciple_of_one_le`: validity of the Korenblum
  domination principle on `WeightedBergmanSpace p w` for all `1 ≤ p` and radial weights `w`.
* `Papers.arxiv_2307_14699.korenblumRadius_pos_and_lt_one_of_one_le`,
  `Papers.arxiv_2307_14699.korenblumRadius_one_bounds`: non-vacuous strict bounds
  `0 < korenblumRadius p w < 1` for `1 ≤ p` and radial `w`, specialized also to `p = 1`, `w = 1`.
* `Papers.arxiv_2307_14699.schusterH_counterexample_bergman`: explicit weighted-Bergman
  counterexample (`p = 1`, `w = 1`, `c = 1 / 5`, `ρ = 999 / 1000`) showing `schusterH` fails on
  genuine `WeightedBergmanSpace 1 (fun _ ↦ 1)` functions satisfying all hypotheses of the
  domination proof.
* `Papers.arxiv_2307_14699.isRadialWeight_one_sub_norm_sq`,
  `Papers.arxiv_2307_14699.korenblumRadius_one_sub_norm_sq_bounds`,
  `Papers.arxiv_2307_14699.not_holdsKorenblumPrinciple_one_half_one_sub_norm_sq`: verification
  on the non-constant radial weight `z ↦ 1 - ‖z‖ ^ 2` for `p = 2` (`0 < korenblumRadius < 1`) and
  `p = 1 / 2` (failure of the Korenblum domination principle).

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.14699`):

*  (`main.tex` line 236): `Papers.arxiv_2307_14699.elem_rpow_double_ineq`.
*  (`main.tex` line 270):
  `Papers.arxiv_2307_14699.korenblum_annulus_integral_ineq`.
*  (`main.tex` line 280):
  `Papers.arxiv_2307_14699.exists_radius_integral_le_annulusUnivBound`.
*  (`main.tex` lines 207–209):
  `Papers.arxiv_2307_14699.holdsKorenblumPrinciple_of_one_le`, together with
  `Papers.arxiv_2307_14699.korenblumRadius_pos_and_lt_one_of_one_le`.

## Formalization Notes

In `main.tex` lines 292–299, the proof of
bounds the annulus oscillation quotient `γ(ρ)` by Schuster's 5-factor truncated product `H(ρ, c)`
on `0 < c < 1 / 4`, `c < ρ < 1`. As formalized in `Papers.arxiv_2307_14699.AnnulusUniversalBound`,
`schusterF ρ c > 1` on a left neighborhood of `ρ = 1` for every `c ∈ (0, 1)`, making `1 - F^2 < 0`
so `H(ρ, c)` is non-real there; `Papers.arxiv_2307_14699.schusterH_counterexample_bergman`
exhibits genuine `WeightedBergmanSpace 1 (fun _ ↦ 1)` functions (`f(z) = 1`, `g(z) = 25 z ^ 2`)
satisfying every assumption of the domination proof for which `1 < schusterF (999 / 1000) (1 / 5)`
(`1 - schusterF (999 / 1000) (1 / 5) ^ 2 < 0`) while the oscillation quotient is strictly
positive. Here we replace `H(ρ, c)` by
`Papers.arxiv_2307_14699.annulusUnivBound ρ c`, which bounds `γ(ρ)` globally on `c < ρ < 1` for
every `c ∈ (0, 1)`, is integrable against `ρ * w (ρ : ℂ)`, and satisfies the `c → 0⁺` Fatou
lower bound.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal Real

namespace Papers.arxiv_2307_14699

/-! ### Elementary Power Double Inequality -/

section ElemIneq

private lemma elem_rpow_double_ineq_of_lt {p x y : ℝ} (hp : 1 < p) (hy : 0 ≤ y) (hyx : y < x) :
    p * y ^ (p - 1) * (x - y) ≤ x ^ p - y ^ p ∧ x ^ p - y ^ p ≤ p * x ^ (p - 1) * (x - y) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc y x) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0
  have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * t ^ (p - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hy.trans_lt ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t : ℝ ↦ p * t ^ (p - 1)) hyx hcont hderiv
  have hxy_pos : 0 < x - y := sub_pos.mpr hyx
  have hslope_eq : x ^ p - y ^ p = p * ξ ^ (p - 1) * (x - y) := by
    rw [eq_div_iff hxy_pos.ne'] at hslope; exact hslope.symm
  have hlow : y ^ (p - 1) ≤ ξ ^ (p - 1) := Real.rpow_le_rpow hy hξ.1.le hp1
  have hhigh : ξ ^ (p - 1) ≤ x ^ (p - 1) :=
    Real.rpow_le_rpow (hy.trans hξ.1.le) hξ.2.le hp1
  rw [hslope_eq]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hp0) hxy_pos.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh hp0) hxy_pos.le⟩

/-- Elementary double inequality for `p ≥ 1` and `x, y ≥ 0`:
`p * y ^ (p - 1) * (x - y) ≤ x ^ p - y ^ p ≤ p * x ^ (p - 1) * (x - y)`. -/
theorem elem_rpow_double_ineq {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p * y ^ (p - 1) * (x - y) ≤ x ^ p - y ^ p ∧ x ^ p - y ^ p ≤ p * x ^ (p - 1) * (x - y) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp [Real.rpow_one, Real.rpow_zero]
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hswap := elem_rpow_double_ineq_of_lt hp1 hx hxy
      constructor <;> linarith [hswap.1, hswap.2]
    · simp
    · exact elem_rpow_double_ineq_of_lt hp1 hy hyx

end ElemIneq

/-! ### Subharmonicity and Circle-Average Monotonicity -/

section SubharmonicHelper

private lemma norm_le_setAverage_norm_of_differentiableOn {G : ℂ → ℂ} {z₀ : ℂ} {δ r : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball z₀ δ)) (hr0 : 0 < r) (hrδ : r < δ) :
    ‖G z₀‖ ≤ ⨍ y in Metric.ball z₀ r, ‖G y‖ := by
  have hsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ δ := Metric.closedBall_subset_ball hrδ
  have hharm : HarmonicOnNhd G (Metric.closedBall z₀ r) := fun y hy ↦
    AnalyticAt.harmonicAt ((hG.analyticOnNhd isOpen_ball) y (hsub hy))
  have havg : ⨍ y in Metric.ball z₀ r, G y = G z₀ :=
    InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq hharm hr0
  calc ‖G z₀‖
      = ‖⨍ y in Metric.ball z₀ r, G y‖ := by rw [havg]
    _ = (volume.real (Metric.ball z₀ r))⁻¹ * ‖∫ y in Metric.ball z₀ r, G y‖ := by
        rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    _ ≤ (volume.real (Metric.ball z₀ r))⁻¹ * ∫ y in Metric.ball z₀ r, ‖G y‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (inv_nonneg.mpr measureReal_nonneg)
    _ = ⨍ y in Metric.ball z₀ r, ‖G y‖ := by rw [setAverage_eq, smul_eq_mul]

private lemma norm_exp_rpow_log_mul_norm_log {p : ℝ} {f h : ℂ → ℂ} {z₀ y : ℂ}
    (hfz : f z₀ ≠ 0) (hhz : h z₀ ≠ 0) (hfy : f y / f z₀ ∈ Complex.slitPlane)
    (hhy : h y / h z₀ ∈ Complex.slitPlane) :
    ‖((‖f z₀‖ ^ (p - 1) * ‖h z₀‖ : ℝ) : ℂ) *
        Complex.exp (((p - 1 : ℝ) : ℂ) * Complex.log (f y / f z₀) +
          Complex.log (h y / h z₀))‖ =
      ‖f y‖ ^ (p - 1) * ‖h y‖ := by
  have hf0 : 0 < ‖f z₀‖ := norm_pos_iff.mpr hfz
  have hh0 : 0 < ‖h z₀‖ := norm_pos_iff.mpr hhz
  have hfy_pos : 0 < ‖f y / f z₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hfy)
  have hhy_pos : 0 < ‖h y / h z₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hhy)
  have hc_pos : 0 < ‖f z₀‖ ^ (p - 1) * ‖h z₀‖ :=
    mul_pos (Real.rpow_pos_of_pos hf0 (p - 1)) hh0
  have hre : (((p - 1 : ℝ) : ℂ) * Complex.log (f y / f z₀) + Complex.log (h y / h z₀)).re =
      Real.log ‖f y / f z₀‖ * (p - 1) + Real.log ‖h y / h z₀‖ := by
    simp [Complex.log_re, mul_comm]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, Complex.norm_exp, hre,
    Real.exp_add, Real.exp_log hhy_pos, ← Real.rpow_def_of_pos hfy_pos, norm_div, norm_div,
    Real.div_rpow (norm_nonneg _) hf0.le]
  have hf_pow_ne : ‖f z₀‖ ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hf0 (p - 1)).ne'
  field_simp [hf_pow_ne, hh0.ne']

private lemma subharmonicOn_rpow_norm_mul_norm_sub {p : ℝ} (hp : 1 ≤ p) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (α : ℂ) :
    SubharmonicOn (fun z ↦ ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖) (Metric.ball (0 : ℂ) 1) := by
  let h : ℂ → ℂ := fun y ↦ f y - α * g y
  let u : ℂ → ℝ := fun y ↦ ‖f y‖ ^ (p - 1) * ‖h y‖
  have hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := hf.sub (hg.const_mul α)
  have hu_cont : ContinuousOn u (Metric.ball (0 : ℂ) 1) :=
    (hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hp)).mul hh.continuousOn.norm
  refine ⟨hu_cont, fun z₀ hz₀ ↦ ?_⟩
  by_cases huz₀ : u z₀ = 0
  · refine Eventually.frequently (eventually_nhdsWithin_of_forall fun r _ ↦ ?_)
    change u z₀ ≤ ⨍ y in Metric.ball z₀ r, u y
    rw [huz₀, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun y _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
  rcases hp.eq_or_lt with rfl | hp1
  · obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_ball z₀ hz₀
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    simpa only [sub_self, Real.rpow_zero, one_mul] using
      norm_le_setAverage_norm_of_differentiableOn (hh.mono hδ_ball) hr.1 hr.2
  · have hf_ne : f z₀ ≠ 0 := fun hfz ↦ by
      apply huz₀
      simp [u, hfz, Real.zero_rpow (sub_pos.mpr hp1).ne']
    have hh_ne : h z₀ ≠ 0 := fun hhz ↦ by apply huz₀; simp [u, hhz]
    have hball_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
    have hf_slit_nhds : {y : ℂ | f y / f z₀ ∈ Complex.slitPlane} ∈ 𝓝 z₀ :=
      ((hf.continuousOn.continuousAt hball_nhds).div_const (f z₀)).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (by simp [div_self hf_ne]))
    have hh_slit_nhds : {y : ℂ | h y / h z₀ ∈ Complex.slitPlane} ∈ 𝓝 z₀ :=
      ((hh.continuousOn.continuousAt hball_nhds).div_const (h z₀)).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (by simp [div_self hh_ne]))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hball_nhds (Filter.inter_mem hf_slit_nhds hh_slit_nhds))
    have hδ_ball : Metric.ball z₀ δ ⊆ Metric.ball (0 : ℂ) 1 := fun y hy ↦ (hδ_sub hy).1
    have hδ_f : ∀ y ∈ Metric.ball z₀ δ, f y / f z₀ ∈ Complex.slitPlane :=
      fun y hy ↦ (hδ_sub hy).2.1
    have hδ_h : ∀ y ∈ Metric.ball z₀ δ, h y / h z₀ ∈ Complex.slitPlane :=
      fun y hy ↦ (hδ_sub hy).2.2
    let G : ℂ → ℂ := fun y ↦
      ((‖f z₀‖ ^ (p - 1) * ‖h z₀‖ : ℝ) : ℂ) *
        Complex.exp (((p - 1 : ℝ) : ℂ) * Complex.log (f y / f z₀) + Complex.log (h y / h z₀))
    have hG_diff : DifferentiableOn ℂ G (Metric.ball z₀ δ) :=
      differentiableOn_const _ |>.mul
        (((differentiableOn_const _).mul ((hf.mono hδ_ball).div_const (f z₀) |>.clog hδ_f)).add
          ((hh.mono hδ_ball).div_const (h z₀) |>.clog hδ_h)).cexp
    have hG_norm : ∀ y ∈ Metric.ball z₀ δ, ‖G y‖ = u y := fun y hy ↦
      norm_exp_rpow_log_mul_norm_log hf_ne hh_ne (hδ_f y hy) (hδ_h y hy)
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hle := norm_le_setAverage_norm_of_differentiableOn hG_diff hr.1 hr.2
    rw [hG_norm z₀ (Metric.mem_ball_self hδ)] at hle
    exact hle.trans_eq <| setAverage_congr_fun measurableSet_ball
      (ae_of_all _ fun y hy ↦ hG_norm y (Metric.ball_subset_ball hr.2.le hy))

private lemma circleAverage_mono_of_subharmonicOn {u : ℂ → ℝ}
    (hu : SubharmonicOn u (Metric.ball (0 : ℂ) 1)) {r ρ : ℝ}
    (hr0 : 0 < r) (hrρ : r ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage u 0 r ≤ Real.circleAverage u 0 ρ := by
  rcases hrρ.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hρ0 : 0 < ρ := hr0.trans hlt
  have hcl_sub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hρ1
  have hu_cl : ContinuousOn u (Metric.closedBall (0 : ℂ) ρ) := hu.continuousOn.mono hcl_sub
  obtain ⟨H, hH_harm, hH_cont, hH_eq⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hu_cl.mono Metric.sphere_subset_closedBall)
  have hu_le_H : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, u z ≤ H z :=
    (hu.mono (Metric.ball_subset_ball hρ1.le)).le_of_le_sphere hu_cl hH_harm hH_cont
      fun z hz ↦ (hH_eq hz).ge
  have hu_int : CircleIntegrable u 0 r :=
    (hu.continuousOn.mono (by
      rw [abs_of_pos hr0]
      exact Metric.sphere_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall hlt.le).trans hcl_sub))).circleIntegrable'
  have hH_int : CircleIntegrable H 0 r :=
    (hH_cont.mono (by
      rw [abs_of_pos hr0]
      exact Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hlt.le))).circleIntegrable'
  have havg_r : Real.circleAverage H 0 r = H 0 := by
    have hH_cl : HarmonicContOnCl H (Metric.ball (0 : ℂ) |r|) := by
      rw [abs_of_pos hr0]
      exact HarmonicContOnCl.mk_ball (hH_harm.mono (Metric.ball_subset_ball hlt.le))
        (hH_cont.mono (Metric.closedBall_subset_closedBall hlt.le))
    exact hH_cl.circleAverage_eq
  have havg_ρ : Real.circleAverage H 0 ρ = H 0 := by
    have hH_cl : HarmonicContOnCl H (Metric.ball (0 : ℂ) |ρ|) := by
      rw [abs_of_pos hρ0]
      exact HarmonicContOnCl.mk_ball hH_harm hH_cont
    exact hH_cl.circleAverage_eq
  have hcongr : Real.circleAverage H 0 ρ = Real.circleAverage u 0 ρ :=
    Real.circleAverage_congr_sphere (by simpa [abs_of_pos hρ0] using hH_eq)
  calc Real.circleAverage u 0 r
      ≤ Real.circleAverage H 0 r := by
        refine Real.circleAverage_mono hu_int hH_int fun z hz ↦ hu_le_H z ?_
        rw [abs_of_pos hr0] at hz
        exact Metric.closedBall_subset_closedBall hlt.le (Metric.sphere_subset_closedBall hz)
    _ = H 0 := havg_r
    _ = Real.circleAverage H 0 ρ := havg_ρ.symm
    _ = Real.circleAverage u 0 ρ := hcongr

end SubharmonicHelper

/-! ### Integrated Annulus Inequality -/

section AnnulusInequality

private lemma ofReal_mem_ball_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1

private lemma norm_bounds_of_mem_annulus {c : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c) : c < ‖z‖ ∧ ‖z‖ < 1 :=
  ⟨not_le.mp (mt mem_closedBall_zero_iff.mpr hz.2), mem_ball_zero_iff.mp hz.1⟩

private lemma circleIntegrable_norm_rpow {p r : ℝ} {w : ℂ → ℝ} (hp : 0 ≤ p) (hr0 : 0 < r)
    (hr1 : r < 1) (f : WeightedBergmanSpace p w) :
    CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 r :=
  ((f.continuousOn.mono (by
    rw [abs_of_pos hr0]
    exact Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball hr1))).norm.rpow_const
    fun _ _ ↦ Or.inr hp).circleIntegrable'

private lemma integrableOn_radial_div_annulusUnivBound {w : ℂ → ℝ} (hw : IsRadialWeight w)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IntegrableOn (fun ρ : ℝ ↦ ρ * w (ρ : ℂ) / annulusUnivBound ρ c) (Set.Ioo c 1) volume := by
  have hmul : IntegrableOn (fun ρ : ℝ ↦ ρ * w (ρ : ℂ)) (Set.Ioo c 1) volume := by
    have h := (hw.integrableOn_mul_radial.mono_set (Set.Ioo_subset_Ioo_left hc0.le)).const_mul
      (2 : ℝ)⁻¹
    exact h.congr (Eventually.of_forall fun ρ ↦ by dsimp only; ring)
  have hinv_cont : ContinuousOn (fun ρ : ℝ ↦ (annulusUnivBound ρ c)⁻¹) (Set.Ioo c 1) :=
    (continuousOn_annulusUnivBound hc0 hc1).inv₀ fun ρ hρ ↦
      (annulusUnivBound_pos hc0 hρ.1 hρ.2).ne'
  let M : ℝ := (Real.sinh (Real.pi ^ 2 / (2 * Real.log c⁻¹)))⁻¹
  have hbd : ∀ᵐ ρ : ℝ ∂volume.restrict (Set.Ioo c 1), ‖(annulusUnivBound ρ c)⁻¹‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hpos : 0 < annulusUnivBound ρ c := annulusUnivBound_pos hc0 hρ.1 hρ.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), annulusUnivBound_def, inv_div]
    have hlogc : 0 < Real.log c⁻¹ := Real.log_pos ((one_lt_inv₀ hc0).mpr hc1)
    have hsinh_pos : 0 < Real.sinh (Real.pi ^ 2 / (2 * Real.log c⁻¹)) :=
      Real.sinh_pos_iff.mpr (by positivity)
    simpa [M, one_div] using div_le_div_of_nonneg_right (Real.sin_le_one _) hsinh_pos.le
  refine (hmul.bdd_mul (hinv_cont.aestronglyMeasurable measurableSet_Ioo) hbd).congr ?_
  exact Eventually.of_forall fun ρ ↦ by dsimp only; rw [div_eq_mul_inv, mul_comm]

private lemma isPreconnected_annulus {c : ℝ} (hc0 : 0 < c) :
    IsPreconnected (Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).cexp
  have himg : φ '' (Set.Ioo c 1 ×ˢ (Set.univ : Set ℝ)) =
      Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c := by
    ext z
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true,
      Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, Prod.exists]
    constructor
    · rintro ⟨r, θ, ⟨hcr, hr1⟩, rfl⟩
      have hnorm : ‖φ (r, θ)‖ = r := by
        simp [φ, Complex.norm_real, Real.norm_of_nonneg (hc0.trans hcr).le,
          Complex.norm_exp_ofReal_mul_I]
      rw [hnorm]
      exact ⟨hr1, hcr⟩
    · rintro ⟨hz1, hcz⟩
      exact ⟨‖z‖, Complex.arg z, ⟨hcz, hz1⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image φ hφ_cont.continuousOn

private lemma exists_frequently_ne_on_sphere {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ᶠ z in 𝓝[≠] (ρ : ℂ), z ∈ Metric.sphere (0 : ℂ) ρ := by
  let s : ℕ → ℂ := fun n ↦ circleMap 0 ρ (1 / (n + 2 : ℝ))
  have hs_mem : ∀ n : ℕ, s n ∈ Metric.sphere (0 : ℂ) ρ :=
    fun n ↦ circleMap_mem_sphere 0 hρ.le _
  have hs_ne : ∀ n : ℕ, s n ≠ (ρ : ℂ) := by
    intro n h
    have hn : (2 : ℝ) ≤ n + 2 := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hpos : 0 < 1 / (n + 2 : ℝ) := by positivity
    have hlt : 1 / (n + 2 : ℝ) < Real.pi := by
      have hle : 1 / (n + 2 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
      linarith [Real.two_le_pi]
    have him := congrArg Complex.im h
    simp only [s, circleMap, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_mul, add_zero] at him
    linarith [mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hpos hlt)]
  have hs_lim : Tendsto s atTop (𝓝 (ρ : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : Continuous fun θ : ℝ ↦ circleMap 0 ρ θ :=
      continuous_circleMap 0 ρ
    have h0 : circleMap 0 ρ 0 = (ρ : ℂ) := by simp [circleMap]
    simpa only [s, Function.comp_def, h0] using (hcont.tendsto 0).comp h1
  have hs_within : Tendsto s atTop (𝓝[≠] (ρ : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim (Eventually.of_forall hs_ne)
  exact hs_within.frequently (Frequently.of_forall hs_mem)

private lemma setIntegral_ball_sub_eq_polar {p : ℝ} {w : ℂ → ℝ} (hw : IsRadialWeight w)
    (f g : WeightedBergmanSpace p w) {c : ℝ} (hc1 : c ≤ 1) :
    ∫ z in Metric.ball (0 : ℂ) c, (‖f z‖ ^ p - ‖g z‖ ^ p) * w z ∂Complex.diskAreaMeasure =
      ∫ r in Set.Ioo (0 : ℝ) c,
        2 * r * w (r : ℂ) *
          (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r -
            Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) := by
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub f.integrable_rpow_mul.integrableOn g.integrable_rpow_mul.integrableOn,
    WeightedBergmanSpace.setIntegral_ball_eq_polar hw f hc1,
    WeightedBergmanSpace.setIntegral_ball_eq_polar hw g hc1,
    integral_sub
      ((WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw f).mono_set
        (Set.Ioo_subset_Ioo_right hc1))
      ((WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw g).mono_set
        (Set.Ioo_subset_Ioo_right hc1))]

private lemma setIntegral_annulus_sub_eq_polar {p : ℝ} {w : ℂ → ℝ} (hw : IsRadialWeight w)
    (f g : WeightedBergmanSpace p w) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
        (‖g z‖ ^ p - ‖f z‖ ^ p) * w z ∂Complex.diskAreaMeasure =
      ∫ ρ in Set.Ioo c 1,
        2 * ρ * w (ρ : ℂ) *
          (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub g.integrable_rpow_mul.integrableOn f.integrable_rpow_mul.integrableOn,
    WeightedBergmanSpace.setIntegral_annulus_eq_polar hw g hc0 hc1,
    WeightedBergmanSpace.setIntegral_annulus_eq_polar hw f hc0 hc1,
    integral_sub
      ((WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw g).mono_set
        (Set.Ioo_subset_Ioo_left hc0))
      ((WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw f).mono_set
        (Set.Ioo_subset_Ioo_left hc0))]

private lemma annulus_quotient_exists_and_le {p : ℝ} {w : ℂ → ℝ}
    {c : ℝ} (f g : WeightedBergmanSpace p w)
    (hfg : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖)
    (hg_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) :
    ∃ ω : ℂ → ℂ,
      DifferentiableOn ℂ ω (Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c, ‖ω z‖ ≤ 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c, f z = ω z * g z) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hU_sub : U ⊆ Metric.ball (0 : ℂ) 1 := Set.sdiff_subset
  let ω : ℂ → ℂ := fun z ↦ if g z ≠ 0 then f z / g z else limUnder (𝓝[≠] z) (fun u ↦ f u / g u)
  have hg_ev_ne : ∀ z₀ ∈ U, ∀ᶠ u in 𝓝[≠] z₀, g u ≠ 0 := by
    intro z₀ hz₀
    rcases (g.analyticOnNhd z₀ (hU_sub hz₀)).eventually_eq_zero_or_eventually_ne_zero with
      h0 | hne
    · exfalso
      have hg0 := (g.analyticOnNhd).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected (hU_sub hz₀) h0
      obtain ⟨z₁, hz₁, hgz₁⟩ := hg_ne
      exact hgz₁ (hg0 hz₁)
    · exact hne
  have hω_diff : DifferentiableOn ℂ ω U := by
    intro z₀ hz₀
    by_cases hgz₀ : g z₀ ≠ 0
    · have hnhds : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 :=
        (g.continuousOn.continuousAt (isOpen_ball.mem_nhds (hU_sub hz₀))).eventually_ne hgz₀
      have heq : ω =ᶠ[𝓝 z₀] fun z ↦ f z / g z :=
        hnhds.mono fun z hz ↦ by simp [ω, hz]
      have hdiff_at : DifferentiableAt ℂ (fun z ↦ f z / g z) z₀ :=
        ((f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hU_sub hz₀))).div
          (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hU_sub hz₀))) hgz₀)
      exact (hdiff_at.congr_of_eventuallyEq heq).differentiableWithinAt
    · obtain ⟨s, hs_sub, hs_open, hz₀_s⟩ :=
        _root_.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hg_ev_ne z₀ hz₀))
      let t : Set ℂ := U ∩ s
      have ht_nhds : t ∈ 𝓝 z₀ := Filter.inter_mem (hU_open.mem_nhds hz₀) (hs_open.mem_nhds hz₀_s)
      have hdiff_punct : DifferentiableOn ℂ (fun u ↦ f u / g u) (t \ {z₀}) := by
        intro u hu
        have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := hU_sub hu.1.1
        have hgu_ne : g u ≠ 0 := hs_sub u hu.1.2 hu.2
        exact ((f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu_ball)).div
          (g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hu_ball))
          hgu_ne).differentiableWithinAt
      have hbdd : BddAbove ((norm ∘ fun u ↦ f u / g u) '' (t \ {z₀})) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨hcu, hu1⟩ := norm_bounds_of_mem_annulus hu.1.1
        change ‖f u / g u‖ ≤ 1
        rw [norm_div, div_le_one (norm_pos_iff.mpr (hs_sub u hu.1.2 hu.2))]
        exact hfg u hcu.le hu1
      have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove ht_nhds hdiff_punct hbdd
      have heq : EqOn (Function.update (fun u ↦ f u / g u) z₀
          (limUnder (𝓝[≠] z₀) (fun u ↦ f u / g u))) ω t := by
        intro u hu
        rcases eq_or_ne u z₀ with rfl | hne
        · simp [ω, hgz₀]
        · simp [ω, hne, hs_sub u hu.2 hne]
      exact ((hupd.congr heq.symm).differentiableAt ht_nhds).differentiableWithinAt
  have hω_le : ∀ z ∈ U, ‖ω z‖ ≤ 1 := by
    intro z hz
    by_cases hgz : g z ≠ 0
    · obtain ⟨hcz, hz1⟩ := norm_bounds_of_mem_annulus hz
      rw [show ω z = f z / g z by simp [ω, hgz], norm_div, div_le_one (norm_pos_iff.mpr hgz)]
      exact hfg z hcz.le hz1
    · have hcont : ContinuousWithinAt (fun u ↦ ‖ω u‖) U z := (hω_diff.continuousOn z hz).norm
      have htend : Tendsto (fun u ↦ ‖ω u‖) (𝓝[≠] z) (𝓝 ‖ω z‖) :=
        (hcont.tendsto.mono_left (le_of_eq (hU_open.nhdsWithin_eq hz).symm)).mono_left
          nhdsWithin_le_nhds
      have hev_le : ∀ᶠ u in 𝓝[≠] z, ‖ω u‖ ≤ 1 := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU_open.mem_nhds hz),
          hg_ev_ne z hz] with u huU hgu
        obtain ⟨hcu, hu1⟩ := norm_bounds_of_mem_annulus huU
        rw [show ω u = f u / g u by simp [ω, hgu], norm_div, div_le_one (norm_pos_iff.mpr hgu)]
        exact hfg u hcu.le hu1
      exact le_of_tendsto htend hev_le
  have hω_mul : ∀ z ∈ U, f z = ω z * g z := by
    intro z hz
    by_cases hgz : g z ≠ 0
    · rw [show ω z = f z / g z by simp [ω, hgz]]
      field_simp [hgz]
    · push Not at hgz
      obtain ⟨hcz, hz1⟩ := norm_bounds_of_mem_annulus hz
      have hfz : f z = 0 := norm_le_zero_iff.mp (by simpa [hgz] using hfg z hcz.le hz1)
      simp [hfz, hgz]
  exact ⟨ω, hω_diff, hω_le, hω_mul⟩

private lemma annulus_mean_diff_le_gamma {p : ℝ} {w : ℂ → ℝ} (hp : 1 ≤ p)
    {c ρ : ℝ} (hc0 : 0 < c) (hcr : c < ρ) (hρ1 : ρ < 1)
    (f g : WeightedBergmanSpace p w) {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c))
    (hω_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c, ‖ω z‖ < 1)
    (hω_mul : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c, f z = ω z * g z)
    (hω_nc : ¬ ∃ α : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c, ω z = α) :
    ∀ r ∈ Set.Ioo (0 : ℝ) c,
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r ≤
        2 * annulusUnivBound ρ c *
          (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hS_sub : Metric.sphere (0 : ℂ) ρ ⊆ U := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hz]
    exact ⟨hρ1, hcr⟩
  have hρ0 : 0 < ρ := hc0.trans hcr
  have hS_ne : (Metric.sphere (0 : ℂ) ρ).Nonempty :=
    ⟨(ρ : ℂ), by simp [Complex.norm_real, Real.norm_of_nonneg hρ0.le]⟩
  obtain ⟨ζ, hζ_mem, hζ_max⟩ :=
    (isCompact_sphere (0 : ℂ) ρ).exists_isMaxOn hS_ne (hω_diff.continuousOn.mono hS_sub).norm
  let α : ℂ := ω ζ
  have hα1 : ‖α‖ < 1 := hω_lt ζ (hS_sub hζ_mem)
  let q : ℂ → ℝ := fun z ↦ ‖ω z - α‖ / (1 - ‖ω z‖ ^ 2)
  have hq_cont : ContinuousOn q (Metric.sphere (0 : ℂ) ρ) := by
    refine ((hω_diff.continuousOn.mono hS_sub).sub continuousOn_const).norm.div ?_ ?_
    · exact continuousOn_const.sub ((hω_diff.continuousOn.mono hS_sub).norm.pow 2)
    · intro z hz
      have hz_lt : ‖ω z‖ < 1 := hω_lt z (hS_sub hz)
      nlinarith [norm_nonneg (ω z)]
  obtain ⟨z₁, hz₁_mem, hz₁_max⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMaxOn hS_ne hq_cont
  let γ : ℝ := q z₁
  have hγ_pos : 0 < γ := by
    by_contra hγ_le
    have hq_zero : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ω z = α := fun z hz ↦ by
      have hle0 : q z ≤ 0 := (hz₁_max hz).trans (not_lt.mp hγ_le)
      have hden : 0 < 1 - ‖ω z‖ ^ 2 := by
        have := hω_lt z (hS_sub hz); nlinarith [norm_nonneg (ω z)]
      have hnum_le : ‖ω z - α‖ ≤ 0 := by simpa using (div_le_iff₀ hden).mp hle0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnum_le)
    refine hω_nc ⟨α, ?_⟩
    have hρ_mem : (ρ : ℂ) ∈ U := by
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
        Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      exact ⟨hρ1, hcr⟩
    have hfreq : ∃ᶠ z in 𝓝[≠] (ρ : ℂ), ω z = α :=
      (exists_frequently_ne_on_sphere hρ0).mono fun z hz ↦ hq_zero z hz
    exact (hω_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (isPreconnected_annulus hc0) hρ_mem hfreq
  have hγ_le : γ ≤ annulusUnivBound ρ c :=
    annulus_oscillation_le_annulusUnivBound hc0 hcr hρ1 hω_diff hω_lt hz₁_mem hζ_mem
      (hζ_max hz₁_mem)
  have hp0 : 0 ≤ p := by linarith
  have hsubh := subharmonicOn_rpow_norm_mul_norm_sub hp f.differentiableOn g.differentiableOn α
  intro r hr
  have hr1 : r < 1 := hr.2.trans (hcr.trans hρ1)
  have hrρ : r ≤ ρ := (hr.2.trans hcr).le
  have hmono := circleAverage_mono_of_subharmonicOn hsubh hr.1 hrρ hρ1
  have hf_int_r := circleIntegrable_norm_rpow hp0 hr.1 hr1 f
  have hg_int_r := circleIntegrable_norm_rpow hp0 hr.1 hr1 g
  have hu_int_r : CircleIntegrable (fun z ↦ ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖) 0 r :=
    (hsubh.continuousOn.mono (by
      rw [abs_of_pos hr.1]
      exact Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_ball hr1))).circleIntegrable'
  have hf_int_ρ := circleIntegrable_norm_rpow hp0 hρ0 hρ1 f
  have hg_int_ρ := circleIntegrable_norm_rpow hp0 hρ0 hρ1 g
  have hu_int_ρ : CircleIntegrable (fun z ↦ ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖) 0 ρ :=
    (hsubh.continuousOn.mono (by
      rw [abs_of_pos hρ0]
      exact Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_ball hρ1))).circleIntegrable'
  have hstep1 :
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r - Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r ≤
        p * Real.circleAverage (fun z ↦ ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖) 0 r := by
    rw [← Real.circleAverage_sub hf_int_r hg_int_r, ← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_mono (hf_int_r.sub hg_int_r) (hu_int_r.smul p) fun z _ ↦ ?_
    have hαg : ‖α * g z‖ ≤ ‖g z‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hα1.le
    have hαgp : ‖α * g z‖ ^ p ≤ ‖g z‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hαg hp0
    have helem := (elem_rpow_double_ineq hp (norm_nonneg (f z)) (norm_nonneg (α * g z))).2
    have htri : ‖f z‖ - ‖α * g z‖ ≤ ‖f z - α * g z‖ := norm_sub_norm_le _ _
    have hmul_le : p * ‖f z‖ ^ (p - 1) * (‖f z‖ - ‖α * g z‖) ≤
        p * ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖ :=
      mul_le_mul_of_nonneg_left htri (mul_nonneg hp0 (Real.rpow_nonneg (norm_nonneg _) _))
    dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hstep2 :
      p * Real.circleAverage (fun z ↦ ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖) 0 ρ ≤
        2 * γ *
          (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by
    rw [← smul_eq_mul, ← Real.circleAverage_smul, ← Real.circleAverage_sub hg_int_ρ hf_int_ρ,
      ← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_mono (hu_int_ρ.smul p) ((hg_int_ρ.sub hf_int_ρ).smul (2 * γ))
      fun z hz ↦ ?_
    rw [abs_of_pos hρ0] at hz
    have hzU : z ∈ U := hS_sub hz
    have hωz_lt : ‖ω z‖ < 1 := hω_lt z hzU
    have hden : 0 < 1 - ‖ω z‖ ^ 2 := by nlinarith [norm_nonneg (ω z)]
    have hosc : ‖ω z - α‖ ≤ γ * (1 - ‖ω z‖ ^ 2) := (div_le_iff₀ hden).mp (hz₁_max hz)
    have h1m : 1 - ‖ω z‖ ^ 2 ≤ 2 * (1 - ‖ω z‖) := by
      rw [show 1 - ‖ω z‖ ^ 2 = (1 + ‖ω z‖) * (1 - ‖ω z‖) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hωz_lt.le)
    have hsub_le : ‖f z - α * g z‖ ≤ 2 * γ * (‖g z‖ - ‖f z‖) := by
      have hfac : f z - α * g z = (ω z - α) * g z := by rw [hω_mul z hzU]; ring
      have hf_norm : ‖f z‖ = ‖ω z‖ * ‖g z‖ := by rw [hω_mul z hzU, norm_mul]
      rw [hfac, norm_mul, hf_norm]
      calc ‖ω z - α‖ * ‖g z‖
          ≤ (γ * (1 - ‖ω z‖ ^ 2)) * ‖g z‖ := mul_le_mul_of_nonneg_right hosc (norm_nonneg _)
        _ ≤ (γ * (2 * (1 - ‖ω z‖))) * ‖g z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m hγ_pos.le) (norm_nonneg _)
        _ = 2 * γ * (‖g z‖ - ‖ω z‖ * ‖g z‖) := by ring
    have helem := (elem_rpow_double_ineq hp (norm_nonneg (g z)) (norm_nonneg (f z))).1
    have hmul_le : p * ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖ ≤
        2 * γ * (p * ‖f z‖ ^ (p - 1) * (‖g z‖ - ‖f z‖)) := by
      calc p * ‖f z‖ ^ (p - 1) * ‖f z - α * g z‖
          ≤ p * ‖f z‖ ^ (p - 1) * (2 * γ * (‖g z‖ - ‖f z‖)) :=
            mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hp0 (Real.rpow_nonneg (norm_nonneg _) _))
        _ = 2 * γ * (p * ‖f z‖ ^ (p - 1) * (‖g z‖ - ‖f z‖)) := by ring
    dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left helem (by linarith : 0 ≤ 2 * γ)]
  have hD_nonneg : 0 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
    rw [sub_nonneg]
    refine Real.circleAverage_mono hf_int_ρ hg_int_ρ fun z hz ↦ ?_
    rw [abs_of_pos hρ0] at hz
    have hle_norm : ‖f z‖ ≤ ‖g z‖ := by
      rw [hω_mul z (hS_sub hz), norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω_lt z (hS_sub hz)).le
    exact Real.rpow_le_rpow (norm_nonneg _) hle_norm hp0
  have hγ_bound :
      2 * γ * (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
          Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) ≤
        2 * annulusUnivBound ρ c *
          (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le zero_le_two) hD_nonneg
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hmono hp0).trans (hstep2.trans hγ_bound))

/-- Integrated annulus comparison inequality for `p ≥ 1`, a radial weight `w`, and `0 < c < 1`:
for any `f, g : WeightedBergmanSpace p w` with `‖f z‖ ≤ ‖g z‖` on `c ≤ ‖z‖ < 1`,
`(∫ ρ in Ioo c 1, ρ * w (ρ : ℂ) / annulusUnivBound ρ c) * ∫_{‖z‖ < c} (‖f‖^p - ‖g‖^p) w ≤
(∫ r in Ioo 0 c, 2 r w(r)) * ∫_{c < ‖z‖ < 1} (‖g‖^p - ‖f‖^p) w`. -/
theorem korenblum_annulus_integral_ineq {p : ℝ} {w : ℂ → ℝ} (hp : 1 ≤ p)
    (hw : IsRadialWeight w) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (f g : WeightedBergmanSpace p w)
    (hfg : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖) :
    (∫ ρ in Set.Ioo c 1, ρ * w (ρ : ℂ) / annulusUnivBound ρ c) *
        ∫ z in Metric.ball (0 : ℂ) c, (‖f z‖ ^ p - ‖g z‖ ^ p) * w z ∂Complex.diskAreaMeasure ≤
      (∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ)) *
        ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
          (‖g z‖ ^ p - ‖f z‖ ^ p) * w z ∂Complex.diskAreaMeasure := by
  let A : ℝ :=
    ∫ z in Metric.ball (0 : ℂ) c, (‖f z‖ ^ p - ‖g z‖ ^ p) * w z ∂Complex.diskAreaMeasure
  let B : ℝ :=
    ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
      (‖g z‖ ^ p - ‖f z‖ ^ p) * w z ∂Complex.diskAreaMeasure
  let I₁ : ℝ := ∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ)
  let I₂ : ℝ := ∫ ρ in Set.Ioo c 1, ρ * w (ρ : ℂ) / annulusUnivBound ρ c
  change I₂ * A ≤ I₁ * B
  have hI₁_nonneg : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
    mul_nonneg (by linarith [hr.1])
      (hw.isWeight.nonneg (ofReal_mem_ball_one hr.1.le (hr.2.trans hc1)))
  have hI₂_nonneg : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
    div_nonneg (mul_nonneg (hc0.trans hρ.1).le
      (hw.isWeight.nonneg (ofReal_mem_ball_one (hc0.trans hρ.1).le hρ.2)))
      (annulusUnivBound_pos hc0 hρ.1 hρ.2).le
  have hB_nonneg : 0 ≤ B := by
    refine setIntegral_nonneg (isOpen_ball.sdiff isClosed_closedBall).measurableSet fun z hz ↦ ?_
    obtain ⟨hcz, hz1⟩ := norm_bounds_of_mem_annulus hz
    have hpow : ‖f z‖ ^ p ≤ ‖g z‖ ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hfg z hcz.le hz1) (by linarith)
    exact mul_nonneg (sub_nonneg.mpr hpow) (hw.isWeight.nonneg hz.1)
  by_cases hA_le : A ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hI₂_nonneg hA_le).trans (mul_nonneg hI₁_nonneg hB_nonneg)
  have hA_pos : 0 < A := lt_of_not_ge hA_le
  let z₀ : ℂ := (((c + 1) / 2 : ℝ) : ℂ)
  have hz₀_ann : z₀ ∈ Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c := by
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hg_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev : f =ᶠ[𝓝 z₀] 0 := by
      refine eventually_of_mem ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz₀_ann)
        fun z hz ↦ ?_
      obtain ⟨hcz, hz1⟩ := norm_bounds_of_mem_annulus hz
      exact norm_le_zero_iff.mp (by simpa [hall z hz.1] using hfg z hcz.le hz1)
    have hf0 := (f.analyticOnNhd).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀_ann.1 hev
    have hA0 : A = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
      have hzb := Metric.ball_subset_ball hc1.le hz
      simp [hf0 hzb, hall z hzb, Real.zero_rpow (by linarith : p ≠ 0)]
    linarith
  obtain ⟨ω, hω_diff, hω_le, hω_mul⟩ := annulus_quotient_exists_and_le f g hfg hg_ne
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c
  have hω_not_const : ¬ ∃ α : ℂ, ∀ z ∈ U, ω z = α := by
    rintro ⟨α, hα⟩
    have hα_le : ‖α‖ ≤ 1 := by simpa [hα z₀ hz₀_ann] using hω_le z₀ hz₀_ann
    have hev : f =ᶠ[𝓝 z₀] fun z ↦ α * g z :=
      eventually_of_mem ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz₀_ann)
        fun z hz ↦ by rw [hω_mul z hz, hα z hz]
    have hball_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = α * g z :=
      (f.analyticOnNhd).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_const.mul g.analyticOnNhd) (convex_ball (0 : ℂ) 1).isPreconnected
        hz₀_ann.1 hev
    have hA_nonpos : A ≤ 0 := by
      refine setIntegral_nonpos measurableSet_ball fun z hz ↦ ?_
      have hzb := Metric.ball_subset_ball hc1.le hz
      have hnorm_le : ‖f z‖ ≤ ‖g z‖ := by
        rw [hball_eq z hzb, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hα_le
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)))
        (hw.isWeight.nonneg hzb)
    linarith
  have hω_lt : ∀ z ∈ U, ‖ω z‖ < 1 := fun z hz ↦ by
    refine lt_of_le_of_ne (hω_le z hz) fun h1 ↦ hω_not_const ⟨ω z, ?_⟩
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_annulus hc0)
      (isOpen_ball.sdiff isClosed_closedBall) hω_diff hz fun w hwU ↦ ?_
    change ‖ω w‖ ≤ ‖ω z‖
    rw [h1]
    exact hω_le w hwU
  have hpt_ρ : ∀ ρ ∈ Set.Ioo c 1,
      (ρ * w (ρ : ℂ) / annulusUnivBound ρ c) * A ≤
        (2 * ρ * w (ρ : ℂ) *
          (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ)) * I₁ := by
    intro ρ hρ
    have hmean_r :=
      annulus_mean_diff_le_gamma hp hc0 hρ.1 hρ.2 f g hω_diff hω_lt hω_mul hω_not_const
    let Dρ : ℝ := Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ
    have h_int_r :
        ∫ r in Set.Ioo (0 : ℝ) c,
            2 * r * w (r : ℂ) *
              (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r -
                Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) ≤
          ∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ) * (2 * annulusUnivBound ρ c * Dρ) := by
      have hf_rad := (WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw f).mono_set
        (Set.Ioo_subset_Ioo_right hc1.le)
      have hg_rad := (WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw g).mono_set
        (Set.Ioo_subset_Ioo_right hc1.le)
      have hint_lhs : IntegrableOn
          (fun r : ℝ ↦ 2 * r * w (r : ℂ) *
            (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r -
              Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r))
          (Set.Ioo (0 : ℝ) c) volume :=
        (hf_rad.sub hg_rad).congr_fun (fun r _ ↦ by dsimp only [Pi.sub_apply]; ring)
          measurableSet_Ioo
      have hint_rhs : IntegrableOn
          (fun r : ℝ ↦ 2 * r * w (r : ℂ) * (2 * annulusUnivBound ρ c * Dρ))
          (Set.Ioo (0 : ℝ) c) volume :=
        (hw.integrableOn_mul_radial.mono_set (Set.Ioo_subset_Ioo_right hc1.le)).mul_const _
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun r hr ↦ ?_
      exact mul_le_mul_of_nonneg_left (hmean_r r hr)
        (mul_nonneg (by linarith [hr.1])
          (hw.isWeight.nonneg (ofReal_mem_ball_one hr.1.le (hr.2.trans hc1))))
    have hA_le_rhs : A ≤ (2 * annulusUnivBound ρ c * Dρ) * I₁ := by
      calc A
          = ∫ r in Set.Ioo (0 : ℝ) c,
              2 * r * w (r : ℂ) *
                (Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r -
                  Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) :=
            setIntegral_ball_sub_eq_polar hw f g hc1.le
        _ ≤ ∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ) * (2 * annulusUnivBound ρ c * Dρ) :=
            h_int_r
        _ = (2 * annulusUnivBound ρ c * Dρ) * I₁ := by rw [integral_mul_const, mul_comm]
    have hdiv : A / annulusUnivBound ρ c ≤ 2 * Dρ * I₁ := by
      rw [div_le_iff₀ (annulusUnivBound_pos hc0 hρ.1 hρ.2)]; linarith
    have hρw : 0 ≤ ρ * w (ρ : ℂ) :=
      mul_nonneg (hc0.trans hρ.1).le
        (hw.isWeight.nonneg (ofReal_mem_ball_one (hc0.trans hρ.1).le hρ.2))
    calc (ρ * w (ρ : ℂ) / annulusUnivBound ρ c) * A
        = (ρ * w (ρ : ℂ)) * (A / annulusUnivBound ρ c) := by ring
      _ ≤ (ρ * w (ρ : ℂ)) * (2 * Dρ * I₁) := mul_le_mul_of_nonneg_left hdiv hρw
      _ = (2 * ρ * w (ρ : ℂ) * Dρ) * I₁ := by ring
  have hint_L :
      IntegrableOn (fun ρ : ℝ ↦ (ρ * w (ρ : ℂ) / annulusUnivBound ρ c) * A)
        (Set.Ioo c 1) volume :=
    (integrableOn_radial_div_annulusUnivBound hw hc0 hc1).mul_const A
  have hint_R :
      IntegrableOn
        (fun ρ : ℝ ↦ (2 * ρ * w (ρ : ℂ) *
          (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
            Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ)) * I₁)
        (Set.Ioo c 1) volume := by
    have hg_rad := (WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw g).mono_set
      (Set.Ioo_subset_Ioo_left hc0.le)
    have hf_rad := (WeightedBergmanSpace.integrableOn_radial_mul_circleAverage hw f).mono_set
      (Set.Ioo_subset_Ioo_left hc0.le)
    refine ((hg_rad.sub hf_rad).mul_const I₁).congr ?_
    exact Eventually.of_forall fun ρ ↦ by dsimp only [Pi.sub_apply]; ring
  calc I₂ * A
      = ∫ ρ in Set.Ioo c 1, (ρ * w (ρ : ℂ) / annulusUnivBound ρ c) * A := by
        rw [integral_mul_const]
    _ ≤ ∫ ρ in Set.Ioo c 1,
          (2 * ρ * w (ρ : ℂ) *
            (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
              Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ)) * I₁ :=
        setIntegral_mono_on hint_L hint_R measurableSet_Ioo hpt_ρ
    _ = I₁ *
          ∫ ρ in Set.Ioo c 1,
            2 * ρ * w (ρ : ℂ) *
              (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ -
                Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by
        rw [integral_mul_const, mul_comm]
    _ = I₁ * B := by rw [← setIntegral_annulus_sub_eq_polar hw f g hc0.le hc1.le]

end AnnulusInequality

/-! ### Universal Radius Existence and Main Theorem (`p ≥ 1`) -/

section LargeExponentMain

private lemma measurable_annulusUnivBound (c : ℝ) :
    Measurable (fun ρ : ℝ ↦ annulusUnivBound ρ c) := by
  have h : (fun ρ : ℝ ↦ annulusUnivBound ρ c) = fun ρ : ℝ ↦
      Real.sinh (Real.pi ^ 2 / (2 * Real.log c⁻¹)) /
        Real.sin (Real.pi * Real.log (ρ / c) / Real.log c⁻¹) :=
    funext fun ρ ↦ annulusUnivBound_def ρ c
  rw [h]
  exact measurable_const.div
    (Real.measurable_sin.comp
      ((measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const c))).div_const _))

/-- Existence of a universal radius `c ∈ (0, 1)` (depending only on `w`) satisfying
`∫ r in Ioo 0 c, 2 * r * w (r : ℂ) ≤ ∫ ρ in Ioo c 1, ρ * w (ρ : ℂ) / annulusUnivBound ρ c`. -/
theorem exists_radius_integral_le_annulusUnivBound {w : ℂ → ℝ} (hw : IsRadialWeight w) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ) ≤
        ∫ ρ in Set.Ioo c 1, ρ * w (ρ : ℂ) / annulusUnivBound ρ c := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ≥0∞ := fun c ρ ↦
    ENNReal.ofReal ((Set.Ioi c).indicator (fun ρ ↦ ρ * w (ρ : ℂ) / annulusUnivBound ρ c) ρ)
  have hw_meas : AEMeasurable (fun ρ : ℝ ↦ w (ρ : ℂ)) μ :=
    hw.aestronglyMeasurable_radial.aemeasurable
  have hF_meas : ∀ c : ℝ, AEMeasurable (F c) μ := fun c ↦
    ENNReal.measurable_ofReal.comp_aemeasurable <|
      ((measurable_id.aemeasurable.mul hw_meas).div
        (measurable_annulusUnivBound c).aemeasurable).indicator measurableSet_Ioi
  let g : ℝ → ℝ := fun ρ ↦ ρ * w (ρ : ℂ) * (2 * Real.log ρ⁻¹ / Real.pi)
  have hg_meas : AEMeasurable g μ :=
    (measurable_id.aemeasurable.mul hw_meas).mul
      ((measurable_const.mul (Real.measurable_log.comp measurable_inv)).div_const _).aemeasurable
  have hF_lim : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      liminf (fun c ↦ F c ρ) (𝓝[>] (0 : ℝ)) = ENNReal.ofReal (g ρ) := by
    intro ρ hρ
    have hlogρ : 0 < Real.log ρ⁻¹ := Real.log_pos ((one_lt_inv₀ hρ.1).mpr hρ.2)
    have hlim_ann := tendsto_annulusUnivBound_zero hρ.1 hρ.2
    have hlim_ne : Real.pi / (2 * Real.log ρ⁻¹) ≠ 0 := by positivity
    have hlim_inv : Tendsto (fun c : ℝ ↦ (annulusUnivBound ρ c)⁻¹) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * Real.log ρ⁻¹ / Real.pi)) := by
      have h := hlim_ann.inv₀ hlim_ne
      rwa [inv_div] at h
    have hconst : Tendsto (fun _ : ℝ ↦ ρ * w (ρ : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (ρ * w (ρ : ℂ))) :=
      tendsto_const_nhds
    have hlim_mul : Tendsto (fun c : ℝ ↦ ρ * w (ρ : ℂ) / annulusUnivBound ρ c) (𝓝[>] (0 : ℝ))
        (𝓝 (g ρ)) := by
      simpa only [div_eq_mul_inv, g, mul_assoc] using hconst.mul hlim_inv
    have hev : (fun c : ℝ ↦ F c ρ) =ᶠ[𝓝[>] (0 : ℝ)]
        fun c : ℝ ↦ ENNReal.ofReal (ρ * w (ρ : ℂ) / annulusUnivBound ρ c) := by
      filter_upwards [Ioo_mem_nhdsGT hρ.1] with c hc
      simp [F, Set.indicator_of_mem (show ρ ∈ Set.Ioi c from hc.2)]
    exact ((ENNReal.continuous_ofReal.tendsto (g ρ)).comp hlim_mul).congr' hev.symm |>.liminf_eq
  have hL₀_pos : 0 < ∫⁻ ρ, ENNReal.ofReal (g ρ) ∂μ := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hw.set_pos_measure_Ioo.ne' ?_
    have hae0 : ∀ᵐ ρ ∂μ, ENNReal.ofReal (g ρ) = 0 :=
      (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas)).mp h0
    have hle0 : ∀ᵐ ρ ∂μ, g ρ ≤ 0 := hae0.mono fun _ h ↦ ENNReal.ofReal_eq_zero.mp h
    have hnull : μ {ρ : ℝ | ¬ g ρ ≤ 0} = 0 := ae_iff.mp hle0
    have hsub : {ρ ∈ Set.Ioo (0 : ℝ) 1 | 0 < w (ρ : ℂ)} ⊆
        Set.Ioo (0 : ℝ) 1 ∩ {ρ : ℝ | ¬ g ρ ≤ 0} := by
      rintro ρ ⟨hρ, hwρ⟩
      refine ⟨hρ, not_le.mpr ?_⟩
      have hlogρ : 0 < Real.log ρ⁻¹ := Real.log_pos ((one_lt_inv₀ hρ.1).mpr hρ.2)
      exact mul_pos (mul_pos hρ.1 hwρ) (div_pos (mul_pos two_pos hlogρ) Real.pi_pos)
    rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hnull
    exact measure_mono_null hsub hnull
  have hfatou : ∫⁻ ρ, ENNReal.ofReal (g ρ) ∂μ ≤ liminf (fun c ↦ ∫⁻ ρ, F c ρ ∂μ) (𝓝[>] (0 : ℝ)) := by
    calc ∫⁻ ρ, ENNReal.ofReal (g ρ) ∂μ
        = ∫⁻ ρ, liminf (fun c ↦ F c ρ) (𝓝[>] (0 : ℝ)) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
          exact (hF_lim ρ hρ).symm
      _ ≤ liminf (fun c ↦ ∫⁻ ρ, F c ρ ∂μ) (𝓝[>] (0 : ℝ)) :=
          lintegral_liminf_le' hF_meas
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ∫⁻ ρ, ENNReal.ofReal (g ρ) ∂μ := by
    by_cases htop : ∫⁻ ρ, ENNReal.ofReal (g ρ) ∂μ = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · refine ⟨(∫⁻ ρ, ENNReal.ofReal (g ρ) ∂μ).toReal / 2,
        half_pos (ENNReal.toReal_pos hL₀_pos.ne' htop), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal htop, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hL₀_pos.ne' htop
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ_ex
  have hev_gt : ∀ᶠ c in 𝓝[>] (0 : ℝ), ENNReal.ofReal δ < ∫⁻ ρ, F c ρ ∂μ :=
    eventually_lt_of_lt_liminf (hδ_lt.trans_le hfatou)
  have hev_small : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ) < δ :=
    (tendsto_order.mp hw.tendsto_integral_Ioo_zero).2 δ hδ_pos
  obtain ⟨c, hc_gt, hc_small, hc_Ioo⟩ :=
    (hev_gt.and (hev_small.and (Ioo_mem_nhdsGT zero_lt_one))).exists
  have h_rhs_nn : ∀ ρ ∈ Set.Ioo c 1, 0 ≤ ρ * w (ρ : ℂ) / annulusUnivBound ρ c := fun ρ hρ ↦
    div_nonneg (mul_nonneg (hc_Ioo.1.trans hρ.1).le
      (hw.isWeight.nonneg (ofReal_mem_ball_one (hc_Ioo.1.trans hρ.1).le hρ.2)))
      (annulusUnivBound_pos hc_Ioo.1 hρ.1 hρ.2).le
  have hF_eq : ∫⁻ ρ, F c ρ ∂μ =
      ENNReal.ofReal (∫ ρ in Set.Ioo c 1, ρ * w (ρ : ℂ) / annulusUnivBound ρ c) := by
    have hint_c := integrableOn_radial_div_annulusUnivBound hw hc_Ioo.1 hc_Ioo.2
    have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo c 1)]
        fun ρ : ℝ ↦ ρ * w (ρ : ℂ) / annulusUnivBound ρ c :=
      (ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ h_rhs_nn ρ hρ
    rw [ofReal_integral_eq_lintegral_ofReal hint_c hae_nn]
    have hsub_Ioo : Set.Ioo c 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_left hc_Ioo.1.le
    dsimp only [μ]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : ρ ∈ Set.Ioo c 1
    · simp [F, hρ, hsub_Ioo hρ, hρ.1]
    · by_cases hρ01 : ρ ∈ Set.Ioo (0 : ℝ) 1
      · have hnot : ¬ (c < ρ) := fun h ↦ hρ ⟨h, hρ01.2⟩
        simp [F, hρ, hρ01, hnot]
      · simp [hρ, hρ01]
  rw [hF_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ_pos.le] at hc_gt
  exact ⟨c, hc_Ioo, (hc_small.trans hc_gt).le⟩

/-- **Korenblum domination principle for `p ≥ 1` and arbitrary radial weights `w`.** -/
theorem holdsKorenblumPrinciple_of_one_le {p : ℝ} {w : ℂ → ℝ} (hp : 1 ≤ p)
    (hw : IsRadialWeight w) : HoldsKorenblumPrinciple p w := by
  obtain ⟨c, hc, hI⟩ := exists_radius_integral_le_annulusUnivBound hw
  refine ⟨c, hc, fun f g hfg ↦ ?_⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [WeightedBergmanSpace.weightedBergmanNorm_le_iff_integral_le hp0 hw.isWeight,
    ← WeightedBergmanSpace.weightedBergmanNorm_rpow_eq_integral hp0 hw.isWeight f,
    ← WeightedBergmanSpace.weightedBergmanNorm_rpow_eq_integral hp0 hw.isWeight g,
    ← WeightedBergmanSpace.setIntegral_ball_add_annulus_eq hp0 hw.isWeight f hc.2,
    ← WeightedBergmanSpace.setIntegral_ball_add_annulus_eq hp0 hw.isWeight g hc.2]
  let A : ℝ :=
    ∫ z in Metric.ball (0 : ℂ) c, (‖f z‖ ^ p - ‖g z‖ ^ p) * w z ∂Complex.diskAreaMeasure
  let B : ℝ :=
    ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
      (‖g z‖ ^ p - ‖f z‖ ^ p) * w z ∂Complex.diskAreaMeasure
  have hA_eq : A = (∫ z in Metric.ball (0 : ℂ) c, ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure) -
      ∫ z in Metric.ball (0 : ℂ) c, ‖g z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
    dsimp only [A]
    rw [← integral_sub f.integrable_rpow_mul.integrableOn g.integrable_rpow_mul.integrableOn]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    change (‖f z‖ ^ p - ‖g z‖ ^ p) * w z = ‖f z‖ ^ p * w z - ‖g z‖ ^ p * w z; ring
  have hB_eq : B =
      (∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
        ‖g z‖ ^ p * w z ∂Complex.diskAreaMeasure) -
      ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall (0 : ℂ) c,
        ‖f z‖ ^ p * w z ∂Complex.diskAreaMeasure := by
    dsimp only [B]
    rw [← integral_sub g.integrable_rpow_mul.integrableOn f.integrable_rpow_mul.integrableOn]
    refine setIntegral_congr_fun (isOpen_ball.sdiff isClosed_closedBall).measurableSet
      fun z _ ↦ ?_
    change (‖g z‖ ^ p - ‖f z‖ ^ p) * w z = ‖g z‖ ^ p * w z - ‖f z‖ ^ p * w z; ring
  suffices hAB : A ≤ B by linarith
  have hB_nonneg : 0 ≤ B := by
    refine setIntegral_nonneg (isOpen_ball.sdiff isClosed_closedBall).measurableSet fun z hz ↦ ?_
    obtain ⟨hcz, hz1⟩ := norm_bounds_of_mem_annulus hz
    have hpow : ‖f z‖ ^ p ≤ ‖g z‖ ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hfg z hcz.le hz1) hp0.le
    exact mul_nonneg (sub_nonneg.mpr hpow) (hw.isWeight.nonneg hz.1)
  by_cases hA_le : A ≤ 0
  · exact hA_le.trans hB_nonneg
  have hA_pos : 0 < A := lt_of_not_ge hA_le
  let I₁ : ℝ := ∫ r in Set.Ioo (0 : ℝ) c, 2 * r * w (r : ℂ)
  let I₂ : ℝ := ∫ ρ in Set.Ioo c 1, ρ * w (ρ : ℂ) / annulusUnivBound ρ c
  have hI₁_nonneg : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
    mul_nonneg (by linarith [hr.1])
      (hw.isWeight.nonneg (ofReal_mem_ball_one hr.1.le (hr.2.trans hc.2)))
  have hI₁_pos : 0 < I₁ := by
    refine lt_of_le_of_ne hI₁_nonneg fun h0 ↦ ?_
    have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) c)] fun r : ℝ ↦ 2 * r * w (r : ℂ) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        mul_nonneg (by linarith [hr.1])
          (hw.isWeight.nonneg (ofReal_mem_ball_one hr.1.le (hr.2.trans hc.2)))
    have hae0 : (fun r : ℝ ↦ 2 * r * w (r : ℂ)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) c)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn
        (hw.integrableOn_mul_radial.mono_set (Set.Ioo_subset_Ioo_right hc.2.le))).mp h0.symm
    have hA0 : A = 0 := by
      dsimp only [A]
      rw [setIntegral_ball_sub_eq_polar hw f g hc.2.le]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with r hr
      simp [hr]
    linarith
  have hineq := korenblum_annulus_integral_ineq hp hw hc.1 hc.2 f g hfg
  have hmul_le : I₁ * A ≤ I₁ * B := by
    calc I₁ * A ≤ I₂ * A := mul_le_mul_of_nonneg_right hI hA_pos.le
      _ ≤ I₁ * B := hineq
  exact le_of_mul_le_mul_left hmul_le hI₁_pos

/-- For every `p ≥ 1` and every radial weight `w`, the Korenblum radius satisfies
`0 < korenblumRadius p w ∧ korenblumRadius p w < 1`. -/
theorem korenblumRadius_pos_and_lt_one_of_one_le {p : ℝ} {w : ℂ → ℝ} (hp : 1 ≤ p)
    (hw : IsRadialWeight w) : 0 < korenblumRadius p w ∧ korenblumRadius p w < 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hfact : Fact (0 < p) := ⟨hp0⟩
  have hK : HoldsKorenblumPrinciple p w := holdsKorenblumPrinciple_of_one_le hp hw
  exact ⟨korenblumRadius_pos hK,
    korenblumRadius_lt_one hp0 hw.isWeight
      (WeightedBergmanSpace.nontrivial hw.isIntegrableWeight) hK⟩

/-- For the unweighted `p = 1` Bergman space, `0 < korenblumRadius 1 (fun _ ↦ 1) < 1`. -/
theorem korenblumRadius_one_bounds :
    0 < korenblumRadius 1 (fun _ ↦ 1) ∧ korenblumRadius 1 (fun _ ↦ 1) < 1 :=
  korenblumRadius_pos_and_lt_one_of_one_le le_rfl isRadialWeight_one

end LargeExponentMain

/-! ### Concrete Verification and Counterexample Checks -/

section Verification

private lemma diskAreaMeasure_ball_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < Complex.diskAreaMeasure (Metric.ball (0 : ℂ) r) := by
  rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr (Metric.ball_subset_ball hr1)]
  have hvol : 0 < volume (Metric.ball (0 : ℂ) r) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr0⟩
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hvol.ne'

/-- Explicit weighted-Bergman counterexample showing that Schuster's truncated bound `schusterH`
from `main.tex` line 298 fails at `c = 1 / 5`, `ρ = 999 / 1000` for genuine functions
`f, g ∈ WeightedBergmanSpace 1 (fun _ ↦ 1)` satisfying every hypothesis of the domination proof,
including strict domination failure on `Metric.ball (0 : ℂ) (1 / 5)`. -/
theorem schusterH_counterexample_bergman :
    ∃ (f g : WeightedBergmanSpace 1 (fun _ ↦ 1)) (z₁ ζ : ℂ),
      (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 / 4 ∧ (1 / 5 : ℝ) < 999 / 1000 ∧ (999 / 1000 : ℝ) < 1 ∧
      (∀ z : ℂ, 1 / 5 ≤ ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖) ∧
      (0 < ∫ z in Metric.ball (0 : ℂ) (1 / 5),
        (‖f z‖ ^ (1 : ℝ) - ‖g z‖ ^ (1 : ℝ)) * (1 : ℝ) ∂Complex.diskAreaMeasure) ∧
      ζ ∈ Metric.sphere (0 : ℂ) (999 / 1000) ∧
      z₁ ∈ Metric.sphere (0 : ℂ) (999 / 1000) ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) (999 / 1000), g u ≠ 0) ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) (999 / 1000),
        ‖f u / g u‖ ≤ ‖f ζ / g ζ‖) ∧
      ‖f z₁ / g z₁‖ < 1 ∧
      (1 : ℝ) < schusterF (999 / 1000) (1 / 5) ∧
      1 - schusterF (999 / 1000) (1 / 5) ^ 2 < 0 ∧
      0 < ‖f z₁ / g z₁ - f ζ / g ζ‖ / (1 - ‖f z₁ / g z₁‖ ^ 2) := by
  have hfact : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let f : WeightedBergmanSpace 1 (fun _ ↦ 1) :=
    WeightedBergmanSpace.ofBounded 1 _ isIntegrableWeight_one (fun _ ↦ 1)
      (differentiableOn_const 1) (C := 1) fun _ _ ↦ by simp
  let g : WeightedBergmanSpace 1 (fun _ ↦ 1) :=
    WeightedBergmanSpace.ofBounded 1 _ isIntegrableWeight_one (fun z ↦ 25 * z ^ 2)
      ((differentiable_const 25).mul (differentiable_pow 2)).differentiableOn (C := 25)
      fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        rw [norm_mul, norm_pow, Complex.norm_ofNat]
        nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
  let ρ : ℝ := 999 / 1000
  let ζ : ℂ := (ρ : ℂ)
  let z₁ : ℂ := Complex.I * (ρ : ℂ)
  have hf_val : ∀ {z : ℂ}, ‖z‖ < 1 → f z = 1 := fun hz ↦
    WeightedBergmanSpace.ofBounded_apply_of_mem _ _ _ _ _ _ (mem_ball_zero_iff.mpr hz)
  have hg_val : ∀ {z : ℂ}, ‖z‖ < 1 → g z = 25 * z ^ 2 := fun hz ↦
    WeightedBergmanSpace.ofBounded_apply_of_mem _ _ _ _ _ _ (mem_ball_zero_iff.mpr hz)
  have hF : (1 : ℝ) < schusterF ρ (1 / 5) := one_lt_schusterF_counterexample
  have hsq : 1 - schusterF ρ (1 / 5) ^ 2 < 0 := by nlinarith
  have hz₁_norm : ‖z₁‖ = ρ := by
    dsimp [z₁]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ ρ)]
  have hz₁1 : ‖z₁‖ < 1 := by rw [hz₁_norm]; norm_num [ρ]
  have hζ_norm : ‖ζ‖ = ρ := by
    dsimp [ζ]; rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ ρ)]
  have hζ1 : ‖ζ‖ < 1 := by rw [hζ_norm]; norm_num [ρ]
  have hq_ζ : f ζ / g ζ = ((25 * ρ ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [hf_val hζ1, hg_val hζ1]
    dsimp [ζ]
    push_cast
    rw [one_div]
  have hq_z₁ : f z₁ / g z₁ = -((25 * ρ ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [hf_val hz₁1, hg_val hz₁1]
    dsimp [z₁]
    rw [mul_pow, Complex.I_sq, neg_one_mul, mul_neg, one_div, inv_neg]
    push_cast
    rfl
  refine ⟨f, g, z₁, ζ, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hF, hsq, ?_⟩
  · intro z hcz hz1
    rw [hf_val hz1, hg_val hz1, norm_one, norm_mul, norm_pow, Complex.norm_ofNat]
    nlinarith [norm_nonneg z]
  · let φ : ℂ → ℝ := fun z ↦ (‖f z‖ ^ (1 : ℝ) - ‖g z‖ ^ (1 : ℝ)) * (1 : ℝ)
    have hφ_int : IntegrableOn φ (Metric.ball (0 : ℂ) (1 / 5)) Complex.diskAreaMeasure := by
      have hsub := (f.integrable_rpow_mul.sub g.integrable_rpow_mul).integrableOn
        (s := Metric.ball (0 : ℂ) (1 / 5))
      exact hsub.congr_fun (fun z _ ↦ by simp [φ]) measurableSet_ball
    have hφ_eq : ∀ {z : ℂ}, ‖z‖ < 1 / 5 → φ z = 1 - 25 * ‖z‖ ^ 2 := fun {z} hz ↦ by
      have hz1 : ‖z‖ < 1 := hz.trans (by norm_num)
      simp only [φ, hf_val hz1, hg_val hz1, Real.rpow_one, mul_one, norm_one, norm_mul,
        norm_pow, Complex.norm_ofNat]
    have hφ_nonneg :
        ∀ᵐ z ∂(Complex.diskAreaMeasure.restrict (Metric.ball (0 : ℂ) (1 / 5))), 0 ≤ φ z := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz5 : ‖z‖ < 1 / 5 := mem_ball_zero_iff.mp hz
      rw [hφ_eq hz5]
      nlinarith [norm_nonneg z]
    have hsub_ball : Metric.ball (0 : ℂ) (1 / 10) ⊆ Metric.ball (0 : ℂ) (1 / 5) :=
      Metric.ball_subset_ball (by norm_num)
    have hlow_const :
        ∫ z in Metric.ball (0 : ℂ) (1 / 10), (3 / 4 : ℝ) ∂Complex.diskAreaMeasure ≤
          ∫ z in Metric.ball (0 : ℂ) (1 / 10), φ z ∂Complex.diskAreaMeasure := by
      refine setIntegral_mono_on (integrable_const (3 / 4 : ℝ)).integrableOn
        (hφ_int.mono_set hsub_ball) measurableSet_ball fun z hz ↦ ?_
      have hz10 : ‖z‖ < 1 / 10 := mem_ball_zero_iff.mp hz
      rw [hφ_eq (hz10.trans (by norm_num))]
      nlinarith [norm_nonneg z]
    have hmono_set :
        ∫ z in Metric.ball (0 : ℂ) (1 / 10), φ z ∂Complex.diskAreaMeasure ≤
          ∫ z in Metric.ball (0 : ℂ) (1 / 5), φ z ∂Complex.diskAreaMeasure :=
      setIntegral_mono_set hφ_int hφ_nonneg hsub_ball.eventuallySubset
    have hreal_pos : 0 < Complex.diskAreaMeasure.real (Metric.ball (0 : ℂ) (1 / 10)) :=
      ENNReal.toReal_pos (diskAreaMeasure_ball_pos (by norm_num) (by norm_num)).ne'
        (measure_ne_top _ _)
    have hconst_pos :
        0 < ∫ z in Metric.ball (0 : ℂ) (1 / 10), (3 / 4 : ℝ) ∂Complex.diskAreaMeasure := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos hreal_pos (by norm_num)
    exact hconst_pos.trans_le (hlow_const.trans hmono_set)
  · rw [mem_sphere_zero_iff_norm]
    dsimp [ζ]
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ ρ)]
  · rw [mem_sphere_zero_iff_norm]
    dsimp [z₁]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ ρ)]
  · intro u hu
    have hu_norm : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
    have hu1 : ‖u‖ < 1 := by rw [hu_norm]; norm_num [ρ]
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu_norm]; norm_num [ρ])
    rw [hg_val hu1]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_ne)
  · intro u hu
    have hu_norm : ‖u‖ = ρ := mem_sphere_zero_iff_norm.mp hu
    have hu1 : ‖u‖ < 1 := by rw [hu_norm]; norm_num [ρ]
    rw [hf_val hu1, hg_val hu1, hf_val hζ1, hg_val hζ1, norm_div, norm_div, norm_one,
      norm_mul, norm_mul, norm_pow, norm_pow, hu_norm, hζ_norm]
  · rw [hq_z₁, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    norm_num [ρ]
  · rw [hq_z₁, hq_ζ]
    have hdiff : -((25 * ρ ^ 2 : ℝ)⁻¹ : ℂ) - ((25 * ρ ^ 2 : ℝ)⁻¹ : ℂ) =
        -((2 * (25 * ρ ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, norm_neg, norm_neg, Complex.norm_real, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    norm_num [ρ]

/-- The non-constant weight `z ↦ 1 - ‖z‖ ^ 2` is a radial weight on the open unit disc. -/
theorem isRadialWeight_one_sub_norm_sq : IsRadialWeight (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) Complex.diskAreaMeasure :=
    (continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable
  have hnonneg : ∀ z ∈ Metric.ball (0 : ℂ) 1, (0 : ℝ) ≤ 1 - ‖z‖ ^ 2 := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hlint_pos :
      0 < ∫⁻ z, ENNReal.ofReal (1 - ‖z‖ ^ 2) ∂Complex.diskAreaMeasure := by
    let U : Set ℂ := Metric.ball (0 : ℂ) (1 / 2)
    have hU_area : 0 < Complex.diskAreaMeasure U :=
      diskAreaMeasure_ball_pos (by norm_num) (by norm_num)
    have hle : ∫⁻ z, U.indicator (fun _ ↦ ENNReal.ofReal (3 / 4)) z ∂Complex.diskAreaMeasure ≤
        ∫⁻ z, ENNReal.ofReal (1 - ‖z‖ ^ 2) ∂Complex.diskAreaMeasure := by
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
        have hz2 : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
        exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg z])
      · rw [Set.indicator_of_notMem hz]
        exact bot_le
    rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const] at hle
    have hpos : 0 < ENNReal.ofReal (3 / 4) * Complex.diskAreaMeasure U :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hU_area.ne'
    exact hpos.trans_le hle
  have hint : Integrable (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) Complex.diskAreaMeasure := by
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
    rw [Real.norm_of_nonneg (hnonneg z hz)]
    nlinarith [sq_nonneg ‖z‖]
  refine ⟨⟨⟨hmeas, hnonneg, hlint_pos⟩, hint⟩, fun z _ ↦ ?_⟩
  simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]

/-- For the non-constant radial weight `z ↦ 1 - ‖z‖ ^ 2` and exponent `p = 2`, the Korenblum
radius satisfies `0 < korenblumRadius 2 (fun z ↦ 1 - ‖z‖ ^ 2) < 1`. -/
theorem korenblumRadius_one_sub_norm_sq_bounds :
    0 < korenblumRadius 2 (fun z ↦ 1 - ‖z‖ ^ 2) ∧
      korenblumRadius 2 (fun z ↦ 1 - ‖z‖ ^ 2) < 1 :=
  korenblumRadius_pos_and_lt_one_of_one_le (by norm_num) isRadialWeight_one_sub_norm_sq

/-- For the non-constant radial weight `z ↦ 1 - ‖z‖ ^ 2` and exponent `p = 1 / 2`, the Korenblum
domination principle fails. -/
theorem not_holdsKorenblumPrinciple_one_half_one_sub_norm_sq :
    ¬ HoldsKorenblumPrinciple (1 / 2) (fun z ↦ 1 - ‖z‖ ^ 2) := by
  refine not_holdsKorenblumPrinciple_of_lt_one (by norm_num) (by norm_num)
    isRadialWeight_one_sub_norm_sq ?_
  have hle : ((3 / 4 : ℝ) : EReal) ≤
      Filter.liminf (fun r : ℝ ↦ ((1 - ‖(r : ℂ)‖ ^ 2 : ℝ) : EReal)) (𝓝[>] 0) := by
    refine Filter.le_liminf_of_le ?_ ?_
    · exact isCoboundedUnder_ge_of_le (𝓝[>] 0) (fun _ ↦ le_top)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hle

end Verification

end Papers.arxiv_2307_14699
