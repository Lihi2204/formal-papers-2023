/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Localization and the landscape function for regular Sturm-Liouville operators",
   arXiv:2306.16137, https://arxiv.org/abs/2306.16137. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SturmLiouville.Operator
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Definitions and Canonical API for Regular Sturm–Liouville Localization

Core paper-specific definitions and non-exposed public APIs for `arXiv:2306.16137`, built directly
on `SturmLiouville.RegularOperator`, `SturmLiouville.IntervalW120`, and `Mathlib` interval
integrals and Sobolev norms.

## Main declarations

* `supNormOn`, `lpNormReal`, `locCoeff`: uniform norm on `[a, b]`, real `L^t(a, b)` norm, and
  localization coefficient `α(u) = ‖u‖₂⁴ / ‖u‖₄⁴`.
* `repFn`, `IsWeakEigenpair`, `IsClassicalEigenpair`: continuous Sobolev representative and
  weak/classical Sturm–Liouville eigenpairs.
* `liouvilleCoord`, `liouvilleLength`, `liouvilleInv`, `liouvilleScale`, `liouvillePotential`,
  `liouvilleMode`: Liouville coordinate transformation, scaling `f`, Schrödinger potential `Q`,
  and transformed mode `v_λ`.
* `modelMode`, `boundA`, `boundB`, `betaCoeff`, `gammaCoeff`, `volterraApply`: model sine mode,
  non-asymptotic bounds `a(B, λ)` and `b(B, λ)`, weight distortion factors `β(p, w)` and
  `γ(p, w)`, and the Volterra integral operator action `K_Q`.
* `eigenspaceProj`, `IsWeakDomainPair`, `IsWeakScaledDomainPair`, `iteratedLandscape`:
  orthogonal spectral projections, iterated operator domain characterizations `T^k u = g` and
  `(t T)^k u = g`, and iterated landscape functions.

## Source correspondence

Formalizes the definitions in `main.tex` (`arXiv:2306.16137`),
Sections 1–5 (`eqn:MAIN`, `eqn:Q`, `eqn:a`, `eqn:b`, `eqn:v`, `eqn:Volterra`, `iterated-landscape`,
`iterated landscape large index`).

## Formalization Notes

At `main.tex` line 77, `f(y)` is printed with `w(y)` instead of `w(x(y))`; this file uses the
intended formula `f(y) = (w(x(y)) * p(x(y)))^{1/4}` from `main.tex` line 230.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Uniform Norms, `L^t` Norms, and Localization Coefficient -/

section Norms

/-- Uniform norm `‖u‖_∞ = sup_{x ∈ [a, b]} |u x|` on `[a, b]`. -/
def supNormOn (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |u x|) '' Icc a b)

theorem supNormOn_def (a b : ℝ) (u : ℝ → ℝ) :
    supNormOn a b u = sSup ((fun x ↦ |u x|) '' Icc a b) := by rfl

/-- Real `L^t((a, b))` norm `(∫ x in a..b, |u x| ^ t) ^ (1 / t)` for `t : ℝ`. -/
def lpNormReal (t a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, |u x| ^ t) ^ (1 / t)

theorem lpNormReal_def (t a b : ℝ) (u : ℝ → ℝ) :
    lpNormReal t a b u = (∫ x in a..b, |u x| ^ t) ^ (1 / t) := by rfl

/-- Localization coefficient (existence surface) `α(u) = ‖u‖₂⁴ / ‖u‖₄⁴` on `[a, b]`. -/
def locCoeff (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  lpNormReal 2 a b u ^ 4 / lpNormReal 4 a b u ^ 4

theorem locCoeff_def (a b : ℝ) (u : ℝ → ℝ) :
    locCoeff a b u = lpNormReal 2 a b u ^ 4 / lpNormReal 4 a b u ^ 4 := by rfl

/-- Attainment of `supNormOn` by a continuous function on a nonempty compact interval `[a, b]`. -/
theorem exists_mem_Icc_abs_eq_supNormOn {a b : ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) :
    ∃ x ∈ Icc a b, |u x| = supNormOn a b u := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hu.abs
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup (isCompact_Icc.image_of_continuousOn hu.abs).bddAbove ⟨x, hx, rfl⟩
  · refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy

/-- Pointwise bound `|u x| ≤ supNormOn a b u` for continuous `u` on `[a, b]`. -/
theorem abs_le_supNormOn {a b : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤ supNormOn a b u := by
  rw [supNormOn_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hu.abs).bddAbove ⟨x, hx, rfl⟩

/-- Nonnegativity of `supNormOn` on a nonempty interval `[a, b]`. -/
theorem supNormOn_nonneg {a b : ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) :
    0 ≤ supNormOn a b u :=
  (abs_nonneg (u a)).trans (abs_le_supNormOn hu (left_mem_Icc.mpr hab))

/-- Upper bound on `supNormOn a b u` from a pointwise bound on `[a, b]`. -/
theorem supNormOn_le {a b C : ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ∀ x ∈ Icc a b, |u x| ≤ C) :
    supNormOn a b u ≤ C := by
  rw [supNormOn_def]
  refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hu x hx

/-- Strict positivity of `supNormOn` for a positive continuous function on `[a, b]`. -/
theorem supNormOn_pos {a b : ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < u x) :
    0 < supNormOn a b u :=
  lt_of_lt_of_le (abs_pos.mpr (hpos a (left_mem_Icc.mpr hab)).ne')
    (abs_le_supNormOn hu (left_mem_Icc.mpr hab))

/-- Scaling property of `supNormOn` for continuous functions on `[a, b]`. -/
theorem supNormOn_const_mul {a b c : ℝ} {u : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) :
    supNormOn a b (fun x ↦ c * u x) = |c| * supNormOn a b u := by
  refine le_antisymm ?_ ?_
  · refine supNormOn_le hab fun x hx ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNormOn hu hx) (abs_nonneg c)
  · obtain ⟨x, hx, hxmax⟩ := exists_mem_Icc_abs_eq_supNormOn hab hu
    rw [← hxmax, ← abs_mul]
    exact abs_le_supNormOn (continuousOn_const.mul hu) hx

/-- `supNormOn a b u` agrees with `(eLpNorm u ⊤ (volume.restrict (Ioo a b))).toReal` when
`a < b` and `u` is continuous on `[a, b]`. -/
theorem supNormOn_eq_eLpNorm_toReal {a b : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) :
    supNormOn a b u = (eLpNorm u ⊤ (volume.restrict (Ioo a b))).toReal := by
  have hmeas : AEStronglyMeasurable u (volume.restrict (Ioo a b)) :=
    (hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  have hess_eq : essSup (fun x ↦ ‖u x‖ₑ) (volume.restrict (Ioo a b)) =
      ENNReal.ofReal (supNormOn a b u) := by
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_le_supNormOn hu (Ioo_subset_Icc_self hx))
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_Icc_abs_eq_supNormOn hab.le hu
      have hlt_x₀ : essSup (fun x ↦ ‖u x‖ₑ) (volume.restrict (Ioo a b)) < ‖u x₀‖ₑ := by
        rwa [Real.eNorm_eq_ofReal_abs, hx₀_eq]
      have hev : ∀ᶠ x in 𝓝[Icc a b] x₀,
          essSup (fun y ↦ ‖u y‖ₑ) (volume.restrict (Ioo a b)) < ‖u x‖ₑ :=
        ((continuous_eNorm.comp_continuousOn hu).continuousWithinAt hx₀).eventually
          (eventually_gt_nhds hlt_x₀)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
      obtain ⟨y, hyI, hyd⟩ :=
        Metric.mem_closure_iff.mp ((closure_Ioo hab.ne).symm ▸ hx₀) δ hδ
      have hpos_meas : 0 < volume (Metric.ball x₀ δ ∩ Ioo a b) :=
        (Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume
          ⟨y, Metric.mem_ball.mpr (by simpa [Real.dist_eq, dist_comm] using hyd), hyI⟩
      have h_ae : ∀ᵐ z ∂volume, z ∈ Ioo a b →
          ‖u z‖ₑ ≤ essSup (fun w ↦ ‖u w‖ₑ) (volume.restrict (Ioo a b)) :=
        (ae_restrict_iff' measurableSet_Ioo).mp (ENNReal.ae_le_essSup _)
      have hzero : volume (Metric.ball x₀ δ ∩ Ioo a b) = 0 := by
        refine measure_mono_null (fun z ⟨hzB, hzI⟩ ↦ ?_) (ae_iff.mp h_ae)
        simp only [Set.mem_ofPred_eq, not_forall, not_le]
        exact ⟨hzI, hball ⟨hzB, Ioo_subset_Icc_self hzI⟩⟩
      exact hpos_meas.ne' hzero
  rw [hess_eq, ENNReal.toReal_ofReal (supNormOn_nonneg hab.le hu)]

/-- Agreement of `supNormOn` with the norm on `C(Icc a b, ℝ)`. -/
theorem supNormOn_eq_norm_continuousMap {a b : ℝ} (hab : a < b) (u : C(Icc a b, ℝ)) :
    supNormOn a b (fun x ↦ u (projIcc a b hab.le x)) = ‖u‖ := by
  have hu : ContinuousOn (fun x ↦ u (projIcc a b hab.le x)) (Icc a b) :=
    (u.continuous.comp continuous_projIcc).continuousOn
  refine le_antisymm (supNormOn_le hab.le fun x hx ↦ ?_) ?_
  · rw [projIcc_of_mem hab.le hx, ← Real.norm_eq_abs]
    exact u.norm_coe_le_norm ⟨x, hx⟩
  · refine (ContinuousMap.norm_le u (supNormOn_nonneg hab.le hu)).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hx' : |u (projIcc a b hab.le x.1)| ≤ supNormOn a b (fun t ↦ u (projIcc a b hab.le t)) :=
      abs_le_supNormOn hu x.2
    simpa only [projIcc_of_mem hab.le x.2] using hx'

/-- Nonnegativity of `lpNormReal t a b u` when `a ≤ b`. -/
theorem lpNormReal_nonneg {t a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    0 ≤ lpNormReal t a b u := by
  rw [lpNormReal_def]
  exact Real.rpow_nonneg
    (intervalIntegral.integral_nonneg hab fun x _ ↦ Real.rpow_nonneg (abs_nonneg (u x)) t) _

/-- `L¹((a, b))` specialization of `lpNormReal`. -/
@[simp]
theorem lpNormReal_one (a b : ℝ) (u : ℝ → ℝ) :
    lpNormReal 1 a b u = ∫ x in a..b, |u x| := by
  rw [lpNormReal_def, div_one, Real.rpow_one]
  simp only [Real.rpow_one]

/-- Squared `L²((a, b))` specialization of `lpNormReal` for `a ≤ b`. -/
theorem lpNormReal_two_sq {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    lpNormReal 2 a b u ^ 2 = ∫ x in a..b, u x ^ 2 := by
  rw [lpNormReal_def]
  have hnonneg : 0 ≤ ∫ x in a..b, |u x| ^ (2 : ℝ) :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow : ((∫ x in a..b, |u x| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 =
      ∫ x in a..b, |u x| ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hpow]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- Fourth power of `L²((a, b))` norm for `a ≤ b`. -/
theorem lpNormReal_two_pow_four {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    lpNormReal 2 a b u ^ 4 = (∫ x in a..b, u x ^ 2) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, lpNormReal_two_sq hab]

/-- Fourth power of `L⁴((a, b))` norm for `a ≤ b`. -/
theorem lpNormReal_four_pow_four {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    lpNormReal 4 a b u ^ 4 = ∫ x in a..b, u x ^ 4 := by
  rw [lpNormReal_def]
  have hnonneg : 0 ≤ ∫ x in a..b, |u x| ^ (4 : ℝ) :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow : ((∫ x in a..b, |u x| ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 =
      ∫ x in a..b, |u x| ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hpow]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast, ← abs_pow, abs_of_nonneg ((by decide : Even 4).pow_nonneg (u x))]

/-- Agreement of `lpNormReal t a b u` with `(eLpNorm u (ENNReal.ofReal t) ...).toReal`
for `1 ≤ t` and `a ≤ b` when `u` is `L^t`-integrable on `(a, b)`. -/
theorem lpNormReal_eq_eLpNorm_toReal {t a b : ℝ} (ht : 1 ≤ t) (hab : a ≤ b) {u : ℝ → ℝ}
    (hu : MemLp u (ENNReal.ofReal t) (volume.restrict (Ioo a b))) :
    lpNormReal t a b u = (eLpNorm u (ENNReal.ofReal t) (volume.restrict (Ioo a b))).toReal := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : ENNReal.ofReal t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht_pos
  have hp_top : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal t).toReal = t := ENNReal.toReal_ofReal ht_pos.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hu.aestronglyMeasurable, hp_toReal,
    ← ENNReal.toReal_rpow, one_div]
  have hint : Integrable (fun x ↦ |u x| ^ t) (volume.restrict (Ioo a b)) := by
    have hi := hu.integrable_norm_rpow hp0 hp_top
    rw [hp_toReal] at hi
    simpa only [Real.norm_eq_abs] using hi
  have hlhs : ∫ x in a..b, |u x| ^ t = ∫ x in Ioo a b, |u x| ^ t := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hlint : ∫⁻ x in Ioo a b, ‖u x‖ₑ ^ t =
      ENNReal.ofReal (∫ x in Ioo a b, |u x| ^ t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ht_pos.le]
  rw [lpNormReal_def, one_div, hlhs, hlint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

/-- Integral formula for `locCoeff a b u` when `a ≤ b`. -/
theorem locCoeff_eq_div {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℝ) :
    locCoeff a b u = (∫ x in a..b, u x ^ 2) ^ 2 / ∫ x in a..b, u x ^ 4 := by
  rw [locCoeff_def, lpNormReal_two_pow_four hab, lpNormReal_four_pow_four hab]

/-- Nonnegativity of `locCoeff a b u`. -/
theorem locCoeff_nonneg (a b : ℝ) (u : ℝ → ℝ) :
    0 ≤ locCoeff a b u := by
  rw [locCoeff_def]
  exact div_nonneg ((by decide : Even 4).pow_nonneg _) ((by decide : Even 4).pow_nonneg _)

/-- Scale invariance of `locCoeff` under nonzero scalar multiplication. -/
theorem locCoeff_const_mul {a b c : ℝ} (hab : a ≤ b) (hc : c ≠ 0) (u : ℝ → ℝ) :
    locCoeff a b (fun x ↦ c * u x) = locCoeff a b u := by
  rw [locCoeff_eq_div hab, locCoeff_eq_div hab]
  have h2 : ∫ x in a..b, (c * u x) ^ 2 = c ^ 2 * ∫ x in a..b, u x ^ 2 := by
    simp_rw [mul_pow, intervalIntegral.integral_const_mul]
  have h4 : ∫ x in a..b, (c * u x) ^ 4 = c ^ 4 * ∫ x in a..b, u x ^ 4 := by
    simp_rw [mul_pow, intervalIntegral.integral_const_mul]
  rw [h2, h4, mul_pow, show (c ^ 2) ^ 2 = c ^ 4 from by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 4 hc)

/-- Congruence of `locCoeff` for functions agreeing on `[a, b]`. -/
theorem locCoeff_congr_Icc {a b : ℝ} {u v : ℝ → ℝ} (hab : a ≤ b)
    (huv : EqOn u v (Icc a b)) :
    locCoeff a b u = locCoeff a b v := by
  rw [locCoeff_eq_div hab, locCoeff_eq_div hab]
  have h2 : ∫ x in a..b, u x ^ 2 = ∫ x in a..b, v x ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hab] at hx; rw [huv hx]
  have h4 : ∫ x in a..b, u x ^ 4 = ∫ x in a..b, v x ^ 4 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le hab] at hx; rw [huv hx]
  rw [h2, h4]

private lemma intervalIntegral_pow_even_pos_of_continuousOn {a b : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hne : ∃ x ∈ Icc a b, u x ≠ 0) {k : ℕ} (hk : Even k) :
    0 < ∫ x in a..b, u x ^ k := by
  obtain ⟨x₀, hx₀, hux₀⟩ := hne
  have hint : IntervalIntegrable (fun x ↦ u x ^ k) volume a b :=
    (hu.pow k).intervalIntegrable_of_Icc hab.le
  have hnonneg : ∀ x : ℝ, 0 ≤ u x ^ k := fun x ↦ hk.pow_nonneg (u x)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnonneg) hint]
  refine ⟨hab, ?_⟩
  have hcont_Ioo : ContinuousOn u (Ioo a b) := hu.mono Ioo_subset_Icc_self
  have hx₀' : x₀ ∈ closure (Ioo a b) := (closure_Ioo hab.ne).symm ▸ hx₀
  have hnhds : ∀ᶠ x in 𝓝[Ioo a b] x₀, u x ≠ 0 :=
    ((hu x₀ hx₀).tendsto.mono_left (nhdsWithin_mono x₀ Ioo_subset_Icc_self)).eventually
      (isOpen_ne.mem_nhds hux₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  obtain ⟨y, hyI, hyd⟩ := Metric.mem_closure_iff.mp hx₀' δ hδ
  have hy_mem : y ∈ {x ∈ Ioo a b | u x ≠ 0} :=
    ⟨hyI, hball ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq, dist_comm] using hyd), hyI⟩⟩
  have hopen : IsOpen {x ∈ Ioo a b | u x ≠ 0} :=
    hcont_Ioo.isOpen_inter_preimage isOpen_Ioo isOpen_ne
  have hpos_meas : 0 < volume {x ∈ Ioo a b | u x ≠ 0} := hopen.measure_pos volume ⟨y, hy_mem⟩
  refine hpos_meas.trans_le (measure_mono fun x ⟨hxI, hux⟩ ↦ ?_)
  exact ⟨Function.mem_support.mpr (pow_ne_zero k hux), Ioo_subset_Ioc_self hxI⟩

/-- Positivity of `∫ x in a..b, u x ^ 2` for a nontrivial continuous function on `[a, b]`
(`a < b`). -/
theorem integral_pow_two_pos_of_continuousOn {a b : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hne : ∃ x ∈ Icc a b, u x ≠ 0) :
    0 < ∫ x in a..b, u x ^ 2 :=
  intervalIntegral_pow_even_pos_of_continuousOn hab hu hne (by decide : Even 2)

/-- Positivity of `∫ x in a..b, u x ^ 4` for a nontrivial continuous function on `[a, b]`
(`a < b`). -/
theorem integral_pow_four_pos_of_continuousOn {a b : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hne : ∃ x ∈ Icc a b, u x ≠ 0) :
    0 < ∫ x in a..b, u x ^ 4 :=
  intervalIntegral_pow_even_pos_of_continuousOn hab hu hne (by decide : Even 4)

/-- Positivity of `locCoeff a b u` for a nontrivial continuous function on `[a, b]` (`a < b`). -/
theorem locCoeff_pos_of_continuousOn {a b : ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hne : ∃ x ∈ Icc a b, u x ≠ 0) :
    0 < locCoeff a b u := by
  rw [locCoeff_eq_div hab.le]
  exact div_pos (sq_pos_of_pos (integral_pow_two_pos_of_continuousOn hab hu hne))
    (integral_pow_four_pos_of_continuousOn hab hu hne)

end Norms

/-! ### 2. Sobolev Representatives and Weak/Classical Eigenpairs -/

section Eigenpairs

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Continuous representative `uHat : ℝ → ℝ` of `u ∈ IntervalW120 a b`, extended constantly off
`[a, b]`. -/
def repFn {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) (x : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL hab u.1 (projIcc a b hab.le x)

theorem repFn_def {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) :
    repFn hab u = fun x ↦ TauCeti.W1p.intervalRepresentativeL hab u.1 (projIcc a b hab.le x) := by
  rfl

@[grind =]
theorem repFn_apply {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) (x : ℝ) :
    repFn hab u x = TauCeti.W1p.intervalRepresentativeL hab u.1 (projIcc a b hab.le x) := by
  rfl

/-- Continuity of `repFn hab u` on `ℝ`. -/
theorem continuous_repFn {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) :
    Continuous (repFn hab u) := by
  rw [repFn_def]
  exact (TauCeti.W1p.intervalRepresentativeL hab u.1).continuous.comp continuous_projIcc

/-- Continuity of `repFn hab u` on `[a, b]`. -/
theorem continuousOn_repFn {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) :
    ContinuousOn (repFn hab u) (Icc a b) :=
  (continuous_repFn hab u).continuousOn

@[simp]
theorem repFn_zero {a b : ℝ} (hab : a < b) (x : ℝ) :
    repFn hab (0 : SturmLiouville.IntervalW120 a b) x = 0 := by
  simp [repFn_apply]

@[simp]
theorem repFn_add {a b : ℝ} (hab : a < b) (u v : SturmLiouville.IntervalW120 a b) (x : ℝ) :
    repFn hab (u + v) x = repFn hab u x + repFn hab v x := by
  simp [repFn_apply, show (u + v).1 = u.1 + v.1 from rfl]

@[simp]
theorem repFn_sub {a b : ℝ} (hab : a < b) (u v : SturmLiouville.IntervalW120 a b) (x : ℝ) :
    repFn hab (u - v) x = repFn hab u x - repFn hab v x := by
  simp [repFn_apply, show (u - v).1 = u.1 - v.1 from rfl]

@[simp]
theorem repFn_neg {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) (x : ℝ) :
    repFn hab (-u) x = -repFn hab u x := by
  simp [repFn_apply, show (-u).1 = -u.1 from rfl]

@[simp]
theorem repFn_smul {a b : ℝ} (hab : a < b) (c : ℝ) (u : SturmLiouville.IntervalW120 a b)
    (x : ℝ) :
    repFn hab (c • u) x = c * repFn hab u x := by
  simp [repFn_apply, show (c • u).1 = c • u.1 from rfl]

/-- Zero left Dirichlet boundary value of `repFn`. -/
@[simp]
theorem repFn_left {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) :
    repFn hab u a = 0 := by
  have htrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htrace
  rw [repFn_apply, projIcc_of_mem hab.le (left_mem_Icc.mpr hab.le)]
  exact congrArg Prod.fst htrace

/-- Zero right Dirichlet boundary value of `repFn`. -/
@[simp]
theorem repFn_right {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) :
    repFn hab u b = 0 := by
  have htrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htrace
  rw [repFn_apply, projIcc_of_mem hab.le (right_mem_Icc.mpr hab.le)]
  exact congrArg Prod.snd htrace

/-- Almost-everywhere agreement of `TauCeti.W1p.value u.1` with `repFn hab u` on `(a, b)`. -/
theorem repFn_value_ae {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) :
    TauCeti.W1p.value u.1 =ᵐ[volume.restrict (Ioo a b)] repFn hab u := by
  rw [repFn_def]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u.1

/-- Uniform norm identity for `repFn hab u` on `[a, b]`. -/
theorem supNormOn_repFn_eq {a b : ℝ} (hab : a < b) (u : SturmLiouville.IntervalW120 a b) :
    supNormOn a b (repFn hab u) = ‖TauCeti.W1p.intervalRepresentativeL hab u.1‖ := by
  rw [repFn_def]
  exact supNormOn_eq_norm_continuousMap hab (TauCeti.W1p.intervalRepresentativeL hab u.1)

/-- Weak eigenpair `(lam, u)` for `op : SturmLiouville.RegularOperator 0 L`: `u ≠ 0` in
`W^{1,2}_0(0, L)` satisfies `op.energyForm u v = lam * ⟪op.valueWeightedL u, op.valueWeightedL v⟫`
for all `v ∈ W^{1,2}_0(0, L)`. -/
def IsWeakEigenpair {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (u : SturmLiouville.IntervalW120 0 L) : Prop :=
  u ≠ 0 ∧ ∀ v : SturmLiouville.IntervalW120 0 L,
    op.energyForm u v = lam * ⟪op.valueWeightedL u, op.valueWeightedL v⟫_ℝ

theorem isWeakEigenpair_iff {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (u : SturmLiouville.IntervalW120 0 L) :
    IsWeakEigenpair op lam u ↔
      u ≠ 0 ∧ ∀ v : SturmLiouville.IntervalW120 0 L,
        op.energyForm u v = lam * ⟪op.valueWeightedL u, op.valueWeightedL v⟫_ℝ := by
  rfl

/-- Classical `C²` eigenpair `(lam, φ)` for `op : SturmLiouville.RegularOperator 0 L`:
`φ ∈ C²([0, L])` is nontrivial, vanishes at `0` and `L`, and solves `-(p φ')' + q φ = lam * w * φ`
on `(0, L)`. -/
def IsClassicalEigenpair {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Icc 0 L) ∧ φ 0 = 0 ∧ φ L = 0 ∧ (∃ x ∈ Icc 0 L, φ x ≠ 0) ∧
    ∀ x ∈ Ioo 0 L,
      -(op.p x * deriv (deriv φ) x + deriv op.p x * deriv φ x) + op.q x * φ x =
        lam * op.w x * φ x

theorem isClassicalEigenpair_iff {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (φ : ℝ → ℝ) :
    IsClassicalEigenpair op lam φ ↔
      ContDiffOn ℝ 2 φ (Icc 0 L) ∧ φ 0 = 0 ∧ φ L = 0 ∧ (∃ x ∈ Icc 0 L, φ x ≠ 0) ∧
        ∀ x ∈ Ioo 0 L,
          -(op.p x * deriv (deriv φ) x + deriv op.p x * deriv φ x) + op.q x * φ x =
            lam * op.w x * φ x := by
  rfl

/-- Strict positivity of any weak eigenvalue `lam` of `op : RegularOperator 0 L`. -/
theorem IsWeakEigenpair.pos {L : ℝ} {op : SturmLiouville.RegularOperator 0 L} {lam : ℝ}
    {u : SturmLiouville.IntervalW120 0 L} (hu : IsWeakEigenpair op lam u) : 0 < lam := by
  rw [isWeakEigenpair_iff] at hu
  exact op.isCoercive_energyForm.pos_of_forall_apply_eq_smul_inner op.valueWeightedL hu.1 hu.2

/-- Non-vanishing of `repFn op.hab u` on `[0, L]` when `u ≠ 0` in `IntervalW120 0 L`. -/
theorem exists_repFn_ne_zero_of_ne_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {u : SturmLiouville.IntervalW120 0 L} (hu : u ≠ 0) :
    ∃ x ∈ Icc 0 L, repFn op.hab u x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hval : TauCeti.W1p.value u.1 = TauCeti.W1p.value 0 := by
    have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 L)] fun _ ↦ 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))
    apply Lp.ext
    filter_upwards [repFn_value_ae op.hab u, h0, ae_restrict_mem measurableSet_Ioo]
      with x hx1 hx2 hxI
    rw [hx1, hx2, hall x (Ioo_subset_Icc_self hxI)]
  have hu0 : u.1 = 0 := TauCeti.W1p.ext_value hval
  exact hu (Subtype.ext hu0)

/-- Bridge from a weak eigenpair to a classical `C²` eigenpair when `op.p ∈ C¹([0, L])`. -/
theorem IsWeakEigenpair.toClassical {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp1 : ContDiffOn ℝ 1 op.p (Icc 0 L)) {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L}
    (hu : IsWeakEigenpair op lam u) :
    IsClassicalEigenpair op lam (repFn op.hab u) := by
  rw [isWeakEigenpair_iff] at hu
  have hu_cont : ContinuousOn (repFn op.hab u) (Icc 0 L) := continuousOn_repFn op.hab u
  let g : ℝ → ℝ := fun x ↦ lam * repFn op.hab u x
  have hg_cont : ContinuousOn g (Icc 0 L) := continuousOn_const.mul hu_cont
  have htoW : op.toWeightedL2 g hg_cont = lam • op.valueWeightedL u := by
    apply Lp.ext
    refine (op.coeFn_toWeightedL2_ae hg_cont).trans ((op.ae_weightedMeasure_iff).mpr ?_)
    have hsmul : (⇑(lam • op.valueWeightedL u)) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ lam * op.valueWeightedL u x := by
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul
        op.volume_restrict_le_smul_weightedMeasure).ae_eq
        (Lp.coeFn_smul lam (op.valueWeightedL u))] with x hx
      exact hx
    filter_upwards [hsmul, op.coeFn_valueWeightedL_ae u, repFn_value_ae op.hab u] with x h1 h2 h3
    rw [h1, h2, h3]
  have hsol : u = op.solutionMap (op.toWeightedL2 g hg_cont) := by
    refine op.isCoercive_energyForm.eq_formSolutionMap op.valueWeightedL fun v ↦ ?_
    have hinner : ⟪op.toWeightedL2 g hg_cont, op.valueWeightedL v⟫_ℝ =
        lam * ⟪op.valueWeightedL u, op.valueWeightedL v⟫_ℝ := by
      rw [htoW, real_inner_smul_left]
    exact (hu.2 v).trans hinner.symm
  have hreg := op.contDiffOn_two_of_solutionMap hp1 hg_cont
  rw [← hsol] at hreg
  rw [isClassicalEigenpair_iff]
  refine ⟨?_, repFn_left op.hab u, repFn_right op.hab u,
    exists_repFn_ne_zero_of_ne_zero op hu.1, fun x hx ↦ ?_⟩
  · simpa only [repFn_def] using hreg.1
  · have h2 := hreg.2 x hx
    dsimp only [g] at h2
    simp only [← repFn_apply] at h2 ⊢
    linarith

/-- Bridge from a classical `C²` eigenpair to a weak eigenpair when `op.p ∈ C¹([0, L])`. -/
theorem IsClassicalEigenpair.exists_weak {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp1 : ContDiffOn ℝ 1 op.p (Icc 0 L)) {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IsClassicalEigenpair op lam φ) :
    ∃ u : SturmLiouville.IntervalW120 0 L,
      IsWeakEigenpair op lam u ∧ ∀ x ∈ Icc 0 L, repFn op.hab u x = φ x := by
  rw [isClassicalEigenpair_iff] at hφ
  obtain ⟨hφ2, hφ0, hφL, ⟨x₀, hx₀, hφx₀⟩, hode⟩ := hφ
  have hφ_cont : ContinuousOn φ (Icc 0 L) := hφ2.continuousOn
  have huDiff := uniqueDiffOn_Icc op.hab
  have hφ'_cont : ContinuousOn (derivWithin φ (Icc 0 L)) (Icc 0 L) :=
    (hφ2.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huDiff).congr
      fun x _ ↦ by rw [iteratedDerivWithin_one]
  let u₁ : ℝ → ℝ := fun x ↦ op.p x * derivWithin φ (Icc 0 L) x
  have hφ_deriv : ∀ x ∈ Icc 0 L, HasDerivWithinAt φ (u₁ x / op.p x) (Icc 0 L) x := by
    intro x hx
    have hpx : op.p x ≠ 0 := (op.hp_pos x hx).ne'
    have hdiff1 : DifferentiableOn ℝ φ (Icc 0 L) :=
      hφ2.differentiableOn (by norm_num : (2 : ℕ∞ω) ≠ 0)
    rw [show u₁ x / op.p x = derivWithin φ (Icc 0 L) x from mul_div_cancel_left₀ _ hpx]
    exact (hdiff1 x hx).hasDerivWithinAt
  have hφ'_c1 : ContDiffOn ℝ 1 (derivWithin φ (Icc 0 L)) (Icc 0 L) := by
    have h2' : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) φ (Icc 0 L) := hφ2
    have h := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin huDiff).mp h2'
    simpa only [iteratedDerivWithin_one] using h.2
  have hu₁_c1 : ContDiffOn ℝ 1 u₁ (Icc 0 L) := hp1.mul hφ'_c1
  have hu₁_deriv_cont : ContinuousOn (derivWithin u₁ (Icc 0 L)) (Icc 0 L) :=
    (hu₁_c1.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huDiff).congr
      fun x _ ↦ by rw [iteratedDerivWithin_one]
  have hEq_oo : EqOn (derivWithin u₁ (Icc 0 L)) (fun x ↦ op.q x * φ x - lam * op.w x * φ x)
      (Ioo 0 L) := by
    intro x hx
    have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
    have hnhds : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hu₁_d : HasDerivAt u₁ (derivWithin u₁ (Icc 0 L) x) x :=
      ((hu₁_c1.differentiableOn one_ne_zero x hxIcc).hasDerivWithinAt).hasDerivAt hnhds
    have hp_d : HasDerivAt op.p (deriv op.p x) x :=
      ((hp1.differentiableOn one_ne_zero x hxIcc).differentiableAt hnhds).hasDerivAt
    have hc1 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      ((hφ2.mono Ioo_subset_Icc_self).of_le (m := (1 : ℕ∞ω) + 1) (by norm_num))
    have hφ'_d : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
      ((hc1.2.2.differentiableOn one_ne_zero x hx).differentiableAt
        (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hφ'_ev : derivWithin φ (Icc 0 L) =ᶠ[𝓝 x] deriv φ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hu₁_ev : u₁ =ᶠ[𝓝 x] fun y ↦ op.p y * deriv φ y :=
      hφ'_ev.mono fun y hy ↦ by dsimp only [u₁]; rw [hy]
    have hmul_d : HasDerivAt (fun y ↦ op.p y * deriv φ y)
        (deriv op.p x * deriv φ x + op.p x * deriv (deriv φ) x) x :=
      hp_d.mul hφ'_d
    have h_eq := hu₁_d.unique (hmul_d.congr_of_eventuallyEq hu₁_ev)
    linarith [hode x hx]
  have hEq_Icc : EqOn (derivWithin u₁ (Icc 0 L)) (fun x ↦ op.q x * φ x - lam * op.w x * φ x)
      (Icc 0 L) :=
    hEq_oo.of_subset_closure hu₁_deriv_cont
      ((op.hq_cont.mul hφ_cont).sub ((continuousOn_const.mul op.hw_cont).mul hφ_cont))
      Ioo_subset_Icc_self (closure_Ioo op.hab.ne).ge
  have hu₁_deriv : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt u₁ (op.q x * φ x - lam * op.w x * φ x) (Icc 0 L) x := fun x hx ↦
    ((hu₁_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt).congr_deriv (hEq_Icc hx)
  let g : ℝ → ℝ := fun x ↦ lam * φ x
  have hg_cont : ContinuousOn g (Icc 0 L) := continuousOn_const.mul hφ_cont
  have hu₁_deriv' : ∀ x ∈ Icc 0 L,
      HasDerivWithinAt u₁ (op.q x * φ x - op.w x * g x) (Icc 0 L) x := fun x hx ↦
    (hu₁_deriv x hx).congr_deriv (by dsimp only [g]; ring)
  obtain ⟨U, hrep, hval, _, hsol⟩ :=
    op.solutionMap_eq_of_quasiDeriv hg_cont hφ_deriv hu₁_deriv' hφ0 hφL
  have hU_ne : U ≠ 0 := by
    intro hU0
    have hrep0 := hrep x₀ hx₀
    rw [hU0, Submodule.coe_zero, map_zero, ContinuousMap.zero_apply] at hrep0
    exact hφx₀ hrep0.symm
  have hrep_fn : ∀ x ∈ Icc 0 L, repFn op.hab U x = φ x := fun x hx ↦ by
    rw [repFn_apply, projIcc_of_mem op.hab.le hx]
    exact hrep x hx
  have htoW : op.toWeightedL2 g hg_cont = lam • op.valueWeightedL U := by
    apply Lp.ext
    refine (op.coeFn_toWeightedL2_ae hg_cont).trans ((op.ae_weightedMeasure_iff).mpr ?_)
    have hsmul : (⇑(lam • op.valueWeightedL U)) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ lam * op.valueWeightedL U x := by
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul
        op.volume_restrict_le_smul_weightedMeasure).ae_eq
        (Lp.coeFn_smul lam (op.valueWeightedL U))] with x hx
      exact hx
    filter_upwards [hsmul, op.coeFn_valueWeightedL_ae U, hval] with x h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨U, ?_, hrep_fn⟩
  rw [isWeakEigenpair_iff]
  refine ⟨hU_ne, fun v ↦ ?_⟩
  have heq := op.apply_solutionMap (op.toWeightedL2 g hg_cont) v
  rw [← hsol] at heq
  have hinner : ⟪op.toWeightedL2 g hg_cont, op.valueWeightedL v⟫_ℝ =
      lam * ⟪op.valueWeightedL U, op.valueWeightedL v⟫_ℝ := by
    rw [htoW, real_inner_smul_left]
  exact heq.trans hinner

/-- Strict positivity of any classical `C²` eigenvalue `lam` when `op.p ∈ C¹([0, L])`. -/
theorem IsClassicalEigenpair.pos {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp1 : ContDiffOn ℝ 1 op.p (Icc 0 L)) {lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IsClassicalEigenpair op lam φ) : 0 < lam :=
  let ⟨_, hu, _⟩ := hφ.exists_weak hp1; hu.pos

end Eigenpairs

/-! ### 3. Liouville Transformation Definitions -/

section LiouvilleDefs

/-- Liouville change of variable `y(x) = ∫_0^x √(w(s) / p(s)) ds`. -/
def liouvilleCoord {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, Real.sqrt (op.w s / op.p s)

theorem liouvilleCoord_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleCoord op = fun x ↦ ∫ s in (0 : ℝ)..x, Real.sqrt (op.w s / op.p s) := by rfl

@[simp, grind =]
theorem liouvilleCoord_apply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (x : ℝ) :
    liouvilleCoord op x = ∫ s in (0 : ℝ)..x, Real.sqrt (op.w s / op.p s) := by rfl

/-- Transformed interval length `B = y(L) = ∫_0^L √(w(s) / p(s)) ds`. -/
def liouvilleLength {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) : ℝ :=
  liouvilleCoord op L

theorem liouvilleLength_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleLength op = ∫ s in (0 : ℝ)..L, Real.sqrt (op.w s / op.p s) := by rfl

/-- Inverse Liouville coordinate map `x(y)` on `[0, B]` (`[0, L]`-valued). -/
def liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (y : ℝ) : ℝ :=
  Function.invFunOn (liouvilleCoord op) (Icc 0 L) y

theorem liouvilleInv_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleInv op = Function.invFunOn (liouvilleCoord op) (Icc 0 L) := by rfl

/-- Liouville amplitude scaling `f(y) = (w(x(y)) * p(x(y)))^{1/4}`. -/
def liouvilleScale {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (y : ℝ) : ℝ :=
  (op.w (liouvilleInv op y) * op.p (liouvilleInv op y)) ^ ((1 : ℝ) / 4)

theorem liouvilleScale_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleScale op =
      fun y ↦ (op.w (liouvilleInv op y) * op.p (liouvilleInv op y)) ^ ((1 : ℝ) / 4) := by rfl

@[simp, grind =]
theorem liouvilleScale_apply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (y : ℝ) :
    liouvilleScale op y =
      (op.w (liouvilleInv op y) * op.p (liouvilleInv op y)) ^ ((1 : ℝ) / 4) := by rfl

/-- Liouville–Schrödinger potential `Q(y) = f''(y)/f(y) + q(x(y))/w(x(y))` on `[0, B]`, using
`iteratedDerivWithin 2` on `[0, B]` so endpoint values at `0` and `B` match the continuous
one-sided limits. -/
def liouvillePotential {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (y : ℝ) : ℝ :=
  iteratedDerivWithin 2 (liouvilleScale op) (Icc 0 (liouvilleLength op)) y /
      liouvilleScale op y +
    op.q (liouvilleInv op y) / op.w (liouvilleInv op y)

theorem liouvillePotential_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvillePotential op = fun y ↦
      iteratedDerivWithin 2 (liouvilleScale op) (Icc 0 (liouvilleLength op)) y /
          liouvilleScale op y +
        op.q (liouvilleInv op y) / op.w (liouvilleInv op y) := by rfl

@[simp, grind =]
theorem liouvillePotential_apply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (y : ℝ) :
    liouvillePotential op y =
      iteratedDerivWithin 2 (liouvilleScale op) (Icc 0 (liouvilleLength op)) y /
          liouvilleScale op y +
        op.q (liouvilleInv op y) / op.w (liouvilleInv op y) := by rfl

/-- Liouville-transformed eigenmode `v_λ(y) = φ_λ(x(y)) * f(y)`. -/
def liouvilleMode {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  φ (liouvilleInv op y) * liouvilleScale op y

theorem liouvilleMode_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (φ : ℝ → ℝ) :
    liouvilleMode op φ = fun y ↦ φ (liouvilleInv op y) * liouvilleScale op y := by rfl

@[simp, grind =]
theorem liouvilleMode_apply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (φ : ℝ → ℝ)
    (y : ℝ) :
    liouvilleMode op φ y = φ (liouvilleInv op y) * liouvilleScale op y := by rfl

end LiouvilleDefs

/-! ### 4. Model Mode, Non-Asymptotic Constants, and Volterra Action -/

section VolterraDefs

/-- Model Dirichlet sine mode `Φ_λ(y) = sin (√λ * y)`. -/
def modelMode (lam y : ℝ) : ℝ :=
  Real.sin (Real.sqrt lam * y)

theorem modelMode_def (lam : ℝ) :
    modelMode lam = fun y ↦ Real.sin (Real.sqrt lam * y) := by rfl

@[simp, grind =]
theorem modelMode_apply (lam y : ℝ) :
    modelMode lam y = Real.sin (Real.sqrt lam * y) := by rfl

/-- Non-asymptotic `L²` Volterra smallness parameter `a(B, λ) = B * ‖Q‖_∞ / (2 * √λ)`. -/
def boundA {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ) : ℝ :=
  liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) /
    (2 * Real.sqrt lam)

theorem boundA_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ) :
    boundA op lam =
      liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) /
        (2 * Real.sqrt lam) := by rfl

/-- Non-asymptotic `L⁴` Volterra smallness parameter
`b(B, λ) = (B^3/12 + 5B/(32λ) + 5/(32λ^{3/2}))^{1/4} * ‖Q‖_4 / √λ`. -/
def boundB {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ) : ℝ :=
  (liouvilleLength op ^ 3 / 12 + 5 * liouvilleLength op / (32 * lam) +
      5 / (32 * lam ^ ((3 : ℝ) / 2))) ^ ((1 : ℝ) / 4) *
    lpNormReal 4 0 (liouvilleLength op) (liouvillePotential op) / Real.sqrt lam

theorem boundB_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ) :
    boundB op lam =
      (liouvilleLength op ^ 3 / 12 + 5 * liouvilleLength op / (32 * lam) +
          5 / (32 * lam ^ ((3 : ℝ) / 2))) ^ ((1 : ℝ) / 4) *
        lpNormReal 4 0 (liouvilleLength op) (liouvillePotential op) / Real.sqrt lam := by rfl

/-- Lower weight distortion coefficient `β(p, w) = ‖w‖_∞⁻² * ‖p⁻¹/² w⁻³/²‖_∞⁻¹`. -/
def betaCoeff {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) : ℝ :=
  (supNormOn 0 L op.w) ^ (-2 : ℤ) *
    (supNormOn 0 L fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2))⁻¹

theorem betaCoeff_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    betaCoeff op = (supNormOn 0 L op.w) ^ (-2 : ℤ) *
      (supNormOn 0 L fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2))⁻¹ := by rfl

/-- Upper weight distortion coefficient `γ(p, w) = ‖w⁻¹‖_∞² * ‖p¹/² w³⁄²‖_∞`. -/
def gammaCoeff {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) : ℝ :=
  (supNormOn 0 L fun x ↦ (op.w x)⁻¹) ^ 2 *
    supNormOn 0 L fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2)

theorem gammaCoeff_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    gammaCoeff op = (supNormOn 0 L fun x ↦ (op.w x)⁻¹) ^ 2 *
      supNormOn 0 L fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2) := by rfl

/-- Pointwise Volterra integral operator action
`(K_Q u)(y) = ∫_{z=0}^y Q(z) * sin (√λ * (y - z)) * u(z) dz`. -/
def volterraApply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * u z

theorem volterraApply_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (u : ℝ → ℝ) :
    volterraApply op lam u = fun y ↦
      ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * u z := by
  rfl

@[simp, grind =]
theorem volterraApply_apply {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ)
    (u : ℝ → ℝ) (y : ℝ) :
    volterraApply op lam u y =
      ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * u z := by
  rfl

/-- Strict positivity of `betaCoeff op` for any `RegularOperator 0 L`. -/
theorem betaCoeff_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) : 0 < betaCoeff op := by
  rw [betaCoeff_def]
  have hw_pos := supNormOn_pos op.hab.le op.hw_cont op.hw_pos
  have hp_cont : ContinuousOn (fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2))
      (Icc 0 L) :=
    (op.hp_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hp_pos x hx).ne').mul
      (op.hw_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hw_pos x hx).ne')
  have hp_pos : ∀ x ∈ Icc 0 L, 0 < op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2) :=
    fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (op.hp_pos x hx) _)
      (Real.rpow_pos_of_pos (op.hw_pos x hx) _)
  exact mul_pos (zpow_pos hw_pos _) (inv_pos.mpr (supNormOn_pos op.hab.le hp_cont hp_pos))

/-- Strict positivity of `gammaCoeff op` for any `RegularOperator 0 L`. -/
theorem gammaCoeff_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) : 0 < gammaCoeff op := by
  rw [gammaCoeff_def]
  have hw_cont : ContinuousOn (fun x ↦ (op.w x)⁻¹) (Icc 0 L) :=
    op.hw_cont.inv₀ fun x hx ↦ (op.hw_pos x hx).ne'
  have hw_pos : ∀ x ∈ Icc 0 L, 0 < (op.w x)⁻¹ := fun x hx ↦ inv_pos.mpr (op.hw_pos x hx)
  have hp_cont : ContinuousOn (fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2))
      (Icc 0 L) :=
    (op.hp_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hp_pos x hx).ne').mul
      (op.hw_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hw_pos x hx).ne')
  have hp_pos : ∀ x ∈ Icc 0 L, 0 < op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2) :=
    fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (op.hp_pos x hx) _)
      (Real.rpow_pos_of_pos (op.hw_pos x hx) _)
  exact mul_pos (pow_pos (supNormOn_pos op.hab.le hw_cont hw_pos) 2)
    (supNormOn_pos op.hab.le hp_cont hp_pos)

end VolterraDefs

/-! ### 5. Spectral Projections, Iterated Operator Domains, and Landscape Functions -/

section SpectralAndLandscapeDefs

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Orthogonal projection `P_λ` in `op.WeightedL2` onto the `λ`-eigenspace of `op`
(`ker (op.solutionOp - λ⁻¹ • id)`). -/
def eigenspaceProj {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ) :
    op.WeightedL2 →L[ℝ] op.WeightedL2 :=
  let shiftOp : op.WeightedL2 →L[ℝ] op.WeightedL2 :=
    op.solutionOp - lam⁻¹ • ContinuousLinearMap.id ℝ op.WeightedL2
  have : CompleteSpace (LinearMap.ker (shiftOp : op.WeightedL2 →ₗ[ℝ] op.WeightedL2)) :=
    (ContinuousLinearMap.isClosed_ker shiftOp).completeSpace_coe
  (LinearMap.ker (shiftOp : op.WeightedL2 →ₗ[ℝ] op.WeightedL2)).starProjection

theorem eigenspaceProj_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (lam : ℝ) :
    eigenspaceProj op lam =
      let shiftOp : op.WeightedL2 →L[ℝ] op.WeightedL2 :=
        op.solutionOp - lam⁻¹ • ContinuousLinearMap.id ℝ op.WeightedL2
      have : CompleteSpace (LinearMap.ker (shiftOp : op.WeightedL2 →ₗ[ℝ] op.WeightedL2)) :=
        (ContinuousLinearMap.isClosed_ker shiftOp).completeSpace_coe
      (LinearMap.ker (shiftOp : op.WeightedL2 →ₗ[ℝ] op.WeightedL2)).starProjection := by rfl

/-- Weak iterated domain relation `T^k u = g` (`u ∈ D(T^k)`) on `op.WeightedL2`. -/
def IsWeakDomainPair {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ℕ → op.WeightedL2 → op.WeightedL2 → Prop
  | 0, u, g => u = g
  | k + 1, u, g =>
      ∃ w : SturmLiouville.IntervalW120 0 L, op.valueWeightedL w = u ∧
        ∃ f : op.WeightedL2,
          (∀ v : SturmLiouville.IntervalW120 0 L,
            op.energyForm w v = ⟪f, op.valueWeightedL v⟫_ℝ) ∧
          IsWeakDomainPair op k f g

@[simp]
theorem isWeakDomainPair_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u g : op.WeightedL2) :
    IsWeakDomainPair op 0 u g ↔ u = g := by rfl

@[simp]
theorem isWeakDomainPair_succ {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (k : ℕ) (u g : op.WeightedL2) :
    IsWeakDomainPair op (k + 1) u g ↔
      ∃ w : SturmLiouville.IntervalW120 0 L, op.valueWeightedL w = u ∧
        ∃ f : op.WeightedL2,
          (∀ v : SturmLiouville.IntervalW120 0 L,
            op.energyForm w v = ⟪f, op.valueWeightedL v⟫_ℝ) ∧
          IsWeakDomainPair op k f g := by rfl

/-- Weak scaled iterated domain relation `(t T)^k u = g` (`u ∈ D(T^k)`) on `op.WeightedL2`. -/
def IsWeakScaledDomainPair {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (t : ℝ) :
    ℕ → op.WeightedL2 → op.WeightedL2 → Prop
  | 0, u, g => u = g
  | k + 1, u, g =>
      ∃ w : SturmLiouville.IntervalW120 0 L, op.valueWeightedL w = u ∧
        ∃ f : op.WeightedL2,
          (∀ v : SturmLiouville.IntervalW120 0 L,
            t * op.energyForm w v = ⟪f, op.valueWeightedL v⟫_ℝ) ∧
          IsWeakScaledDomainPair op t k f g

@[simp]
theorem isWeakScaledDomainPair_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (t : ℝ) (u g : op.WeightedL2) :
    IsWeakScaledDomainPair op t 0 u g ↔ u = g := by rfl

@[simp]
theorem isWeakScaledDomainPair_succ {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (t : ℝ) (k : ℕ) (u g : op.WeightedL2) :
    IsWeakScaledDomainPair op t (k + 1) u g ↔
      ∃ w : SturmLiouville.IntervalW120 0 L, op.valueWeightedL w = u ∧
        ∃ f : op.WeightedL2,
          (∀ v : SturmLiouville.IntervalW120 0 L,
            t * op.energyForm w v = ⟪f, op.valueWeightedL v⟫_ℝ) ∧
          IsWeakScaledDomainPair op t k f g := by rfl

/-- Canonical characterization of `IsWeakDomainPair op k u g`: `u = (op.solutionOp^[k]) g`. -/
theorem isWeakDomainPair_iff_eq_iterate {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {k : ℕ} {u g : op.WeightedL2} :
    IsWeakDomainPair op k u g ↔ u = (op.solutionOp^[k]) g := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
      rw [isWeakDomainPair_succ, Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hwu, f, hweak, hfg⟩
        have hw : w = op.solutionMap f :=
          op.isCoercive_energyForm.eq_formSolutionMap op.valueWeightedL hweak
        rw [← hwu, hw, ← op.solutionOp_apply, ih.mp hfg]
      · intro hu
        refine ⟨op.solutionMap ((op.solutionOp^[k]) g), ?_, (op.solutionOp^[k]) g,
          fun v ↦ op.apply_solutionMap _ v, ih.mpr rfl⟩
        rw [← op.solutionOp_apply, hu]

/-- Canonical characterization of `IsWeakScaledDomainPair op t k u g` for `t ≠ 0`:
`u = ((t⁻¹) ^ k) • (op.solutionOp^[k]) g`. -/
theorem isWeakScaledDomainPair_iff_eq_iterate {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {t : ℝ} (ht : t ≠ 0) {k : ℕ} {u g : op.WeightedL2} :
    IsWeakScaledDomainPair op t k u g ↔ u = (t⁻¹) ^ k • (op.solutionOp^[k]) g := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
      rw [isWeakScaledDomainPair_succ, Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hwu, f, hweak, hfg⟩
        have hweak' : ∀ v, op.energyForm w v = ⟪t⁻¹ • f, op.valueWeightedL v⟫_ℝ := fun v ↦ by
          rw [real_inner_smul_left, ← hweak v, inv_mul_cancel_left₀ ht]
        have hw : w = op.solutionMap (t⁻¹ • f) :=
          op.isCoercive_energyForm.eq_formSolutionMap op.valueWeightedL hweak'
        rw [← hwu, hw, ← op.solutionOp_apply, map_smul, ih.mp hfg, map_smul, smul_smul,
          ← pow_succ']
      · intro hu
        let f : op.WeightedL2 := (t⁻¹) ^ k • (op.solutionOp^[k]) g
        let w : SturmLiouville.IntervalW120 0 L := op.solutionMap (t⁻¹ • f)
        refine ⟨w, ?_, f, fun v ↦ ?_, ih.mpr rfl⟩
        · dsimp only [w, f]
          rw [← op.solutionOp_apply, map_smul, map_smul, smul_smul, ← pow_succ', hu]
        · dsimp only [w]
          rw [op.apply_solutionMap, real_inner_smul_left, mul_inv_cancel_left₀ ht]

/-- Canonical `k`-th unnormalized iterated landscape function `ℓ̃_k` solving `T^k ℓ̃_k = 1`
(`1 ≤ k`), realized in `IntervalW120 0 L`. -/
def iteratedLandscape {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (k : ℕ) :
    SturmLiouville.IntervalW120 0 L :=
  op.solutionMap ((op.solutionOp^[k - 1]) op.constOneWeightedL2)

theorem iteratedLandscape_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) (k : ℕ) :
    iteratedLandscape op k =
      op.solutionMap ((op.solutionOp^[k - 1]) op.constOneWeightedL2) := by rfl

/-- Image of `iteratedLandscape op k` in `op.WeightedL2` for `1 ≤ k`. -/
theorem valueWeightedL_iteratedLandscape {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {k : ℕ} (hk : 1 ≤ k) :
    op.valueWeightedL (iteratedLandscape op k) = (op.solutionOp^[k]) op.constOneWeightedL2 := by
  rw [iteratedLandscape_def, ← op.solutionOp_apply, ← Function.iterate_succ_apply' op.solutionOp,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hk]

end SpectralAndLandscapeDefs

end Papers.arxiv_2306_16137

end

