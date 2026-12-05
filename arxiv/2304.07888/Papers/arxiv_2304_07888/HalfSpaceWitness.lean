module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2304_07888.ExteriorDensity
public import Papers.arxiv_2304_07888.OneDimReduction
public import Papers.arxiv_2304_07888.UnboundedMaximumPrinciple

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Half-Space Non-Vacuity Witness for Corollary 1.5 (`s = 1 / 2`)

This module constructs an explicit non-vacuity witness `(halfSpaceWitnessU, halfSpaceWitnessF)`
for Corollary 1.5 (`vertSlideDiff_neg_upperHalfSpace` and `monotonicity_upperHalfSpace`) in
arbitrary dimension `n ≥ 1` (`[NeZero n]`) with `s = 1 / 2` and `α = 1`, formalized under
standard Lean axioms:

* `halfSpaceWitnessU (x, t) = (2 / π) arctan(√((x_n)_+))` vanishes outside `upperHalfSpace n × ℝ`,
  is strictly positive and bounded by `1` on `upperHalfSpace n × ℝ`, is globally continuous on
  `ℝ^n × ℝ`, and is locally smooth (hence `IsLocalParabolicHolder 1`) on
  `upperHalfSpace n ×ˢ Set.univ`.
* `halfSpaceWitnessF (_t, u) = (1 / π) cos((π / 2) max 0 (min u 1))^2` is antitone in `u` for
  every fixed `t ∈ ℝ`.
* Exact PDE identity: `(∂_t - Δ)^{1 / 2} halfSpaceWitnessU (x, t) =
  halfSpaceWitnessF t (halfSpaceWitnessU (x, t))` for every `x ∈ upperHalfSpace n` and `t ∈ ℝ`.
* Combined non-vacuity theorem `corollary_1_5_nonvacuity` jointly realizing all hypotheses and
  both conclusions of Corollary 1.5.

## Main declarations

* `Papers.«arxiv-2304.07888».halfSpaceWitnessU`,
  `Papers.«arxiv-2304.07888».halfSpaceWitnessF`.
* `Papers.«arxiv-2304.07888».halfSpaceWitnessU_pos`,
  `Papers.«arxiv-2304.07888».halfSpaceWitnessU_eq_zero`,
  `Papers.«arxiv-2304.07888».halfSpaceWitnessU_lt_one`,
  `Papers.«arxiv-2304.07888».halfSpaceWitnessU_nonneg`,
  `Papers.«arxiv-2304.07888».bddAbove_halfSpaceWitnessU`,
  `Papers.«arxiv-2304.07888».continuous_halfSpaceWitnessU`,
  `Papers.«arxiv-2304.07888».isLocalParabolicHolder_halfSpaceWitnessU`,
  `Papers.«arxiv-2304.07888».antitone_halfSpaceWitnessF`.
* `Papers.«arxiv-2304.07888».masterOperator_halfSpaceWitnessU`.
* `Papers.«arxiv-2304.07888».corollary_1_5_nonvacuity`.

## Source correspondence

* Corollary 1.5 (`\label{Application}`, `\eqref{AP1}`–`\eqref{AP3}`): `main.tex:590-606`,
  `943-993`.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. Half-Space Witness Profile and Nonlinearity -/

/-- Explicit upper half-space witness `u(x, t) = (2 / π) arctan(√((x_n)_+))` on `ℝ^n × ℝ` for
`[NeZero n]`. -/
def halfSpaceWitnessU {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (Real.sqrt (max (lastCoord p.1) 0))

theorem halfSpaceWitnessU_def {n : ℕ} [NeZero n] :
    (halfSpaceWitnessU (n := n)) =
      fun p ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (max (lastCoord p.1) 0)) := by
  rfl

@[simp]
theorem halfSpaceWitnessU_apply {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    halfSpaceWitnessU p = (2 / Real.pi) * Real.arctan (Real.sqrt (max (lastCoord p.1) 0)) := by
  rfl

/-- Explicit antitone nonlinearity `f(t, u) = (1 / π) cos((π / 2) max 0 (min u 1))^2`. -/
def halfSpaceWitnessF (_t u : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.cos ((Real.pi / 2) * max 0 (min u 1))) ^ 2

theorem halfSpaceWitnessF_def :
    halfSpaceWitnessF =
      fun _t u ↦ (1 / Real.pi) * (Real.cos ((Real.pi / 2) * max 0 (min u 1))) ^ 2 := by
  rfl

@[simp]
theorem halfSpaceWitnessF_apply (t u : ℝ) :
    halfSpaceWitnessF t u =
      (1 / Real.pi) * (Real.cos ((Real.pi / 2) * max 0 (min u 1))) ^ 2 := by
  rfl

private def lastCoordCLM (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (lastIdx n)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

private theorem lastCoordCLM_apply (n : ℕ) [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    lastCoordCLM n p = lastCoord p.1 := by
  rw [lastCoord_apply]
  rfl

/-- Strict positivity `halfSpaceWitnessU (x, t) > 0` for `x ∈ upperHalfSpace n`. -/
theorem halfSpaceWitnessU_pos {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ upperHalfSpace n) (t : ℝ) :
    0 < halfSpaceWitnessU (x, t) := by
  rw [mem_upperHalfSpace] at hx
  rw [halfSpaceWitnessU_apply, max_eq_left hx.le]
  have hsqrt : 0 < Real.sqrt (lastCoord x) := Real.sqrt_pos.mpr hx
  have harc : 0 < Real.arctan (Real.sqrt (lastCoord x)) := by
    simpa [Real.arctan_zero] using (Real.arctan_lt_arctan_iff.mpr hsqrt)
  exact mul_pos (by positivity) harc

/-- Exterior vanishing `halfSpaceWitnessU (x, t) = 0` for `x ∉ upperHalfSpace n`. -/
theorem halfSpaceWitnessU_eq_zero {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ (upperHalfSpace n)ᶜ) (t : ℝ) :
    halfSpaceWitnessU (x, t) = 0 := by
  rw [mem_compl_iff, mem_upperHalfSpace, not_lt] at hx
  simp [halfSpaceWitnessU_apply, max_eq_right hx]

/-- Strict upper bound `halfSpaceWitnessU p < 1` everywhere on `ℝ^n × ℝ`. -/
theorem halfSpaceWitnessU_lt_one {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    halfSpaceWitnessU p < 1 := by
  rw [halfSpaceWitnessU_apply]
  have harc : Real.arctan (Real.sqrt (max (lastCoord p.1) 0)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  calc
    (2 / Real.pi) * Real.arctan (Real.sqrt (max (lastCoord p.1) 0))
      < (2 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left harc (by positivity)
    _ = 1 := by field_simp [Real.pi_ne_zero]

/-- Global nonnegativity `0 ≤ halfSpaceWitnessU p` everywhere on `ℝ^n × ℝ`. -/
theorem halfSpaceWitnessU_nonneg {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    0 ≤ halfSpaceWitnessU p := by
  rw [halfSpaceWitnessU_apply]
  have hnn : 0 ≤ Real.sqrt (max (lastCoord p.1) 0) := Real.sqrt_nonneg _
  have harc : 0 ≤ Real.arctan (Real.sqrt (max (lastCoord p.1) 0)) := by
    calc (0 : ℝ) = Real.arctan 0 := Real.arctan_zero.symm
      _ ≤ Real.arctan (Real.sqrt (max (lastCoord p.1) 0)) := Real.arctan_mono hnn
  exact mul_nonneg (by positivity) harc

/-- Boundedness above of `halfSpaceWitnessU` on `upperHalfSpace n ×ˢ Set.univ`. -/
theorem bddAbove_halfSpaceWitnessU {n : ℕ} [NeZero n] :
    BddAbove ((halfSpaceWitnessU (n := n)) '' (upperHalfSpace n ×ˢ Set.univ)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact (halfSpaceWitnessU_lt_one p).le

/-- Global space-time continuity of `halfSpaceWitnessU` on `ℝ^n × ℝ`. -/
theorem continuous_halfSpaceWitnessU {n : ℕ} [NeZero n] :
    Continuous (halfSpaceWitnessU (n := n)) := by
  rw [halfSpaceWitnessU_def]
  have hlast : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ lastCoord p.1) :=
    (continuous_lastCoord n).comp continuous_fst
  exact continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (hlast.max continuous_const)))

/-- Local parabolic Hölder regularity `IsLocalParabolicHolder 1` of `halfSpaceWitnessU` on
`upperHalfSpace n ×ˢ Set.univ`. -/
theorem isLocalParabolicHolder_halfSpaceWitnessU {n : ℕ} [NeZero n] :
    ParabolicHolder.IsLocalParabolicHolder 1 (upperHalfSpace n ×ˢ Set.univ)
      (halfSpaceWitnessU (n := n)) := by
  refine ParabolicHolder.IsLocalParabolicHolder.of_contDiff_isOpen zero_lt_one
    ((isOpen_upperHalfSpace n).prod isOpen_univ) ?_
  have hrpow : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (lastCoordCLM n p) ^ (1 / 2 : ℝ))
      (upperHalfSpace n ×ˢ Set.univ) :=
    (lastCoordCLM n).contDiff.contDiffOn.rpow_const_of_ne fun p hp ↦ by
      rw [lastCoordCLM_apply]
      exact ((mem_upperHalfSpace p.1).mp hp.1).ne'
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (2 / Real.pi) • Real.arctan ((lastCoordCLM n p) ^ (1 / 2 : ℝ)))
      (upperHalfSpace n ×ˢ Set.univ) :=
    (Real.contDiff_arctan.comp_contDiffOn hrpow).const_smul (2 / Real.pi)
  refine hcd.congr fun p hp ↦ ?_
  have hx : 0 < lastCoord p.1 := (mem_upperHalfSpace p.1).mp hp.1
  simp only [halfSpaceWitnessU_apply, lastCoordCLM_apply, Real.sqrt_eq_rpow,
    max_eq_left hx.le, smul_eq_mul]

/-- Antitonicity of `halfSpaceWitnessF t` for every fixed `t ∈ ℝ`. -/
theorem antitone_halfSpaceWitnessF (t : ℝ) : Antitone (halfSpaceWitnessF t) := by
  have hφ_anti : AntitoneOn (fun v : ℝ ↦ (Real.cos ((Real.pi / 2) * v)) ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop) (by fun_prop) ?_
    intro v hv
    rw [interior_Icc] at hv
    have hlin : HasDerivAt (fun y : ℝ ↦ (Real.pi / 2) * y) (Real.pi / 2) v := by
      simpa using (hasDerivAt_id v).const_mul (Real.pi / 2)
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos ((Real.pi / 2) * y))
        (-Real.sin ((Real.pi / 2) * v) * (Real.pi / 2)) v :=
      (Real.hasDerivAt_cos ((Real.pi / 2) * v)).comp v hlin
    have hsq : HasDerivAt (fun y : ℝ ↦ (Real.cos ((Real.pi / 2) * y)) ^ 2)
        (2 * Real.cos ((Real.pi / 2) * v) ^ 1 *
          (-Real.sin ((Real.pi / 2) * v) * (Real.pi / 2))) v :=
      hcos.pow 2
    rw [hsq.deriv, pow_one]
    have hsin_nn : 0 ≤ Real.sin ((Real.pi / 2) * v) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hv.1, Real.pi_pos])
        (by nlinarith [hv.2, Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos ((Real.pi / 2) * v) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [hv.1, Real.pi_pos], by nlinarith [hv.2, Real.pi_pos]⟩
    have hprod : 0 ≤ Real.cos ((Real.pi / 2) * v) * Real.sin ((Real.pi / 2) * v) :=
      mul_nonneg hcos_nn hsin_nn
    nlinarith [Real.pi_pos, hprod]
  intro u v huv
  simp only [halfSpaceWitnessF_apply]
  have hclamp_le : max 0 (min u 1) ≤ max 0 (min v 1) :=
    max_le_max le_rfl (min_le_min huv le_rfl)
  have hu_mem : max 0 (min u 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hv_mem : max 0 (min v 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  exact mul_le_mul_of_nonneg_left (hφ_anti hu_mem hv_mem hclamp_le) (by positivity)

/-! ### 2. Exact PDE Evaluation `(∂_t - Δ)^{1/2} u = f(t, u)` on `ℝ^n_+ × ℝ` -/

private theorem fractionalKernelConst_one_one :
    MeasureTheory.fractionalKernelConst 1 1 = 1 / Real.pi := by
  rw [MeasureTheory.fractionalKernelConst_def]
  norm_num
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← mul_inv,
    Real.mul_self_sqrt Real.pi_pos.le]

private theorem abs_arctan_sqrt_second_diff_le (x₀ z : ℝ) :
    |Real.arctan (Real.sqrt (max (x₀ + z) 0)) + Real.arctan (Real.sqrt (max (x₀ - z) 0)) -
      2 * Real.arctan (Real.sqrt x₀)| ≤ 2 * Real.pi := by
  have h1 := abs_le.mp (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan (Real.sqrt (max (x₀ + z) 0))).le,
      (Real.arctan_lt_pi_div_two (Real.sqrt (max (x₀ + z) 0))).le⟩)
  have h2 := abs_le.mp (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan (Real.sqrt (max (x₀ - z) 0))).le,
      (Real.arctan_lt_pi_div_two (Real.sqrt (max (x₀ - z) 0))).le⟩)
  have h0 := abs_le.mp (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan (Real.sqrt x₀)).le,
      (Real.arctan_lt_pi_div_two (Real.sqrt x₀)).le⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem hasDerivAt_arctan_sqrt_add {x₀ t : ℝ} (ht : 0 < x₀ + t) :
    HasDerivAt (fun y : ℝ ↦ Real.arctan (Real.sqrt (x₀ + y)))
      (1 / (2 * Real.sqrt (x₀ + t) * (1 + (x₀ + t)))) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ x₀ + y) 1 t := by
    simpa using (hasDerivAt_id t).const_add x₀
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (x₀ + y)) (1 / (2 * Real.sqrt (x₀ + t))) t := by
    simpa using (hlin.sqrt ht.ne')
  have harc := (Real.hasDerivAt_arctan (Real.sqrt (x₀ + t))).comp t hsqrt
  refine harc.congr_deriv ?_
  have hp_pos : 0 < Real.sqrt (x₀ + t) := Real.sqrt_pos.mpr ht
  rw [Real.sq_sqrt ht.le]
  field_simp [hp_pos.ne']

private theorem hasDerivAt_arctan_sqrt_sub {x₀ t : ℝ} (ht : 0 < x₀ - t) :
    HasDerivAt (fun y : ℝ ↦ Real.arctan (Real.sqrt (x₀ - y)))
      (-(1 / (2 * Real.sqrt (x₀ - t) * (1 + (x₀ - t))))) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ x₀ - y) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub x₀
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (x₀ - y))
      (-(1 / (2 * Real.sqrt (x₀ - t)))) t := by
    have hs := hlin.sqrt ht.ne'
    refine hs.congr_deriv ?_
    ring
  have harc := (Real.hasDerivAt_arctan (Real.sqrt (x₀ - t))).comp t hsqrt
  refine harc.congr_deriv ?_
  have hq_pos : 0 < Real.sqrt (x₀ - t) := Real.sqrt_pos.mpr ht
  rw [Real.sq_sqrt ht.le]
  field_simp [hq_pos.ne']

private theorem hasDerivAt_halfSpace_second_diff {x₀ t : ℝ} (hx₀ : 0 < x₀)
    (ht : t ∈ Set.Icc 0 (x₀ / 2)) :
    HasDerivAt
      (fun y : ℝ ↦
        Real.arctan (Real.sqrt (max (x₀ + y) 0)) +
          Real.arctan (Real.sqrt (max (x₀ - y) 0)) - 2 * Real.arctan (Real.sqrt x₀))
      (1 / (2 * Real.sqrt (x₀ + t) * (1 + (x₀ + t))) -
        1 / (2 * Real.sqrt (x₀ - t) * (1 + (x₀ - t)))) t := by
  have hp_pos : 0 < x₀ + t := by linarith [ht.1]
  have hq_pos : 0 < x₀ - t := by linarith [ht.2]
  have hsum : HasDerivAt
      (fun y : ℝ ↦
        Real.arctan (Real.sqrt (x₀ + y)) + Real.arctan (Real.sqrt (x₀ - y)) -
          2 * Real.arctan (Real.sqrt x₀))
      (1 / (2 * Real.sqrt (x₀ + t) * (1 + (x₀ + t))) -
        1 / (2 * Real.sqrt (x₀ - t) * (1 + (x₀ - t)))) t := by
    simpa [sub_eq_add_neg] using
      ((hasDerivAt_arctan_sqrt_add hp_pos).add (hasDerivAt_arctan_sqrt_sub hq_pos)).sub_const
        (2 * Real.arctan (Real.sqrt x₀))
  refine hsum.congr_of_eventuallyEq ?_
  have hev1 : ∀ᶠ y in 𝓝 t, 0 < x₀ + y :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp_pos)
  have hev2 : ∀ᶠ y in 𝓝 t, 0 < x₀ - y :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq_pos)
  filter_upwards [hev1, hev2] with y hy1 hy2
  simp [max_eq_left hy1.le, max_eq_left hy2.le]

private theorem integrableOn_halfSpace_second_diff_Ioi {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IntegrableOn
      (fun z : ℝ ↦
        (Real.arctan (Real.sqrt (max (x₀ + z) 0)) +
          Real.arctan (Real.sqrt (max (x₀ - z) 0)) - 2 * Real.arctan (Real.sqrt x₀)) / z ^ 2)
      (Set.Ioi 0) volume := by
  let u : ℝ → ℝ := fun z ↦
    Real.arctan (Real.sqrt (max (x₀ + z) 0)) + Real.arctan (Real.sqrt (max (x₀ - z) 0)) -
      2 * Real.arctan (Real.sqrt x₀)
  let u' : ℝ → ℝ := fun z ↦
    1 / (2 * Real.sqrt (x₀ + z) * (1 + (x₀ + z))) -
      1 / (2 * Real.sqrt (x₀ - z) * (1 + (x₀ - z)))
  let h : ℝ → ℝ := fun z ↦ u z / z ^ 2
  have hu_cont : Continuous u := by
    change Continuous (fun z : ℝ ↦
      Real.arctan (Real.sqrt (max (x₀ + z) 0)) + Real.arctan (Real.sqrt (max (x₀ - z) 0)) -
        2 * Real.arctan (Real.sqrt x₀))
    fun_prop
  set r₀ : ℝ := Real.sqrt (x₀ / 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  set K : ℝ := (1 + 6 * x₀) / r₀ ^ 3
  have hK_nn : 0 ≤ K := by positivity
  have hu_near : ∀ z ∈ Set.Ioc 0 (x₀ / 2), |u z| ≤ K * z ^ 2 := fun z hz ↦ by
    have hbd : ∀ t ∈ Set.Icc 0 z, ‖u' t‖ ≤ K * z := fun t ht ↦ by
      have ht_mem : t ∈ Set.Icc 0 (x₀ / 2) := ⟨ht.1, ht.2.trans hz.2⟩
      have hp_pos : 0 < x₀ + t := by linarith [ht.1]
      have hq_pos : 0 < x₀ - t := by linarith [ht_mem.2]
      set p : ℝ := Real.sqrt (x₀ + t)
      set q : ℝ := Real.sqrt (x₀ - t)
      have hp_sq : p ^ 2 = x₀ + t := Real.sq_sqrt hp_pos.le
      have hq_sq : q ^ 2 = x₀ - t := Real.sq_sqrt hq_pos.le
      have hp_ge : r₀ ≤ p := Real.sqrt_le_sqrt (by linarith [ht.1])
      have hq_ge : r₀ ≤ q := Real.sqrt_le_sqrt (by linarith [ht_mem.2])
      have hpq_ge : r₀ ≤ p + q := by linarith
      have hqp_le : q ≤ p := Real.sqrt_le_sqrt (by linarith [ht.1])
      have hden_ge : r₀ ^ 3 ≤ (p + q) * p * q * (1 + p ^ 2) * (1 + q ^ 2) := by
        have h1p : 1 ≤ 1 + p ^ 2 := by linarith [sq_nonneg p]
        have h1q : 1 ≤ 1 + q ^ 2 := by linarith [sq_nonneg q]
        have h3 : r₀ ^ 3 ≤ (p + q) * p * q := by
          have := mul_le_mul (mul_le_mul hpq_ge hp_ge hr₀_pos.le (by positivity))
            hq_ge hr₀_pos.le (by positivity)
          nlinarith
        have hprod1 : 1 ≤ (1 + p ^ 2) * (1 + q ^ 2) := by nlinarith
        calc
          r₀ ^ 3 = r₀ ^ 3 * 1 := (mul_one _).symm
          _ ≤ ((p + q) * p * q) * ((1 + p ^ 2) * (1 + q ^ 2)) :=
              mul_le_mul h3 hprod1 zero_le_one (by positivity)
          _ = (p + q) * p * q * (1 + p ^ 2) * (1 + q ^ 2) := by ring
      have hden_pos : 0 < (p + q) * p * q * (1 + p ^ 2) * (1 + q ^ 2) :=
        lt_of_lt_of_le (by positivity) hden_ge
      have hp_ne : p ≠ 0 := (lt_of_lt_of_le hr₀_pos hp_ge).ne'
      have hq_ne : q ≠ 0 := (lt_of_lt_of_le hr₀_pos hq_ge).ne'
      have hp1_ne : 1 + p ^ 2 ≠ 0 := by positivity
      have hq1_ne : 1 + q ^ 2 ≠ 0 := by positivity
      have hpq_ne : p + q ≠ 0 := (lt_of_lt_of_le hr₀_pos hpq_ge).ne'
      have heq : u' t = -(t * (1 + q ^ 2 + p * q + p ^ 2)) /
          ((p + q) * p * q * (1 + p ^ 2) * (1 + q ^ 2)) := by
        have hu'_rew : u' t = 1 / (2 * p * (1 + p ^ 2)) - 1 / (2 * q * (1 + q ^ 2)) := by
          simp only [u', p, q, hp_sq, hq_sq]
        have hnum_id : (q * (1 + q ^ 2) - p * (1 + p ^ 2)) * (p + q) =
            -(2 * t * (1 + q ^ 2 + p * q + p ^ 2)) := by
          calc
            (q * (1 + q ^ 2) - p * (1 + p ^ 2)) * (p + q)
              = (q ^ 2 - p ^ 2) * (1 + q ^ 2 + p * q + p ^ 2) := by ring
            _ = -(2 * t * (1 + q ^ 2 + p * q + p ^ 2)) := by rw [hq_sq, hp_sq]; ring
        rw [hu'_rew]
        field_simp [hp_ne, hq_ne, hp1_ne, hq1_ne, hpq_ne]
        linear_combination hnum_id
      have hnum_le : |-(t * (1 + q ^ 2 + p * q + p ^ 2))| ≤ (1 + 6 * x₀) * z := by
        have hpoly_nn : 0 ≤ 1 + q ^ 2 + p * q + p ^ 2 := by positivity
        have hpoly_le : 1 + q ^ 2 + p * q + p ^ 2 ≤ 1 + 6 * x₀ := by
          have hq2 : q ^ 2 ≤ p ^ 2 := by nlinarith [hq_ge, hqp_le]
          have hpq2 : p * q ≤ p ^ 2 := by nlinarith [hp_ge, hqp_le]
          nlinarith [hp_sq, ht_mem.2]
        rw [abs_neg, abs_of_nonneg (mul_nonneg ht.1 hpoly_nn)]
        calc
          t * (1 + q ^ 2 + p * q + p ^ 2) ≤ z * (1 + 6 * x₀) :=
            mul_le_mul ht.2 hpoly_le hpoly_nn hz.1.le
          _ = (1 + 6 * x₀) * z := mul_comm _ _
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hden_pos]
      calc
        |-(t * (1 + q ^ 2 + p * q + p ^ 2))| / ((p + q) * p * q * (1 + p ^ 2) * (1 + q ^ 2))
          ≤ ((1 + 6 * x₀) * z) / r₀ ^ 3 :=
            div_le_div₀ (mul_nonneg (by positivity) hz.1.le) hnum_le (by positivity) hden_ge
        _ = K * z := by simp only [K]; ring
    have hmvt := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Set.Icc 0 z) ↦
        (hasDerivAt_halfSpace_second_diff hx₀ ⟨ht.1, ht.2.trans hz.2⟩).hasDerivWithinAt)
      hbd (left_mem_Icc.mpr hz.1.le) (right_mem_Icc.mpr hz.1.le)
    have hu0 : u 0 = 0 := by
      simp only [u, add_zero, sub_zero, max_eq_left hx₀.le]
      ring
    simp only [Real.norm_eq_abs] at hmvt
    change |u z - u 0| ≤ K * z * |z - 0| at hmvt
    rw [hu0, sub_zero, sub_zero, abs_of_nonneg hz.1.le] at hmvt
    nlinarith [hz.1]
  have hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi 0)) :=
    (hu_cont.measurable.div (continuous_id.pow 2).measurable).aestronglyMeasurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ x₀ / 2)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := K) (by simp)).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hz.1),
      div_le_iff₀ (sq_pos_of_pos hz.1)]
    exact hu_near z hz
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by positivity : 0 < x₀ / 2)).const_mul (2 * Real.pi)).mono'
      (hmeas.mono_set (Ioi_subset_Ioi (by positivity)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    have hz_pos : 0 < z := (by positivity : (0 : ℝ) < x₀ / 2).trans (mem_Ioi.mp hz)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hz_pos),
      Real.rpow_neg hz_pos.le, ← div_eq_mul_inv]
    norm_num
    exact div_le_div_of_nonneg_right (abs_arctan_sqrt_second_diff_le x₀ z)
      (sq_pos_of_pos hz_pos).le

private theorem hasDerivAt_F1 {x₀ z : ℝ} (hx₀ : 0 < x₀) (hz : 0 < z) :
    let a := Real.sqrt x₀
    HasDerivAt
      (fun y : ℝ ↦
        (1 / (1 + a ^ 2)) *
          ((1 / (2 * a)) * (Real.log (Real.sqrt (x₀ + y) - a) -
            Real.log (Real.sqrt (x₀ + y) + a)) - Real.arctan (Real.sqrt (x₀ + y))))
      (1 / (2 * z * Real.sqrt (x₀ + z) * (1 + (x₀ + z)))) z := by
  intro a
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hx₀
  have ha_sq : a ^ 2 = x₀ := Real.sq_sqrt hx₀.le
  have hy_pos : 0 < x₀ + z := by linarith
  have hp_pos : 0 < Real.sqrt (x₀ + z) := Real.sqrt_pos.mpr hy_pos
  have hp_sq : Real.sqrt (x₀ + z) ^ 2 = x₀ + z := Real.sq_sqrt hy_pos.le
  have hp_gt_a : a < Real.sqrt (x₀ + z) := Real.sqrt_lt_sqrt hx₀.le (by linarith)
  have hlin : HasDerivAt (fun y : ℝ ↦ x₀ + y) 1 z := by
    simpa using (hasDerivAt_id z).const_add x₀
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (x₀ + y))
      (1 / (2 * Real.sqrt (x₀ + z))) z := by
    simpa using hlin.sqrt hy_pos.ne'
  have hl1 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.sqrt (x₀ + y) - a))
      ((1 / (2 * Real.sqrt (x₀ + z))) / (Real.sqrt (x₀ + z) - a)) z :=
    (hsqrt.sub_const a).log (sub_pos.mpr hp_gt_a).ne'
  have hl2 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.sqrt (x₀ + y) + a))
      ((1 / (2 * Real.sqrt (x₀ + z))) / (Real.sqrt (x₀ + z) + a)) z :=
    (hsqrt.add_const a).log (by positivity)
  have harc : HasDerivAt (fun y : ℝ ↦ Real.arctan (Real.sqrt (x₀ + y)))
      (1 / (2 * Real.sqrt (x₀ + z) * (1 + (x₀ + z)))) z :=
    hasDerivAt_arctan_sqrt_add hy_pos
  refine (((((hl1.sub hl2).const_mul (1 / (2 * a))).sub harc).const_mul
    (1 / (1 + a ^ 2)))).congr_deriv ?_
  set p : ℝ := Real.sqrt (x₀ + z)
  have hdiff_sq : (p - a) * (p + a) = z := by
    calc (p - a) * (p + a) = p ^ 2 - a ^ 2 := by ring
      _ = z := by rw [hp_sq, ha_sq]; ring
  have hpa1 : p - a ≠ 0 := (sub_pos.mpr hp_gt_a).ne'
  have hpa2 : p + a ≠ 0 := by positivity
  have h1a : 1 + a ^ 2 ≠ 0 := by positivity
  have h1y : 1 + (x₀ + z) ≠ 0 := by positivity
  field_simp [ha_pos.ne', hp_pos.ne', hz.ne', hpa1, hpa2, h1a, h1y]
  calc
    z * ((p + a - (p - a)) * (1 + (x₀ + z)) - a * 2 * (p - a) * (p + a))
      = z * (2 * a * (1 + (x₀ + z)) - 2 * a * ((p - a) * (p + a))) := by ring
    _ = z * (2 * a * (1 + (x₀ + z)) - 2 * a * z) := by rw [hdiff_sq]
    _ = a * (1 + a ^ 2) * 2 * ((p - a) * (p + a)) := by rw [ha_sq, hdiff_sq]; ring
    _ = a * (1 + a ^ 2) * 2 * (p - a) * (p + a) := by ring

private theorem hasDerivAt_F2 {x₀ z : ℝ} (hx₀ : 0 < x₀) (hz₀ : 0 < z) (hzx : z < x₀) :
    let a := Real.sqrt x₀
    HasDerivAt
      (fun y : ℝ ↦
        -(1 / (1 + a ^ 2)) *
          ((1 / (2 * a)) * (Real.log (a + Real.sqrt (x₀ - y)) -
            Real.log (a - Real.sqrt (x₀ - y))) + Real.arctan (Real.sqrt (x₀ - y))))
      (1 / (2 * z * Real.sqrt (x₀ - z) * (1 + (x₀ - z)))) z := by
  intro a
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hx₀
  have ha_sq : a ^ 2 = x₀ := Real.sq_sqrt hx₀.le
  have hy_pos : 0 < x₀ - z := sub_pos.mpr hzx
  have hq_pos : 0 < Real.sqrt (x₀ - z) := Real.sqrt_pos.mpr hy_pos
  have hq_sq : Real.sqrt (x₀ - z) ^ 2 = x₀ - z := Real.sq_sqrt hy_pos.le
  have hq_lt_a : Real.sqrt (x₀ - z) < a := Real.sqrt_lt_sqrt hy_pos.le (by linarith)
  have hlin : HasDerivAt (fun y : ℝ ↦ x₀ - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub x₀
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (x₀ - y))
      (-(1 / (2 * Real.sqrt (x₀ - z)))) z :=
    (hlin.sqrt hy_pos.ne').congr_deriv (by ring)
  have hl1 : HasDerivAt (fun y : ℝ ↦ Real.log (a + Real.sqrt (x₀ - y)))
      ((-(1 / (2 * Real.sqrt (x₀ - z)))) / (a + Real.sqrt (x₀ - z))) z :=
    (hsqrt.const_add a).log (by positivity)
  have hl2 : HasDerivAt (fun y : ℝ ↦ Real.log (a - Real.sqrt (x₀ - y)))
      ((-(-(1 / (2 * Real.sqrt (x₀ - z))))) / (a - Real.sqrt (x₀ - z))) z :=
    (hsqrt.const_sub a).log (sub_pos.mpr hq_lt_a).ne'
  have harc : HasDerivAt (fun y : ℝ ↦ Real.arctan (Real.sqrt (x₀ - y)))
      (-(1 / (2 * Real.sqrt (x₀ - z) * (1 + (x₀ - z))))) z :=
    hasDerivAt_arctan_sqrt_sub hy_pos
  refine (((((hl1.sub hl2).const_mul (1 / (2 * a))).add harc).const_mul
    (-(1 / (1 + a ^ 2))))).congr_deriv ?_
  set q : ℝ := Real.sqrt (x₀ - z)
  have hdiff_sq : (a + q) * (a - q) = z := by
    calc (a + q) * (a - q) = a ^ 2 - q ^ 2 := by ring
      _ = z := by rw [ha_sq, hq_sq]; ring
  have hqa1 : a + q ≠ 0 := by positivity
  have hqa2 : a - q ≠ 0 := (sub_pos.mpr hq_lt_a).ne'
  have h1a : 1 + a ^ 2 ≠ 0 := by positivity
  have h1y : 1 + (x₀ - z) ≠ 0 := by positivity
  field_simp [ha_pos.ne', hq_pos.ne', hz₀.ne', hqa1, hqa2, h1a, h1y]
  calc
    -(z * ((-(a - q) - (a + q)) * (1 + (x₀ - z)) + -(a * 2 * (a + q) * (a - q))))
      = z * (2 * a * (1 + (x₀ - z)) + 2 * a * ((a + q) * (a - q))) := by ring
    _ = z * (2 * a * (1 + (x₀ - z)) + 2 * a * z) := by rw [hdiff_sq]
    _ = a * (1 + a ^ 2) * 2 * ((a + q) * (a - q)) := by rw [ha_sq, hdiff_sq]; ring
    _ = a * (1 + a ^ 2) * 2 * (a + q) * (a - q) := by ring

private theorem integral_Ioi_halfSpace_second_diff {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∫ z in Set.Ioi (0 : ℝ),
      (Real.arctan (Real.sqrt (max (x₀ + z) 0)) +
        Real.arctan (Real.sqrt (max (x₀ - z) 0)) - 2 * Real.arctan (Real.sqrt x₀)) / z ^ 2 =
      -Real.pi / (2 * (1 + x₀)) := by
  set a : ℝ := Real.sqrt x₀
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hx₀
  have ha_sq : a ^ 2 = x₀ := Real.sq_sqrt hx₀.le
  let u₁ : ℝ → ℝ := fun z ↦ Real.arctan (Real.sqrt (x₀ + z)) - Real.arctan a
  let u₁' : ℝ → ℝ := fun z ↦ 1 / (2 * Real.sqrt (x₀ + z) * (1 + (x₀ + z)))
  let u₂ : ℝ → ℝ := fun z ↦ Real.arctan (Real.sqrt (max (x₀ - z) 0)) - Real.arctan a
  let u₂_in : ℝ → ℝ := fun z ↦ Real.arctan (Real.sqrt (x₀ - z)) - Real.arctan a
  let u₂_in' : ℝ → ℝ := fun z ↦ -(1 / (2 * Real.sqrt (x₀ - z) * (1 + (x₀ - z))))
  let u : ℝ → ℝ := fun z ↦
    Real.arctan (Real.sqrt (max (x₀ + z) 0)) +
      Real.arctan (Real.sqrt (max (x₀ - z) 0)) - 2 * Real.arctan a
  let F₁ : ℝ → ℝ := fun z ↦
    (1 / (1 + a ^ 2)) *
      ((1 / (2 * a)) * (Real.log (Real.sqrt (x₀ + z) - a) -
        Real.log (Real.sqrt (x₀ + z) + a)) - Real.arctan (Real.sqrt (x₀ + z)))
  let F₂ : ℝ → ℝ := fun z ↦
    -(1 / (1 + a ^ 2)) *
      ((1 / (2 * a)) * (Real.log (a + Real.sqrt (x₀ - z)) -
        Real.log (a - Real.sqrt (x₀ - z))) + Real.arctan (Real.sqrt (x₀ - z)))
  have hibp₁ : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      ∫ z in ε..R, u₁ z / z ^ 2 = u₁ ε / ε - u₁ R / R + F₁ R - F₁ ε := fun {ε R} hε hεR ↦ by
    have hv_deriv : ∀ z ∈ Set.Ioo (min ε R) (max ε R),
        HasDerivAt (fun y : ℝ ↦ -y⁻¹) (z ^ 2)⁻¹ z := fun z hz ↦ by
      have hz_pos : 0 < z := lt_of_lt_of_le (lt_min hε (hε.trans_le hεR)) hz.1.le
      exact (hasDerivAt_inv hz_pos.ne').neg.congr_deriv (by ring)
    have hcont_u₁ : ContinuousOn u₁ (Set.uIcc ε R) := by
      change ContinuousOn (fun z ↦ Real.arctan (Real.sqrt (x₀ + z)) - Real.arctan a) _
      fun_prop
    have hcont_v : ContinuousOn (fun y : ℝ ↦ -y⁻¹) (Set.uIcc ε R) := by
      refine ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id fun z hz ↦ ?_)
      rw [Set.uIcc_of_le hεR] at hz
      exact (lt_of_lt_of_le hε hz.1).ne'
    have hu₁_deriv : ∀ z ∈ Set.Ioo (min ε R) (max ε R), HasDerivAt u₁ (u₁' z) z :=
      fun z hz ↦ by
        have hz_pos : 0 < z := lt_of_lt_of_le (lt_min hε (hε.trans_le hεR)) hz.1.le
        exact (hasDerivAt_arctan_sqrt_add (by linarith)).sub_const (Real.arctan a)
    have hu₁'_int : IntervalIntegrable u₁' volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεR]
      change ContinuousOn (fun z ↦ 1 / (2 * Real.sqrt (x₀ + z) * (1 + (x₀ + z)))) _
      refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
      have hz_pos : 0 < z := lt_of_lt_of_le hε hz.1
      have hsq : 0 < Real.sqrt (x₀ + z) := Real.sqrt_pos.mpr (by linarith)
      positivity
    have hv'_int : IntervalIntegrable (fun z : ℝ ↦ (z ^ 2)⁻¹) volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεR]
      exact ContinuousOn.inv₀ (by fun_prop) fun z hz ↦
        (sq_pos_of_pos (lt_of_lt_of_le hε hz.1)).ne'
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hcont_u₁ hcont_v hu₁_deriv hv_deriv hu₁'_int hv'_int
    have hleft : ∫ z in ε..R, u₁ z / z ^ 2 = ∫ z in ε..R, u₁ z * (z ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv]
    have hpos_F₁ : ∫ z in ε..R, u₁' z * (-z⁻¹) =
        ∫ z in ε..R, -(1 / (2 * z * Real.sqrt (x₀ + z) * (1 + (x₀ + z)))) := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      simp only [u₁', div_eq_mul_inv, mul_inv]
      ring
    have hF₁'_int : IntervalIntegrable
        (fun z ↦ 1 / (2 * z * Real.sqrt (x₀ + z) * (1 + (x₀ + z)))) volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεR]
      refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
      have hz_pos : 0 < z := lt_of_lt_of_le hε hz.1
      have hsq : 0 < Real.sqrt (x₀ + z) := Real.sqrt_pos.mpr (by linarith)
      positivity
    have hftc : ∫ z in ε..R, 1 / (2 * z * Real.sqrt (x₀ + z) * (1 + (x₀ + z))) =
        F₁ R - F₁ ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ ?_) hF₁'_int
      rw [Set.uIcc_of_le hεR] at hz
      exact hasDerivAt_F1 hx₀ (lt_of_lt_of_le hε hz.1)
    have hneg_ftc : ∫ z in ε..R, u₁' z * (-z⁻¹) = -(F₁ R - F₁ ε) := by
      rw [hpos_F₁, intervalIntegral.integral_neg, hftc]
    rw [hleft, hparts, hneg_ftc]
    ring
  have hibp₂_sub : ∀ {ε b : ℝ}, 0 < ε → ε ≤ b → b < x₀ →
      ∫ z in ε..b, u₂_in z / z ^ 2 = u₂_in ε / ε - u₂_in b / b + F₂ ε - F₂ b :=
    fun {ε b} hε hεb hbx ↦ by
      have hv_deriv : ∀ z ∈ Set.Ioo (min ε b) (max ε b),
          HasDerivAt (fun y : ℝ ↦ -y⁻¹) (z ^ 2)⁻¹ z := fun z hz ↦ by
        have hz_pos : 0 < z := lt_of_lt_of_le (lt_min hε (hε.trans_le hεb)) hz.1.le
        exact (hasDerivAt_inv hz_pos.ne').neg.congr_deriv (by ring)
      have hcont_u₂ : ContinuousOn u₂_in (Set.uIcc ε b) := by
        change ContinuousOn (fun z ↦ Real.arctan (Real.sqrt (x₀ - z)) - Real.arctan a) _
        fun_prop
      have hcont_v : ContinuousOn (fun y : ℝ ↦ -y⁻¹) (Set.uIcc ε b) := by
        refine ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id fun z hz ↦ ?_)
        rw [Set.uIcc_of_le hεb] at hz
        exact (lt_of_lt_of_le hε hz.1).ne'
      have hu₂_deriv : ∀ z ∈ Set.Ioo (min ε b) (max ε b), HasDerivAt u₂_in (u₂_in' z) z :=
        fun z hz ↦ by
          have hz_lt : z < x₀ := hz.2.trans_le (max_le (hεb.trans_lt hbx).le hbx.le)
          exact (hasDerivAt_arctan_sqrt_sub (sub_pos.mpr hz_lt)).sub_const (Real.arctan a)
      have hu₂'_int : IntervalIntegrable u₂_in' volume ε b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεb]
        change ContinuousOn (fun z ↦ -(1 / (2 * Real.sqrt (x₀ - z) * (1 + (x₀ - z))))) _
        refine ContinuousOn.neg (continuousOn_const.div (by fun_prop) fun z hz ↦ ?_)
        have hsq : 0 < Real.sqrt (x₀ - z) :=
          Real.sqrt_pos.mpr (sub_pos.mpr (hz.2.trans_lt hbx))
        have h1 : 0 < 1 + (x₀ - z) := by linarith [hz.2]
        positivity
      have hv'_int : IntervalIntegrable (fun z : ℝ ↦ (z ^ 2)⁻¹) volume ε b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεb]
        exact ContinuousOn.inv₀ (by fun_prop) fun z hz ↦
          (sq_pos_of_pos (lt_of_lt_of_le hε hz.1)).ne'
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hcont_u₂ hcont_v hu₂_deriv hv_deriv hu₂'_int hv'_int
      have hleft : ∫ z in ε..b, u₂_in z / z ^ 2 = ∫ z in ε..b, u₂_in z * (z ^ 2)⁻¹ := by
        simp_rw [div_eq_mul_inv]
      have hpos_F₂ : ∫ z in ε..b, u₂_in' z * (-z⁻¹) =
          ∫ z in ε..b, 1 / (2 * z * Real.sqrt (x₀ - z) * (1 + (x₀ - z))) := by
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        simp only [u₂_in', div_eq_mul_inv, mul_inv]
        ring
      have hF₂'_int : IntervalIntegrable
          (fun z ↦ 1 / (2 * z * Real.sqrt (x₀ - z) * (1 + (x₀ - z)))) volume ε b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεb]
        refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
        have hz_pos : 0 < z := lt_of_lt_of_le hε hz.1
        have hsq : 0 < Real.sqrt (x₀ - z) :=
          Real.sqrt_pos.mpr (sub_pos.mpr (hz.2.trans_lt hbx))
        have h1 : 0 < 1 + (x₀ - z) := by linarith [hz.2]
        positivity
      have hftc : ∫ z in ε..b, 1 / (2 * z * Real.sqrt (x₀ - z) * (1 + (x₀ - z))) =
          F₂ b - F₂ ε := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ ?_) hF₂'_int
        rw [Set.uIcc_of_le hεb] at hz
        exact hasDerivAt_F2 hx₀ (lt_of_lt_of_le hε hz.1) (hz.2.trans_lt hbx)
      rw [hleft, hparts, hpos_F₂, hftc]
      ring
  have hibp₂_Ioc : ∀ {ε : ℝ}, 0 < ε → ε < x₀ →
      ∫ z in ε..x₀, u₂ z / z ^ 2 = u₂ ε / ε + Real.arctan a / x₀ + F₂ ε :=
    fun {ε} hε hεx ↦ by
      have hint_u₂ : IntegrableOn (fun z ↦ u₂ z / z ^ 2) (Set.uIcc ε x₀) volume := by
        rw [Set.uIcc_of_le hεx.le]
        refine ContinuousOn.integrableOn_Icc ?_
        change ContinuousOn
          (fun z ↦ (Real.arctan (Real.sqrt (max (x₀ - z) 0)) - Real.arctan a) / z ^ 2) _
        exact ((by fun_prop : Continuous (fun z ↦
          Real.arctan (Real.sqrt (max (x₀ - z) 0)) - Real.arctan a)).continuousOn).div
          (by fun_prop) fun z hz ↦ (sq_pos_of_pos (lt_of_lt_of_le hε hz.1)).ne'
      have hcont : ContinuousOn (fun b ↦ ∫ z in ε..b, u₂ z / z ^ 2) (Set.uIcc ε x₀) :=
        intervalIntegral.continuousOn_primitive_interval hint_u₂
      let seq : ℕ → ℝ := fun k ↦ x₀ - (x₀ - ε) / ((k : ℝ) + 2)
      have hseq_tend : Tendsto seq atTop (𝓝 x₀) := by
        have h0 : Tendsto (fun k : ℕ ↦ (x₀ - ε) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h0
      have hseq_bounds : ∀ k : ℕ, ε ≤ seq k ∧ seq k < x₀ := fun k ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hgap : 0 < x₀ - ε := sub_pos.mpr hεx
        have hdiv_pos : 0 < (x₀ - ε) / ((k : ℝ) + 2) := div_pos hgap hk_pos
        have hdiv_le : (x₀ - ε) / ((k : ℝ) + 2) ≤ x₀ - ε :=
          div_le_self hgap.le (by linarith)
        exact ⟨by simp only [seq]; linarith, by simp only [seq]; linarith⟩
      have htend_lhs : Tendsto (fun k ↦ ∫ z in ε..seq k, u₂ z / z ^ 2) atTop
          (𝓝 (∫ z in ε..x₀, u₂ z / z ^ 2)) :=
        (hcont.continuousWithinAt Set.right_mem_uIcc).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Filter.Eventually.of_forall fun k ↦
            Set.uIcc_of_le hεx.le ▸ ⟨(hseq_bounds k).1, (hseq_bounds k).2.le⟩⟩)
      have heq_seq : (fun k ↦ ∫ z in ε..seq k, u₂ z / z ^ 2) =
          fun k ↦ u₂_in ε / ε - u₂_in (seq k) / seq k + F₂ ε - F₂ (seq k) := by
        ext k
        have hcongr : ∫ z in ε..seq k, u₂ z / z ^ 2 = ∫ z in ε..seq k, u₂_in z / z ^ 2 := by
          refine intervalIntegral.integral_congr fun z hz ↦ ?_
          rw [Set.uIcc_of_le (hseq_bounds k).1] at hz
          have hnn : 0 ≤ x₀ - z := by linarith [hz.2, (hseq_bounds k).2]
          simp [u₂, u₂_in, max_eq_left hnn]
        rw [hcongr, hibp₂_sub hε (hseq_bounds k).1 (hseq_bounds k).2]
      have hsqrt_tend : Tendsto (fun k ↦ Real.sqrt (x₀ - seq k)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun k ↦ x₀ - seq k) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := x₀)).sub hseq_tend
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsub
      have hu₂_tend : Tendsto (fun k ↦ u₂_in (seq k) / seq k) atTop
          (𝓝 (-Real.arctan a / x₀)) := by
        have hnum : Tendsto (fun k ↦ Real.arctan (Real.sqrt (x₀ - seq k)) - Real.arctan a)
            atTop (𝓝 (Real.arctan 0 - Real.arctan a)) :=
          ((Real.continuous_arctan.continuousAt.tendsto.comp hsqrt_tend).sub
            tendsto_const_nhds)
        rw [Real.arctan_zero, zero_sub] at hnum
        exact hnum.div hseq_tend hx₀.ne'
      have hF₂_tend : Tendsto (fun k ↦ F₂ (seq k)) atTop (𝓝 0) := by
        have harg1 : Tendsto (fun k ↦ a + Real.sqrt (x₀ - seq k)) atTop (𝓝 a) := by
          simpa using (tendsto_const_nhds (x := a)).add hsqrt_tend
        have hlog1 : Tendsto (fun k ↦ Real.log (a + Real.sqrt (x₀ - seq k))) atTop
            (𝓝 (Real.log a)) :=
          (Real.continuousAt_log ha_pos.ne').tendsto.comp harg1
        have harg2 : Tendsto (fun k ↦ a - Real.sqrt (x₀ - seq k)) atTop (𝓝 a) := by
          simpa using (tendsto_const_nhds (x := a)).sub hsqrt_tend
        have hlog2 : Tendsto (fun k ↦ Real.log (a - Real.sqrt (x₀ - seq k))) atTop
            (𝓝 (Real.log a)) :=
          (Real.continuousAt_log ha_pos.ne').tendsto.comp harg2
        have harc_t : Tendsto (fun k ↦ Real.arctan (Real.sqrt (x₀ - seq k))) atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.arctan_zero] using
            Real.continuous_arctan.continuousAt.tendsto.comp hsqrt_tend
        have hsum : Tendsto (fun k ↦
            -(1 / (1 + a ^ 2)) *
              ((1 / (2 * a)) * (Real.log (a + Real.sqrt (x₀ - seq k)) -
                Real.log (a - Real.sqrt (x₀ - seq k))) +
                Real.arctan (Real.sqrt (x₀ - seq k)))) atTop
            (𝓝 (-(1 / (1 + a ^ 2)) * ((1 / (2 * a)) * (Real.log a - Real.log a) + 0))) :=
          (tendsto_const_nhds (x := -(1 / (1 + a ^ 2)))).mul
            (((tendsto_const_nhds (x := 1 / (2 * a))).mul (hlog1.sub hlog2)).add harc_t)
        simpa [F₂] using hsum
      have htend_rhs :
          Tendsto (fun k ↦ u₂_in ε / ε - u₂_in (seq k) / seq k + F₂ ε - F₂ (seq k)) atTop
            (𝓝 (u₂ ε / ε + Real.arctan a / x₀ + F₂ ε)) := by
        have heq_u : u₂ ε = u₂_in ε := by
          simp [u₂, u₂_in, max_eq_left (sub_nonneg.mpr hεx.le)]
        have heq_lim : u₂ ε / ε + Real.arctan a / x₀ + F₂ ε =
            u₂_in ε / ε - (-Real.arctan a / x₀) + F₂ ε - 0 := by
          rw [heq_u]; ring
        rw [heq_lim]
        exact ((tendsto_const_nhds.sub hu₂_tend).add tendsto_const_nhds).sub hF₂_tend
      rw [heq_seq] at htend_lhs
      exact tendsto_nhds_unique htend_lhs htend_rhs
  have hint₂_tail : ∀ {R : ℝ}, x₀ ≤ R →
      ∫ z in x₀..R, u₂ z / z ^ 2 = -Real.arctan a / x₀ + Real.arctan a / R := fun {R} hxR ↦ by
    have heq : ∫ z in x₀..R, u₂ z / z ^ 2 = ∫ z in x₀..R, (-Real.arctan a) * (z ^ 2)⁻¹ := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hxR] at hz
      have hnp : x₀ - z ≤ 0 := by linarith [hz.1]
      simp [u₂, max_eq_right hnp, div_eq_mul_inv]
    rw [heq, intervalIntegral.integral_const_mul]
    have hinv_int : IntervalIntegrable (fun z : ℝ ↦ (z ^ 2)⁻¹) volume x₀ R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hxR]
      exact ContinuousOn.inv₀ (by fun_prop) fun z hz ↦
        (sq_pos_of_pos (lt_of_lt_of_le hx₀ hz.1)).ne'
    have hftc : ∫ z in x₀..R, (z ^ 2)⁻¹ = (-R⁻¹) - (-x₀⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ ↦ -z⁻¹)
        (fun z hz ↦ ?_) hinv_int
      rw [Set.uIcc_of_le hxR] at hz
      have hz_pos : 0 < z := lt_of_lt_of_le hx₀ hz.1
      exact (hasDerivAt_inv hz_pos.ne').neg.congr_deriv (by ring)
    rw [hftc]
    ring
  have hsum_eps_R : ∀ {ε R : ℝ}, 0 < ε → ε < x₀ → x₀ < R →
      ∫ z in ε..R, u z / z ^ 2 =
        (u₁ ε + u₂ ε) / ε - (u₁ R - Real.arctan a) / R + F₁ R + (F₂ ε - F₁ ε) :=
    fun {ε R} hε hεx hxR ↦ by
      have hεR : ε ≤ R := (hεx.trans hxR).le
      have h1_int : IntervalIntegrable (fun z ↦ u₁ z / z ^ 2) volume ε R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεR]
        change ContinuousOn (fun z ↦ (Real.arctan (Real.sqrt (x₀ + z)) - Real.arctan a) / z ^ 2) _
        exact (by fun_prop : Continuous _).continuousOn.div (by fun_prop) fun z hz ↦
          (sq_pos_of_pos (lt_of_lt_of_le hε hz.1)).ne'
      have h2_int_1 : IntervalIntegrable (fun z ↦ u₂ z / z ^ 2) volume ε x₀ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεx.le]
        change ContinuousOn
          (fun z ↦ (Real.arctan (Real.sqrt (max (x₀ - z) 0)) - Real.arctan a) / z ^ 2) _
        exact (by fun_prop : Continuous _).continuousOn.div (by fun_prop) fun z hz ↦
          (sq_pos_of_pos (lt_of_lt_of_le hε hz.1)).ne'
      have h2_int_2 : IntervalIntegrable (fun z ↦ u₂ z / z ^ 2) volume x₀ R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hxR.le]
        change ContinuousOn
          (fun z ↦ (Real.arctan (Real.sqrt (max (x₀ - z) 0)) - Real.arctan a) / z ^ 2) _
        exact (by fun_prop : Continuous _).continuousOn.div (by fun_prop) fun z hz ↦
          (sq_pos_of_pos (lt_of_lt_of_le hx₀ hz.1)).ne'
      have h2_int : IntervalIntegrable (fun z ↦ u₂ z / z ^ 2) volume ε R :=
        h2_int_1.trans h2_int_2
      have hsplit_u : ∫ z in ε..R, u z / z ^ 2 =
          (∫ z in ε..R, u₁ z / z ^ 2) + ∫ z in ε..R, u₂ z / z ^ 2 := by
        rw [← intervalIntegral.integral_add h1_int h2_int]
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [Set.uIcc_of_le hεR] at hz
        have hpos : 0 ≤ x₀ + z := by linarith [hz.1]
        simp only [u, u₁, u₂, max_eq_left hpos]
        ring
      have hsplit_2 : ∫ z in ε..R, u₂ z / z ^ 2 =
          (∫ z in ε..x₀, u₂ z / z ^ 2) + ∫ z in x₀..R, u₂ z / z ^ 2 :=
        (intervalIntegral.integral_add_adjacent_intervals h2_int_1 h2_int_2).symm
      rw [hsplit_u, hsplit_2, hibp₁ hε hεR, hibp₂_Ioc hε hεx, hint₂_tail hxR.le]
      ring
  have hint_Ioi : IntegrableOn (fun z ↦ u z / z ^ 2) (Set.Ioi 0) volume := by
    simpa [u, a] using integrableOn_halfSpace_second_diff_Ioi hx₀
  have hzero_lim : ∀ R : ℝ, x₀ < R →
      ∫ z in (0 : ℝ)..R, u z / z ^ 2 = -(u₁ R - Real.arctan a) / R + F₁ R := fun R hxR ↦ by
    have hR : 0 < R := hx₀.trans hxR
    have hint_Icc : IntegrableOn (fun z ↦ u z / z ^ 2) (Set.uIcc 0 R) volume := by
      rw [Set.uIcc_of_le hR.le, IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
    have hcont : ContinuousOn (fun ε ↦ ∫ z in ε..R, u z / z ^ 2) (Set.uIcc 0 R) :=
      intervalIntegral.continuousOn_primitive_interval_left hint_Icc
    let eps : ℕ → ℝ := fun k ↦ x₀ / ((k : ℝ) + 2)
    have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ div_pos hx₀ (by positivity)
    have heps_lt_x₀ : ∀ k : ℕ, eps k < x₀ := fun k ↦
      div_lt_self hx₀ (by linarith)
    have heps_le_R : ∀ k : ℕ, eps k ≤ R := fun k ↦ ((heps_lt_x₀ k).trans hxR).le
    have heps_tend : Tendsto eps atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_lhs : Tendsto (fun k ↦ ∫ z in eps k..R, u z / z ^ 2) atTop
        (𝓝 (∫ z in (0 : ℝ)..R, u z / z ^ 2)) :=
      (hcont.continuousWithinAt Set.left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨heps_tend, Filter.Eventually.of_forall fun k ↦
          Set.uIcc_of_le hR.le ▸ ⟨(heps_pos k).le, heps_le_R k⟩⟩)
    have hu_deriv0 : HasDerivAt u 0 0 := by
      have hd := hasDerivAt_halfSpace_second_diff hx₀ ⟨le_rfl, by positivity⟩
      have heq_d : 1 / (2 * Real.sqrt (x₀ + 0) * (1 + (x₀ + 0))) -
          1 / (2 * Real.sqrt (x₀ - 0) * (1 + (x₀ - 0))) = 0 := by
        simp
      rwa [heq_d] at hd
    have hu_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * u t) (𝓝[≠] 0) (𝓝 0) := by
      have hs := hu_deriv0.tendsto_slope_zero
      have hu0 : u 0 = 0 := by
        simp only [u, a, add_zero, sub_zero, max_eq_left hx₀.le]
        ring
      simpa [hu0, smul_eq_mul] using hs
    have hu_eps : Tendsto (fun k : ℕ ↦ (u₁ (eps k) + u₂ (eps k)) / eps k) atTop (𝓝 0) := by
      have heq_u : ∀ k : ℕ, (u₁ (eps k) + u₂ (eps k)) / eps k = (eps k)⁻¹ * u (eps k) :=
        fun k ↦ by
          have hpos : 0 ≤ x₀ + eps k := by linarith [heps_pos k]
          simp only [u, u₁, u₂, max_eq_left hpos]
          ring
      simp_rw [heq_u]
      exact hu_slope.comp (tendsto_nhdsWithin_iff.mpr
        ⟨heps_tend, Filter.Eventually.of_forall fun k ↦ (heps_pos k).ne'⟩)
    have hF_cancel : ∀ k : ℕ, F₂ (eps k) - F₁ (eps k) =
        -(1 / (1 + a ^ 2)) * ((1 / a) * (Real.log (a + Real.sqrt (x₀ - eps k)) -
          Real.log (Real.sqrt (x₀ + eps k) + a)) +
          Real.arctan (Real.sqrt (x₀ - eps k)) - Real.arctan (Real.sqrt (x₀ + eps k))) :=
      fun k ↦ by
        set e := eps k
        have he_pos : 0 < e := heps_pos k
        have he_lt : e < x₀ := heps_lt_x₀ k
        set p := Real.sqrt (x₀ + e)
        set q := Real.sqrt (x₀ - e)
        have hp_sq : p ^ 2 = x₀ + e := Real.sq_sqrt (by linarith)
        have hq_sq : q ^ 2 = x₀ - e := Real.sq_sqrt (by linarith)
        have hp_gt : a < p := Real.sqrt_lt_sqrt hx₀.le (by linarith)
        have hq_lt : q < a := Real.sqrt_lt_sqrt (by linarith) (by linarith)
        have hp_pa : p - a = e / (p + a) := by
          have hp_pos : 0 < p + a := by positivity
          field_simp [hp_pos.ne']
          nlinarith [ha_sq, hp_sq]
        have hq_aq : a - q = e / (a + q) := by
          have hq_pos : 0 < a + q := by positivity
          field_simp [hq_pos.ne']
          nlinarith [ha_sq, hq_sq]
        have hl1 : Real.log (p - a) = Real.log e - Real.log (p + a) := by
          rw [hp_pa, Real.log_div he_pos.ne' (by positivity)]
        have hl2 : Real.log (a - q) = Real.log e - Real.log (a + q) := by
          rw [hq_aq, Real.log_div he_pos.ne' (by positivity)]
        simp only [F₁, F₂]
        change -(1 / (1 + a ^ 2)) * ((1 / (2 * a)) * (Real.log (a + q) - Real.log (a - q)) +
            Real.arctan q) -
          (1 / (1 + a ^ 2)) * ((1 / (2 * a)) * (Real.log (p - a) - Real.log (p + a)) -
            Real.arctan p) = _
        rw [hl1, hl2]
        field_simp [ha_pos.ne']
        ring
    have hp_tend : Tendsto (fun k ↦ Real.sqrt (x₀ + eps k)) atTop (𝓝 a) := by
      have hs := (tendsto_const_nhds (x := x₀)).add heps_tend
      simpa [a, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hs
    have hq_tend : Tendsto (fun k ↦ Real.sqrt (x₀ - eps k)) atTop (𝓝 a) := by
      have hs := (tendsto_const_nhds (x := x₀)).sub heps_tend
      simpa [a, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hs
    have hF_diff_tend : Tendsto (fun k ↦ F₂ (eps k) - F₁ (eps k)) atTop (𝓝 0) := by
      simp_rw [hF_cancel]
      have harg_q : Tendsto (fun k ↦ a + Real.sqrt (x₀ - eps k)) atTop (𝓝 (2 * a)) := by
        simpa [two_mul] using (tendsto_const_nhds (x := a)).add hq_tend
      have hlog_q : Tendsto (fun k ↦ Real.log (a + Real.sqrt (x₀ - eps k))) atTop
          (𝓝 (Real.log (2 * a))) :=
        (Real.continuousAt_log (by positivity : 2 * a ≠ 0)).tendsto.comp harg_q
      have harg_p : Tendsto (fun k ↦ Real.sqrt (x₀ + eps k) + a) atTop (𝓝 (2 * a)) := by
        simpa [two_mul] using hp_tend.add (tendsto_const_nhds (x := a))
      have hlog_p : Tendsto (fun k ↦ Real.log (Real.sqrt (x₀ + eps k) + a)) atTop
          (𝓝 (Real.log (2 * a))) :=
        (Real.continuousAt_log (by positivity : 2 * a ≠ 0)).tendsto.comp harg_p
      have harc_q : Tendsto (fun k ↦ Real.arctan (Real.sqrt (x₀ - eps k))) atTop
          (𝓝 (Real.arctan a)) :=
        Real.continuous_arctan.continuousAt.tendsto.comp hq_tend
      have harc_p : Tendsto (fun k ↦ Real.arctan (Real.sqrt (x₀ + eps k))) atTop
          (𝓝 (Real.arctan a)) :=
        Real.continuous_arctan.continuousAt.tendsto.comp hp_tend
      have hlim := (tendsto_const_nhds (x := -(1 / (1 + a ^ 2)))).mul
        ((((tendsto_const_nhds (x := 1 / a)).mul (hlog_q.sub hlog_p)).add harc_q).sub harc_p)
      simpa using hlim
    have htend_rhs : Tendsto (fun k ↦ (u₁ (eps k) + u₂ (eps k)) / eps k -
          (u₁ R - Real.arctan a) / R + F₁ R + (F₂ (eps k) - F₁ (eps k))) atTop
        (𝓝 (-(u₁ R - Real.arctan a) / R + F₁ R)) := by
      have heq : -(u₁ R - Real.arctan a) / R + F₁ R =
          0 - (u₁ R - Real.arctan a) / R + F₁ R + 0 := by ring
      rw [heq]
      exact (((hu_eps.sub tendsto_const_nhds).add tendsto_const_nhds).add hF_diff_tend)
    have heq_seq : (fun k ↦ ∫ z in eps k..R, u z / z ^ 2) =
        fun k ↦ (u₁ (eps k) + u₂ (eps k)) / eps k - (u₁ R - Real.arctan a) / R + F₁ R +
          (F₂ (eps k) - F₁ (eps k)) :=
      funext fun k ↦ hsum_eps_R (heps_pos k) (heps_lt_x₀ k) hxR
    rw [heq_seq] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..R, u z / z ^ 2) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), u z / z ^ 2)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have hsqrt_atTop : Tendsto (fun R : ℝ ↦ Real.sqrt (x₀ + R)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hu₁_div_tend : Tendsto (fun R : ℝ ↦ -(u₁ R - Real.arctan a) / R) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun R : ℝ ↦ 2 * Real.pi / R) _ _))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 := abs_le.mp (abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan (Real.sqrt (x₀ + R))).le,
        (Real.arctan_lt_pi_div_two (Real.sqrt (x₀ + R))).le⟩)
    have h0 := abs_le.mp (abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan a).le, (Real.arctan_lt_pi_div_two a).le⟩)
    have hbd : |-(u₁ R - Real.arctan a)| ≤ 2 * Real.pi := by
      simp only [u₁]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right hbd hR.le
  have hlog_R_tend : Tendsto (fun R : ℝ ↦
      Real.log (Real.sqrt (x₀ + R) - a) - Real.log (Real.sqrt (x₀ + R) + a)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun R : ℝ ↦
        (Real.sqrt (x₀ + R) - a) / (Real.sqrt (x₀ + R) + a)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun R : ℝ ↦ 2 * a / (Real.sqrt (x₀ + R) + a)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hsqrt_atTop.atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun R : ℝ ↦ 1 - 2 * a / (Real.sqrt (x₀ + R) + a)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hp_pos : 0 < Real.sqrt (x₀ + R) + a := by positivity
      field_simp [hp_pos.ne']
      ring
    have hl : Tendsto (fun R : ℝ ↦
        Real.log ((Real.sqrt (x₀ + R) - a) / (Real.sqrt (x₀ + R) + a))) atTop
        (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hp_gt : a < Real.sqrt (x₀ + R) := Real.sqrt_lt_sqrt hx₀.le (by linarith)
    exact Real.log_div (sub_pos.mpr hp_gt).ne' (by positivity)
  have harc_R_tend : Tendsto (fun R : ℝ ↦ Real.arctan (Real.sqrt (x₀ + R))) atTop
      (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsqrt_atTop
  have hF₁_tend : Tendsto F₁ atTop (𝓝 (-Real.pi / (2 * (1 + x₀)))) := by
    have hlim : Tendsto F₁ atTop
        (𝓝 ((1 / (1 + a ^ 2)) * ((1 / (2 * a)) * 0 - Real.pi / 2))) :=
      (tendsto_const_nhds (x := 1 / (1 + a ^ 2))).mul
        (((tendsto_const_nhds (x := 1 / (2 * a))).mul hlog_R_tend).sub harc_R_tend)
    have hval : (1 / (1 + a ^ 2)) * ((1 / (2 * a)) * 0 - Real.pi / 2) =
        -Real.pi / (2 * (1 + x₀)) := by
      rw [ha_sq]
      field_simp [show (1 + x₀ : ℝ) ≠ 0 by positivity]
      ring
    rwa [hval] at hlim
  have hrhs_tend : Tendsto (fun R : ℝ ↦ -(u₁ R - Real.arctan a) / R + F₁ R) atTop
      (𝓝 (-Real.pi / (2 * (1 + x₀)))) := by
    simpa using hu₁_div_tend.add hF₁_tend
  have hcongr_main :
      Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..R, u z / z ^ 2) atTop
        (𝓝 (-Real.pi / (2 * (1 + x₀)))) := by
    refine hrhs_tend.congr' ?_
    filter_upwards [eventually_gt_atTop x₀] with R hR
    exact (hzero_lim R hR).symm
  simpa [u, a] using tendsto_nhds_unique htend_int hcongr_main

/-- Exact PDE identity `(∂_t - Δ)^{1 / 2} halfSpaceWitnessU (x, t) =
halfSpaceWitnessF t (halfSpaceWitnessU (x, t))` for every `x ∈ upperHalfSpace n` and `t ∈ ℝ`. -/
theorem masterOperator_halfSpaceWitnessU {n : ℕ} [NeZero n]
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) (t : ℝ) :
    FractionalHeat.masterOperator (1 / 2) (halfSpaceWitnessU (n := n)) (x, t) =
      halfSpaceWitnessF t (halfSpaceWitnessU (x, t)) := by
  let g : ℝ → ℝ := fun y ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (max y 0))
  have hg_cont : Continuous g := by
    change Continuous (fun y : ℝ ↦ (2 / Real.pi) * Real.arctan (Real.sqrt (max y 0)))
    fun_prop
  have hg_bdd : ∀ y : ℝ, |g y| ≤ 1 := fun y ↦ by
    rw [show g y = (2 / Real.pi) * Real.arctan (Real.sqrt (max y 0)) by rfl,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have harc : |Real.arctan (Real.sqrt (max y 0))| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    calc
      (2 / Real.pi) * |Real.arctan (Real.sqrt (max y 0))| ≤ (2 / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have hg_tail : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) g :=
    TauCeti.RealFracSobolev.MemWeightedLs.of_bounded (by norm_num)
      hg_cont.aestronglyMeasurable (C := 1) (Filter.Eventually.of_forall hg_bdd)
  have h1_loc : ParabolicHolder.IsLocalParabolicHolder 1 (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun q : ℝ × ℝ ↦ g q.1) := by
    refine ParabolicHolder.IsLocalParabolicHolder.of_contDiff_isOpen zero_lt_one
      (isOpen_Ioi.prod isOpen_univ) ?_
    have hrpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ q.1 ^ (1 / 2 : ℝ))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      contDiff_fst.contDiffOn.rpow_const_of_ne fun q hq ↦ (mem_Ioi.mp hq.1).ne'
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × ℝ ↦ (2 / Real.pi) • Real.arctan (q.1 ^ (1 / 2 : ℝ)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (Real.contDiff_arctan.comp_contDiffOn hrpow).const_smul (2 / Real.pi)
    refine hcd.congr fun q hq ↦ ?_
    have hq_pos : 0 < q.1 := mem_Ioi.mp hq.1
    simp only [g, Real.sqrt_eq_rpow, max_eq_left hq_pos.le, smul_eq_mul]
  have hx₀ : 0 < lastCoord x := (mem_upperHalfSpace x).mp hx
  have hE_loc : ParabolicHolder.IsLocalParabolicHolder 1 (upperHalfSpace n ×ˢ Set.univ)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g (lastCoord p.1)) := by
    simpa only [halfSpaceWitnessU_def] using (isLocalParabolicHolder_halfSpaceWitnessU (n := n))
  have hred : FractionalHeat.masterOperator (1 / 2) (halfSpaceWitnessU (n := n)) (x, t) =
      FractionalHeat.masterOperator (E := ℝ) (1 / 2) (fun q : ℝ × ℝ ↦ g q.1)
        (lastCoord x, t) := by
    rw [halfSpaceWitnessU_def]
    exact masterOperator_lastCoord_eq_oneD (by norm_num) (by norm_num) (by norm_num) hg_tail
      hE_loc h1_loc ⟨hx, mem_univ t⟩ ⟨mem_Ioi.mpr hx₀, mem_univ t⟩
  rw [hred, FractionalHeat.masterOperator_timeIndependent_eq_fracLaplacianPointwise
      (E := ℝ) (by norm_num) (by norm_num) (by norm_num) h1_loc hg_tail
      ⟨mem_Ioi.mpr hx₀, mem_univ t⟩,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one]
  set x₀ : ℝ := lastCoord x
  have hconst : MeasureTheory.fractionalKernelConst 1 (2 * (1 / 2 : ℝ)) = 1 / Real.pi := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact fractionalKernelConst_one_one
  let h : ℝ → ℝ := fun z ↦
    (Real.arctan (Real.sqrt (max (x₀ + z) 0)) +
      Real.arctan (Real.sqrt (max (x₀ - z) 0)) - 2 * Real.arctan (Real.sqrt x₀)) / z ^ 2
  have heq_int : (fun z : ℝ ↦
      (g (x₀ + z) + g (x₀ - z) - 2 * g x₀) / ‖z‖ ^ ((1 : ℝ) + 2 * (1 / 2 : ℝ))) =
      fun z : ℝ ↦ (2 / Real.pi) * h z := by
    ext z
    have hpow : ‖z‖ ^ ((1 : ℝ) + 2 * (1 / 2 : ℝ)) = z ^ 2 := by
      rw [show (1 : ℝ) + 2 * (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        Real.norm_eq_abs, sq_abs]
    rw [hpow]
    simp only [g, h, max_eq_left hx₀.le]
    ring
  rw [hconst, heq_int, integral_const_mul]
  have hint_Ioi : IntegrableOn h (Set.Ioi 0) volume :=
    integrableOn_halfSpace_second_diff_Ioi hx₀
  have heven : ∀ z : ℝ, h (-z) = h z := fun z ↦ by
    simp only [h, ← sub_eq_add_neg, sub_neg_eq_add]
    ring_nf
  have hsplit : ∫ z : ℝ, h z = 2 * ∫ z in Set.Ioi (0 : ℝ), h z :=
    integral_univ_even_eq_two_mul_Ioi heven hint_Ioi
  change -(1 / Real.pi / 2) * ((2 / Real.pi) * ∫ z : ℝ, h z) =
    halfSpaceWitnessF t (halfSpaceWitnessU (x, t))
  rw [hsplit, integral_Ioi_halfSpace_second_diff hx₀, halfSpaceWitnessF_apply,
    halfSpaceWitnessU_apply]
  have hu_pos : 0 ≤ (2 / Real.pi) * Real.arctan (Real.sqrt (max x₀ 0)) := by
    have := halfSpaceWitnessU_nonneg (x, t)
    simpa [halfSpaceWitnessU_apply, x₀] using this
  have hu_le : (2 / Real.pi) * Real.arctan (Real.sqrt (max x₀ 0)) ≤ 1 := by
    have := (halfSpaceWitnessU_lt_one (x, t)).le
    simpa [halfSpaceWitnessU_apply, x₀] using this
  have hclamp : max 0 (min ((2 / Real.pi) * Real.arctan (Real.sqrt (max x₀ 0))) 1) =
      (2 / Real.pi) * Real.arctan (Real.sqrt x₀) := by
    rw [min_eq_left hu_le, max_eq_right hu_pos, max_eq_left hx₀.le]
  have hmul : (Real.pi / 2) * ((2 / Real.pi) * Real.arctan (Real.sqrt x₀)) =
      Real.arctan (Real.sqrt x₀) := by
    field_simp [Real.pi_ne_zero]
  have hcos_sq : Real.cos (Real.arctan (Real.sqrt x₀)) ^ 2 = 1 / (1 + x₀) := by
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hx₀.le]
  rw [hclamp, hmul, hcos_sq]
  field_simp [Real.pi_ne_zero]

/-! ### 3. Combined Non-Vacuity Theorem for Corollary 1.5 -/

/-- **Non-vacuity of Corollary 1.5**: in every nonzero dimension `n ≥ 1`, `(halfSpaceWitnessU,
halfSpaceWitnessF)` jointly satisfies all regularity, boundary-continuity, boundedness,
nonlinearity-antitonicity, exterior-vanishing, interior-positivity, and `s = 1 / 2`, `α = 1`
master-equation hypotheses together with both strict sliding-difference and vertical-monotonicity
conclusions of `vertSlideDiff_neg_upperHalfSpace` and `monotonicity_upperHalfSpace`. -/
theorem corollary_1_5_nonvacuity (n : ℕ) [NeZero n] :
    ParabolicHolder.IsLocalParabolicHolder 1 (upperHalfSpace n ×ˢ Set.univ)
        (halfSpaceWitnessU (n := n)) ∧
      ContinuousOn (halfSpaceWitnessU (n := n)) (closure (upperHalfSpace n) ×ˢ Set.univ) ∧
      BddAbove ((halfSpaceWitnessU (n := n)) '' (upperHalfSpace n ×ˢ Set.univ)) ∧
      (∀ t : ℝ, Antitone (halfSpaceWitnessF t)) ∧
      (∀ x ∈ upperHalfSpace n, ∀ t : ℝ,
        FractionalHeat.masterOperator (1 / 2) (halfSpaceWitnessU (n := n)) (x, t) =
          halfSpaceWitnessF t (halfSpaceWitnessU (x, t))) ∧
      (∀ x ∈ upperHalfSpace n, ∀ t : ℝ, 0 < halfSpaceWitnessU (x, t)) ∧
      (∀ x ∈ (upperHalfSpace n)ᶜ, ∀ t : ℝ, halfSpaceWitnessU (x, t) = 0) ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ x ∈ upperHalfSpace n, ∀ t : ℝ,
        vertSlideDiff (halfSpaceWitnessU (n := n)) lam (x, t) < 0) ∧
      (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
        StrictMonoOn
          (fun xn : ℝ ↦ halfSpaceWitnessU (n := n) (splitCoords x' xn, t)) (Set.Ioi 0)) := by
  have hloc := isLocalParabolicHolder_halfSpaceWitnessU (n := n)
  have hcont : ContinuousOn (halfSpaceWitnessU (n := n))
      (closure (upperHalfSpace n) ×ˢ Set.univ) :=
    (continuous_halfSpaceWitnessU (n := n)).continuousOn
  have hbdd := bddAbove_halfSpaceWitnessU (n := n)
  have hanti := antitone_halfSpaceWitnessF
  have hpde : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ,
      FractionalHeat.masterOperator (1 / 2) (halfSpaceWitnessU (n := n)) (x, t) =
        halfSpaceWitnessF t (halfSpaceWitnessU (x, t)) :=
    fun x hx t ↦ masterOperator_halfSpaceWitnessU hx t
  have hpos : ∀ x ∈ upperHalfSpace n, ∀ t : ℝ, 0 < halfSpaceWitnessU (x, t) :=
    fun x hx t ↦ halfSpaceWitnessU_pos x hx t
  have hext : ∀ x ∈ (upperHalfSpace n)ᶜ, ∀ t : ℝ, halfSpaceWitnessU (x, t) = 0 :=
    fun x hx t ↦ halfSpaceWitnessU_eq_zero x hx t
  refine ⟨hloc, hcont, hbdd, hanti, hpde, hpos, hext, ?_, ?_⟩
  · intro lam hlam x hx t
    exact vertSlideDiff_neg_upperHalfSpace (n := n) (s := 1 / 2) (α := 1)
      (by norm_num) (by norm_num) (by norm_num)
      hloc hcont hbdd hanti hpde hpos hext hlam x hx t
  · intro x' t
    exact monotonicity_upperHalfSpace (n := n) (s := 1 / 2) (α := 1)
      (by norm_num) (by norm_num) (by norm_num)
      hloc hcont hbdd hanti hpde hpos hext x' t

end

end Papers.arxiv_2304_07888
