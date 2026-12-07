module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17705.HarmonicMeasureLimit
public import Papers.arxiv_2312_17705.SchwarzChristoffel

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Large-`β` Spike Conformal Map and Partial Results (Appendix A.1)

This module formalizes the mathematical content of Appendix A.1 ("The large `β` limit: partial
results", `mainNew.tex:1273-1315`) of Starr and Wu (2023) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `infiniteStrip` (`𝒱 = {x + i y : 0 < x < 1}`) and `spikeSet a` (`Σ(a) = {a + i y : y ≥ 0}`);
* `spikeMap a z`: the repaired spike conformal map
  `a + (i / π) * ((1 - a) * log ((1 - a) / (1 - z)) - a * log (z / a))`
  (restoring the imaginary factor `i` omitted in `mainNew.tex:1284`);
* holomorphy on `lowerHalfPlaneSet` and `(0, 1)`, critical point `deriv (spikeMap a) a = 0`, and
  bijectivity `bijOn_spikeMap : BijOn (spikeMap a) lowerHalfPlaneSet (infiniteStrip \ spikeSet a)`;
* boundary limits on `(-∞, 0)` (left wall `Re = 0`), `(1, ∞)` (right wall `Re = 1`), and
  `(0, a)` / `(a, 1)` (left and right sides of `spikeSet a`), together with the arcsine measures
  `(2 / π) arcsin(√a)` and `(2 / π) arcsin(√(1 - a))`;
* `IsUniqueMinWalk` and `LargeBetaUniqueMinSurmise`: explicit `Prop` formulation of the unproved
  large-`β` edge-limit surmise (`mainNew.tex:1304-1308`), with the swapped edge weights corrected.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17705

open Complex Filter MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

/-- The infinite vertical strip `𝒱 = {x + i y : 0 < x < 1, y ∈ ℝ}`. -/
def infiniteStrip : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}

theorem infiniteStrip_def : infiniteStrip = {z : ℂ | 0 < z.re ∧ z.re < 1} := by rfl

@[simp]
theorem mem_infiniteStrip_iff {z : ℂ} : z ∈ infiniteStrip ↔ 0 < z.re ∧ z.re < 1 := Iff.rfl

/-- The vertical spike `Σ(a) = {a + i y : y ≥ 0}` inside `𝒱`. -/
def spikeSet (a : ℝ) : Set ℂ := {z : ℂ | z.re = a ∧ 0 ≤ z.im}

theorem spikeSet_def (a : ℝ) : spikeSet a = {z : ℂ | z.re = a ∧ 0 ≤ z.im} := by rfl

@[simp]
theorem mem_spikeSet_iff {a : ℝ} {z : ℂ} : z ∈ spikeSet a ↔ z.re = a ∧ 0 ≤ z.im := Iff.rfl

/-- Repaired Appendix A.1 spike conformal map `φ : ℍ⁻ → 𝒱 \ Σ(a)` (`mainNew.tex:1284` with
the omitted factor `i` restored):
`φ(z) = a + (i / π) * ((1 - a) * log ((1 - a) / (1 - z)) - a * log (z / a))`. -/
def spikeMap (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) + (Complex.I / Real.pi) *
    (((1 - a : ℝ) : ℂ) * Complex.log (((1 - a : ℝ) : ℂ) / (1 - z)) -
      (a : ℂ) * Complex.log (z / (a : ℂ)))

theorem spikeMap_def (a : ℝ) (z : ℂ) :
    spikeMap a z = (a : ℂ) + (Complex.I / Real.pi) *
      (((1 - a : ℝ) : ℂ) * Complex.log (((1 - a : ℝ) : ℂ) / (1 - z)) -
        (a : ℂ) * Complex.log (z / (a : ℂ))) := by rfl

private lemma div_ofReal_mem_slitPlane_of_im_neg {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ lowerHalfPlaneSet) : z / (a : ℂ) ∈ Complex.slitPlane := by
  have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
  rw [Complex.mem_slitPlane_iff]
  right
  have him : (z / (a : ℂ)).im = z.im / a := by simp
  rw [him]
  exact ne_of_lt (div_neg_of_neg_of_pos hz_im ha)

private lemma one_sub_div_mem_slitPlane_of_im_neg {a : ℝ} (ha1 : a < 1) {z : ℂ}
    (hz : z ∈ lowerHalfPlaneSet) : (((1 - a : ℝ) : ℂ) / (1 - z)) ∈ Complex.slitPlane := by
  have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
  rw [Complex.mem_slitPlane_iff]
  right
  have hne : 1 - z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [sub_im, one_im, zero_im, zero_sub] at this
    linarith
  have him : (((1 - a : ℝ) : ℂ) / (1 - z)).im = (1 - a) * z.im / Complex.normSq (1 - z) := by
    rw [Complex.div_im]
    simp only [ofReal_im, ofReal_re, zero_mul, sub_im, one_im, zero_sub, mul_neg]
    ring
  rw [him]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hnsq : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  exact ne_of_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1a hz_im) hnsq)

private lemma div_ofReal_mem_slitPlane_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (x : ℂ) / (a : ℂ) ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_div, Complex.ofReal_mem_slitPlane]
  exact div_pos hx ha

private lemma one_sub_div_mem_slitPlane_of_lt_one {a x : ℝ} (ha1 : a < 1) (hx1 : x < 1) :
    ((1 - a : ℝ) : ℂ) / (1 - (x : ℂ)) ∈ Complex.slitPlane := by
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_div,
    Complex.ofReal_mem_slitPlane]
  exact div_pos (sub_pos.mpr ha1) (sub_pos.mpr hx1)

/-- Explicit derivative formula `φ'(z) = (i / π) * (z - a) / (z * (1 - z))` on `ℍ⁻`. -/
theorem hasDerivAt_spikeMap_of_mem_lowerHalfPlane {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {z : ℂ} (hz : z ∈ lowerHalfPlaneSet) :
    HasDerivAt (spikeMap a) ((Complex.I / Real.pi) * (z - (a : ℂ)) / (z * (1 - z))) z := by
  have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz_im
  have hz1 : 1 - z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [sub_im, one_im, zero_im] at this
    linarith
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have h1a_c : ((1 - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha1).ne'
  have h1 : HasDerivAt (fun w : ℂ => ((1 - a : ℝ) : ℂ) / (1 - w))
      (((1 - a : ℝ) : ℂ) / (1 - z) ^ 2) z := by
    have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
    simpa [div_eq_mul_inv] using (hsub.inv hz1).const_mul ((1 - a : ℝ) : ℂ)
  have hlog1 : HasDerivAt (fun w : ℂ => Complex.log (((1 - a : ℝ) : ℂ) / (1 - w)))
      ((1 - z)⁻¹) z := by
    have hcomp := h1.clog (one_sub_div_mem_slitPlane_of_im_neg ha1 hz)
    refine hcomp.congr_deriv ?_
    field_simp [hz1, h1a_c]
  have h2 : HasDerivAt (fun w : ℂ => w / (a : ℂ)) ((a : ℂ)⁻¹) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).div_const (a : ℂ)
  have hlog2 : HasDerivAt (fun w : ℂ => Complex.log (w / (a : ℂ))) (z⁻¹) z := by
    have hcomp := h2.clog (div_ofReal_mem_slitPlane_of_im_neg ha0 hz)
    refine hcomp.congr_deriv ?_
    field_simp [hz0, ha_c]
  have hcomb := ((hlog1.const_mul ((1 - a : ℝ) : ℂ)).sub (hlog2.const_mul (a : ℂ))).const_mul
    (Complex.I / Real.pi) |>.const_add (a : ℂ)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_deriv ?_
  · rfl
  · push_cast; field_simp [hz0, hz1]; ring

/-- `spikeMap a` is holomorphic on the open lower half-plane `ℍ⁻`. -/
theorem differentiableOn_spikeMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    DifferentiableOn ℂ (spikeMap a) lowerHalfPlaneSet := fun _ hz =>
  (hasDerivAt_spikeMap_of_mem_lowerHalfPlane ha0 ha1 hz).differentiableAt.differentiableWithinAt

/-- Explicit derivative formula on the open interval `(0, 1) ⊂ ℝ`. -/
theorem hasDerivAt_spikeMap_of_mem_Ioo {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (spikeMap a)
      ((Complex.I / Real.pi) * ((x : ℂ) - (a : ℂ)) / ((x : ℂ) * (1 - (x : ℂ)))) (x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hx1 : 1 - (x : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [sub_re, one_re, ofReal_re, zero_re] at this
    linarith [hx.2]
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have h1a_c : ((1 - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha1).ne'
  have h1 : HasDerivAt (fun w : ℂ => ((1 - a : ℝ) : ℂ) / (1 - w))
      (((1 - a : ℝ) : ℂ) / (1 - (x : ℂ)) ^ 2) (x : ℂ) := by
    have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) (x : ℂ) := (hasDerivAt_id (x : ℂ)).const_sub 1
    simpa [div_eq_mul_inv] using (hsub.inv hx1).const_mul ((1 - a : ℝ) : ℂ)
  have hlog1 : HasDerivAt (fun w : ℂ => Complex.log (((1 - a : ℝ) : ℂ) / (1 - w)))
      ((1 - (x : ℂ))⁻¹) (x : ℂ) := by
    have hcomp := h1.clog (one_sub_div_mem_slitPlane_of_lt_one ha1 hx.2)
    refine hcomp.congr_deriv ?_
    field_simp [hx1, h1a_c]
  have h2 : HasDerivAt (fun w : ℂ => w / (a : ℂ)) ((a : ℂ)⁻¹) (x : ℂ) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (x : ℂ)).div_const (a : ℂ)
  have hlog2 : HasDerivAt (fun w : ℂ => Complex.log (w / (a : ℂ))) ((x : ℂ)⁻¹) (x : ℂ) := by
    have hcomp := h2.clog (div_ofReal_mem_slitPlane_of_pos ha0 hx.1)
    refine hcomp.congr_deriv ?_
    field_simp [hx0, ha_c]
  have hcomb := ((hlog1.const_mul ((1 - a : ℝ) : ℂ)).sub (hlog2.const_mul (a : ℂ))).const_mul
    (Complex.I / Real.pi) |>.const_add (a : ℂ)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_deriv ?_
  · rfl
  · push_cast; field_simp [hx0, hx1]; ring

/-- Critical point at `z = a`: `φ'(a) = 0` (`mainNew.tex:1299`). -/
theorem deriv_spikeMap_eq_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    deriv (spikeMap a) (a : ℂ) = 0 := by
  have hd := hasDerivAt_spikeMap_of_mem_Ioo ha0 ha1 ⟨ha0, ha1⟩
  simpa using hd.deriv

/-- At `z = a`, `spikeMap a a = a` (the tip of the spike `Σ(a)`). -/
@[simp]
theorem spikeMap_at_tip (a : ℝ) : spikeMap a (a : ℂ) = (a : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [spikeMap]
  rcases eq_or_ne (1 - a) 0 with h1a | h1a
  · have : a = 1 := by linarith
    subst this; simp [spikeMap]
  have h1 : ((1 - a : ℝ) : ℂ) / (1 - (a : ℂ)) = 1 := by
    rw [show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring,
      div_self (Complex.ofReal_ne_zero.mpr h1a)]
  have h2 : (a : ℂ) / (a : ℂ) = 1 := div_self (Complex.ofReal_ne_zero.mpr ha0)
  simp [spikeMap, h2]

/-! ### Bipolar Angle Coordinates and Bijectivity `ℍ⁻ → 𝒱 \ Σ(a)` -/

private lemma arg_mem_Ioo_zero_pi_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    w.arg ∈ Ioo 0 Real.pi := by
  have hnn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw.le
  have hne : w.arg ≠ 0 := fun h => by
    have := (Complex.arg_eq_zero_iff.mp h).2
    linarith
  have hlt : w.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  exact ⟨lt_of_le_of_ne hnn hne.symm, hlt⟩

private lemma spikeMap_re_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ}
    (hz : z ∈ lowerHalfPlaneSet) :
    (spikeMap a z).re = a + (1 / Real.pi) *
      ((1 - a) * (1 - z).arg + a * z.arg) := by
  have h1 : (((1 - a : ℝ) : ℂ) / (1 - z)).arg = -(1 - z).arg := by
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have him : 0 < (1 - z).im := by
      simp only [sub_im, one_im, zero_sub]
      linarith [mem_lowerHalfPlaneSet_iff.mp hz]
    have harg_pos : (1 - z).arg ∈ Ioo 0 Real.pi := arg_mem_Ioo_zero_pi_of_im_pos him
    rw [div_eq_mul_inv, Complex.arg_mul (Complex.ofReal_ne_zero.mpr h1a.ne')
      (inv_ne_zero fun h => by simp [h] at him)]
    · rw [Complex.arg_ofReal_of_nonneg h1a.le, zero_add, Complex.arg_inv]
      simp [harg_pos.2.ne]
    · rw [Complex.arg_ofReal_of_nonneg h1a.le, zero_add, Complex.arg_inv]
      simp only [harg_pos.2.ne, ↓reduceIte]
      exact ⟨by linarith [harg_pos.2], by linarith [harg_pos.1, Real.pi_pos]⟩
  have h2 : (z / (a : ℂ)).arg = z.arg := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.arg_mul_real (inv_pos.mpr ha0)]
  rw [spikeMap_def]
  have hm1 : (((1 - a : ℝ) : ℂ) * Complex.log (((1 - a : ℝ) : ℂ) / (1 - z))).im =
      -(1 - a) * (1 - z).arg := by
    rw [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.log_im, h1]
    ring
  have hm2 : ((a : ℂ) * Complex.log (z / (a : ℂ))).im = a * z.arg := by
    rw [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.log_im, h2]
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, div_ofReal_re, Complex.I_re,
    div_ofReal_im, Complex.I_im, sub_im, hm1, hm2]
  ring

private lemma spikeMap_im_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ} :
    (spikeMap a z).im = (1 / Real.pi) *
      ((1 - a) * Real.log ((1 - a) / ‖1 - z‖) - a * Real.log (‖z‖ / a)) := by
  rw [spikeMap_def]
  simp only [add_im, ofReal_im, zero_add, mul_im, div_ofReal_re, Complex.I_re, div_ofReal_im,
    Complex.I_im, zero_mul, sub_re, mul_re, Complex.log_re, ofReal_re, ofReal_im,
    Complex.log_im, sub_zero]
  have hn1 : ‖((1 - a : ℝ) : ℂ) / (1 - z)‖ = (1 - a) / ‖1 - z‖ := by
    rw [norm_div, Complex.norm_of_nonneg (sub_pos.mpr ha1).le]
  have hn2 : ‖z / (a : ℂ)‖ = ‖z‖ / a := by
    rw [norm_div, Complex.norm_of_nonneg ha0.le]
  rw [hn1, hn2]
  ring

private lemma spike_bipolar_angles {z : ℂ} (hz : z ∈ lowerHalfPlaneSet) :
    let θ₁ := (1 - z).arg
    let θ₂ := -z.arg
    θ₁ ∈ Ioo 0 Real.pi ∧ θ₂ ∈ Ioo 0 Real.pi ∧ θ₁ + θ₂ < Real.pi ∧
      ‖z‖ = Real.sin θ₁ / Real.sin (θ₁ + θ₂) ∧
      ‖1 - z‖ = Real.sin θ₂ / Real.sin (θ₁ + θ₂) ∧
      z = ((Real.sin θ₁ / Real.sin (θ₁ + θ₂) : ℝ) : ℂ) * Complex.exp (-θ₂ * Complex.I) := by
  have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
  have h1z_im : 0 < (1 - z).im := by simp only [sub_im, one_im, zero_sub]; linarith
  have hθ1 : (1 - z).arg ∈ Ioo 0 Real.pi := arg_mem_Ioo_zero_pi_of_im_pos h1z_im
  have harg_neg : z.arg ∈ Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg z, Complex.arg_neg_iff.mpr hz_im⟩
  have hθ2 : -z.arg ∈ Ioo 0 Real.pi := ⟨neg_pos.mpr harg_neg.2, neg_lt.mp harg_neg.1⟩
  have hz_ne : z ≠ 0 := fun h => by simp [h] at hz_im
  have hre_sum : ‖z‖ * Real.cos (-z.arg) + ‖1 - z‖ * Real.cos (1 - z).arg = 1 := by
    have := congrArg Complex.re (show z + (1 - z) = 1 by ring)
    rw [add_re, one_re] at this
    have hz_re : z.re = ‖z‖ * Real.cos (-z.arg) := by
      rw [Real.cos_neg, Complex.norm_mul_cos_arg]
    have h1z_re : (1 - z).re = ‖1 - z‖ * Real.cos (1 - z).arg :=
      (Complex.norm_mul_cos_arg (1 - z)).symm
    linarith
  have him_sum : ‖1 - z‖ * Real.sin (1 - z).arg = ‖z‖ * Real.sin (-z.arg) := by
    have := congrArg Complex.im (show z + (1 - z) = 1 by ring)
    rw [add_im, one_im] at this
    have hz_im' : z.im = -(‖z‖ * Real.sin (-z.arg)) := by
      rw [Real.sin_neg, mul_neg, neg_neg, Complex.norm_mul_sin_arg]
    have h1z_im' : (1 - z).im = ‖1 - z‖ * Real.sin (1 - z).arg :=
      (Complex.norm_mul_sin_arg (1 - z)).symm
    linarith
  have hs1 : 0 < Real.sin (1 - z).arg := Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2
  have hs2 : 0 < Real.sin (-z.arg) := Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
  have hsin_sum : ‖z‖ * Real.sin ((1 - z).arg + (-z.arg)) = Real.sin (1 - z).arg := by
    calc ‖z‖ * Real.sin ((1 - z).arg + (-z.arg))
        = ‖z‖ * (Real.sin (1 - z).arg * Real.cos (-z.arg) +
            Real.cos (1 - z).arg * Real.sin (-z.arg)) := by rw [Real.sin_add]
      _ = (‖z‖ * Real.cos (-z.arg)) * Real.sin (1 - z).arg +
            (‖z‖ * Real.sin (-z.arg)) * Real.cos (1 - z).arg := by ring
      _ = (‖z‖ * Real.cos (-z.arg)) * Real.sin (1 - z).arg +
            (‖1 - z‖ * Real.sin (1 - z).arg) * Real.cos (1 - z).arg := by rw [him_sum]
      _ = (‖z‖ * Real.cos (-z.arg) + ‖1 - z‖ * Real.cos (1 - z).arg) *
            Real.sin (1 - z).arg := by ring
      _ = Real.sin (1 - z).arg := by rw [hre_sum, one_mul]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hs_sum_pos : 0 < Real.sin ((1 - z).arg + (-z.arg)) := by
    nlinarith [hsin_sum, hs1, hz_pos]
  have hsum_lt_pi : (1 - z).arg + (-z.arg) < Real.pi := by
    by_contra hge
    push Not at hge
    have hlt2 : (1 - z).arg + (-z.arg) < 2 * Real.pi := by linarith [hθ1.2, hθ2.2]
    have hnonpos : Real.sin ((1 - z).arg + (-z.arg)) ≤ 0 := by
      rw [show (1 - z).arg + (-z.arg) = ((1 - z).arg + (-z.arg) - Real.pi) + Real.pi by ring,
        Real.sin_add_pi, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  have hnz : ‖z‖ = Real.sin (1 - z).arg / Real.sin ((1 - z).arg + (-z.arg)) :=
    (eq_div_iff hs_sum_pos.ne').mpr hsin_sum
  have hn1z : ‖1 - z‖ = Real.sin (-z.arg) / Real.sin ((1 - z).arg + (-z.arg)) := by
    have : ‖1 - z‖ * Real.sin (1 - z).arg =
        (Real.sin (-z.arg) / Real.sin ((1 - z).arg + (-z.arg))) * Real.sin (1 - z).arg := by
      rw [him_sum, hnz]; ring
    exact mul_right_cancel₀ hs1.ne' this
  have hz_polar : z = ((Real.sin (1 - z).arg / Real.sin ((1 - z).arg + (-z.arg)) : ℝ) : ℂ) *
      Complex.exp (-↑(-z.arg) * Complex.I) := by
    rw [← hnz]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    congr 2
    simp [mul_comm]
  exact ⟨hθ1, hθ2, hsum_lt_pi, hnz, hn1z, hz_polar⟩

private lemma sin_div_strictAntiOn :
    StrictAntiOn (fun u : ℝ => Real.sin u / u) (Ioc 0 Real.pi) := by
  let g : ℝ → ℝ := fun t => Real.cos t * t - Real.sin t
  have hg_deriv : ∀ t, HasDerivAt g (-t * Real.sin t) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.cos s * s) (-Real.sin t * t + Real.cos t * 1) t :=
      (Real.hasDerivAt_cos t).mul (hasDerivAt_id t)
    have h2 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hg_neg : ∀ t ∈ Ioo 0 Real.pi, g t < 0 := fun t ht => by
    have hcont : ContinuousOn g (Icc 0 t) :=
      ((Real.continuous_cos.mul continuous_id).sub Real.continuous_sin).continuousOn
    have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt g (-s * Real.sin s) s := fun s _ => hg_deriv s
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g (fun s => -s * Real.sin s)
      ht.1 hcont hderiv
    have hg0 : g 0 = 0 := by simp [g]
    have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans ht.2)
    have hneg_slope : -c * Real.sin c < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc.1) hsin_c
    rw [hg0, sub_zero, sub_zero] at hce
    have hlt : g t / t < 0 := hce.symm ▸ hneg_slope
    have hprod := mul_neg_of_neg_of_pos hlt ht.1
    rwa [div_mul_cancel₀ (g t) ht.1.ne'] at hprod
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi) ?_ ?_
  · intro t ht
    exact (Real.continuous_sin.continuousAt.div continuousAt_id ht.1.ne').continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    have hd : HasDerivAt (fun x : ℝ => Real.sin x / x)
        ((Real.cos t * t - Real.sin t) / t ^ 2) t :=
      ((Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht.1.ne').congr_deriv (by dsimp; ring)
    rw [hd.deriv]
    exact div_neg_of_neg_of_pos (hg_neg t ht) (sq_pos_of_pos ht.1)

/-- `spikeMap a` maps `lowerHalfPlaneSet` into `infiniteStrip \ spikeSet a`. -/
theorem mapsTo_spikeMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    MapsTo (spikeMap a) lowerHalfPlaneSet (infiniteStrip \ spikeSet a) := by
  intro z hz
  obtain ⟨hθ1, hθ2, hsum, hnz, hn1z, _⟩ := spike_bipolar_angles hz
  have hre : (spikeMap a z).re = a * (1 - (-z.arg) / Real.pi) +
      (1 - a) * ((1 - z).arg / Real.pi) := by
    rw [spikeMap_re_eq ha0 ha1 hz]
    field_simp [Real.pi_ne_zero]; ring
  have h1 : (1 - z).arg / Real.pi ∈ Ioo 0 1 :=
    ⟨div_pos hθ1.1 Real.pi_pos, (div_lt_one Real.pi_pos).mpr hθ1.2⟩
  have h2 : 1 - (-z.arg) / Real.pi ∈ Ioo 0 1 := by
    have := div_pos hθ2.1 Real.pi_pos
    have := (div_lt_one Real.pi_pos).mpr hθ2.2
    exact ⟨by linarith, by linarith⟩
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hre_pos : 0 < (spikeMap a z).re := by rw [hre]; nlinarith [h1.1, h2.1]
  have hre_lt1 : (spikeMap a z).re < 1 := by rw [hre]; nlinarith [h1.2, h2.2]
  refine ⟨⟨hre_pos, hre_lt1⟩, fun hspike => ?_⟩
  have hre_a : (spikeMap a z).re = a := hspike.1
  have him_a : 0 ≤ (spikeMap a z).im := hspike.2
  have hbal : (1 - a) * (1 - z).arg = a * (-z.arg) := by
    rw [spikeMap_re_eq ha0 ha1 hz] at hre_a
    have hmul : (1 / Real.pi) * ((1 - a) * (1 - z).arg + a * z.arg) = 0 := by linarith
    have h0 : (1 - a) * (1 - z).arg + a * z.arg = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero Real.pi_ne_zero)
    linarith
  let t : ℝ := (1 - z).arg + (-z.arg)
  have ht_pos : 0 < t := add_pos hθ1.1 hθ2.1
  have hθ1_eq : (1 - z).arg = a * t := by dsimp [t]; linarith
  have hθ2_eq : -z.arg = (1 - a) * t := by dsimp [t]; linarith
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos hsum
  have hsin_1 : 0 < Real.sin (a * t) := hθ1_eq ▸ Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2
  have hsin_2 : 0 < Real.sin ((1 - a) * t) := hθ2_eq ▸ Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
  have hlt1 : Real.sin t / t < Real.sin (a * t) / (a * t) :=
    sin_div_strictAntiOn ⟨mul_pos ha0 ht_pos, (hθ1_eq ▸ hθ1.2).le⟩ ⟨ht_pos, hsum.le⟩
      (by nlinarith)
  have hlt2 : Real.sin t / t < Real.sin ((1 - a) * t) / ((1 - a) * t) :=
    sin_div_strictAntiOn ⟨mul_pos h1a ht_pos, (hθ2_eq ▸ hθ2.2).le⟩ ⟨ht_pos, hsum.le⟩
      (by nlinarith)
  have hlog1 : Real.log (Real.sin t / t) < Real.log (Real.sin (a * t) / (a * t)) :=
    Real.log_lt_log (div_pos hsin_t ht_pos) hlt1
  have hlog2 : Real.log (Real.sin t / t) < Real.log (Real.sin ((1 - a) * t) / ((1 - a) * t)) :=
    Real.log_lt_log (div_pos hsin_t ht_pos) hlt2
  have hcomb : Real.log (Real.sin t / t) <
      a * Real.log (Real.sin (a * t) / (a * t)) +
        (1 - a) * Real.log (Real.sin ((1 - a) * t) / ((1 - a) * t)) := by
    nlinarith
  have him_expr : (spikeMap a z).im = (1 / Real.pi) *
      (Real.log (Real.sin t / t) - (a * Real.log (Real.sin (a * t) / (a * t)) +
        (1 - a) * Real.log (Real.sin ((1 - a) * t) / ((1 - a) * t)))) := by
    rw [spikeMap_im_eq ha0 ha1, hnz, hn1z]
    change (1 / Real.pi) * ((1 - a) * Real.log ((1 - a) / (Real.sin (-z.arg) / Real.sin t)) -
      a * Real.log ((Real.sin (1 - z).arg / Real.sin t) / a)) = _
    rw [hθ1_eq, hθ2_eq]
    have hr1 : (1 - a) / (Real.sin ((1 - a) * t) / Real.sin t) =
        ((1 - a) * Real.sin t) / Real.sin ((1 - a) * t) := by
      field_simp [hsin_t.ne', hsin_2.ne']
    have hr2 : (Real.sin (a * t) / Real.sin t) / a =
        Real.sin (a * t) / (a * Real.sin t) := by
      field_simp [hsin_t.ne', ha0.ne']
    rw [hr1, hr2, Real.log_div (mul_pos h1a hsin_t).ne' hsin_2.ne',
      Real.log_div hsin_1.ne' (mul_pos ha0 hsin_t).ne',
      Real.log_mul h1a.ne' hsin_t.ne', Real.log_mul ha0.ne' hsin_t.ne',
      Real.log_div hsin_t.ne' ht_pos.ne',
      Real.log_div hsin_1.ne' (mul_pos ha0 ht_pos).ne',
      Real.log_div hsin_2.ne' (mul_pos h1a ht_pos).ne',
      Real.log_mul ha0.ne' ht_pos.ne', Real.log_mul h1a.ne' ht_pos.ne']
    ring
  have him_neg : (spikeMap a z).im < 0 := by
    rw [him_expr]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr Real.pi_pos) (sub_neg.mpr hcomb)
  linarith

private noncomputable def spikeTMin (a x : ℝ) : ℝ :=
  max (Real.pi * (a - x) / a) (Real.pi * (x - a) / (1 - a))

private noncomputable def spikeTheta1 (a x t : ℝ) : ℝ :=
  a * t + Real.pi * (x - a)

private noncomputable def spikeTheta2 (a x t : ℝ) : ℝ :=
  (1 - a) * t - Real.pi * (x - a)

private noncomputable def spikeZ (a x t : ℝ) : ℂ :=
  ((Real.sin (spikeTheta1 a x t) / Real.sin t : ℝ) : ℂ) *
    Complex.exp (-(spikeTheta2 a x t : ℂ) * Complex.I)

private noncomputable def spikeImVal (a x t : ℝ) : ℝ :=
  (1 / Real.pi) * ((1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin t) -
    (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
    a * Real.log (Real.sin (spikeTheta1 a x t)))

private lemma spikeTMin_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    0 ≤ spikeTMin a x := by
  dsimp [spikeTMin]
  rcases le_total x a with h | h
  · exact le_trans (div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)) ha0.le)
      (le_max_left _ _)
  · exact le_trans (div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)) (sub_pos.mpr ha1).le)
      (le_max_right _ _)

private lemma spikeTMin_lt_pi {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    spikeTMin a x < Real.pi := by
  dsimp [spikeTMin]
  refine max_lt ?_ ?_
  · rw [div_lt_iff₀ ha0]; nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ (sub_pos.mpr ha1)]; nlinarith [Real.pi_pos]

private lemma spikeTheta_mem_Ioo {a x t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (_hx0 : 0 < x) (_hx1 : x < 1) (ht : t ∈ Ioo (spikeTMin a x) Real.pi) :
    spikeTheta1 a x t ∈ Ioo 0 Real.pi ∧ spikeTheta2 a x t ∈ Ioo 0 Real.pi := by
  dsimp [spikeTMin] at ht
  have ht1 : Real.pi * (a - x) / a < t := (le_max_left _ _).trans_lt ht.1
  have ht2 : Real.pi * (x - a) / (1 - a) < t := (le_max_right _ _).trans_lt ht.1
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hpos1 : 0 < spikeTheta1 a x t := by
    dsimp [spikeTheta1]
    have hmul := (div_lt_iff₀ ha0).mp ht1
    linarith
  have hpos2 : 0 < spikeTheta2 a x t := by
    dsimp [spikeTheta2]
    have hmul := (div_lt_iff₀ h1a).mp ht2
    linarith
  have hsum : spikeTheta1 a x t + spikeTheta2 a x t = t := by
    dsimp [spikeTheta1, spikeTheta2]; ring
  exact ⟨⟨hpos1, by linarith [ht.2]⟩, ⟨hpos2, by linarith [ht.2]⟩⟩

private lemma spikeImVal_eq_of_angles {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ}
    (hz : z ∈ lowerHalfPlaneSet) :
    (spikeMap a z).im =
      spikeImVal a (spikeMap a z).re ((1 - z).arg + (-z.arg)) := by
  obtain ⟨hθ1, hθ2, hsum, hnz, hn1z, _⟩ := spike_bipolar_angles hz
  let x := (spikeMap a z).re
  let t := (1 - z).arg + (-z.arg)
  have hbal : (1 - a) * (1 - z).arg - a * (-z.arg) = Real.pi * (x - a) := by
    dsimp [x]
    rw [spikeMap_re_eq ha0 ha1 hz]
    field_simp [Real.pi_ne_zero]; ring
  have h1_eq : spikeTheta1 a x t = (1 - z).arg := by
    dsimp [spikeTheta1, t]; linarith
  have h2_eq : spikeTheta2 a x t = -z.arg := by
    dsimp [spikeTheta2, t]; linarith
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (add_pos hθ1.1 hθ2.1) hsum
  have hsin_1 : 0 < Real.sin (1 - z).arg := Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2
  have hsin_2 : 0 < Real.sin (-z.arg) := Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rw [spikeMap_im_eq ha0 ha1, hnz, hn1z]
  dsimp [spikeImVal]
  rw [h1_eq, h2_eq]
  change (1 / Real.pi) * ((1 - a) * Real.log ((1 - a) / (Real.sin (-z.arg) / Real.sin t)) -
    a * Real.log ((Real.sin (1 - z).arg / Real.sin t) / a)) = _
  have hr1 : (1 - a) / (Real.sin (-z.arg) / Real.sin t) =
      ((1 - a) * Real.sin t) / Real.sin (-z.arg) := by
    field_simp [hsin_t.ne', hsin_2.ne']
  have hr2 : (Real.sin (1 - z).arg / Real.sin t) / a =
      Real.sin (1 - z).arg / (a * Real.sin t) := by
    field_simp [hsin_t.ne', ha0.ne']
  rw [hr1, hr2, Real.log_div (mul_pos h1a hsin_t).ne' hsin_2.ne',
    Real.log_div hsin_1.ne' (mul_pos ha0 hsin_t).ne',
    Real.log_mul h1a.ne' hsin_t.ne', Real.log_mul ha0.ne' hsin_t.ne']
  ring

private lemma spikeZ_mem_and_eval {a x t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hx1 : x < 1) (ht : t ∈ Ioo (spikeTMin a x) Real.pi) :
    spikeZ a x t ∈ lowerHalfPlaneSet ∧
      (1 - spikeZ a x t).arg = spikeTheta1 a x t ∧
      -(spikeZ a x t).arg = spikeTheta2 a x t ∧
      spikeMap a (spikeZ a x t) = (x : ℂ) + (spikeImVal a x t : ℂ) * Complex.I := by
  obtain ⟨hθ1, hθ2⟩ := spikeTheta_mem_Ioo ha0 ha1 hx0 hx1 ht
  have ht_pos : 0 < t := (spikeTMin_nonneg ha0 ha1 x).trans_lt ht.1
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht.2
  have hsin_1 : 0 < Real.sin (spikeTheta1 a x t) := Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2
  have hsin_2 : 0 < Real.sin (spikeTheta2 a x t) := Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
  set θ₁ := spikeTheta1 a x t
  set θ₂ := spikeTheta2 a x t
  have hsum : θ₁ + θ₂ = t := by dsimp [θ₁, θ₂, spikeTheta1, spikeTheta2]; ring
  have hr_pos : 0 < Real.sin θ₁ / Real.sin t := div_pos hsin_1 hsin_t
  have hZ_eq : spikeZ a x t =
      ((Real.sin θ₁ / Real.sin t : ℝ) : ℂ) * Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) := by
    dsimp [spikeZ, θ₁, θ₂]
    congr 2; push_cast; ring
  have hz_im : (spikeZ a x t).im < 0 := by
    rw [hZ_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    exact mul_neg_of_pos_of_neg hr_pos (neg_lt_zero.mpr hsin_2)
  have hz_mem : spikeZ a x t ∈ lowerHalfPlaneSet := mem_lowerHalfPlaneSet_iff.mpr hz_im
  have hz_arg : -(spikeZ a x t).arg = θ₂ := by
    rw [hZ_eq, Complex.arg_real_mul _ hr_pos, Complex.arg_exp_mul_I]
    have hIoc : -θ₂ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hθ2.2], by linarith [hθ2.1, Real.pi_pos]⟩
    rw [toIocMod_eq_self Real.two_pi_pos |>.mpr hIoc, neg_neg]
  have h1z_eq : 1 - spikeZ a x t =
      ((Real.sin θ₂ / Real.sin t : ℝ) : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    rw [hZ_eq]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      have hs : Real.sin t = Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂ := by
        rw [← hsum, Real.sin_add]
      field_simp [hsin_t.ne']
      linarith
    · rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      ring
  have h1z_arg : (1 - spikeZ a x t).arg = θ₁ := by
    rw [h1z_eq, Complex.arg_real_mul _ (div_pos hsin_2 hsin_t), Complex.arg_exp_mul_I]
    have hIoc : θ₁ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hθ1.1, Real.pi_pos], by linarith [hθ1.2, Real.pi_pos]⟩
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr hIoc
  have hre_map : (spikeMap a (spikeZ a x t)).re = x := by
    rw [spikeMap_re_eq ha0 ha1 hz_mem, h1z_arg, show (spikeZ a x t).arg = -θ₂ by linarith]
    dsimp [θ₁, θ₂, spikeTheta1, spikeTheta2]
    field_simp [Real.pi_ne_zero]; ring
  have him_map : (spikeMap a (spikeZ a x t)).im = spikeImVal a x t := by
    rw [spikeImVal_eq_of_angles ha0 ha1 hz_mem, hre_map, h1z_arg, hz_arg, hsum]
  exact ⟨hz_mem, h1z_arg, hz_arg, Complex.ext (by simp [hre_map]) (by simp [him_map])⟩

private lemma strictAntiOn_spikeImVal {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    StrictAntiOn (spikeImVal a x) (Ioo (spikeTMin a x) Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro t ht
    obtain ⟨hθ1, hθ2⟩ := spikeTheta_mem_Ioo ha0 ha1 hx0 hx1 ht
    have ht_pos : 0 < t := (spikeTMin_nonneg ha0 ha1 x).trans_lt ht.1
    have hsin_t : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht.2).ne'
    have hsin_1 : Real.sin (spikeTheta1 a x t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2).ne'
    have hsin_2 : Real.sin (spikeTheta2 a x t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2).ne'
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt (fun s => (1 / Real.pi) * ((1 - a) * Real.log (1 - a) + a * Real.log a +
      Real.log (Real.sin s) - (1 - a) * Real.log (Real.sin ((1 - a) * s - Real.pi * (x - a))) -
      a * Real.log (Real.sin (a * s + Real.pi * (x - a))))) t
    fun_prop (disch := assumption)
  · intro t ht
    rw [interior_Ioo] at ht
    obtain ⟨hθ1, hθ2⟩ := spikeTheta_mem_Ioo ha0 ha1 hx0 hx1 ht
    have ht_pos : 0 < t := (spikeTMin_nonneg ha0 ha1 x).trans_lt ht.1
    have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht.2
    have hsin_1 : 0 < Real.sin (spikeTheta1 a x t) := Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2
    have hsin_2 : 0 < Real.sin (spikeTheta2 a x t) := Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
    have hd_t : HasDerivAt (fun s => Real.log (Real.sin s)) (Real.cos t / Real.sin t) t :=
      (Real.hasDerivAt_sin t).log hsin_t.ne'
    have hd_1 : HasDerivAt (fun s => Real.log (Real.sin (spikeTheta1 a x s)))
        (a * Real.cos (spikeTheta1 a x t) / Real.sin (spikeTheta1 a x t)) t := by
      have hlin : HasDerivAt (fun s => spikeTheta1 a x s) a t := by
        simpa [spikeTheta1] using ((hasDerivAt_id t).const_mul a).add_const (Real.pi * (x - a))
      have hs : HasDerivAt (fun s => Real.sin (spikeTheta1 a x s))
          (Real.cos (spikeTheta1 a x t) * a) t :=
        (Real.hasDerivAt_sin (spikeTheta1 a x t)).comp t hlin
      refine (hs.log hsin_1.ne').congr_deriv ?_
      ring
    have hd_2 : HasDerivAt (fun s => Real.log (Real.sin (spikeTheta2 a x s)))
        ((1 - a) * Real.cos (spikeTheta2 a x t) / Real.sin (spikeTheta2 a x t)) t := by
      have hlin : HasDerivAt (fun s => spikeTheta2 a x s) (1 - a) t := by
        simpa [spikeTheta2] using
          ((hasDerivAt_id t).const_mul (1 - a)).sub_const (Real.pi * (x - a))
      have hs : HasDerivAt (fun s => Real.sin (spikeTheta2 a x s))
          (Real.cos (spikeTheta2 a x t) * (1 - a)) t :=
        (Real.hasDerivAt_sin (spikeTheta2 a x t)).comp t hlin
      refine (hs.log hsin_2.ne').congr_deriv ?_
      ring
    have hd_all : HasDerivAt (spikeImVal a x)
        ((1 / Real.pi) * (Real.cos t / Real.sin t -
          (1 - a) * ((1 - a) * Real.cos (spikeTheta2 a x t) / Real.sin (spikeTheta2 a x t)) -
          a * (a * Real.cos (spikeTheta1 a x t) / Real.sin (spikeTheta1 a x t)))) t := by
      have hcomb := (((hd_t.const_add ((1 - a) * Real.log (1 - a) + a * Real.log a)).sub
        (hd_2.const_mul (1 - a))).sub (hd_1.const_mul a)).const_mul (1 / Real.pi)
      refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · rfl
      · ring
    rw [hd_all.deriv]
    set X := Real.cos (spikeTheta1 a x t) * Real.sin (spikeTheta2 a x t)
    set Y := Real.sin (spikeTheta1 a x t) * Real.cos (spikeTheta2 a x t)
    set Z := Real.sin (spikeTheta1 a x t) * Real.sin (spikeTheta2 a x t)
    have hsum : spikeTheta1 a x t + spikeTheta2 a x t = t := by
      dsimp [spikeTheta1, spikeTheta2]; ring
    have hsin_add : Real.sin t = X + Y := by
      dsimp [X, Y]; nth_rw 1 [← hsum]; rw [Real.sin_add]; ring
    have hcos_add :
        Real.cos t = Real.cos (spikeTheta1 a x t) * Real.cos (spikeTheta2 a x t) - Z := by
      dsimp [Z]; nth_rw 1 [← hsum]; rw [Real.cos_add]
    have hnum_id : Z * Real.cos t -
        (1 - a) ^ 2 * Real.cos (spikeTheta2 a x t) * Real.sin (spikeTheta1 a x t) * Real.sin t -
        a ^ 2 * Real.cos (spikeTheta1 a x t) * Real.sin (spikeTheta2 a x t) * Real.sin t =
        -((a * X - (1 - a) * Y) ^ 2 + Z ^ 2) := by
      have hZ_cos : Z * Real.cos t = X * Y - Z ^ 2 := by
        rw [hcos_add]; dsimp [X, Y, Z]; ring
      rw [hZ_cos, hsin_add]
      dsimp [X, Y, Z]
      ring
    have hZ_pos : 0 < Z := mul_pos hsin_1 hsin_2
    have hquot : Real.cos t / Real.sin t -
        (1 - a) * ((1 - a) * Real.cos (spikeTheta2 a x t) / Real.sin (spikeTheta2 a x t)) -
        a * (a * Real.cos (spikeTheta1 a x t) / Real.sin (spikeTheta1 a x t)) =
        -((a * X - (1 - a) * Y) ^ 2 + Z ^ 2) / (Z * Real.sin t) := by
      rw [eq_div_iff (mul_pos hZ_pos hsin_t).ne']
      calc (Real.cos t / Real.sin t -
            (1 - a) * ((1 - a) * Real.cos (spikeTheta2 a x t) / Real.sin (spikeTheta2 a x t)) -
            a * (a * Real.cos (spikeTheta1 a x t) / Real.sin (spikeTheta1 a x t))) *
              (Z * Real.sin t)
          = Z * Real.cos t -
              (1 - a) ^ 2 * Real.cos (spikeTheta2 a x t) * Real.sin (spikeTheta1 a x t) *
                Real.sin t -
              a ^ 2 * Real.cos (spikeTheta1 a x t) * Real.sin (spikeTheta2 a x t) *
                Real.sin t := by
            dsimp [Z]; field_simp [hsin_t.ne', hsin_1.ne', hsin_2.ne']
        _ = -((a * X - (1 - a) * Y) ^ 2 + Z ^ 2) := hnum_id
    rw [hquot]
    have hpos_num : 0 < (a * X - (1 - a) * Y) ^ 2 + Z ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr Real.pi_pos)
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_num) (mul_pos hZ_pos hsin_t))

/-- `spikeMap a` is injective on `lowerHalfPlaneSet`. -/
theorem injOn_spikeMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    InjOn (spikeMap a) lowerHalfPlaneSet := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hx_mem := mapsTo_spikeMap ha0 ha1 hz₁
  let x := (spikeMap a z₁).re
  have hx0 : 0 < x := hx_mem.1.1
  have hx1 : x < 1 := hx_mem.1.2
  obtain ⟨h1_1, h1_2, h1_sum, _, _, hz1_eq⟩ := spike_bipolar_angles hz₁
  obtain ⟨h2_1, h2_2, h2_sum, _, _, hz2_eq⟩ := spike_bipolar_angles hz₂
  let t₁ := (1 - z₁).arg + (-z₁.arg)
  let t₂ := (1 - z₂).arg + (-z₂.arg)
  have hre2 : (spikeMap a z₂).re = x := congrArg Complex.re heq.symm
  have hbal1 : (1 - a) * (1 - z₁).arg - a * (-z₁.arg) = Real.pi * (x - a) := by
    dsimp [x]; rw [spikeMap_re_eq ha0 ha1 hz₁]; field_simp [Real.pi_ne_zero]; ring
  have hbal2 : (1 - a) * (1 - z₂).arg - a * (-z₂.arg) = Real.pi * (x - a) := by
    rw [← hre2, spikeMap_re_eq ha0 ha1 hz₂]; field_simp [Real.pi_ne_zero]; ring
  have ht1_mem : t₁ ∈ Ioo (spikeTMin a x) Real.pi := by
    have ht1_eq1 : a * t₁ + Real.pi * (x - a) = (1 - z₁).arg := by dsimp [t₁]; linarith
    have ht1_eq2 : (1 - a) * t₁ - Real.pi * (x - a) = -z₁.arg := by dsimp [t₁]; linarith
    refine ⟨max_lt ?_ ?_, h1_sum⟩
    · rw [div_lt_iff₀ ha0]; linarith [h1_1.1]
    · rw [div_lt_iff₀ (sub_pos.mpr ha1)]; linarith [h1_2.1]
  have ht2_mem : t₂ ∈ Ioo (spikeTMin a x) Real.pi := by
    have ht2_eq1 : a * t₂ + Real.pi * (x - a) = (1 - z₂).arg := by dsimp [t₂]; linarith
    have ht2_eq2 : (1 - a) * t₂ - Real.pi * (x - a) = -z₂.arg := by dsimp [t₂]; linarith
    refine ⟨max_lt ?_ ?_, h2_sum⟩
    · rw [div_lt_iff₀ ha0]; linarith [h2_1.1]
    · rw [div_lt_iff₀ (sub_pos.mpr ha1)]; linarith [h2_2.1]
  have him1 := spikeImVal_eq_of_angles ha0 ha1 hz₁
  have him2 := spikeImVal_eq_of_angles ha0 ha1 hz₂
  have him_eq : spikeImVal a x t₁ = spikeImVal a x t₂ := by
    rw [← him1, ← hre2, ← him2]
    exact congrArg Complex.im heq
  have ht_eq : t₁ = t₂ :=
    (strictAntiOn_spikeImVal ha0 ha1 hx0 hx1).injOn ht1_mem ht2_mem him_eq
  have hsum_eq : (1 - z₁).arg + (-z₁.arg) = (1 - z₂).arg + (-z₂.arg) := ht_eq
  have ha1_eq : (1 - z₁).arg = (1 - z₂).arg := by
    have hdiff : ((1 - z₁).arg - (1 - z₂).arg) = 0 := by
      have h1 : (1 - a) * ((1 - z₁).arg - (1 - z₂).arg) - a * ((-z₁.arg) - (-z₂.arg)) = 0 := by
        linarith
      have h2 : (-z₁.arg) - (-z₂.arg) = -((1 - z₁).arg - (1 - z₂).arg) := by linarith
      rw [h2] at h1
      linarith
    linarith
  have ha2_eq : -z₁.arg = -z₂.arg := by linarith
  rw [hz1_eq, hz2_eq, ha1_eq, ha2_eq]

private lemma tendsto_spikeImVal_pi {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (spikeImVal a x) (𝓝[<] Real.pi) atBot := by
  have hth1 : Tendsto (spikeTheta1 a x) (𝓝[<] Real.pi) (𝓝 (Real.pi * x)) := by
    have hcont : Continuous (spikeTheta1 a x) := by unfold spikeTheta1; fun_prop
    have h0 : spikeTheta1 a x Real.pi = Real.pi * x := by dsimp [spikeTheta1]; ring
    have ht : Tendsto (spikeTheta1 a x) (𝓝[<] Real.pi) (𝓝 (spikeTheta1 a x Real.pi)) :=
      (hcont.tendsto Real.pi).mono_left nhdsWithin_le_nhds
    simpa [h0] using ht
  have hth2 : Tendsto (spikeTheta2 a x) (𝓝[<] Real.pi) (𝓝 (Real.pi * (1 - x))) := by
    have hcont : Continuous (spikeTheta2 a x) := by unfold spikeTheta2; fun_prop
    have h0 : spikeTheta2 a x Real.pi = Real.pi * (1 - x) := by dsimp [spikeTheta2]; ring
    have ht : Tendsto (spikeTheta2 a x) (𝓝[<] Real.pi) (𝓝 (spikeTheta2 a x Real.pi)) :=
      (hcont.tendsto Real.pi).mono_left nhdsWithin_le_nhds
    simpa [h0] using ht
  have hsin1_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (Real.pi * (1 - x)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr hx1))
      (by nlinarith [Real.pi_pos])
  have hsin_t : Tendsto (fun t => Real.sin t) (𝓝[<] Real.pi) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝 (Real.sin Real.pi)) :=
        (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds
      simpa [Real.sin_pi] using ht
    · filter_upwards [Ioo_mem_nhdsLT (spikeTMin_lt_pi ha0 ha1 hx0 hx1)] with t ht
      exact Real.sin_pos_of_pos_of_lt_pi ((spikeTMin_nonneg ha0 ha1 x).trans_lt ht.1) ht.2
  have hlog_t : Tendsto (fun t => Real.log (Real.sin t)) (𝓝[<] Real.pi) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsin_t
  have hrest : Tendsto (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a -
      (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
      a * Real.log (Real.sin (spikeTheta1 a x t))) (𝓝[<] Real.pi)
      (𝓝 ((1 - a) * Real.log (1 - a) + a * Real.log a -
        (1 - a) * Real.log (Real.sin (Real.pi * (1 - x))) -
        a * Real.log (Real.sin (Real.pi * x)))) := by
    refine Tendsto.sub (Tendsto.sub tendsto_const_nhds ?_) ?_
    · exact ((Real.continuousAt_log hsin2_pos.ne').tendsto.comp
        (Real.continuous_sin.continuousAt.tendsto.comp hth2)).const_mul (1 - a)
    · exact ((Real.continuousAt_log hsin1_pos.ne').tendsto.comp
        (Real.continuous_sin.continuousAt.tendsto.comp hth1)).const_mul a
  have hsum : Tendsto (fun t => ((1 - a) * Real.log (1 - a) + a * Real.log a +
      Real.log (Real.sin t) - (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
      a * Real.log (Real.sin (spikeTheta1 a x t)))) (𝓝[<] Real.pi) atBot := by
    have heq : (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin t) -
        (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
        a * Real.log (Real.sin (spikeTheta1 a x t))) =
        fun t => Real.log (Real.sin t) + ((1 - a) * Real.log (1 - a) + a * Real.log a -
          (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
          a * Real.log (Real.sin (spikeTheta1 a x t))) := by
      ext t; ring
    rw [heq]
    exact Tendsto.atBot_add hlog_t hrest
  exact hsum.const_mul_atBot (one_div_pos.mpr Real.pi_pos)

private lemma tendsto_spikeImVal_tMin_lt {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hxa : x < a) :
    Tendsto (spikeImVal a x) (𝓝[>] (spikeTMin a x)) atTop := by
  have htMin : spikeTMin a x = Real.pi * (a - x) / a := by
    dsimp [spikeTMin]; apply max_eq_left
    have h1 : 0 < Real.pi * (a - x) / a := div_pos (mul_pos Real.pi_pos (sub_pos.mpr hxa)) ha0
    have h2 : Real.pi * (x - a) / (1 - a) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hxa))
        (sub_pos.mpr ha1)
    linarith
  have htMin_pos : 0 < spikeTMin a x := by
    rw [htMin]; exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hxa)) ha0
  have htMin_lt : spikeTMin a x < Real.pi := spikeTMin_lt_pi ha0 ha1 hx0 (hxa.trans ha1)
  have hth2_lim : spikeTheta2 a x (spikeTMin a x) = Real.pi * (a - x) / a := by
    dsimp [spikeTheta2]; rw [htMin]; field_simp [ha0.ne']; ring
  have hsin_t : 0 < Real.sin (spikeTMin a x) := Real.sin_pos_of_pos_of_lt_pi htMin_pos htMin_lt
  have hsin_2 : 0 < Real.sin (spikeTheta2 a x (spikeTMin a x)) := by
    rw [hth2_lim]; exact htMin ▸ hsin_t
  have hth1 : Tendsto (fun t => Real.sin (spikeTheta1 a x t))
      (𝓝[>] (spikeTMin a x)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun t => Real.sin (spikeTheta1 a x t)) := by
        unfold spikeTheta1; fun_prop
      have h0 : Real.sin (spikeTheta1 a x (spikeTMin a x)) = 0 := by
        have : spikeTheta1 a x (spikeTMin a x) = 0 := by
          dsimp [spikeTheta1]; rw [htMin]; field_simp [ha0.ne']; ring
        simp [this]
      have ht : Tendsto (fun t => Real.sin (spikeTheta1 a x t))
          (𝓝[>] (spikeTMin a x)) (𝓝 (Real.sin (spikeTheta1 a x (spikeTMin a x)))) :=
        (hcont.tendsto (spikeTMin a x)).mono_left nhdsWithin_le_nhds
      simpa [h0] using ht
    · filter_upwards [Ioo_mem_nhdsGT htMin_lt] with t ht
      exact Real.sin_pos_of_pos_of_lt_pi
        (spikeTheta_mem_Ioo ha0 ha1 hx0 (hxa.trans ha1) ht).1.1
        (spikeTheta_mem_Ioo ha0 ha1 hx0 (hxa.trans ha1) ht).1.2
  have hneg_log1 : Tendsto (fun t => -(a * Real.log (Real.sin (spikeTheta1 a x t))))
      (𝓝[>] (spikeTMin a x)) atTop :=
    tendsto_neg_atBot_atTop.comp ((Real.tendsto_log_nhdsGT_zero.comp hth1).const_mul_atBot ha0)
  have hrest : Tendsto (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a +
      Real.log (Real.sin t) - (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)))
      (𝓝[>] (spikeTMin a x))
      (𝓝 ((1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin (spikeTMin a x)) -
        (1 - a) * Real.log (Real.sin (spikeTheta2 a x (spikeTMin a x))))) := by
    refine Tendsto.sub (Tendsto.add tendsto_const_nhds ?_) ?_
    · exact (Real.continuousAt_log hsin_t.ne').tendsto.comp
        (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · have hcont : Continuous (fun t => Real.sin (spikeTheta2 a x t)) := by
        unfold spikeTheta2; fun_prop
      exact ((Real.continuousAt_log hsin_2.ne').tendsto.comp
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).const_mul (1 - a)
  have hsum : Tendsto (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a +
      Real.log (Real.sin t) - (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
      a * Real.log (Real.sin (spikeTheta1 a x t))) (𝓝[>] (spikeTMin a x)) atTop := by
    have heq : (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin t) -
        (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
        a * Real.log (Real.sin (spikeTheta1 a x t))) =
        fun t => -(a * Real.log (Real.sin (spikeTheta1 a x t))) +
          ((1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin t) -
            (1 - a) * Real.log (Real.sin (spikeTheta2 a x t))) := by
      ext t; ring
    rw [heq]
    exact Tendsto.atTop_add hneg_log1 hrest
  exact hsum.const_mul_atTop (one_div_pos.mpr Real.pi_pos)

private lemma tendsto_spikeImVal_tMin_gt {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hax : a < x) (hx1 : x < 1) :
    Tendsto (spikeImVal a x) (𝓝[>] (spikeTMin a x)) atTop := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have htMin : spikeTMin a x = Real.pi * (x - a) / (1 - a) := by
    dsimp [spikeTMin]; apply max_eq_right
    have h1 : Real.pi * (a - x) / a < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hax)) ha0
    have h2 : 0 < Real.pi * (x - a) / (1 - a) :=
      div_pos (mul_pos Real.pi_pos (sub_pos.mpr hax)) h1a
    linarith
  have htMin_pos : 0 < spikeTMin a x := by
    rw [htMin]; exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hax)) h1a
  have htMin_lt : spikeTMin a x < Real.pi := spikeTMin_lt_pi ha0 ha1 (ha0.trans hax) hx1
  have hth1_lim : spikeTheta1 a x (spikeTMin a x) = Real.pi * (x - a) / (1 - a) := by
    dsimp [spikeTheta1]; rw [htMin]; field_simp [h1a.ne']; ring
  have hsin_t : 0 < Real.sin (spikeTMin a x) := Real.sin_pos_of_pos_of_lt_pi htMin_pos htMin_lt
  have hsin_1 : 0 < Real.sin (spikeTheta1 a x (spikeTMin a x)) := by
    rw [hth1_lim]; exact htMin ▸ hsin_t
  have hth2 : Tendsto (fun t => Real.sin (spikeTheta2 a x t))
      (𝓝[>] (spikeTMin a x)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun t => Real.sin (spikeTheta2 a x t)) := by
        unfold spikeTheta2; fun_prop
      have h0 : Real.sin (spikeTheta2 a x (spikeTMin a x)) = 0 := by
        have : spikeTheta2 a x (spikeTMin a x) = 0 := by
          dsimp [spikeTheta2]; rw [htMin]; field_simp [h1a.ne']; ring
        simp [this]
      have ht : Tendsto (fun t => Real.sin (spikeTheta2 a x t))
          (𝓝[>] (spikeTMin a x)) (𝓝 (Real.sin (spikeTheta2 a x (spikeTMin a x)))) :=
        (hcont.tendsto (spikeTMin a x)).mono_left nhdsWithin_le_nhds
      simpa [h0] using ht
    · filter_upwards [Ioo_mem_nhdsGT htMin_lt] with t ht
      exact Real.sin_pos_of_pos_of_lt_pi
        (spikeTheta_mem_Ioo ha0 ha1 (ha0.trans hax) hx1 ht).2.1
        (spikeTheta_mem_Ioo ha0 ha1 (ha0.trans hax) hx1 ht).2.2
  have hneg_log2 : Tendsto (fun t => -((1 - a) * Real.log (Real.sin (spikeTheta2 a x t))))
      (𝓝[>] (spikeTMin a x)) atTop :=
    tendsto_neg_atBot_atTop.comp ((Real.tendsto_log_nhdsGT_zero.comp hth2).const_mul_atBot h1a)
  have hrest : Tendsto (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a +
      Real.log (Real.sin t) - a * Real.log (Real.sin (spikeTheta1 a x t)))
      (𝓝[>] (spikeTMin a x))
      (𝓝 ((1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin (spikeTMin a x)) -
        a * Real.log (Real.sin (spikeTheta1 a x (spikeTMin a x))))) := by
    refine Tendsto.sub (Tendsto.add tendsto_const_nhds ?_) ?_
    · exact (Real.continuousAt_log hsin_t.ne').tendsto.comp
        (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · have hcont : Continuous (fun t => Real.sin (spikeTheta1 a x t)) := by
        unfold spikeTheta1; fun_prop
      exact ((Real.continuousAt_log hsin_1.ne').tendsto.comp
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).const_mul a
  have hsum : Tendsto (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a +
      Real.log (Real.sin t) - (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
      a * Real.log (Real.sin (spikeTheta1 a x t))) (𝓝[>] (spikeTMin a x)) atTop := by
    have heq : (fun t => (1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin t) -
        (1 - a) * Real.log (Real.sin (spikeTheta2 a x t)) -
        a * Real.log (Real.sin (spikeTheta1 a x t))) =
        fun t => -((1 - a) * Real.log (Real.sin (spikeTheta2 a x t))) +
          ((1 - a) * Real.log (1 - a) + a * Real.log a + Real.log (Real.sin t) -
            a * Real.log (Real.sin (spikeTheta1 a x t))) := by
      ext t; ring
    rw [heq]
    exact Tendsto.atTop_add hneg_log2 hrest
  exact hsum.const_mul_atTop (one_div_pos.mpr Real.pi_pos)

private lemma tendsto_sin_div_nhdsGT :
    Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def] at hd
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx)
  simpa [sub_zero, Real.sin_zero, div_eq_inv_mul] using hd.mono_left hle

private lemma tendsto_spikeImVal_tMin_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (spikeImVal a a) (𝓝[>] (spikeTMin a a)) (𝓝 0) := by
  have htMin0 : spikeTMin a a = 0 := by simp [spikeTMin]
  rw [htMin0]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h0 : Tendsto (fun t => Real.log (Real.sin t / t)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sin_div_nhdsGT
    simpa [Function.comp_def, Real.log_one] using hc
  have h1 : Tendsto (fun t => Real.log (Real.sin (a * t) / (a * t))) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => a * t) := continuous_const.mul continuous_id
        have ht : Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝 (a * 0)) :=
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using ht
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos ha0 ht
    have hc := ((Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sin_div_nhdsGT).comp hmul
    simpa [Function.comp_def, Real.log_one] using hc
  have h2 : Tendsto (fun t => Real.log (Real.sin ((1 - a) * t) / ((1 - a) * t)))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ => (1 - a) * t) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => (1 - a) * t) := continuous_const.mul continuous_id
        have ht : Tendsto (fun t : ℝ => (1 - a) * t) (𝓝[>] 0) (𝓝 ((1 - a) * 0)) :=
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using ht
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos h1a ht
    have hc := ((Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sin_div_nhdsGT).comp hmul
    simpa [Function.comp_def, Real.log_one] using hc
  have hcomb : Tendsto (fun t => (1 / Real.pi) * (Real.log (Real.sin t / t) -
      (1 - a) * Real.log (Real.sin ((1 - a) * t) / ((1 - a) * t)) -
      a * Real.log (Real.sin (a * t) / (a * t)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((h0.sub (h2.const_mul (1 - a))).sub (h1.const_mul a)).const_mul (1 / Real.pi)
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsin_1 : 0 < Real.sin (a * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ha0 ht.1) (by nlinarith [ht.1, ht.2, ha0, ha1])
  have hsin_2 : 0 < Real.sin ((1 - a) * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos h1a ht.1) (by nlinarith [ht.1, ht.2, ha0, ha1])
  dsimp [spikeImVal, spikeTheta1, spikeTheta2]
  simp only [sub_self, mul_zero, add_zero, sub_zero]
  rw [Real.log_div hsin_t.ne' ht.1.ne', Real.log_div hsin_1.ne' (mul_pos ha0 ht.1).ne',
    Real.log_div hsin_2.ne' (mul_pos h1a ht.1).ne', Real.log_mul ha0.ne' ht.1.ne',
    Real.log_mul h1a.ne' ht.1.ne']
  ring

/-- `spikeMap a` maps `lowerHalfPlaneSet` surjectively onto `infiniteStrip \ spikeSet a`. -/
theorem surjOn_spikeMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    SurjOn (spikeMap a) lowerHalfPlaneSet (infiniteStrip \ spikeSet a) := by
  intro w ⟨⟨hx0, hx1⟩, hnot_spike⟩
  set x := w.re
  set y := w.im
  have htMin_lt : spikeTMin a x < Real.pi := spikeTMin_lt_pi ha0 ha1 hx0 hx1
  have hpi_ev : ∀ᶠ t in 𝓝[<] Real.pi, spikeImVal a x t < y :=
    (tendsto_spikeImVal_pi ha0 ha1 hx0 hx1).eventually (eventually_lt_atBot y)
  have htMin_ev : ∀ᶠ t in 𝓝[>] (spikeTMin a x), y < spikeImVal a x t := by
    rcases lt_trichotomy x a with hxa | rfl | hax
    · exact (tendsto_spikeImVal_tMin_lt ha0 ha1 hx0 hxa).eventually (eventually_gt_atTop y)
    · have hy_neg : y < 0 := by
        by_contra hge
        exact hnot_spike ⟨rfl, not_lt.mp hge⟩
      exact (tendsto_spikeImVal_tMin_eq ha0 ha1).eventually (Ioi_mem_nhds hy_neg)
    · exact (tendsto_spikeImVal_tMin_gt ha0 ha1 hax hx1).eventually (eventually_gt_atTop y)
  obtain ⟨t₁, ht1_gt, ht1_mem⟩ := (htMin_ev.and (Ioo_mem_nhdsGT htMin_lt)).exists
  obtain ⟨t₂, ht2_lt, ht2_mem⟩ := (hpi_ev.and (Ioo_mem_nhdsLT ht1_mem.2)).exists
  have ht12 : t₁ ≤ t₂ := ht2_mem.1.le
  have hcont : ContinuousOn (spikeImVal a x) (Icc t₁ t₂) := fun t ht => by
    have ht_Ioo : t ∈ Ioo (spikeTMin a x) Real.pi :=
      ⟨ht1_mem.1.trans_le ht.1, ht.2.trans_lt ht2_mem.2⟩
    obtain ⟨hθ1, hθ2⟩ := spikeTheta_mem_Ioo ha0 ha1 hx0 hx1 ht_Ioo
    have ht_pos : 0 < t := (spikeTMin_nonneg ha0 ha1 x).trans_lt ht_Ioo.1
    have hsin_t : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_Ioo.2).ne'
    have hsin_1 : Real.sin (spikeTheta1 a x t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ1.1 hθ1.2).ne'
    have hsin_2 : Real.sin (spikeTheta2 a x t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2).ne'
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt (fun s => (1 / Real.pi) * ((1 - a) * Real.log (1 - a) + a * Real.log a +
      Real.log (Real.sin s) - (1 - a) * Real.log (Real.sin ((1 - a) * s - Real.pi * (x - a))) -
      a * Real.log (Real.sin (a * s + Real.pi * (x - a))))) t
    fun_prop (disch := assumption)
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc' ht12 hcont ⟨ht2_lt.le, ht1_gt.le⟩
  have ht_Ioo : t ∈ Ioo (spikeTMin a x) Real.pi :=
    ⟨ht1_mem.1.trans_le ht_Icc.1, ht_Icc.2.trans_lt ht2_mem.2⟩
  obtain ⟨hz_mem, _, _, heval⟩ := spikeZ_mem_and_eval ha0 ha1 hx0 hx1 ht_Ioo
  refine ⟨spikeZ a x t, hz_mem, ?_⟩
  rw [heval, ht_eq]
  exact Complex.re_add_im w

/-- **Bijectivity of the Spike Conformal Map (`mainNew.tex:1286`)**: `spikeMap a` is a conformal
bijection from `lowerHalfPlaneSet` onto `infiniteStrip \ spikeSet a`. -/
theorem bijOn_spikeMap {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    BijOn (spikeMap a) lowerHalfPlaneSet (infiniteStrip \ spikeSet a) :=
  ⟨mapsTo_spikeMap ha0 ha1, injOn_spikeMap ha0 ha1, surjOn_spikeMap ha0 ha1⟩

/-! ### Boundary Correspondences (`mainNew.tex:1299-1300`) and Edge Arcsine Measures -/

/-- On `(0, 1)`, `spikeMap a` takes values on the spike `spikeSet a = {a + i y : y ≥ 0}`
with strict positivity `0 < (spikeMap a x).im` whenever `x ≠ a`. -/
theorem spikeMap_ofReal_mem_spikeSet {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    spikeMap a (x : ℂ) ∈ spikeSet a ∧ (x ≠ a → 0 < (spikeMap a (x : ℂ)).im) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hdiv1 : ((1 - a : ℝ) : ℂ) / (1 - (x : ℂ)) = (((1 - a) / (1 - x) : ℝ) : ℂ) := by
    push_cast; ring
  have hdiv2 : (x : ℂ) / (a : ℂ) = ((x / a : ℝ) : ℂ) := by push_cast; ring
  have hlog1 : Complex.log (((1 - a : ℝ) : ℂ) / (1 - (x : ℂ))) =
      (Real.log ((1 - a) / (1 - x)) : ℂ) := by
    rw [hdiv1, Complex.ofReal_log (div_pos h1a h1x).le]
  have hlog2 : Complex.log ((x : ℂ) / (a : ℂ)) = (Real.log (x / a) : ℂ) := by
    rw [hdiv2, Complex.ofReal_log (div_pos hx.1 ha0).le]
  have hval : spikeMap a (x : ℂ) = (a : ℂ) +
      (((1 - a) * Real.log ((1 - a) / (1 - x)) - a * Real.log (x / a)) / Real.pi : ℝ) *
        Complex.I := by
    rw [spikeMap_def, hlog1, hlog2]
    apply Complex.ext
    · simp
    · simp; ring
  have hre : (spikeMap a (x : ℂ)).re = a := by rw [hval]; simp
  have him_eq : (spikeMap a (x : ℂ)).im =
      ((1 - a) * Real.log ((1 - a) / (1 - x)) - a * Real.log (x / a)) / Real.pi := by
    rw [hval]; simp
  let h : ℝ → ℝ := fun u => (1 - a) * Real.log ((1 - a) / (1 - u)) - a * Real.log (u / a)
  have hh_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt h ((u - a) / (u * (1 - u))) u := fun u hu => by
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hd1 : HasDerivAt (fun t => Real.log ((1 - a) / (1 - t))) ((1 - u)⁻¹) u := by
      have hd_sub : HasDerivAt (fun t => 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
      have hd_div : HasDerivAt (fun t => (1 - a) / (1 - t)) ((1 - a) / (1 - u) ^ 2) u := by
        simpa [div_eq_mul_inv] using (hd_sub.inv h1u.ne').const_mul (1 - a)
      refine (hd_div.log (div_pos h1a h1u).ne').congr_deriv ?_
      field_simp [h1a.ne', h1u.ne']
    have hd2 : HasDerivAt (fun t => Real.log (t / a)) (u⁻¹) u := by
      have hd_div : HasDerivAt (fun t => t / a) (a⁻¹) u := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id u).div_const a
      refine (hd_div.log (div_pos hu.1 ha0).ne').congr_deriv ?_
      field_simp [ha0.ne', hu.1.ne']
    refine ((hd1.const_mul (1 - a)).sub (hd2.const_mul a)).congr_deriv ?_
    field_simp [hu.1.ne', h1u.ne']; ring
  have ha_val : h a = 0 := by simp [h, div_self h1a.ne', div_self ha0.ne']
  have hpos_of_ne : x ≠ a → 0 < h x := fun hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn h (Icc x a) := fun u hu =>
        (hh_deriv u ⟨hx.1.trans_le hu.1, hu.2.trans_lt ha1⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope h (fun u => (u - a) / (u * (1 - u)))
        hlt hcont (fun u hu => hh_deriv u ⟨hx.1.trans hu.1, hu.2.trans ha1⟩)
      have hc_mem : c ∈ Ioo 0 1 := ⟨hx.1.trans hc.1, hc.2.trans ha1⟩
      have hneg : (c - a) / (c * (1 - c)) < 0 :=
        div_neg_of_neg_of_pos (sub_neg.mpr hc.2) (mul_pos hc_mem.1 (sub_pos.mpr hc_mem.2))
      rw [ha_val, zero_sub] at hce
      have hdiv_neg : -h x / (a - x) < 0 := hce.symm ▸ hneg
      have := mul_neg_of_neg_of_pos hdiv_neg (sub_pos.mpr hlt)
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
      linarith
    · have hcont : ContinuousOn h (Icc a x) := fun u hu =>
        (hh_deriv u ⟨ha0.trans_le hu.1, hu.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope h (fun u => (u - a) / (u * (1 - u)))
        hgt hcont (fun u hu => hh_deriv u ⟨ha0.trans hu.1, hu.2.trans hx.2⟩)
      have hc_mem : c ∈ Ioo 0 1 := ⟨ha0.trans hc.1, hc.2.trans hx.2⟩
      have hpos : 0 < (c - a) / (c * (1 - c)) :=
        div_pos (sub_pos.mpr hc.1) (mul_pos hc_mem.1 (sub_pos.mpr hc_mem.2))
      rw [ha_val, sub_zero] at hce
      have hdiv_pos : 0 < h x / (x - a) := hce.symm ▸ hpos
      have := mul_pos hdiv_pos (sub_pos.mpr hgt)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at this
  have hnonneg : 0 ≤ (spikeMap a (x : ℂ)).im := by
    rw [him_eq]
    rcases eq_or_ne x a with rfl | hne
    · simp [div_self h1a.ne', div_self ha0.ne']
    · exact (div_pos (hpos_of_ne hne) Real.pi_pos).le
  exact ⟨⟨hre, hnonneg⟩, fun hne => by rw [him_eq]; exact div_pos (hpos_of_ne hne) Real.pi_pos⟩

private lemma tendsto_arg_div_neg_im {x : ℝ} (hx : 0 < x) :
    Tendsto (fun z : ℂ => (-z.arg) / (-z.im)) (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 x⁻¹) := by
  have hsin_pos : ∀ᶠ z in 𝓝[lowerHalfPlaneSet] (x : ℂ),
      0 < Real.sin (-z.arg) ∧ -z.arg ∈ Ioo 0 Real.pi := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
    have hneg : z.arg ∈ Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg z, Complex.arg_neg_iff.mpr hz_im⟩
    have hIoo : -z.arg ∈ Ioo 0 Real.pi := ⟨neg_pos.mpr hneg.2, neg_lt.mp hneg.1⟩
    exact ⟨Real.sin_pos_of_pos_of_lt_pi hIoo.1 hIoo.2, hIoo⟩
  have harg_lim : Tendsto (fun z : ℂ => -z.arg) (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 0) := by
    have hcont : ContinuousAt Complex.arg (x : ℂ) :=
      Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.mpr hx)
    simpa [Complex.arg_ofReal_of_nonneg hx.le] using
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).neg
  have hsin_ratio : Tendsto (fun z : ℂ => (-z.arg) / Real.sin (-z.arg))
      (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 1) := by
    have hinv : Tendsto (fun u : ℝ => u / Real.sin u) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_sin_div_nhdsGT.inv₀ one_ne_zero
    refine hinv.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨harg_lim, hsin_pos.mono fun _ h => h.2.1⟩
  have hnorm_lim : Tendsto (fun z : ℂ => (‖z‖)⁻¹) (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 x⁻¹) := by
    have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 x) := by
      have ht : Tendsto (fun z : ℂ => ‖z‖) (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 ‖(x : ℂ)‖) :=
        (continuous_norm.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le] at ht
      exact ht
    exact hn.inv₀ hx.ne'
  have hprod := hsin_ratio.mul hnorm_lim
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsin_pos] with z _ _
  have him : -z.im = ‖z‖ * Real.sin (-z.arg) := by
    rw [Real.sin_neg, mul_neg, Complex.norm_mul_sin_arg]
  rw [him]
  field_simp

/-- On `(0, a)`, approaching the real axis from `ℍ⁻` stays strictly to the left of `Re = a`
(the left side of `Σ(a)`), and on `(a, 1)` it stays strictly to the right of `Re = a`
(the right side of `Σ(a)`), matching `mainNew.tex:1299`. -/
theorem eventually_spikeMap_re_lt_and_gt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ x ∈ Ioo 0 a, ∀ᶠ z in 𝓝[lowerHalfPlaneSet] (x : ℂ), (spikeMap a z).re < a) ∧
    (∀ x ∈ Ioo a 1, ∀ᶠ z in 𝓝[lowerHalfPlaneSet] (x : ℂ), a < (spikeMap a z).re) := by
  have hratio : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun z : ℂ => ((spikeMap a z).re - a) / (-z.im))
        (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 ((x - a) / (Real.pi * x * (1 - x)))) := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h2 : Tendsto (fun z : ℂ => (1 - z).arg / (-z.im))
        (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 (1 - x)⁻¹) := by
      have hmap : Tendsto (fun z : ℂ => 1 - z) (𝓝[lowerHalfPlaneSet] (x : ℂ))
          (𝓝[upperHalfPlaneSet] ((1 - x : ℝ) : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun z : ℂ => 1 - z) := continuous_const.sub continuous_id
          have ht : Tendsto (fun z : ℂ => 1 - z)
              (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 (1 - (x : ℂ))) :=
            (hc.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
          simpa using ht
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
          change 0 < (1 - z).im
          simp only [sub_im, one_im, zero_sub]
          linarith
      have hconj : Tendsto (fun w : ℂ => (-(starRingEnd ℂ w).arg) / (-(starRingEnd ℂ w).im))
          (𝓝[upperHalfPlaneSet] ((1 - x : ℝ) : ℂ)) (𝓝 (1 - x)⁻¹) := by
        have hc : Tendsto (starRingEnd ℂ) (𝓝[upperHalfPlaneSet] ((1 - x : ℝ) : ℂ))
            (𝓝[lowerHalfPlaneSet] ((1 - x : ℝ) : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have ht : Tendsto (starRingEnd ℂ)
                (𝓝[upperHalfPlaneSet] ((1 - x : ℝ) : ℂ))
                (𝓝 (starRingEnd ℂ ((1 - x : ℝ) : ℂ))) :=
              (Complex.continuous_conj.tendsto _).mono_left nhdsWithin_le_nhds
            simpa using ht
          · filter_upwards [self_mem_nhdsWithin] with w hw
            have hw_im : 0 < w.im := hw
            rw [mem_lowerHalfPlaneSet_iff]
            simpa using hw_im
        exact (tendsto_arg_div_neg_im h1x).comp hc
      refine (hconj.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h1z_im : 0 < (1 - z).im := by
        simp only [sub_im, one_im, zero_sub]
        linarith [mem_lowerHalfPlaneSet_iff.mp hz]
      have hlt_pi : (1 - z).arg < Real.pi := (arg_mem_Ioo_zero_pi_of_im_pos h1z_im).2
      have harg_conj : (starRingEnd ℂ (1 - z)).arg = -(1 - z).arg := by
        rw [Complex.arg_conj]
        simp only [hlt_pi.ne, ↓reduceIte]
      dsimp only [Function.comp_def]
      rw [harg_conj, Complex.conj_im, sub_im, one_im, zero_sub]
      ring
    have h1 := tendsto_arg_div_neg_im hx.1
    have hcomb := ((h2.const_mul (1 - a)).sub (h1.const_mul a)).const_mul (1 / Real.pi)
    have hlim : (1 / Real.pi) * ((1 - a) * (1 - x)⁻¹ - a * x⁻¹) =
        (x - a) / (Real.pi * x * (1 - x)) := by
      field_simp [Real.pi_ne_zero, hx.1.ne', h1x.ne']; ring
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [spikeMap_re_eq ha0 ha1 hz]
    field_simp [Real.pi_ne_zero]; ring
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hlt : (x - a) / (Real.pi * x * (1 - x)) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hx.2)
        (mul_pos (mul_pos Real.pi_pos hx.1) (sub_pos.mpr (hx.2.trans ha1)))
    filter_upwards [(hratio x ⟨hx.1, hx.2.trans ha1⟩).eventually (Iio_mem_nhds hlt),
      self_mem_nhdsWithin] with z hz_rat hz
    have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
    have him : 0 < -z.im := neg_pos.mpr hz_im
    linarith [mul_neg_of_neg_of_pos hz_rat him, div_mul_cancel₀ ((spikeMap a z).re - a) him.ne']
  · have hgt : 0 < (x - a) / (Real.pi * x * (1 - x)) :=
      div_pos (sub_pos.mpr hx.1)
        (mul_pos (mul_pos Real.pi_pos (ha0.trans hx.1)) (sub_pos.mpr hx.2))
    filter_upwards [(hratio x ⟨ha0.trans hx.1, hx.2⟩).eventually (Ioi_mem_nhds hgt),
      self_mem_nhdsWithin] with z hz_rat hz
    have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
    have him : 0 < -z.im := neg_pos.mpr hz_im
    linarith [mul_pos hz_rat him, div_mul_cancel₀ ((spikeMap a z).re - a) him.ne']

private lemma tendsto_log_lowerHalfPlane_of_neg {r : ℝ} (hr : r < 0) :
    Tendsto Complex.log (𝓝[lowerHalfPlaneSet] (r : ℂ))
      (𝓝 ((Real.log (-r) : ℂ) - Complex.I * Real.pi)) := by
  have hset : lowerHalfPlaneSet = {z : ℂ | z.im < 0} := by
    ext z; exact mem_lowerHalfPlaneSet_iff
  have h := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (r : ℂ)) (by simpa using hr) (by simp)
  have hn : ‖(r : ℂ)‖ = -r := by simp [Real.norm_of_nonpos hr.le]
  rw [hn, mul_comm (Real.pi : ℂ) Complex.I] at h
  simpa only [hset] using h

/-- Boundary limit along `(-∞, 0)` (`mainNew.tex:1300`): `spikeMap a z` approaches the left
boundary line `{0 + i y : y ∈ ℝ}` of `𝒱`. -/
theorem tendsto_spikeMap_neg {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : x < 0) :
    Tendsto (spikeMap a) (𝓝[lowerHalfPlaneSet] (x : ℂ))
      (𝓝 ((((1 - a) * Real.log ((1 - a) / (1 - x)) - a * Real.log (-x / a)) /
        Real.pi : ℝ) * Complex.I)) := by
  have h1x : 0 < 1 - x := by linarith
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hlog1 : Tendsto (fun z : ℂ => Complex.log (((1 - a : ℝ) : ℂ) / (1 - z)))
      (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 (Real.log ((1 - a) / (1 - x)) : ℂ)) := by
    have hq : ContinuousAt (fun z : ℂ => ((1 - a : ℝ) : ℂ) / (1 - z)) (x : ℂ) := by
      refine continuousAt_const.div (continuousAt_const.sub continuousAt_id) ?_
      rw [sub_ne_zero]
      exact fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hs : ((1 - a : ℝ) : ℂ) / (1 - (x : ℂ)) ∈ Complex.slitPlane :=
      one_sub_div_mem_slitPlane_of_lt_one ha1 (hx.trans zero_lt_one)
    have hcomp : Tendsto (fun z : ℂ => Complex.log (((1 - a : ℝ) : ℂ) / (1 - z)))
        (𝓝[lowerHalfPlaneSet] (x : ℂ))
        (𝓝 (Complex.log (((1 - a : ℝ) : ℂ) / (1 - (x : ℂ))))) :=
      ((Complex.differentiableAt_log hs).continuousAt.tendsto.comp hq.tendsto).mono_left
        nhdsWithin_le_nhds
    have hlim : Complex.log (((1 - a : ℝ) : ℂ) / (1 - (x : ℂ))) =
        (Real.log ((1 - a) / (1 - x)) : ℂ) := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_div,
        Complex.ofReal_log (div_pos h1a h1x).le]
    rw [hlim] at hcomp
    exact hcomp
  have hlog2 : Tendsto (fun z : ℂ => Complex.log (z / (a : ℂ)))
      (𝓝[lowerHalfPlaneSet] (x : ℂ))
      (𝓝 ((Real.log (-x / a) : ℂ) - Complex.I * Real.pi)) := by
    have hmap : Tendsto (fun z : ℂ => z / (a : ℂ)) (𝓝[lowerHalfPlaneSet] (x : ℂ))
        (𝓝[lowerHalfPlaneSet] ((x / a : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun z : ℂ => z / (a : ℂ)) := continuous_id.div_const (a : ℂ)
        have ht : Tendsto (fun z : ℂ => z / (a : ℂ)) (𝓝[lowerHalfPlaneSet] (x : ℂ))
            (𝓝 ((x : ℂ) / (a : ℂ))) :=
          (hc.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
        simpa [← Complex.ofReal_div] using ht
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
        rw [mem_lowerHalfPlaneSet_iff, div_ofReal_im]
        exact div_neg_of_neg_of_pos hz_im ha0
    have hlim := (tendsto_log_lowerHalfPlane_of_neg (div_neg_of_neg_of_pos hx ha0)).comp hmap
    simpa [Function.comp_def, neg_div] using hlim
  have hcomb := (((hlog1.const_mul ((1 - a : ℝ) : ℂ)).sub
    (hlog2.const_mul (a : ℂ))).const_mul (Complex.I / Real.pi)).const_add (a : ℂ)
  have heq : (a : ℂ) + (Complex.I / (Real.pi : ℂ)) *
      (((1 - a : ℝ) : ℂ) * (Real.log ((1 - a) / (1 - x)) : ℂ) -
        (a : ℂ) * ((Real.log (-x / a) : ℂ) - Complex.I * Real.pi)) =
      ((((1 - a) * Real.log ((1 - a) / (1 - x)) - a * Real.log (-x / a)) /
        Real.pi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp; field_simp [Real.pi_ne_zero]; ring
    · simp; ring
  rw [heq] at hcomb
  exact hcomb.congr' (Eventually.of_forall fun _ => rfl)

/-- Boundary limit along `(1, ∞)` (`mainNew.tex:1300`): `spikeMap a z` approaches the right
boundary line `{1 + i y : y ∈ ℝ}` of `𝒱`. -/
theorem tendsto_spikeMap_gt_one {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 1 < x) :
    Tendsto (spikeMap a) (𝓝[lowerHalfPlaneSet] (x : ℂ))
      (𝓝 (1 + (((1 - a) * Real.log ((1 - a) / (x - 1)) - a * Real.log (x / a)) /
        Real.pi : ℝ) * Complex.I)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hlog2 : Tendsto (fun z : ℂ => Complex.log (z / (a : ℂ)))
      (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 (Real.log (x / a) : ℂ)) := by
    have hq : ContinuousAt (fun z : ℂ => z / (a : ℂ)) (x : ℂ) :=
      continuousAt_id.div_const (a : ℂ)
    have hs : (x : ℂ) / (a : ℂ) ∈ Complex.slitPlane :=
      div_ofReal_mem_slitPlane_of_pos ha0 (zero_lt_one.trans hx)
    have hcomp : Tendsto (fun z : ℂ => Complex.log (z / (a : ℂ)))
        (𝓝[lowerHalfPlaneSet] (x : ℂ)) (𝓝 (Complex.log ((x : ℂ) / (a : ℂ)))) :=
      ((Complex.differentiableAt_log hs).continuousAt.tendsto.comp hq.tendsto).mono_left
        nhdsWithin_le_nhds
    have hlim : Complex.log ((x : ℂ) / (a : ℂ)) = (Real.log (x / a) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_log (div_pos (zero_lt_one.trans hx) ha0).le]
    rw [hlim] at hcomp
    exact hcomp
  have hlog1 : Tendsto (fun z : ℂ => Complex.log (((1 - a : ℝ) : ℂ) / (1 - z)))
      (𝓝[lowerHalfPlaneSet] (x : ℂ))
      (𝓝 ((Real.log ((1 - a) / (x - 1)) : ℂ) - Complex.I * Real.pi)) := by
    have hmap : Tendsto (fun z : ℂ => ((1 - a : ℝ) : ℂ) / (1 - z))
        (𝓝[lowerHalfPlaneSet] (x : ℂ))
        (𝓝[lowerHalfPlaneSet] (((1 - a) / (1 - x) : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hq : ContinuousAt (fun z : ℂ => ((1 - a : ℝ) : ℂ) / (1 - z)) (x : ℂ) := by
          refine continuousAt_const.div (continuousAt_const.sub continuousAt_id) ?_
          rw [sub_ne_zero]
          exact fun h => by have := congrArg Complex.re h; simp at this; linarith
        have h1x_eq : ((1 - a : ℝ) : ℂ) / (1 - (x : ℂ)) = (((1 - a) / (1 - x) : ℝ) : ℂ) := by
          push_cast; ring
        rw [← h1x_eq]
        exact hq.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz_im : z.im < 0 := mem_lowerHalfPlaneSet_iff.mp hz
        have h1z : 1 - z ≠ 0 := fun h => by
          have := congrArg Complex.im h; simp at this; linarith
        have him : (((1 - a : ℝ) : ℂ) / (1 - z)).im =
            (1 - a) * z.im / Complex.normSq (1 - z) := by
          rw [Complex.div_im]
          simp only [ofReal_im, ofReal_re, zero_mul, sub_im, one_im, zero_sub, mul_neg]
          ring
        rw [mem_lowerHalfPlaneSet_iff, him]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1a hz_im) (Complex.normSq_pos.mpr h1z)
    have hneg : (1 - a) / (1 - x) < 0 := div_neg_of_pos_of_neg h1a (sub_neg.mpr hx)
    have hlim := (tendsto_log_lowerHalfPlane_of_neg hneg).comp hmap
    have hr : -((1 - a) / (1 - x)) = (1 - a) / (x - 1) := by
      field_simp [sub_ne_zero.mpr hx.ne', sub_ne_zero.mpr hx.ne]; ring
    simpa [Function.comp_def, hr] using hlim
  have hcomb := (((hlog1.const_mul ((1 - a : ℝ) : ℂ)).sub
    (hlog2.const_mul (a : ℂ))).const_mul (Complex.I / Real.pi)).const_add (a : ℂ)
  have heq : (a : ℂ) + (Complex.I / (Real.pi : ℂ)) *
      (((1 - a : ℝ) : ℂ) * ((Real.log ((1 - a) / (x - 1)) : ℂ) - Complex.I * Real.pi) -
        (a : ℂ) * (Real.log (x / a) : ℂ)) =
      1 + ((((1 - a) * Real.log ((1 - a) / (x - 1)) - a * Real.log (x / a)) /
        Real.pi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp; field_simp [Real.pi_ne_zero]; ring
    · simp; ring
  rw [heq] at hcomb
  exact hcomb.congr' (Eventually.of_forall fun _ => rfl)

private lemma integral_arcsineDensity_Icc_between {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫ x in Icc a b, arcsineDensity x = flatStripMap b - flatStripMap a := by
  have hcont : ContinuousOn flatStripMap (Icc a b) := by
    rw [funext flatStripMap_def]
    exact (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt flatStripMap (arcsineDensity x) x := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    rw [arcsineDensity_of_mem_Ioo hx01]
    exact hasDerivAt_flatStripMap hx01
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    integrable_arcsineDensity.intervalIntegrable

/-- Arcsine measure of `(0, a)` (corresponding to the left side `(0, a)` of `Σ(a)` and edge
`(t_{k-1}, t_k)`): `(2 / π) arcsin(√a)`. -/
theorem integral_arcsineDensity_Icc_zero {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ x in Icc (0 : ℝ) a, arcsineDensity x = (2 / Real.pi) * Real.arcsin (Real.sqrt a) := by
  rw [integral_arcsineDensity_Icc_between le_rfl ha.1 ha.2, flatStripMap_def, flatStripMap_def]
  simp

/-- Arcsine measure of `(a, 1)` (corresponding to the right side `(a, 1)` of `Σ(a)` and edge
`(t_k, t_{k+1})`): `(2 / π) arcsin(√(1 - a))`. -/
theorem integral_arcsineDensity_Icc_one {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ x in Icc a 1, arcsineDensity x = (2 / Real.pi) * Real.arcsin (Real.sqrt (1 - a)) := by
  have h1 : flatStripMap 1 = 1 := by
    rw [flatStripMap_def, Real.sqrt_one, Real.arcsin_one]
    field_simp [Real.pi_ne_zero]
  rw [integral_arcsineDensity_Icc_between ha.1 ha.2 le_rfl, h1, ← flatStripMap_one_sub ha,
    flatStripMap_def]

/-- Unique-minimum hypothesis from Appendix A.1 (`mainNew.tex:1277-1280`): vertex `k` is an
interior node (`0 < k < n`) with `W_k < 0` and `W_k < W_j` for all `j ≠ k`. -/
def IsUniqueMinWalk (w : BridgeWalk) (k : Fin (w.n + 1)) : Prop :=
  0 < k.val ∧ k.val < w.n ∧ w.W k < 0 ∧ ∀ j : Fin (w.n + 1), j ≠ k → w.W k < w.W j

theorem isUniqueMinWalk_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    IsUniqueMinWalk w k ↔
      0 < k.val ∧ k.val < w.n ∧ w.W k < 0 ∧ ∀ j : Fin (w.n + 1), j ≠ k → w.W k < w.W j :=
  by rfl

/-- Unproved large-`β` unique-minimum surmise from Appendix A.1 (`mainNew.tex:1304-1308`),
explicitly recorded as a `Prop` predicate with the swapped edge limits corrected: for a unique
minimum at `a = t_k`, the left incident edge `(t_{k-1}, t_k)` receives limiting harmonic measure
`(2 / π) arcsin(√a)` and the right incident edge `(t_k, t_{k+1})` receives
`(2 / π) arcsin(√(1 - a))`. -/
def LargeBetaUniqueMinSurmise (w : BridgeWalk) (k : Fin (w.n + 1))
    (hk0 : 0 < k.val) (hkn : k.val < w.n) : Prop :=
  have hkm : k.val - 1 < w.n := by omega
  IsUniqueMinWalk w k →
    Tendsto (fun β : ℝ => edgeHarmonicWeight (scaleWalk w β) ⟨k.val - 1, hkm⟩)
      atTop (𝓝 ((2 / Real.pi) * Real.arcsin (Real.sqrt (w.t k)))) ∧
    Tendsto (fun β : ℝ => edgeHarmonicWeight (scaleWalk w β) ⟨k.val, hkn⟩)
      atTop (𝓝 ((2 / Real.pi) * Real.arcsin (Real.sqrt (1 - w.t k))))

/-- Definitional unfolding of `LargeBetaUniqueMinSurmise`. -/
theorem largeBetaUniqueMinSurmise_def (w : BridgeWalk) (k : Fin (w.n + 1))
    (hk0 : 0 < k.val) (hkn : k.val < w.n) :
    LargeBetaUniqueMinSurmise w k hk0 hkn ↔
      (have hkm : k.val - 1 < w.n := by omega
      IsUniqueMinWalk w k →
        Tendsto (fun β : ℝ => edgeHarmonicWeight (scaleWalk w β) ⟨k.val - 1, hkm⟩)
          atTop (𝓝 ((2 / Real.pi) * Real.arcsin (Real.sqrt (w.t k)))) ∧
        Tendsto (fun β : ℝ => edgeHarmonicWeight (scaleWalk w β) ⟨k.val, hkn⟩)
          atTop (𝓝 ((2 / Real.pi) * Real.arcsin (Real.sqrt (1 - w.t k))))) := by
  rfl

example : ∃ (w : BridgeWalk) (k : Fin (w.n + 1)), IsUniqueMinWalk w k := by
  refine ⟨{
    n := 2
    hn := two_pos
    t := ![0, 1 / 2, 1]
    ht := fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
    ht0 := rfl
    htn := rfl
    W := ![0, -1, 0]
    hW0 := rfl
    hWn := rfl }, 1, ?_⟩
  refine ⟨Nat.zero_lt_one, by decide, by norm_num, fun j hj => ?_⟩
  fin_cases j
  · norm_num
  · exact absurd rfl hj
  · norm_num

end Papers.arxiv_2312_17705

