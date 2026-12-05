module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import PaperLib.Analysis.Complex.CasoratiWeierstrass
import PaperLib.Analysis.Complex.IsolatedSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Contour.Argument.Principle

/-!
# Exponential Intertwining Between Periodic Maps and Disc Maps (`arXiv:2311.04134`)

This module formalizes the standard planar domains (§2.1, §2.4), the normalized periodic exponential
covering map `w ↦ exp (2πi w)`, and the three-part exponential intertwining lemma
(`\label{Lem:intertwining-exp}`, §9 Appendix) from Manuel D. Contreras, Santiago Díaz-Madrigal,
and Pavel Gumenyuk, *Centralizers of non-elliptic univalent self-maps and the embeddability problem
in the unit disc* (`arXiv:2311.04134`), in Lean with standard axioms.

## Main declarations

* `unitDisc`, `puncturedDisc`, `upperHalfPlaneSet`, `lowerHalfPlaneSet`, `rightHalfPlaneSet`,
  `horizStrip`: the unit disc $\mathbb{D}$, punctured disc $\mathbb{D}^*$, upper/lower/right
  half-planes, and horizontal strips $S_I$, with membership, openness, convexity, connectedness,
  and simple-connectivity APIs.
* `expTwoPiI`: the `1`-periodic covering map `w ↦ Complex.exp (2 * Real.pi * Complex.I * w)`,
  its periodicity, fiber equivalence, modulus formula, derivative, image identity
  `expTwoPiI '' upperHalfPlaneSet = puncturedDisc`, and local holomorphic inverses
  `exists_localInverse_expTwoPiI_at` and `exists_localInverse_expTwoPiI`.
* `exists_holomorphic_comp_expTwoPiI_of_periodic`: periodic holomorphic functions on a
  translation-invariant domain factor holomorphically through `expTwoPiI` on the image domain.
* `exists_univalent_unitDisc_comp_expTwoPiI`: univalent maps on `upperHalfPlaneSet` satisfying
  `g (w + 1) = g w + 1` descend via `expTwoPiI` to univalent maps on `unitDisc` fixing `0`
  (proved using Casorati--Weierstrass, the open mapping theorem, and the local argument principle
  along `|z| = exp (-2π)`).
* `exists_univalent_upperHalfPlane_periodic_of_unitDisc`: univalent maps on `unitDisc` fixing `0`
  lift via `expTwoPiI` to univalent maps on `upperHalfPlaneSet` satisfying `F (w + 1) = F w + 1`,
  unique up to an additive integer `k : ℤ`.

## Source correspondence

Corresponds to `main.tex` (§2.1 lines 351–353, §2.4 lines 452–455,
and §9 Lemma `\label{Lem:intertwining-exp}` lines 1757–1829):

* §2.1, §2.4: `unitDisc`, `puncturedDisc`, `upperHalfPlaneSet`, `lowerHalfPlaneSet`,
  `rightHalfPlaneSet`, `horizStrip`.
* `\label{IT_periodic-function}`: `exists_holomorphic_comp_expTwoPiI_of_periodic`.
* `\label{IT_periodic-univalent}`: `exists_univalent_unitDisc_comp_expTwoPiI`.
* `\label{IT_periodic-univalent-converse}`: `exists_univalent_upperHalfPlane_periodic_of_unitDisc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Metric Set Topology

section PlanarSets

/-- The open unit disc `{z : ℂ | ‖z‖ < 1}`. -/
@[expose] def unitDisc : Set ℂ :=
  Metric.ball 0 1

/-- Definitional characterization of `unitDisc`. -/
theorem unitDisc_def : unitDisc = Metric.ball 0 1 :=
  rfl

/-- Membership characterization for `unitDisc`. -/
@[simp, grind =]
theorem mem_unitDisc_iff {z : ℂ} : z ∈ unitDisc ↔ ‖z‖ < 1 := by
  simp [unitDisc_def, Metric.mem_ball, dist_zero_right]

/-- The origin `0` lies in `unitDisc`. -/
theorem zero_mem_unitDisc : (0 : ℂ) ∈ unitDisc := by
  simp

/-- `unitDisc` is open in `ℂ`. -/
theorem isOpen_unitDisc : IsOpen unitDisc :=
  Metric.isOpen_ball

/-- `unitDisc` is convex over `ℝ`. -/
theorem convex_unitDisc : Convex ℝ unitDisc :=
  convex_ball 0 1

/-- `unitDisc` is connected. -/
theorem isConnected_unitDisc : IsConnected unitDisc :=
  ⟨⟨0, zero_mem_unitDisc⟩, convex_unitDisc.isPreconnected⟩

/-- `unitDisc` is simply connected. -/
theorem isSimplyConnected_unitDisc : IsSimplyConnected unitDisc := by
  have h : ContractibleSpace unitDisc :=
    convex_unitDisc.contractibleSpace ⟨0, zero_mem_unitDisc⟩
  exact SimplyConnectedSpace.ofContractible _

/-- The punctured open unit disc `{z : ℂ | ‖z‖ < 1 ∧ z ≠ 0}`. -/
@[expose] def puncturedDisc : Set ℂ :=
  Metric.ball 0 1 \ {0}

/-- Definitional characterization of `puncturedDisc`. -/
theorem puncturedDisc_def : puncturedDisc = Metric.ball 0 1 \ {0} :=
  rfl

/-- `puncturedDisc` equals `unitDisc \ {0}`. -/
theorem puncturedDisc_eq_unitDisc_sdiff : puncturedDisc = unitDisc \ {0} :=
  rfl

/-- Membership characterization for `puncturedDisc`. -/
@[simp, grind =]
theorem mem_puncturedDisc_iff {z : ℂ} : z ∈ puncturedDisc ↔ ‖z‖ < 1 ∧ z ≠ 0 := by
  simp [puncturedDisc_def, Metric.mem_ball, dist_zero_right]

/-- `puncturedDisc` is a subset of `unitDisc`. -/
theorem puncturedDisc_subset_unitDisc : puncturedDisc ⊆ unitDisc :=
  Set.sdiff_subset

/-- `puncturedDisc` is open in `ℂ`. -/
theorem isOpen_puncturedDisc : IsOpen puncturedDisc :=
  Metric.isOpen_ball.sdiff isClosed_singleton

/-- The open upper half-plane `{w : ℂ | 0 < w.im}`. -/
@[expose] def upperHalfPlaneSet : Set ℂ :=
  {w : ℂ | 0 < w.im}

/-- Definitional characterization of `upperHalfPlaneSet`. -/
theorem upperHalfPlaneSet_def : upperHalfPlaneSet = {w : ℂ | 0 < w.im} :=
  rfl

/-- Membership characterization for `upperHalfPlaneSet`. -/
@[simp, grind =]
theorem mem_upperHalfPlaneSet_iff {w : ℂ} : w ∈ upperHalfPlaneSet ↔ 0 < w.im :=
  Iff.rfl

/-- `Complex.I` lies in `upperHalfPlaneSet`. -/
theorem I_mem_upperHalfPlaneSet : Complex.I ∈ upperHalfPlaneSet := by
  simp

/-- `upperHalfPlaneSet` is open in `ℂ`. -/
theorem isOpen_upperHalfPlaneSet : IsOpen upperHalfPlaneSet :=
  isOpen_lt continuous_const Complex.continuous_im

/-- `upperHalfPlaneSet` is convex over `ℝ`. -/
theorem convex_upperHalfPlaneSet : Convex ℝ upperHalfPlaneSet :=
  convex_halfSpace_im_gt 0

/-- `upperHalfPlaneSet` is connected. -/
theorem isConnected_upperHalfPlaneSet : IsConnected upperHalfPlaneSet :=
  ⟨⟨Complex.I, I_mem_upperHalfPlaneSet⟩, convex_upperHalfPlaneSet.isPreconnected⟩

/-- `upperHalfPlaneSet` is simply connected. -/
theorem isSimplyConnected_upperHalfPlaneSet : IsSimplyConnected upperHalfPlaneSet := by
  have h : ContractibleSpace upperHalfPlaneSet :=
    convex_upperHalfPlaneSet.contractibleSpace ⟨Complex.I, I_mem_upperHalfPlaneSet⟩
  exact SimplyConnectedSpace.ofContractible _

/-- `upperHalfPlaneSet` is invariant under unit horizontal translation `w ↦ w + 1`. -/
theorem shift_image_upperHalfPlaneSet :
    (fun w : ℂ ↦ w + 1) '' upperHalfPlaneSet = upperHalfPlaneSet := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨w - 1, ?_, sub_add_cancel w 1⟩⟩
  · rintro ⟨u, hu, rfl⟩
    simpa [mem_upperHalfPlaneSet_iff] using hu
  · simpa [mem_upperHalfPlaneSet_iff] using hw

/-- The open lower half-plane `{w : ℂ | w.im < 0}`. -/
@[expose] def lowerHalfPlaneSet : Set ℂ :=
  {w : ℂ | w.im < 0}

/-- Definitional characterization of `lowerHalfPlaneSet`. -/
theorem lowerHalfPlaneSet_def : lowerHalfPlaneSet = {w : ℂ | w.im < 0} :=
  rfl

/-- Membership characterization for `lowerHalfPlaneSet`. -/
@[simp, grind =]
theorem mem_lowerHalfPlaneSet_iff {w : ℂ} : w ∈ lowerHalfPlaneSet ↔ w.im < 0 :=
  Iff.rfl

/-- `lowerHalfPlaneSet` is open in `ℂ`. -/
theorem isOpen_lowerHalfPlaneSet : IsOpen lowerHalfPlaneSet :=
  isOpen_lt Complex.continuous_im continuous_const

/-- `lowerHalfPlaneSet` is convex over `ℝ`. -/
theorem convex_lowerHalfPlaneSet : Convex ℝ lowerHalfPlaneSet :=
  convex_halfSpace_im_lt 0

/-- `lowerHalfPlaneSet` is connected. -/
theorem isConnected_lowerHalfPlaneSet : IsConnected lowerHalfPlaneSet :=
  ⟨⟨-Complex.I, by simp⟩, convex_lowerHalfPlaneSet.isPreconnected⟩

/-- The open right half-plane `{w : ℂ | 0 < w.re}`. -/
@[expose] def rightHalfPlaneSet : Set ℂ :=
  {w : ℂ | 0 < w.re}

/-- Definitional characterization of `rightHalfPlaneSet`. -/
theorem rightHalfPlaneSet_def : rightHalfPlaneSet = {w : ℂ | 0 < w.re} :=
  rfl

/-- Membership characterization for `rightHalfPlaneSet`. -/
@[simp, grind =]
theorem mem_rightHalfPlaneSet_iff {w : ℂ} : w ∈ rightHalfPlaneSet ↔ 0 < w.re :=
  Iff.rfl

/-- `rightHalfPlaneSet` is open in `ℂ`. -/
theorem isOpen_rightHalfPlaneSet : IsOpen rightHalfPlaneSet :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `rightHalfPlaneSet` is convex over `ℝ`. -/
theorem convex_rightHalfPlaneSet : Convex ℝ rightHalfPlaneSet :=
  convex_halfSpace_re_gt 0

/-- `rightHalfPlaneSet` is connected. -/
theorem isConnected_rightHalfPlaneSet : IsConnected rightHalfPlaneSet :=
  ⟨⟨1, by simp⟩, convex_rightHalfPlaneSet.isPreconnected⟩

/-- The horizontal strip `{w : ℂ | w.im ∈ I}` determined by a set `I : Set ℝ`. -/
@[expose] def horizStrip (I : Set ℝ) : Set ℂ :=
  {w : ℂ | w.im ∈ I}

/-- Definitional characterization of `horizStrip`. -/
theorem horizStrip_def (I : Set ℝ) : horizStrip I = {w : ℂ | w.im ∈ I} :=
  rfl

/-- Membership characterization for `horizStrip`. -/
@[simp, grind =]
theorem mem_horizStrip_iff {I : Set ℝ} {w : ℂ} : w ∈ horizStrip I ↔ w.im ∈ I :=
  Iff.rfl

/-- `horizStrip I` is open whenever `I` is open in `ℝ`. -/
theorem isOpen_horizStrip {I : Set ℝ} (hI : IsOpen I) : IsOpen (horizStrip I) :=
  hI.preimage Complex.continuous_im

/-- `horizStrip I` is convex over `ℝ` whenever `I` is convex in `ℝ`. -/
theorem convex_horizStrip {I : Set ℝ} (hI : Convex ℝ I) : Convex ℝ (horizStrip I) :=
  hI.linear_preimage Complex.imCLM.toLinearMap

/-- `horizStrip I` is invariant under unit horizontal translation `w ↦ w + 1`. -/
theorem shift_image_horizStrip (I : Set ℝ) :
    (fun w : ℂ ↦ w + 1) '' horizStrip I = horizStrip I := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨w - 1, ?_, sub_add_cancel w 1⟩⟩
  · rintro ⟨u, hu, rfl⟩
    simpa [mem_horizStrip_iff] using hu
  · simpa [mem_horizStrip_iff] using hw

end PlanarSets

section ExpTwoPiI

/-- The `1`-periodic exponential covering map `w ↦ Complex.exp (2 * Real.pi * Complex.I * w)`. -/
@[expose] def expTwoPiI (w : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * w)

/-- Definitional characterization of `expTwoPiI`. -/
theorem expTwoPiI_def : expTwoPiI = fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w) :=
  rfl

/-- Evaluation formula for `expTwoPiI`. -/
theorem expTwoPiI_apply (w : ℂ) : expTwoPiI w = Complex.exp (2 * Real.pi * Complex.I * w) :=
  rfl

/-- `expTwoPiI` never vanishes. -/
@[simp]
theorem expTwoPiI_ne_zero (w : ℂ) : expTwoPiI w ≠ 0 :=
  Complex.exp_ne_zero _

/-- `expTwoPiI 0 = 1`. -/
@[simp, grind =]
theorem expTwoPiI_zero : expTwoPiI 0 = 1 := by
  simp [expTwoPiI_apply]

/-- Additivity of `expTwoPiI`: `expTwoPiI (w₁ + w₂) = expTwoPiI w₁ * expTwoPiI w₂`. -/
theorem expTwoPiI_add (w₁ w₂ : ℂ) : expTwoPiI (w₁ + w₂) = expTwoPiI w₁ * expTwoPiI w₂ := by
  simp only [expTwoPiI_apply, mul_add, Complex.exp_add]

/-- Subtractivity of `expTwoPiI`: `expTwoPiI (w₁ - w₂) = expTwoPiI w₁ / expTwoPiI w₂`. -/
theorem expTwoPiI_sub (w₁ w₂ : ℂ) : expTwoPiI (w₁ - w₂) = expTwoPiI w₁ / expTwoPiI w₂ := by
  simp only [expTwoPiI_apply, mul_sub, Complex.exp_sub]

/-- Periodicity of `expTwoPiI` by `1`. -/
@[simp, grind =]
theorem expTwoPiI_add_one (w : ℂ) : expTwoPiI (w + 1) = expTwoPiI w := by
  rw [expTwoPiI_add]
  have h1 : expTwoPiI 1 = 1 := by
    rw [expTwoPiI_apply, mul_one]
    exact Complex.exp_two_pi_mul_I
  rw [h1, mul_one]

/-- Periodicity of `expTwoPiI` by any integer `k : ℤ`. -/
@[simp, grind =]
theorem expTwoPiI_add_int (w : ℂ) (k : ℤ) : expTwoPiI (w + k) = expTwoPiI w := by
  rw [expTwoPiI_add]
  have hk : expTwoPiI k = 1 := by
    rw [expTwoPiI_apply, mul_comm (2 * (Real.pi : ℂ) * Complex.I) (k : ℂ)]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

/-- Fiber characterization of `expTwoPiI`: two complex numbers have the same image under
`expTwoPiI` if and only if they differ by an integer. -/
@[simp, grind =]
theorem expTwoPiI_eq_iff {w₁ w₂ : ℂ} :
    expTwoPiI w₁ = expTwoPiI w₂ ↔ ∃ k : ℤ, w₁ = w₂ + k := by
  simp only [expTwoPiI_apply, Complex.exp_eq_exp_iff_exists_int]
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ hc ?_⟩
    rw [mul_add, mul_comm (2 * (Real.pi : ℂ) * Complex.I) (k : ℂ)]
    exact hk
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [mul_add, mul_comm (k : ℂ) (2 * (Real.pi : ℂ) * Complex.I)]

/-- Modulus of `expTwoPiI w`: `‖expTwoPiI w‖ = Real.exp (-(2 * Real.pi * w.im))`. -/
@[simp, grind =]
theorem norm_expTwoPiI (w : ℂ) : ‖expTwoPiI w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [expTwoPiI_apply, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- `expTwoPiI w` lies in `unitDisc` if and only if `0 < w.im`. -/
theorem expTwoPiI_mem_unitDisc_iff {w : ℂ} : expTwoPiI w ∈ unitDisc ↔ 0 < w.im := by
  rw [mem_unitDisc_iff, norm_expTwoPiI, Real.exp_lt_one_iff]
  constructor <;> intro h
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- `expTwoPiI w` lies in `puncturedDisc` if and only if `0 < w.im`. -/
theorem expTwoPiI_mem_puncturedDisc_iff {w : ℂ} : expTwoPiI w ∈ puncturedDisc ↔ 0 < w.im := by
  rw [puncturedDisc_eq_unitDisc_sdiff, Set.mem_sdiff, Set.mem_singleton_iff,
    expTwoPiI_mem_unitDisc_iff]
  exact and_iff_left (expTwoPiI_ne_zero w)

/-- `expTwoPiI` is complex differentiable on `ℂ`, with derivative `2πi * expTwoPiI w`. -/
theorem hasDerivAt_expTwoPiI (w : ℂ) :
    HasDerivAt expTwoPiI (2 * Real.pi * Complex.I * expTwoPiI w) w := by
  have hlin : HasDerivAt (fun u : ℂ ↦ 2 * (Real.pi : ℂ) * Complex.I * u)
      (2 * Real.pi * Complex.I) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hcomp := (Complex.hasDerivAt_exp (2 * (Real.pi : ℂ) * Complex.I * w)).comp w hlin
  rw [mul_comm (Complex.exp _)] at hcomp
  exact hcomp

/-- `expTwoPiI` is entire. -/
theorem differentiable_expTwoPiI : Differentiable ℂ expTwoPiI := fun w ↦
  (hasDerivAt_expTwoPiI w).differentiableAt

/-- Derivative of `expTwoPiI`. -/
@[simp]
theorem deriv_expTwoPiI (w : ℂ) :
    deriv expTwoPiI w = 2 * Real.pi * Complex.I * expTwoPiI w :=
  (hasDerivAt_expTwoPiI w).deriv

/-- The derivative of `expTwoPiI` is everywhere nonzero. -/
theorem deriv_expTwoPiI_ne_zero (w : ℂ) : deriv expTwoPiI w ≠ 0 := by
  rw [deriv_expTwoPiI]
  exact mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) (expTwoPiI_ne_zero w)

/-- Explicit log-lift `z ↦ Complex.log z / (2πi)` inverting `expTwoPiI` on `ℂ \ {0}`. -/
private def logTwoPiI (z : ℂ) : ℂ :=
  Complex.log z / (2 * Real.pi * Complex.I)

private theorem expTwoPiI_logTwoPiI {z : ℂ} (hz : z ≠ 0) : expTwoPiI (logTwoPiI z) = z := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [expTwoPiI_apply, logTwoPiI, mul_div_cancel₀ _ hc, Complex.exp_log hz]

private theorem im_logTwoPiI (z : ℂ) :
    (logTwoPiI z).im = -Real.log ‖z‖ / (2 * Real.pi) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heq : logTwoPiI z =
      Complex.log z * (-(Complex.I / (2 * Real.pi))) := by
    rw [logTwoPiI, div_eq_mul_inv]
    congr 1
    field_simp [hpi]
    rw [Complex.I_sq]
    ring
  rw [heq, Complex.mul_im]
  have hre : (Complex.log z).re = Real.log ‖z‖ := Complex.log_re z
  have him : (-(Complex.I / (2 * Real.pi : ℂ))).re = 0 := by
    simp [Complex.div_re]
  have him2 : (-(Complex.I / (2 * Real.pi : ℂ))).im = -(2 * Real.pi)⁻¹ := by
    simp [div_eq_mul_inv, Complex.mul_im]
  rw [hre, him, him2]
  ring

/-- `expTwoPiI` maps `upperHalfPlaneSet` surjectively onto `puncturedDisc`. -/
theorem image_expTwoPiI_upperHalfPlaneSet :
    expTwoPiI '' upperHalfPlaneSet = puncturedDisc := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact expTwoPiI_mem_puncturedDisc_iff.mpr hw
  · intro hz
    rcases mem_puncturedDisc_iff.mp hz with ⟨hz_norm, hz_ne⟩
    refine ⟨logTwoPiI z, ?_, expTwoPiI_logTwoPiI hz_ne⟩
    rw [mem_upperHalfPlaneSet_iff, im_logTwoPiI]
    have hlog : Real.log ‖z‖ < 0 := Real.log_neg (norm_pos_iff.mpr hz_ne) hz_norm
    exact div_pos (neg_pos.mpr hlog) (by positivity)

/-- Explicit local holomorphic inverse of `expTwoPiI` centered at `w₀ : ℂ`. -/
private def localInvExpTwoPiI (w₀ z : ℂ) : ℂ :=
  w₀ + Complex.log (z / expTwoPiI w₀) / (2 * Real.pi * Complex.I)

private theorem localInvExpTwoPiI_self (w₀ : ℂ) :
    localInvExpTwoPiI w₀ (expTwoPiI w₀) = w₀ := by
  simp [localInvExpTwoPiI]

private theorem div_expTwoPiI_mem_slitPlane {w₀ z : ℂ}
    (hz : z ∈ Metric.ball (expTwoPiI w₀) ‖expTwoPiI w₀‖) :
    z / expTwoPiI w₀ ∈ Complex.slitPlane := by
  have hnorm : ‖z / expTwoPiI w₀ - 1‖ < 1 := by
    rw [← div_self (expTwoPiI_ne_zero w₀), ← sub_div, norm_div, div_lt_one
      (norm_pos_iff.mpr (expTwoPiI_ne_zero w₀))]
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  simpa [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hnorm

private theorem expTwoPiI_localInvExpTwoPiI {w₀ z : ℂ}
    (hz : z ∈ Metric.ball (expTwoPiI w₀) ‖expTwoPiI w₀‖) :
    expTwoPiI (localInvExpTwoPiI w₀ z) = z := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hslit : z / expTwoPiI w₀ ∈ Complex.slitPlane := div_expTwoPiI_mem_slitPlane hz
  have hne : z / expTwoPiI w₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
  rw [localInvExpTwoPiI, expTwoPiI_add, expTwoPiI_apply (Complex.log (z / expTwoPiI w₀) / _),
    mul_div_cancel₀ _ hc, Complex.exp_log hne, mul_div_cancel₀ _ (expTwoPiI_ne_zero w₀)]

private theorem differentiableOn_localInvExpTwoPiI (w₀ : ℂ) :
    DifferentiableOn ℂ (localInvExpTwoPiI w₀)
      (Metric.ball (expTwoPiI w₀) ‖expTwoPiI w₀‖) := by
  intro z hz
  refine (((differentiableAt_id.div_const (expTwoPiI w₀)).clog
    (div_expTwoPiI_mem_slitPlane hz)).div_const _).const_add w₀ |>.differentiableWithinAt

/-- Local holomorphic inverse of `expTwoPiI` mapping `expTwoPiI w₀` to `w₀` and sending a ball
around `expTwoPiI w₀` into a prescribed open neighborhood `V` of `w₀`. -/
theorem exists_localInverse_expTwoPiI_at {V : Set ℂ} (hV : IsOpen V) {w₀ : ℂ} (hw₀ : w₀ ∈ V) :
    ∃ r > 0, ∃ ψ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (Metric.ball (expTwoPiI w₀) r) ∧
      Set.MapsTo ψ (Metric.ball (expTwoPiI w₀) r) V ∧
      Set.InjOn ψ (Metric.ball (expTwoPiI w₀) r) ∧
      ψ (expTwoPiI w₀) = w₀ ∧
      ∀ z ∈ Metric.ball (expTwoPiI w₀) r, expTwoPiI (ψ z) = z := by
  let ψ := localInvExpTwoPiI w₀
  have hR : 0 < ‖expTwoPiI w₀‖ := norm_pos_iff.mpr (expTwoPiI_ne_zero w₀)
  have hψ_diff := differentiableOn_localInvExpTwoPiI w₀
  have hψ_cont : ContinuousAt ψ (expTwoPiI w₀) :=
    hψ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds _ hR)
  have hmem : ψ ⁻¹' V ∈ 𝓝 (expTwoPiI w₀) :=
    hψ_cont (by simpa [ψ, localInvExpTwoPiI_self] using hV.mem_nhds hw₀)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hmem
  let r : ℝ := min r₁ ‖expTwoPiI w₀‖
  have hr : 0 < r := lt_min hr₁ hR
  refine ⟨r, hr, ψ, hψ_diff.mono (Metric.ball_subset_ball (min_le_right _ _)), ?_, ?_,
    localInvExpTwoPiI_self w₀, fun z hz ↦
      expTwoPiI_localInvExpTwoPiI (Metric.ball_subset_ball (min_le_right _ _) hz)⟩
  · exact fun z hz ↦ hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hz₁' := Metric.ball_subset_ball (min_le_right _ _) hz₁
    have hz₂' := Metric.ball_subset_ball (min_le_right _ _) hz₂
    have hExp := congrArg expTwoPiI hEq
    change expTwoPiI (localInvExpTwoPiI w₀ z₁) = expTwoPiI (localInvExpTwoPiI w₀ z₂) at hExp
    rwa [expTwoPiI_localInvExpTwoPiI hz₁', expTwoPiI_localInvExpTwoPiI hz₂'] at hExp

/-- Local holomorphic inverse of `expTwoPiI` around any nonzero complex number `z₀`. -/
theorem exists_localInverse_expTwoPiI {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ r > 0, ∃ ψ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (Metric.ball z₀ r) ∧
      Set.InjOn ψ (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, expTwoPiI (ψ z) = z := by
  let w₀ := logTwoPiI z₀
  have hw₀ : expTwoPiI w₀ = z₀ := expTwoPiI_logTwoPiI hz₀
  obtain ⟨r, hr, ψ, hdiff, -, hinj, -, hinv⟩ :=
    exists_localInverse_expTwoPiI_at isOpen_univ (mem_univ w₀)
  rw [hw₀] at hdiff hinj hinv
  exact ⟨r, hr, ψ, hdiff, hinj, hinv⟩

/-- The image of any open set under `expTwoPiI` is open. -/
theorem isOpen_expTwoPiI_image {S : Set ℂ} (hS : IsOpen S) : IsOpen (expTwoPiI '' S) := by
  refine Metric.isOpen_iff.mpr ?_
  rintro z ⟨w₀, hw₀, rfl⟩
  obtain ⟨r, hr, ψ, -, hmaps, -, -, hinv⟩ := exists_localInverse_expTwoPiI_at hS hw₀
  exact ⟨r, hr, fun z' hz' ↦ ⟨ψ z', hmaps hz', hinv z' hz'⟩⟩

/-- The image of any connected set under `expTwoPiI` is connected. -/
theorem isConnected_expTwoPiI_image {S : Set ℂ} (hS : IsConnected S) :
    IsConnected (expTwoPiI '' S) :=
  hS.image expTwoPiI differentiable_expTwoPiI.continuous.continuousOn

/-- `puncturedDisc` is connected. -/
theorem isConnected_puncturedDisc : IsConnected puncturedDisc := by
  rw [← image_expTwoPiI_upperHalfPlaneSet]
  exact isConnected_expTwoPiI_image isConnected_upperHalfPlaneSet

end ExpTwoPiI

section PeriodicFactorization

/-- A translation-invariant set `S` satisfying `(fun w ↦ w + 1) '' S = S` is invariant under
all integer translations `w ↦ w + k`. -/
private theorem add_int_mem_of_shift_image {S : Set ℂ}
    (hS_shift : (fun w : ℂ ↦ w + 1) '' S = S) {w : ℂ} (hw : w ∈ S) (k : ℤ) :
    w + k ∈ S := by
  have hadd : ∀ u ∈ S, u + 1 ∈ S := fun u hu ↦ by
    rw [← hS_shift]
    exact ⟨u, hu, rfl⟩
  have hsub : ∀ u ∈ S, u - 1 ∈ S := fun u hu ↦ by
    have hu' : u ∈ (fun v : ℂ ↦ v + 1) '' S := by rwa [hS_shift]
    obtain ⟨v, hv, hvu⟩ := hu'
    rwa [show u - 1 = v by linear_combination -hvu]
  induction k with
  | zero => simpa using hw
  | succ n ih =>
    push_cast
    rw [← add_assoc]
    exact hadd _ ih
  | pred n ih =>
    push_cast
    rw [show w + (-(n : ℂ) - 1) = (w + (-n : ℤ)) - 1 by push_cast; ring]
    exact hsub _ ih

/-- A `1`-periodic function on a translation-invariant set `S` is `ℤ`-periodic on `S`. -/
private theorem periodic_int_of_shift_image {S : Set ℂ} {F : ℂ → ℂ}
    (hS_shift : (fun w : ℂ ↦ w + 1) '' S = S)
    (hF_per : ∀ w ∈ S, F (w + 1) = F w) {w : ℂ} (hw : w ∈ S) (k : ℤ) :
    F (w + k) = F w := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hw_n : w + (n : ℂ) ∈ S := by
      simpa using add_int_mem_of_shift_image hS_shift hw n
    have ih' : F (w + (n : ℂ)) = F w := by simpa using ih
    push_cast
    rw [← add_assoc, hF_per _ hw_n, ih']
  | pred n ih =>
    have hmem : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) ∈ S :=
      add_int_mem_of_shift_image hS_shift hw (-(n : ℤ) - 1)
    have hstep := hF_per (w + ((-(n : ℤ) - 1 : ℤ) : ℂ)) hmem
    have heq : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 = w + ((-(n : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [heq] at hstep
    exact hstep.symm.trans ih

/-- Two functions agreeing with `F` along `expTwoPiI` on `S` agree on `expTwoPiI '' S`. -/
theorem eqOn_of_comp_expTwoPiI_eq {S : Set ℂ} {F f₁ f₂ : ℂ → ℂ}
    (h₁ : ∀ w ∈ S, F w = f₁ (expTwoPiI w))
    (h₂ : ∀ w ∈ S, F w = f₂ (expTwoPiI w)) :
    Set.EqOn f₁ f₂ (expTwoPiI '' S) := by
  rintro _ ⟨w, hw, rfl⟩
  exact (h₁ w hw).symm.trans (h₂ w hw)

/-- **Part (I) of the exponential intertwining lemma**: a `1`-periodic holomorphic function `F` on a
translation-invariant domain `S ⊆ ℂ` factors uniquely through `expTwoPiI` via a holomorphic
function `f` on the domain `expTwoPiI '' S`. -/
theorem exists_holomorphic_comp_expTwoPiI_of_periodic {S : Set ℂ} {F : ℂ → ℂ}
    (hS_open : IsOpen S) (hS_conn : IsConnected S)
    (hS_shift : (fun w : ℂ ↦ w + 1) '' S = S)
    (hF_diff : DifferentiableOn ℂ F S)
    (hF_per : ∀ w ∈ S, F (w + 1) = F w) :
    IsOpen (expTwoPiI '' S) ∧ IsConnected (expTwoPiI '' S) ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (expTwoPiI '' S) ∧
        (∀ w ∈ S, F w = f (expTwoPiI w)) ∧
        ∀ f' : ℂ → ℂ, (∀ w ∈ S, F w = f' (expTwoPiI w)) →
          Set.EqOn f' f (expTwoPiI '' S) := by
  classical
  refine ⟨isOpen_expTwoPiI_image hS_open, isConnected_expTwoPiI_image hS_conn, ?_⟩
  let f : ℂ → ℂ := fun z ↦
    if hz : z ∈ expTwoPiI '' S then F (Classical.choose hz) else 0
  have hf_eq : ∀ w ∈ S, F w = f (expTwoPiI w) := by
    intro w hw
    have hz : expTwoPiI w ∈ expTwoPiI '' S := ⟨w, hw, rfl⟩
    have hf_app : f (expTwoPiI w) = F (Classical.choose hz) := by
      dsimp only [f]
      split_ifs
      rfl
    rw [hf_app]
    obtain ⟨hw'_mem, hw'_eq⟩ := Classical.choose_spec hz
    obtain ⟨k, hk⟩ := expTwoPiI_eq_iff.mp hw'_eq
    rw [hk, periodic_int_of_shift_image hS_shift hF_per hw k]
  have hf_diff : DifferentiableOn ℂ f (expTwoPiI '' S) := by
    rintro z ⟨w₀, hw₀, rfl⟩
    obtain ⟨r, hr, ψ, hψ_diff, hψ_maps, -, -, hψ_inv⟩ :=
      exists_localInverse_expTwoPiI_at hS_open hw₀
    have hev : (F ∘ ψ) =ᶠ[𝓝 (expTwoPiI w₀)] f := by
      filter_upwards [Metric.ball_mem_nhds (expTwoPiI w₀) hr] with z' hz'
      simp only [Function.comp_apply, hf_eq (ψ z') (hψ_maps hz'), hψ_inv z' hz']
    have hcomp_diff : DifferentiableAt ℂ (F ∘ ψ) (expTwoPiI w₀) := by
      have hψ_at : DifferentiableAt ℂ ψ (expTwoPiI w₀) :=
        hψ_diff.differentiableAt (Metric.ball_mem_nhds _ hr)
      have hF_at : DifferentiableAt ℂ F (ψ (expTwoPiI w₀)) :=
        hF_diff.differentiableAt (hS_open.mem_nhds (hψ_maps (Metric.mem_ball_self hr)))
      exact hF_at.comp (expTwoPiI w₀) hψ_at
    exact (hcomp_diff.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  exact ⟨f, hf_diff, hf_eq, fun f' hf' ↦ eqOn_of_comp_expTwoPiI_eq hf' hf_eq⟩

end PeriodicFactorization

section UnivalentDescent

/-- Uniqueness on `unitDisc` of functions fixing `0` and intertwining with `expTwoPiI ∘ g`. -/
theorem eqOn_unitDisc_of_comp_expTwoPiI_eq {g f₁ f₂ : ℂ → ℂ}
    (hf₁_zero : f₁ 0 = 0) (hf₂_zero : f₂ 0 = 0)
    (hf₁_eq : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (g w) = f₁ (expTwoPiI w))
    (hf₂_eq : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (g w) = f₂ (expTwoPiI w)) :
    Set.EqOn f₁ f₂ unitDisc := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz_ne
  · exact hf₁_zero.trans hf₂_zero.symm
  · have hz_punc : z ∈ puncturedDisc := ⟨hz, hz_ne⟩
    rw [← image_expTwoPiI_upperHalfPlaneSet] at hz_punc
    obtain ⟨w, hw, rfl⟩ := hz_punc
    exact (hf₁_eq w hw).symm.trans (hf₂_eq w hw)

/-- If `g (w + 1) = g w + 1` on `upperHalfPlaneSet`, then `g (w + k) = g w + k` for all
`k : ℤ`. -/
private theorem add_int_eq_of_add_one {g : ℂ → ℂ}
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) (k : ℤ) :
    g (w + k) = g w + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hw_n : w + (n : ℂ) ∈ upperHalfPlaneSet := by
      simpa [mem_upperHalfPlaneSet_iff] using hw
    have ih' : g (w + (n : ℂ)) = g w + (n : ℂ) := by simpa using ih
    push_cast
    rw [← add_assoc, hg_per _ hw_n, ih']
    ring
  | pred n ih =>
    have hw_pred : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) ∈ upperHalfPlaneSet := by
      simpa [mem_upperHalfPlaneSet_iff] using hw
    have hstep := hg_per (w + ((-(n : ℤ) - 1 : ℤ) : ℂ)) hw_pred
    have heq : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 = w + ((-(n : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    rw [heq, ih] at hstep
    have hstep' : g (w + ((-(n : ℤ) - 1 : ℤ) : ℂ)) = g w + ((-(n : ℤ) : ℤ) : ℂ) - 1 :=
      eq_sub_of_add_eq hstep.symm
    rw [hstep']
    push_cast
    ring

/-- Every `f₀` holomorphic on `puncturedDisc` satisfying `f₀ (expTwoPiI w) = expTwoPiI (g w)` for a
univalent map `g` on `upperHalfPlaneSet` with `g (w + 1) = g w + 1` is injective and nonvanishing
on `puncturedDisc`, and meromorphic at `0`. -/
private theorem meromorphicAt_zero_of_univalent_upperHalfPlane {g f₀ : ℂ → ℂ}
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1)
    (hf₀_diff : DifferentiableOn ℂ f₀ puncturedDisc)
    (hf₀_eq : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (g w) = f₀ (expTwoPiI w)) :
    Set.InjOn f₀ puncturedDisc ∧ (∀ z ∈ puncturedDisc, f₀ z ≠ 0) ∧ MeromorphicAt f₀ 0 := by
  have hf₀_ne : ∀ z ∈ puncturedDisc, f₀ z ≠ 0 := by
    intro z hz
    rw [← image_expTwoPiI_upperHalfPlaneSet] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← hf₀_eq w hw]
    exact expTwoPiI_ne_zero _
  have hf₀_inj : Set.InjOn f₀ puncturedDisc := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [← image_expTwoPiI_upperHalfPlaneSet] at hz₁ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := hz₁
    obtain ⟨w₂, hw₂, rfl⟩ := hz₂
    have hexp : expTwoPiI (g w₁) = expTwoPiI (g w₂) := by
      rw [hf₀_eq w₁ hw₁, hf₀_eq w₂ hw₂, hEq]
    obtain ⟨k, hk⟩ := expTwoPiI_eq_iff.mp hexp
    have hw₂k : w₂ + k ∈ upperHalfPlaneSet := by
      simpa [mem_upperHalfPlaneSet_iff] using hw₂
    have hgk : g w₁ = g (w₂ + k) := by
      rw [add_int_eq_of_add_one hg_per hw₂ k, hk]
    have hw_eq : w₁ = w₂ + k := hg_inj hw₁ hw₂k hgk
    rw [hw_eq, expTwoPiI_add_int]
  let zStar : ℂ := (3 / 4 : ℝ)
  have hzStar_norm : ‖zStar‖ = 3 / 4 := by
    norm_num [zStar]
  have hB_sub : Metric.ball zStar (1 / 8) ⊆ puncturedDisc := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm_lt : ‖z‖ < 1 := by
      have h1 : ‖z‖ ≤ ‖z - zStar‖ + ‖zStar‖ := norm_le_norm_sub_add z zStar
      linarith
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg] at hz
      linarith
    exact mem_puncturedDisc_iff.mpr ⟨hz_norm_lt, hz_ne⟩
  have hB_open_im : IsOpen (f₀ '' Metric.ball zStar (1 / 8)) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball
      (hf₀_diff.mono hB_sub) (hf₀_inj.mono hB_sub)
  have hzStar_im : f₀ zStar ∈ f₀ '' Metric.ball zStar (1 / 8) :=
    ⟨zStar, Metric.mem_ball_self (by norm_num), rfl⟩
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hB_open_im (f₀ zStar) hzStar_im
  have hmiss : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2) \ {0}, ε ≤ ‖f₀ z - f₀ zStar‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hmem_ball : f₀ z ∈ Metric.ball (f₀ zStar) ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using hlt
    obtain ⟨z', hz'B, hz'_eq⟩ := hε_sub hmem_ball
    have hz_punc : z ∈ puncturedDisc :=
      ⟨Metric.ball_subset_ball (by norm_num) hz.1, hz.2⟩
    have hz'_eq_z : z' = z := hf₀_inj (hB_sub hz'B) hz_punc hz'_eq
    rw [hz'_eq_z, Metric.mem_ball, dist_eq_norm] at hz'B
    have hz_half : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    have htri : ‖zStar‖ ≤ ‖z‖ + ‖z - zStar‖ := by
      have hsub : zStar = z - (z - zStar) := by ring
      calc
        ‖zStar‖ = ‖z - (z - zStar)‖ := congrArg norm hsub
        _ ≤ ‖z‖ + ‖z - zStar‖ := norm_sub_le _ _
    linarith
  have hdiff_half : DifferentiableOn ℂ f₀ (Metric.ball (0 : ℂ) (1 / 2) \ {0}) :=
    hf₀_diff.mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (by norm_num)))
  exact ⟨hf₀_inj, hf₀_ne, (Complex.casoratiWeierstrass_at_point (by norm_num) hε
    hdiff_half hmiss).2⟩

/-- Winding computation along the circle `|z| = Real.exp (-2 * Real.pi)` for a map `f₀` on
`puncturedDisc` satisfying `f₀ (expTwoPiI w) = expTwoPiI (g w)` with `g (w + 1) = g w + 1`. -/
private theorem circleIntegral_logDeriv_eq_two_pi_I {g f₀ : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1)
    (hf₀_diff : DifferentiableOn ℂ f₀ puncturedDisc)
    (hf₀_ne : ∀ z ∈ puncturedDisc, f₀ z ≠ 0)
    (hf₀_eq : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (g w) = f₀ (expTwoPiI w)) :
    circleIntegral (logDeriv f₀) 0 (Real.exp (-2 * Real.pi)) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let R : ℝ := Real.exp (-2 * Real.pi)
  let w : ℝ → ℂ := fun θ ↦ Complex.I + (θ : ℂ) / (2 * Real.pi)
  have hw_mem : ∀ θ : ℝ, w θ ∈ upperHalfPlaneSet := by
    intro θ
    simp [w, mem_upperHalfPlaneSet_iff, Complex.div_im]
  have hcircle_eq : ∀ θ : ℝ, circleMap 0 R θ = expTwoPiI (w θ) := by
    intro θ
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hR : (R : ℂ) = Complex.exp (-2 * Real.pi : ℂ) := by
      simp [R]
    rw [circleMap, zero_add, expTwoPiI_apply, hR, ← Complex.exp_add]
    congr 1
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * w θ =
        (-2 * (Real.pi : ℂ)) + (θ : ℂ) * Complex.I := by
      simp only [w, mul_add]
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * Complex.I = -2 * (Real.pi : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I]
        ring
      have h2 :
          2 * (Real.pi : ℂ) * Complex.I * ((θ : ℂ) / (2 * Real.pi)) = (θ : ℂ) * Complex.I := by
        field_simp [hpi]
      rw [h1, h2]
    rw [hmul]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : ∀ θ : ℝ,
      deriv (circleMap 0 R) θ • logDeriv f₀ (circleMap 0 R θ) =
        2 * (Real.pi : ℂ) * Complex.I * ((2 * (Real.pi : ℂ))⁻¹ * deriv g (w θ)) := by
    intro θ
    have hw_at : w θ ∈ upperHalfPlaneSet := hw_mem θ
    have hexp_mem : expTwoPiI (w θ) ∈ puncturedDisc :=
      expTwoPiI_mem_puncturedDisc_iff.mpr hw_at
    have hf₀_at : DifferentiableAt ℂ f₀ (expTwoPiI (w θ)) :=
      hf₀_diff.differentiableAt (isOpen_puncturedDisc.mem_nhds hexp_mem)
    have hg_at : DifferentiableAt ℂ g (w θ) :=
      hg_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw_at)
    have hev : (fun ζ ↦ f₀ (expTwoPiI ζ)) =ᶠ[𝓝 (w θ)] (fun ζ ↦ expTwoPiI (g ζ)) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw_at] with ζ hζ
      exact (hf₀_eq ζ hζ).symm
    have hderiv_comp := hev.deriv_eq
    have hlhs : deriv (fun ζ ↦ f₀ (expTwoPiI ζ)) (w θ) =
        deriv f₀ (expTwoPiI (w θ)) * (2 * Real.pi * Complex.I * expTwoPiI (w θ)) := by
      change deriv (f₀ ∘ expTwoPiI) (w θ) = _
      exact (hf₀_at.hasDerivAt.comp (w θ) (hasDerivAt_expTwoPiI (w θ))).deriv
    have hrhs : deriv (fun ζ ↦ expTwoPiI (g ζ)) (w θ) =
        2 * Real.pi * Complex.I * f₀ (expTwoPiI (w θ)) * deriv g (w θ) := by
      change deriv (expTwoPiI ∘ g) (w θ) = _
      rw [((hasDerivAt_expTwoPiI (g (w θ))).comp (w θ) hg_at.hasDerivAt).deriv,
        hf₀_eq (w θ) hw_at]
    rw [hlhs, hrhs] at hderiv_comp
    have hf₀_w_ne : f₀ (expTwoPiI (w θ)) ≠ 0 := hf₀_ne _ hexp_mem
    rw [deriv_circleMap, hcircle_eq θ, smul_eq_mul, logDeriv_apply]
    have hdiv : deriv f₀ (expTwoPiI (w θ)) * expTwoPiI (w θ) =
        f₀ (expTwoPiI (w θ)) * deriv g (w θ) := by
      apply mul_right_cancel₀ h2piI
      linear_combination hderiv_comp
    calc
      (expTwoPiI (w θ) * Complex.I) *
          (deriv f₀ (expTwoPiI (w θ)) / f₀ (expTwoPiI (w θ)))
          = Complex.I * ((deriv f₀ (expTwoPiI (w θ)) * expTwoPiI (w θ)) /
              f₀ (expTwoPiI (w θ))) := by ring
      _ = Complex.I * ((f₀ (expTwoPiI (w θ)) * deriv g (w θ)) /
              f₀ (expTwoPiI (w θ))) := by rw [hdiv]
      _ = Complex.I * deriv g (w θ) := by
          rw [mul_div_cancel_left₀ _ hf₀_w_ne]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((2 * (Real.pi : ℂ))⁻¹ * deriv g (w θ)) := by
          field_simp [hpiC]
  have hw_cont : Continuous w :=
    continuous_const.add ((Complex.continuous_ofReal).div_const _)
  have hdg_cont : Continuous (fun θ : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * deriv g (w θ)) := by
    have hgan : AnalyticOnNhd ℂ g upperHalfPlaneSet :=
      hg_diff.analyticOnNhd isOpen_upperHalfPlaneSet
    have hd_cont : ContinuousOn (deriv g) upperHalfPlaneSet := hgan.deriv.continuousOn
    exact continuous_const.mul (hd_cont.comp_continuous hw_cont hw_mem)
  have hG_deriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ g (w t))
      ((2 * (Real.pi : ℂ))⁻¹ * deriv g (w θ)) θ := by
    intro θ
    have hg_at : DifferentiableAt ℂ g (w θ) :=
      hg_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds (hw_mem θ))
    have hw_deriv : HasDerivAt w ((2 * (Real.pi : ℂ))⁻¹) θ := by
      have hdiv_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / (2 * (Real.pi : ℂ)))
          ((1 : ℂ) / (2 * (Real.pi : ℂ))) θ :=
        (hasDerivAt_id θ).ofReal_comp.div_const (2 * (Real.pi : ℂ))
      have hadd_d := hdiv_d.const_add Complex.I
      change HasDerivAt w ((1 : ℂ) / (2 * (Real.pi : ℂ))) θ at hadd_d
      rwa [one_div] at hadd_d
    have hscomp := hg_at.hasDerivAt.scomp θ hw_deriv
    rw [smul_eq_mul] at hscomp
    exact hscomp
  calc
    circleIntegral (logDeriv f₀) 0 R
        = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap 0 R) θ • logDeriv f₀ (circleMap 0 R θ) := rfl
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            2 * (Real.pi : ℂ) * Complex.I * ((2 * (Real.pi : ℂ))⁻¹ * deriv g (w θ)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ hint_eq θ
    _ = 2 * (Real.pi : ℂ) * Complex.I *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * (Real.pi : ℂ))⁻¹ * deriv g (w θ) := by
        rw [intervalIntegral.integral_const_mul]
    _ = 2 * (Real.pi : ℂ) * Complex.I * (g (w (2 * Real.pi)) - g (w 0)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG_deriv θ)
          (hdg_cont.intervalIntegrable _ _)]
    _ = 2 * (Real.pi : ℂ) * Complex.I := by
        have hw2pi : w (2 * Real.pi) = Complex.I + 1 := by
          simp only [w]
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat,
            div_self (mul_ne_zero (by norm_num) hpiC)]
        have hw0 : w 0 = Complex.I := by simp [w]
        rw [hw2pi, hw0, hg_per Complex.I I_mem_upperHalfPlaneSet]
        ring

/-- **Part (II) of the exponential intertwining lemma**: a univalent function `g` on
`upperHalfPlaneSet` satisfying `g (w + 1) = g w + 1` descends via `expTwoPiI` to a unique
univalent function `f` on `unitDisc` with `f 0 = 0` and `expTwoPiI (g w) = f (expTwoPiI w)`. -/
theorem exists_univalent_unitDisc_comp_expTwoPiI {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisc ∧ Set.InjOn f unitDisc ∧ f 0 = 0 ∧
      (∀ w ∈ upperHalfPlaneSet, expTwoPiI (g w) = f (expTwoPiI w)) ∧
      (∀ z ∈ puncturedDisc, f z ≠ 0) ∧ deriv f 0 ≠ 0 ∧
      ∀ f' : ℂ → ℂ, f' 0 = 0 →
        (∀ w ∈ upperHalfPlaneSet, expTwoPiI (g w) = f' (expTwoPiI w)) →
        Set.EqOn f' f unitDisc := by
  have hF_diff : DifferentiableOn ℂ (fun w ↦ expTwoPiI (g w)) upperHalfPlaneSet :=
    differentiable_expTwoPiI.comp_differentiableOn hg_diff
  have hF_per : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (g (w + 1)) = expTwoPiI (g w) := by
    intro w hw
    rw [hg_per w hw, expTwoPiI_add_one]
  obtain ⟨-, -, f₀, hf₀_diff, hf₀_eq, -⟩ :=
    exists_holomorphic_comp_expTwoPiI_of_periodic isOpen_upperHalfPlaneSet
      isConnected_upperHalfPlaneSet shift_image_upperHalfPlaneSet hF_diff hF_per
  rw [image_expTwoPiI_upperHalfPlaneSet] at hf₀_diff
  obtain ⟨hf₀_inj, hf₀_ne, hf₀_mero⟩ :=
    meromorphicAt_zero_of_univalent_upperHalfPlane hg_inj hg_per hf₀_diff hf₀_eq
  let R : ℝ := Real.exp (-2 * Real.pi)
  have hR_pos : 0 < R := Real.exp_pos _
  have hR_lt_one : R < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ unitDisc :=
    Metric.closedBall_subset_ball hR_lt_one
  have hf₀_ntop : meromorphicOrderAt f₀ 0 ≠ ⊤ := by
    rw [ne_eq, meromorphicOrderAt_eq_top_iff]
    intro hev
    obtain ⟨ρ, hρ, hρ_sub⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp hev
    let r' : ℝ := min (ρ / 2) (1 / 2)
    have hr'_pos : 0 < r' := lt_min (half_pos hρ) (by norm_num)
    have hr'_ne : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'_pos.ne'
    have hr'_ball : (r' : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hr'_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ)
    have hr'_punc : (r' : ℂ) ∈ puncturedDisc := by
      refine mem_puncturedDisc_iff.mpr ⟨?_, hr'_ne⟩
      rw [Complex.norm_of_nonneg hr'_pos.le]
      exact (min_le_right _ _).trans_lt (by norm_num)
    exact hf₀_ne _ hr'_punc (hρ_sub ⟨hr'_ball, hr'_ne⟩)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hf₀_ntop
  have hf₀_mero_cb : MeromorphicOn f₀ (Metric.closedBall 0 R) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hzne
    · exact hf₀_mero
    · have hz_punc : z ∈ puncturedDisc := ⟨hcb_sub hz, hzne⟩
      exact (hf₀_diff.analyticAt (isOpen_puncturedDisc.mem_nhds hz_punc)).meromorphicAt
  have honly : ∀ z ∈ Metric.closedBall (0 : ℂ) R, meromorphicOrderAt f₀ z ≠ 0 → z = 0 := by
    intro z hz hord_ne
    by_contra hzne
    have hz_punc : z ∈ puncturedDisc := ⟨hcb_sub hz, hzne⟩
    have hz_an : AnalyticAt ℂ f₀ z := hf₀_diff.analyticAt (isOpen_puncturedDisc.mem_nhds hz_punc)
    have hz_ord : meromorphicOrderAt f₀ z = 0 := by
      rw [hz_an.meromorphicOrderAt_eq, hz_an.analyticOrderAt_eq_zero.mpr (hf₀_ne z hz_punc)]
      simp
    exact hord_ne hz_ord
  have harg := TauCeti.Contour.argumentPrinciple_local hR_pos hf₀_mero_cb honly hn.symm
  have hint := circleIntegral_logDeriv_eq_two_pi_I hg_diff hg_per hf₀_diff hf₀_ne hf₀_eq
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hn_one : n = 1 := by
    have hC : (n : ℂ) = 1 := by
      apply mul_left_cancel₀ h2piI
      calc
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = circleIntegral (logDeriv f₀) 0 R := harg.symm
        _ = 2 * (Real.pi : ℂ) * Complex.I * 1 := by rw [hint, mul_one]
    exact_mod_cast hC
  have hord_one : meromorphicOrderAt f₀ 0 = (1 : ℤ) := hn_one ▸ hn.symm
  obtain ⟨h, hh_an, hh_ne, hh_eq⟩ := (meromorphicOrderAt_eq_int_iff hf₀_mero).mp hord_one
  let f : ℂ → ℂ := Function.update f₀ 0 0
  have hf_zero : f 0 = 0 := Function.update_self 0 0 f₀
  have hh_eq' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → f₀ z = z * h z := by
    have hmem := eventually_nhdsWithin_iff.mp hh_eq
    refine hmem.mono fun z hz hzne ↦ ?_
    simpa [sub_zero, zpow_one, smul_eq_mul] using hz hzne
  have hf_eq_nhds : f =ᶠ[𝓝 0] fun z ↦ z * h z := by
    refine hh_eq'.mono fun z hz ↦ ?_
    rcases eq_or_ne z 0 with rfl | hzne
    · simp [hf_zero]
    · simpa [f, Function.update_of_ne hzne] using hz hzne
  have hf_an0 : AnalyticAt ℂ f 0 := (analyticAt_id.mul hh_an).congr hf_eq_nhds.symm
  have hf_deriv0 : deriv f 0 ≠ 0 := by
    rw [hf_eq_nhds.deriv_eq]
    have hmul_deriv : HasDerivAt (fun z : ℂ ↦ z * h z) (1 * h 0 + 0 * deriv h 0) 0 :=
      (hasDerivAt_id 0).mul hh_an.differentiableAt.hasDerivAt
    simpa [hmul_deriv.deriv] using hh_ne
  have hf_diff : DifferentiableOn ℂ f unitDisc := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hzne
    · exact hf_an0.differentiableAt.differentiableWithinAt
    · have hz_punc : z ∈ puncturedDisc := ⟨hz, hzne⟩
      have hf₀_at : DifferentiableAt ℂ f₀ z :=
        hf₀_diff.differentiableAt (isOpen_puncturedDisc.mem_nhds hz_punc)
      have hev : f =ᶠ[𝓝 z] f₀ := by
        filter_upwards [eventually_ne_nhds hzne] with w hw using Function.update_of_ne hw 0 f₀
      exact (hf₀_at.congr_of_eventuallyEq hev).differentiableWithinAt
  have hf_ne : ∀ z ∈ puncturedDisc, f z ≠ 0 := fun z hz ↦ by
    rw [show f z = f₀ z from Function.update_of_ne hz.2 0 f₀]
    exact hf₀_ne z hz
  have hf_eq : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (g w) = f (expTwoPiI w) := fun w hw ↦ by
    rw [show f (expTwoPiI w) = f₀ (expTwoPiI w) from
      Function.update_of_ne (expTwoPiI_ne_zero w) 0 f₀]
    exact hf₀_eq w hw
  have hf_inj : Set.InjOn f unitDisc := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rcases eq_or_ne z₁ 0 with rfl | h1 <;> rcases eq_or_ne z₂ 0 with rfl | h2
    · rfl
    · exact absurd (hEq.symm.trans hf_zero) (hf_ne z₂ ⟨hz₂, h2⟩)
    · exact absurd (hEq.trans hf_zero) (hf_ne z₁ ⟨hz₁, h1⟩)
    · have hz₁' : f z₁ = f₀ z₁ := Function.update_of_ne h1 0 f₀
      have hz₂' : f z₂ = f₀ z₂ := Function.update_of_ne h2 0 f₀
      exact hf₀_inj ⟨hz₁, h1⟩ ⟨hz₂, h2⟩ (hz₁'.symm.trans (hEq.trans hz₂'))
  exact ⟨f, hf_diff, hf_inj, hf_zero, hf_eq, hf_ne, hf_deriv0,
    fun f' hf'_zero hf'_eq ↦ eqOn_unitDisc_of_comp_expTwoPiI_eq hf'_zero hf_zero hf'_eq hf_eq⟩

end UnivalentDescent

section UnivalentLift

/-- Any two continuous functions on `upperHalfPlaneSet` whose images under `expTwoPiI` agree with
`f ∘ expTwoPiI` differ by a constant integer `k : ℤ` on `upperHalfPlaneSet`. -/
theorem exists_int_add_eqOn_upperHalfPlaneSet_of_expTwoPiI_eq {f F₁ F₂ : ℂ → ℂ}
    (hF₁_cont : ContinuousOn F₁ upperHalfPlaneSet)
    (hF₂_cont : ContinuousOn F₂ upperHalfPlaneSet)
    (h₁ : ∀ w ∈ upperHalfPlaneSet, f (expTwoPiI w) = expTwoPiI (F₁ w))
    (h₂ : ∀ w ∈ upperHalfPlaneSet, f (expTwoPiI w) = expTwoPiI (F₂ w)) :
    ∃ k : ℤ, ∀ w ∈ upperHalfPlaneSet, F₁ w = F₂ w + k := by
  let φ : ℂ → ℂ := fun w ↦ F₁ w - F₂ w
  have hφ_int : ∀ w ∈ upperHalfPlaneSet, ∃ m : ℤ, φ w = m := by
    intro w hw
    have hexp : expTwoPiI (F₁ w) = expTwoPiI (F₂ w) := (h₁ w hw).symm.trans (h₂ w hw)
    obtain ⟨m, hm⟩ := expTwoPiI_eq_iff.mp hexp
    exact ⟨m, sub_eq_iff_eq_add'.mpr hm⟩
  obtain ⟨k, hk⟩ := hφ_int Complex.I I_mem_upperHalfPlaneSet
  refine ⟨k, fun w hw ↦ ?_⟩
  have hφ_cont : ContinuousOn φ upperHalfPlaneSet := hF₁_cont.sub hF₂_cont
  have him_pre : IsPreconnected (φ '' upperHalfPlaneSet) :=
    isConnected_upperHalfPlaneSet.isPreconnected.image φ hφ_cont
  let u : Set ℂ := Metric.ball (k : ℂ) (1 / 2)
  let v : Set ℂ := (Metric.closedBall (k : ℂ) (1 / 2))ᶜ
  have hsub : φ '' upperHalfPlaneSet ⊆ u ∪ v := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, hm⟩ := hφ_int z hz
    rw [hm]
    by_cases hmk : m = k
    · left
      subst hmk
      exact Metric.mem_ball_self (by norm_num)
    · right
      simp only [v, Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
      have hdist : ‖(m : ℂ) - (k : ℂ)‖ = |(m - k : ℝ)| := by
        simpa [← Complex.ofReal_intCast] using Complex.norm_real ((m : ℝ) - (k : ℝ))
      have hge : (1 : ℝ) ≤ |(m - k : ℝ)| := by
        have hne : m - k ≠ 0 := sub_ne_zero.mpr hmk
        have hpos : (1 : ℤ) ≤ |m - k| := Int.one_le_abs hne
        exact_mod_cast hpos
      rw [hdist]
      linarith
  have hdisj : Disjoint u v :=
    Set.disjoint_compl_right_iff_subset.mpr Metric.ball_subset_closedBall
  have hne : ((φ '' upperHalfPlaneSet) ∩ u).Nonempty :=
    ⟨k, ⟨Complex.I, I_mem_upperHalfPlaneSet, hk⟩, Metric.mem_ball_self (by norm_num)⟩
  have hsub_u : φ '' upperHalfPlaneSet ⊆ u :=
    him_pre.subset_left_of_subset_union Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl hdisj hsub hne
  have hball : ‖φ w - (k : ℂ)‖ < 1 / 2 := by
    simpa [u, Metric.mem_ball, dist_eq_norm] using hsub_u ⟨w, hw, rfl⟩
  obtain ⟨m, hm⟩ := hφ_int w hw
  rw [hm] at hball
  have hdist : ‖(m : ℂ) - (k : ℂ)‖ = |(m - k : ℝ)| := by
    simpa [← Complex.ofReal_intCast] using Complex.norm_real ((m : ℝ) - (k : ℝ))
  have hmk : m = k := by
    by_contra hne_mk
    have hge : (1 : ℝ) ≤ |(m - k : ℝ)| := by
      have hpos : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hne_mk)
      exact_mod_cast hpos
    linarith
  have hφ_eq : φ w = k := hm.trans (by rw [hmk])
  exact sub_eq_iff_eq_add'.mp hφ_eq

/-- **Part (III) of the exponential intertwining lemma (converse)**: any univalent holomorphic
map `f` on `unitDisc` fixing `0` lifts via `expTwoPiI` to a univalent holomorphic map `F` on
`upperHalfPlaneSet` satisfying `F (w + 1) = F w + 1`, unique up to an additive integer `k : ℤ`. -/
theorem exists_univalent_upperHalfPlane_periodic_of_unitDisc {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f unitDisc)
    (hf_inj : Set.InjOn f unitDisc) (hf0 : f 0 = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlaneSet ∧ Set.InjOn F upperHalfPlaneSet ∧
      (∀ w ∈ upperHalfPlaneSet, F (w + 1) = F w + 1) ∧
      (∀ w ∈ upperHalfPlaneSet, f (expTwoPiI w) = expTwoPiI (F w)) ∧
      ∀ F' : ℂ → ℂ, ContinuousOn F' upperHalfPlaneSet →
        (∀ w ∈ upperHalfPlaneSet, f (expTwoPiI w) = expTwoPiI (F' w)) →
        ∃ k : ℤ, ∀ w ∈ upperHalfPlaneSet, F' w = F w + k := by
  let h : ℂ → ℂ := dslope f 0
  have hh_diff : DifferentiableOn ℂ h unitDisc :=
    (Complex.differentiableOn_dslope (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)).mpr hf_diff
  have hh_mul : ∀ z : ℂ, z * h z = f z := fun z ↦ by
    simpa [h, hf0, sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z
  have hh_ne : ∀ z ∈ unitDisc, h z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hzne
    · rw [show h 0 = deriv f 0 from dslope_same f 0]
      exact TauCeti.deriv_ne_zero_of_injOn hf_diff isOpen_unitDisc hf_inj zero_mem_unitDisc
    · intro hz0
      have hfz0 : f z = 0 := by rw [← hh_mul z, hz0, mul_zero]
      exact hzne (hf_inj hz zero_mem_unitDisc (hfz0.trans hf0.symm))
  have hh_zero : (0 : ℂ) ∉ h '' unitDisc := by
    rintro ⟨z, hz, hz0⟩
    exact hh_ne z hz hz0
  obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    isSimplyConnected_unitDisc isOpen_unitDisc hh_diff hh_zero
  let F : ℂ → ℂ := fun w ↦ w + L (expTwoPiI w) / (2 * Real.pi * Complex.I)
  have hF_diff : DifferentiableOn ℂ F upperHalfPlaneSet := by
    refine differentiableOn_id.add ((hL_diff.comp differentiable_expTwoPiI.differentiableOn
      fun w hw ↦ ?_).div_const _)
    exact expTwoPiI_mem_unitDisc_iff.mpr hw
  have hF_per : ∀ w ∈ upperHalfPlaneSet, F (w + 1) = F w + 1 := by
    intro w _
    simp only [F, expTwoPiI_add_one]
    ring
  have hF_eq : ∀ w ∈ upperHalfPlaneSet, f (expTwoPiI w) = expTwoPiI (F w) := by
    intro w hw
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hL_w : Complex.exp (L (expTwoPiI w)) = h (expTwoPiI w) :=
      hL_eq (expTwoPiI_mem_unitDisc_iff.mpr hw)
    calc
      f (expTwoPiI w) = expTwoPiI w * h (expTwoPiI w) := (hh_mul (expTwoPiI w)).symm
      _ = expTwoPiI w * Complex.exp (L (expTwoPiI w)) := by rw [hL_w]
      _ = Complex.exp (2 * Real.pi * Complex.I * w + L (expTwoPiI w)) := by
          rw [expTwoPiI_apply, Complex.exp_add]
      _ = expTwoPiI (F w) := by
          have hF : F w = w + L (expTwoPiI w) / (2 * Real.pi * Complex.I) := rfl
          rw [expTwoPiI_apply (F w), hF]
          congr 1
          field_simp [hc]
  have hF_inj : Set.InjOn F upperHalfPlaneSet := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hf_eq : f (expTwoPiI w₁) = f (expTwoPiI w₂) := by
      rw [hF_eq w₁ hw₁, hF_eq w₂ hw₂, hEq]
    have hexp_eq : expTwoPiI w₁ = expTwoPiI w₂ :=
      hf_inj (expTwoPiI_mem_unitDisc_iff.mpr hw₁) (expTwoPiI_mem_unitDisc_iff.mpr hw₂) hf_eq
    obtain ⟨k, hk⟩ := expTwoPiI_eq_iff.mp hexp_eq
    have hFk : F (w₂ + k) = F w₂ + k := add_int_eq_of_add_one hF_per hw₂ k
    have hk0 : (k : ℂ) = 0 := by
      have h1 : F w₂ = F w₂ + k := hEq.symm.trans (by rw [hk, hFk])
      linear_combination -h1
    have hk_int : k = 0 := Int.cast_eq_zero.mp hk0
    simpa [hk_int] using hk
  exact ⟨F, hF_diff, hF_inj, hF_per, hF_eq, fun F' hF'_cont hF'_eq ↦
    exists_int_add_eqOn_upperHalfPlaneSet_of_expTwoPiI_eq hF'_cont hF_diff.continuousOn
      hF'_eq hF_eq⟩

end UnivalentLift

end Papers.arxiv_2311_04134

end
