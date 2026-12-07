module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v2),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2309_00204.TravellingWave
public import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linearised Travelling Wave Operator, Dispersion Relation, and Sturm--Liouville Form

This module formalizes the operator-theoretic, spectral-geometry, and Sturm--Liouville setup of
Section 2.4.2 of Miller, Tam, Marangell, Wechselberger, and Bradshaw-Hajek, *Analytic
shock-fronted solutions to a reaction--diffusion equation with negative diffusivity*
(`arXiv:2309.00204v2`). All results are proved under standard Lean axioms.

## Main declarations

* `negHalfMeasure`, `IsH2ZeroRep`, `h2ZeroSubmodule`: the half-line Lebesgue measure on
  `(-∞, 0)`, the Sobolev representation predicate for `H²((-∞, 0)) ∩ H¹₀((-∞, 0))` (with `C¹`
  continuity across the shock `z_s`, far-field decay `p(z), p'(z) → 0` as `z → -∞`, and a.e.
  uniqueness), and the corresponding domain submodule of `Lp ℂ 2 (volume.restrict (Iio 0))`.
* `twCoeffA2`, `twCoeffA1`, `twCoeffA0`, `twLinExpr`, `twLinOp`, `isClosed_spectrum_twLinOp`,
  `mem_spectrum_twLinOp_of_eigenvalue`, `twLinExpr_eq_divergence_form`,
  `eigenfunction_classical_ode`: the unbounded linearised operator
  `L(ū) p = (D(ū) p)_{zz} + c p_z + R'(ū) p` as a `LinearPMap` on
  `Lp ℂ 2 (volume.restrict (Iio 0))`, closedness of its spectrum via `LinearPMap.spectrum`, exact
  divergence-form agreement away from the shock, and classical ODE regularity of eigenfunctions.
* `posReSqrt`, `charDisc`, `charRootPlus`, `charRootMinus`, `dispersionCurve`, `omegaRegion`,
  `leftRegion`: the far-field characteristic exponents `r_±(λ)`, the parabolic dispersion curve,
  its interior `B` (`leftRegion`) and exterior `Ω` (`omegaRegion`), exact real-part sign
  characterizations, and `(closure B)ᶜ = Ω`.
* `slExpFactor`, `slWeightS1`, `slWeightS2`, `slWeightS3`, `sturm_liouville_identity`,
  `slExpFactor_asymp`, `slWeightS1_asymp`, `slWeightS3_asymp`, `slWeightS3_unbounded_atBot`,
  `integrating_factor_square_mismatch`: the Sturm--Liouville weights, global continuity across
  the shock, exact Sturm--Liouville differential identity `(S₁ p')' + S₂ p = S₃ L(ū) p`, exact
  far-field exponential asymptotics, and formal verifications of two proof discrepancies.

## Source correspondence

* `ShockFrontedSolutions_R1.tex` (`arXiv:2309.00204v2`):
  - Section 2.4.2 (`subsubsection:TWS_Stability`): eqs.
    `equation:travelling_wave_perturbation_ode`, `equation:travelling_wave_perturbation_u=1`,
    `equation:dispersion_relation`, `eq:Sturm`, and the weight definitions `S₁, S₂, S₃`.

## Formalization Notes

* `slWeightS3_unbounded_atBot`: at L1196, the proof states that `S₃` is bounded on `(-∞, 0)`,
  whereas `S₃(z) → +∞` exponentially as `z → -∞` (consistent with the asymptotic growth rate
  used immediately afterward at L1200).
* `integrating_factor_square_mismatch`: at L1176, the stated integrating factor has prefactor
  `D(ū)²` (which is `S₁`), whereas producing `(S₁ p')' + S₂ p = λ S₃ p` requires multiplying the
  linearised ODE by `S₃ = D(ū) exp(-k D(0) ∫ D(ū)⁻¹ dz)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2309_00204

/-! ### Section 1: Half-Line `L²` Space and Sobolev Domain `H²((-∞, 0)) ∩ H¹₀((-∞, 0))` -/

/-- Lebesgue measure restricted to the negative half-line `(-∞, 0)`. -/
def negHalfMeasure : Measure ℝ :=
  volume.restrict (Iio (0 : ℝ))

theorem negHalfMeasure_def : negHalfMeasure = volume.restrict (Iio (0 : ℝ)) := by rfl

/-- Representation predicate for an element of `H²((-∞, 0)) ∩ H¹₀((-∞, 0))`: `p`, its first
derivative `p₁`, and its weak second derivative `p₂` lie in `L²((-∞, 0); ℂ)`, `p(0) = 0`, and
both `p` and `p₁` satisfy the fundamental theorem of calculus on every compact subinterval of
`(-∞, 0]`. In particular `p` is `C¹` on `(-∞, 0]`, enforcing `C¹` continuity across the shock. -/
def IsH2ZeroRep (p p₁ p₂ : ℝ → ℂ) : Prop :=
  MemLp p 2 (volume.restrict (Iio (0 : ℝ))) ∧
  MemLp p₁ 2 (volume.restrict (Iio (0 : ℝ))) ∧
  MemLp p₂ 2 (volume.restrict (Iio (0 : ℝ))) ∧
  p 0 = 0 ∧
  (∀ x y : ℝ, x ≤ y → y ≤ 0 → p y - p x = ∫ t in x..y, p₁ t) ∧
  (∀ x y : ℝ, x ≤ y → y ≤ 0 → p₁ y - p₁ x = ∫ t in x..y, p₂ t)

theorem isH2ZeroRep_def (p p₁ p₂ : ℝ → ℂ) :
    IsH2ZeroRep p p₁ p₂ ↔
      MemLp p 2 (volume.restrict (Iio (0 : ℝ))) ∧
      MemLp p₁ 2 (volume.restrict (Iio (0 : ℝ))) ∧
      MemLp p₂ 2 (volume.restrict (Iio (0 : ℝ))) ∧
      p 0 = 0 ∧
      (∀ x y : ℝ, x ≤ y → y ≤ 0 → p y - p x = ∫ t in x..y, p₁ t) ∧
      (∀ x y : ℝ, x ≤ y → y ≤ 0 → p₁ y - p₁ x = ∫ t in x..y, p₂ t) := by
  rfl

private theorem restrict_Ioc_le_Iio {x y : ℝ} (hy : y ≤ 0) :
    volume.restrict (Ioc x y) ≤ volume.restrict (Iio (0 : ℝ)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact Measure.restrict_mono (fun _ ht ↦ (mem_Ioo.mp ht).2.trans_le hy) le_rfl

private theorem intervalIntegrable_of_memLp_Iio {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Iio (0 : ℝ)))) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    IntervalIntegrable f volume x y :=
  ⟨(hf.mono_measure (restrict_Ioc_le_Iio hy)).integrable one_le_two,
   (hf.mono_measure (restrict_Ioc_le_Iio hx)).integrable one_le_two⟩

/-- The zero triple satisfies `IsH2ZeroRep`. -/
theorem isH2ZeroRep_zero : IsH2ZeroRep 0 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, MemLp.zero, rfl, ?_, ?_⟩ <;> intro _ _ _ _ <;> simp

/-- Interval integrability of the first derivative on subintervals of `(-∞, 0]`. -/
theorem IsH2ZeroRep.intervalIntegrable_fst {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂)
    {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) : IntervalIntegrable p₁ volume x y :=
  intervalIntegrable_of_memLp_Iio h.2.1 (hxy.trans hy) hy

/-- Interval integrability of the weak second derivative on subintervals of `(-∞, 0]`. -/
theorem IsH2ZeroRep.intervalIntegrable_snd {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂)
    {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) : IntervalIntegrable p₂ volume x y :=
  intervalIntegrable_of_memLp_Iio h.2.2.1 (hxy.trans hy) hy

/-- Sum of two `H² ∩ H¹₀` representatives. -/
theorem IsH2ZeroRep.add {p p₁ p₂ q q₁ q₂ : ℝ → ℂ}
    (hp : IsH2ZeroRep p p₁ p₂) (hq : IsH2ZeroRep q q₁ q₂) :
    IsH2ZeroRep (p + q) (p₁ + q₁) (p₂ + q₂) := by
  refine ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, hp.2.2.1.add hq.2.2.1, by simp [hp.2.2.2.1, hq.2.2.2.1],
    fun x y hxy hy ↦ ?_, fun x y hxy hy ↦ ?_⟩
  · have hi := intervalIntegral.integral_add (hp.intervalIntegrable_fst hxy hy)
      (hq.intervalIntegrable_fst hxy hy)
    simp only [Pi.add_apply] at hi ⊢
    rw [hi, ← hp.2.2.2.2.1 x y hxy hy, ← hq.2.2.2.2.1 x y hxy hy]; ring
  · have hi := intervalIntegral.integral_add (hp.intervalIntegrable_snd hxy hy)
      (hq.intervalIntegrable_snd hxy hy)
    simp only [Pi.add_apply] at hi ⊢
    rw [hi, ← hp.2.2.2.2.2 x y hxy hy, ← hq.2.2.2.2.2 x y hxy hy]; ring

/-- Scalar multiple of an `H² ∩ H¹₀` representative. -/
theorem IsH2ZeroRep.smul {p p₁ p₂ : ℝ → ℂ} (hp : IsH2ZeroRep p p₁ p₂) (c : ℂ) :
    IsH2ZeroRep (c • p) (c • p₁) (c • p₂) := by
  refine ⟨hp.1.const_smul c, hp.2.1.const_smul c, hp.2.2.1.const_smul c, by simp [hp.2.2.2.1],
    fun x y hxy hy ↦ ?_, fun x y hxy hy ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
      ← hp.2.2.2.2.1 x y hxy hy]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
      ← hp.2.2.2.2.2 x y hxy hy]; ring

private theorem continuousOn_Iic_of_memLp_integral {f f' : ℝ → ℂ}
    (hf' : MemLp f' 2 (volume.restrict (Iio (0 : ℝ))))
    (hint : ∀ x y : ℝ, x ≤ y → y ≤ 0 → f y - f x = ∫ t in x..y, f' t) :
    ContinuousOn f (Iic (0 : ℝ)) := by
  intro z₀ hz₀
  set a : ℝ := z₀ - 1
  have ha0 : a ≤ 0 := by linarith [mem_Iic.mp hz₀]
  have hf'_int := intervalIntegrable_of_memLp_Iio hf' ha0 le_rfl
  have hac :=
    hf'_int.absolutelyContinuousOnInterval_intervalIntegral' (c := a) left_mem_uIcc
  have hcont_int : ContinuousOn (fun t ↦ f a + ∫ s in a..t, f' s) (Icc a 0) :=
    continuousOn_const.add (by simpa only [uIcc_of_le ha0] using hac.continuousOn)
  have hcont_f : ContinuousOn f (Icc a 0) :=
    hcont_int.congr fun t ht ↦ by
      dsimp only
      have := hint a t ht.1 ht.2
      linear_combination this
  have hmem : Icc a 0 ∈ 𝓝[Iic (0 : ℝ)] z₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Ioi a, isOpen_Ioi, mem_Ioi.mpr (by dsimp only [a]; linarith),
      fun _ ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩⟩
  exact (hcont_f z₀ ⟨by dsimp only [a]; linarith, hz₀⟩).mono_of_mem_nhdsWithin hmem

/-- Continuity of `p` on `(-∞, 0]`. -/
theorem IsH2ZeroRep.continuousOn_val {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂) :
    ContinuousOn p (Iic (0 : ℝ)) :=
  continuousOn_Iic_of_memLp_integral h.2.1 h.2.2.2.2.1

/-- Continuity of `p₁` on `(-∞, 0]`, enforcing `C¹` continuity across the shock. -/
theorem IsH2ZeroRep.continuousOn_deriv {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂) :
    ContinuousOn p₁ (Iic (0 : ℝ)) :=
  continuousOn_Iic_of_memLp_integral h.2.2.1 h.2.2.2.2.2

/-- Classical differentiability of `p` with derivative `p₁` everywhere on `(-∞, 0)`. -/
theorem IsH2ZeroRep.hasDerivAt_val {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂)
    {z : ℝ} (hz : z < 0) : HasDerivAt p (p₁ z) z := by
  set a : ℝ := z - 1
  have haz : a < z := by dsimp only [a]; linarith
  have hcont_Iio : ContinuousOn p₁ (Iio (0 : ℝ)) := h.continuousOn_deriv.mono Iio_subset_Iic_self
  have h0 := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable_fst haz.le hz.le)
    (hcont_Iio.stronglyMeasurableAtFilter isOpen_Iio z hz)
    (hcont_Iio.continuousAt (Iio_mem_nhds hz))
  refine (h0.const_add (p a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds haz hz] with t ht
  rw [← h.2.2.2.2.1 a t ht.1.le ht.2.le]; ring

/-- Identification `deriv p z = p₁ z` everywhere on `(-∞, 0)`. -/
theorem IsH2ZeroRep.deriv_val_eq {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂)
    {z : ℝ} (hz : z < 0) : deriv p z = p₁ z :=
  (h.hasDerivAt_val hz).deriv

private theorem tendsto_zero_atBot_of_memLp_integral {f f' : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Iio (0 : ℝ))))
    (hf' : MemLp f' 2 (volume.restrict (Iio (0 : ℝ))))
    (hint : ∀ x y : ℝ, x ≤ y → y ≤ 0 → f y - f x = ∫ t in x..y, f' t) :
    Tendsto f atBot (𝓝 0) := by
  let h : ℝ → ℝ := fun t ↦ 2 * (f' t * starRingEnd ℂ (f t)).re
  have h_ibp : ∀ a ≤ (0 : ℝ), ‖f 0‖ ^ 2 - ‖f a‖ ^ 2 = ∫ t in a..0, h t := by
    intro a ha0
    have hf'_int := intervalIntegrable_of_memLp_Iio hf' ha0 le_rfl
    have hac_int := hf'_int.absolutelyContinuousOnInterval_intervalIntegral' (c := a) left_mem_uIcc
    have hac_c : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f a) a 0 :=
      (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hf_ac : AbsolutelyContinuousOnInterval f a 0 :=
      (hac_c.add hac_int).congr fun t ht ↦ by
        rw [uIcc_of_le ha0] at ht
        dsimp only [Pi.add_apply]; rw [← hint a t ht.1 ht.2]; ring
    have hg_ac : AbsolutelyContinuousOnInterval (fun t ↦ starRingEnd ℂ (f t)) a 0 :=
      Complex.conjLIE.lipschitzWith.comp_absolutelyContinuousOnInterval hf_ac
    have hfa_ae : ∀ᵐ t, t ∈ uIoc a 0 → HasDerivAt f (f' t) t := by
      filter_upwards [hf'_int.ae_hasDerivAt_integral, volume.ae_ne a, volume.ae_ne 0] with
        t ht hta ht0 hmem
      have hmem' : t ∈ Icc a 0 := by rw [← uIcc_of_le ha0]; exact uIoc_subset_uIcc hmem
      have hd := (ht (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_add (f a)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hmem'.1 (Ne.symm hta))
        (lt_of_le_of_ne hmem'.2 ht0)] with x hx
      rw [← hint a x hx.1.le hx.2.le]; ring
    have hga_ae : ∀ᵐ t, t ∈ uIoc a 0 →
        HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ (f' t)) t := by
      filter_upwards [hfa_ae] with t ht hmem
      exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (ht hmem)
    have hibp := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hfa_ae hga_ae
    have hi1 :=
      (hg_ac.intervalIntegrable_of_ae_hasDerivAt hga_ae).continuousOn_mul hf_ac.continuousOn
    have hi2 :=
      (hf_ac.intervalIntegrable_of_ae_hasDerivAt hfa_ae).mul_continuousOn hg_ac.continuousOn
    have hsum : ∫ t in a..0, (f t * starRingEnd ℂ (f' t) + f' t * starRingEnd ℂ (f t)) =
        f 0 * starRingEnd ℂ (f 0) - f a * starRingEnd ℂ (f a) := by
      rw [intervalIntegral.integral_add hi1 hi2, hibp]; ring
    have hre := congrArg Complex.re hsum
    have hre_comm := intervalIntegral.intervalIntegral_re (hi1.add hi2)
    simp only [RCLike.re_to_complex] at hre_comm
    rw [← hre_comm] at hre
    have hpt : ∀ t, (f t * starRingEnd ℂ (f' t) + f' t * starRingEnd ℂ (f t)).re = h t := fun t ↦ by
      dsimp only [h]; simp [Complex.add_re, Complex.mul_re]; ring
    have hsq : ∀ w : ℂ, (w * starRingEnd ℂ w).re = ‖w‖ ^ 2 := fun w ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [hpt, Complex.sub_re, hsq] at hre
    exact hre.symm
  have hf_sq : Integrable (fun t ↦ ‖f t‖ ^ 2) (volume.restrict (Iio (0 : ℝ))) :=
    hf.norm.integrable_sq
  have hf'_sq : Integrable (fun t ↦ ‖f' t‖ ^ 2) (volume.restrict (Iio (0 : ℝ))) :=
    hf'.norm.integrable_sq
  have hh_int_Iic : IntegrableOn h (Iic (0 : ℝ)) volume := by
    have hh_meas : AEStronglyMeasurable h (volume.restrict (Iio (0 : ℝ))) :=
      (continuous_const.mul Complex.continuous_re).comp_aestronglyMeasurable
        (hf'.aestronglyMeasurable.mul
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    have hh_Iio : IntegrableOn h (Iio (0 : ℝ)) volume := by
      refine (hf'_sq.add hf_sq).mono' hh_meas (Eventually.of_forall fun t ↦ ?_)
      dsimp only [h, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Complex.abs_re_le_norm (f' t * starRingEnd ℂ (f t))
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [sq_nonneg (‖f' t‖ - ‖f t‖)]
    exact hh_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  set L : ℝ := ‖f 0‖ ^ 2 - ∫ t in Iic (0 : ℝ), h t
  have hlim_sq : Tendsto (fun a ↦ ‖f a‖ ^ 2) atBot (𝓝 L) := by
    refine (tendsto_const_nhds.sub
      (intervalIntegral_tendsto_integral_Iic 0 hh_int_Iic tendsto_id)).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
    dsimp only [Function.comp_apply, id_eq]
    linarith [h_ibp a ha]
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto' hlim_sq fun _ ↦ sq_nonneg _) (Ne.symm hne)
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp ((tendsto_order.mp hlim_sq).1 (L / 2) (by linarith))
    set M : ℝ := min M₀ 0
    set I : ℝ := ∫ t in Iio (0 : ℝ), ‖f t‖ ^ 2
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _
    set R : ℝ := (2 / L) * I + 1
    have hR_pos : 0 < R := by positivity
    have hlower : R * (L / 2) ≤ ∫ t in Ioc (M - R) M, ‖f t‖ ^ 2 := by
      have h_const : IntegrableOn (fun _ : ℝ ↦ L / 2) (Ioc (M - R) M) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hle := setIntegral_mono_on h_const
        (hf_sq.mono_measure (restrict_Ioc_le_Iio (min_le_right M₀ 0))) measurableSet_Ioc
        fun t ht ↦ (hM₀ t (ht.2.trans (min_le_left M₀ 0))).le
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at hle
      simpa [sub_sub_cancel] using hle
    have hupper : ∫ t in Ioc (M - R) M, ‖f t‖ ^ 2 ≤ I := by
      have h_eq : ∫ t in Ioc (M - R) M, ‖f t‖ ^ 2 = ∫ t in Ioo (M - R) M, ‖f t‖ ^ 2 := by
        simp only [← restrict_Ioo_eq_restrict_Ioc]
      rw [h_eq]
      exact setIntegral_mono_set hf_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ ht ↦ (mem_Ioo.mp ht).2.trans_le (min_le_right M₀ 0))
    have hR_mul : R * (L / 2) = I + L / 2 := by dsimp only [R]; field_simp
    linarith
  rw [hL_zero] at hlim_sq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun a ↦ Real.sqrt (‖f a‖ ^ 2)) atBot (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Far-field decay `p(z) → 0` as `z → -∞` for every `H² ∩ H¹₀` representative. -/
theorem IsH2ZeroRep.tendsto_val_atBot {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂) :
    Tendsto p atBot (𝓝 0) :=
  tendsto_zero_atBot_of_memLp_integral h.1 h.2.1 h.2.2.2.2.1

/-- Far-field decay `p'(z) → 0` as `z → -∞` for every `H² ∩ H¹₀` representative. -/
theorem IsH2ZeroRep.tendsto_deriv_atBot {p p₁ p₂ : ℝ → ℂ} (h : IsH2ZeroRep p p₁ p₂) :
    Tendsto p₁ atBot (𝓝 0) :=
  tendsto_zero_atBot_of_memLp_integral h.2.1 h.2.2.1 h.2.2.2.2.2

/-- Uniqueness of the `H² ∩ H¹₀` representative `(p, p₁, p₂)` determined by an a.e. equivalence
class on `(-∞, 0)`: `p` and `p₁` are uniquely determined everywhere on `(-∞, 0]`, and `p₂` is
uniquely determined almost everywhere on `(-∞, 0)`. -/
theorem IsH2ZeroRep.unique_of_ae_eq {p p₁ p₂ q q₁ q₂ : ℝ → ℂ}
    (hp : IsH2ZeroRep p p₁ p₂) (hq : IsH2ZeroRep q q₁ q₂)
    (hae : p =ᵐ[volume.restrict (Iio (0 : ℝ))] q) :
    (∀ z ≤ 0, p z = q z) ∧ (∀ z ≤ 0, p₁ z = q₁ z) ∧
      p₂ =ᵐ[volume.restrict (Iio (0 : ℝ))] q₂ := by
  have hp_eq_lt : ∀ z < 0, p z = q z := by
    intro z hz
    by_contra hne
    have hcont := (hp.continuousOn_val.continuousAt (Iic_mem_nhds hz)).sub
      (hq.continuousOn_val.continuousAt (Iic_mem_nhds hz))
    have hne_ev := hcont.eventually_ne (sub_ne_zero.mpr hne)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hne_ev
    set δ : ℝ := min ε (-z)
    have hδ : 0 < δ := lt_min hε (neg_pos.mpr hz)
    have hsub : Ioo z (z + δ) ⊆ {t | ¬(t ∈ Iio (0 : ℝ) → p t = q t)} := by
      intro t ht
      rw [mem_ofPred_eq, not_imp]
      have hlt0 : t < 0 := by
        have h1 : δ ≤ -z := min_le_right ε (-z)
        linarith [ht.2]
      refine ⟨hlt0, sub_ne_zero.mp (hball ?_)⟩
      rw [Real.dist_eq, abs_lt]
      have h1 : δ ≤ ε := min_le_left ε (-z)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmeas0 : volume {t | ¬(t ∈ Iio (0 : ℝ) → p t = q t)} = 0 := by
      rwa [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio, ae_iff] at hae
    have hpos : (0 : ENNReal) < volume (Ioo z (z + δ)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos.ne' (measure_mono_null hsub hmeas0)
  have hp_eq : ∀ z ≤ 0, p z = q z := fun z hz ↦
    (eq_or_lt_of_le hz).elim (fun h0 ↦ h0 ▸ hp.2.2.2.1.trans hq.2.2.2.1.symm) (hp_eq_lt z)
  have hp1_eq_lt : ∀ z < 0, p₁ z = q₁ z := fun z hz ↦
    (hp.hasDerivAt_val hz).unique ((hq.hasDerivAt_val hz).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hz] with t ht; exact hp_eq_lt t ht))
  have hp1_eq : ∀ z ≤ 0, p₁ z = q₁ z := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · have ht1 := (hp.continuousOn_deriv 0 (mem_Iic.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Iio_subset_Iic_self)
      have ht2 := (hq.continuousOn_deriv 0 (mem_Iic.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Iio_subset_Iic_self)
      exact tendsto_nhds_unique (ht1.congr'
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hp1_eq_lt t ht)) ht2
    · exact hp1_eq_lt z hlt
  have hp2_ae : p₂ =ᵐ[volume.restrict (Iio (0 : ℝ))] q₂ := by
    have hforn : ∀ n : ℕ, ∀ᵐ x, x ∈ Ioo (-((n : ℝ) + 1)) 0 → p₂ x = q₂ x := by
      intro n
      set a : ℝ := -((n : ℝ) + 1)
      have ha0 : a < 0 := by dsimp only [a]; linarith
      have hint_diff := (hp.intervalIntegrable_snd ha0.le le_rfl).sub
        (hq.intervalIntegrable_snd ha0.le le_rfl)
      have hzero : ∀ y ∈ Icc a 0, ∫ t in a..y, (p₂ t - q₂ t) = 0 := fun y hy ↦ by
        rw [intervalIntegral.integral_sub (hp.intervalIntegrable_snd hy.1 hy.2)
          (hq.intervalIntegrable_snd hy.1 hy.2), ← hp.2.2.2.2.2 a y hy.1 hy.2,
          ← hq.2.2.2.2.2 a y hy.1 hy.2, hp1_eq y hy.2, hp1_eq a ha0.le]; ring
      filter_upwards [hint_diff.ae_hasDerivAt_integral] with x hx hmem
      have hd1 := hx (by rw [uIcc_of_le ha0.le]; exact ⟨hmem.1.le, hmem.2.le⟩) a left_mem_uIcc
      have hd2 : HasDerivAt (fun y ↦ ∫ t in a..y, (p₂ t - q₂ t)) 0 x :=
        (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
          (by filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
              exact hzero y ⟨hy.1.le, hy.2.le⟩)
      exact sub_eq_zero.mp (hd1.unique hd2)
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
    filter_upwards [ae_all_iff.mpr hforn] with x hx hxlt
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact hx n ⟨by linarith, hxlt⟩
  exact ⟨hp_eq, hp1_eq, hp2_ae⟩

/-! ### Section 2: Linearised Differential Operator `twLinOp` -/

/-- Leading second-order coefficient `a₂(z) = D(ū(z))` of the linearised operator. -/
def twCoeffA2 (a b k z : ℝ) : ℝ :=
  quadD a b (twProfile a b k z)

theorem twCoeffA2_def (a b k z : ℝ) : twCoeffA2 a b k z = quadD a b (twProfile a b k z) := by rfl

/-- First-order coefficient `a₁(z) = 2 D(ū)_z + c` of the linearised operator. -/
def twCoeffA1 (a b k z : ℝ) : ℝ :=
  2 * twDiffFirstDeriv a b k (twProfile a b k z) + twSpeed a b k

theorem twCoeffA1_def (a b k z : ℝ) :
    twCoeffA1 a b k z = 2 * twDiffFirstDeriv a b k (twProfile a b k z) + twSpeed a b k := by rfl

/-- Zeroth-order coefficient `a₀(z) = D(ū)_{zz} + R'(ū)` of the linearised operator. -/
def twCoeffA0 (a b k z : ℝ) : ℝ :=
  twDiffSecondDeriv a b k (twProfile a b k z) + quadRDeriv a b k (twProfile a b k z)

theorem twCoeffA0_def (a b k z : ℝ) :
    twCoeffA0 a b k z =
      twDiffSecondDeriv a b k (twProfile a b k z) + quadRDeriv a b k (twProfile a b k z) := by rfl

/-- Pointwise expanded differential expression `a₂ p₂ + a₁ p₁ + a₀ p` for `L(ū) p`. -/
def twLinExpr (a b k : ℝ) (p p₁ p₂ : ℝ → ℂ) (z : ℝ) : ℂ :=
  (twCoeffA2 a b k z : ℂ) * p₂ z + (twCoeffA1 a b k z : ℂ) * p₁ z + (twCoeffA0 a b k z : ℂ) * p z

theorem twLinExpr_def (a b k : ℝ) (p p₁ p₂ : ℝ → ℂ) (z : ℝ) :
    twLinExpr a b k p p₁ p₂ z =
      (twCoeffA2 a b k z : ℂ) * p₂ z + (twCoeffA1 a b k z : ℂ) * p₁ z +
        (twCoeffA0 a b k z : ℂ) * p z := by rfl

private theorem bounded_comp_twProfile_Iic {a b k : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hf : ∀ u, quadD a b u ≠ 0 → ContinuousAt f u) :
    ∃ C : ℝ, ∀ z ≤ 0, |f (twProfile a b k z)| ≤ C := by
  have hcont : ContinuousOn f (Icc (0 : ℝ) (shockLeft a b) ∪ Icc (shockRight a b) 1) := by
    intro u hu
    have hpos : (0 : ℝ) < (b - a) ^ 2 / 2 := by positivity
    have hDu : quadD a b u ≠ 0 := hu.elim
      (fun hl ↦ (hpos.trans_le (quadD_ge_on_shock_domain (Or.inl hl.2))).ne')
      (fun hr ↦ (hpos.trans_le (quadD_ge_on_shock_domain (Or.inr hr.1))).ne')
    exact (hf u hDu).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨C, fun z hz ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hC _ (twProfile_mem_shock_domain hab hul hur hk hz)

private theorem aestronglyMeasurable_of_shock_split {f : ℝ → ℝ} {z_s : ℝ} (hzs : z_s < 0)
    (h1 : ContinuousOn f (Iio z_s)) (h2 : ContinuousOn f (Ioc z_s 0)) :
    AEStronglyMeasurable f (volume.restrict (Iio (0 : ℝ))) := by
  have hae_set : (Iio z_s ∪ Ioc z_s 0 : Set ℝ) =ᵐ[volume] Iio (0 : ℝ) := by
    rw [ae_eq_set]
    have h1sub : (Iio z_s ∪ Ioc z_s 0) \ Iio (0 : ℝ) ⊆ {(0 : ℝ)} := by
      rintro z ⟨hz_u, hz_n⟩
      rw [mem_singleton_iff]
      rcases hz_u with hlt | ⟨_, hle⟩
      · exact (hz_n (hlt.trans hzs)).elim
      · exact le_antisymm hle (not_lt.mp hz_n)
    have h2sub : Iio (0 : ℝ) \ (Iio z_s ∪ Ioc z_s 0) ⊆ {z_s} := by
      rintro z ⟨hz0, hzn⟩
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hzn (Or.inl hlt)
      · exact hzn (Or.inr ⟨hgt, hz0.le⟩)
    exact ⟨measure_mono_null h1sub (measure_singleton 0),
      measure_mono_null h2sub (measure_singleton z_s)⟩
  rw [← Measure.restrict_congr_set hae_set]
  exact aestronglyMeasurable_union_iff.mpr
    ⟨h1.aestronglyMeasurable measurableSet_Iio, h2.aestronglyMeasurable measurableSet_Ioc⟩

/-- Uniform boundedness of the leading coefficient `a₂(z) = D(ū(z))` on `(-∞, 0]`. -/
theorem bounded_twCoeffA2_Iic {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z ≤ 0, |twCoeffA2 a b k z| ≤ C :=
  bounded_comp_twProfile_Iic hab hul hur hk fun _ _ ↦ (continuous_quadD a b).continuousAt

/-- Uniform boundedness of the first-order coefficient `a₁(z)` on `(-∞, 0]`. -/
theorem bounded_twCoeffA1_Iic {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z ≤ 0, |twCoeffA1 a b k z| ≤ C := by
  obtain ⟨C, hC⟩ := bounded_comp_twProfile_Iic (f := twDiffFirstDeriv a b k) hab hul hur hk
    fun u hDu ↦ by
      have hfun : twDiffFirstDeriv a b k =
          fun v ↦ k * (2 * v - (a + b)) * quadPhi a b v / quadD a b v := by
        ext v; rw [twDiffFirstDeriv_def, quadDDeriv_def]
      have hD := continuous_quadD a b; have hPhi := continuous_quadPhi a b
      rw [hfun]; exact (by fun_prop : Continuous _).continuousAt.div hD.continuousAt hDu
  refine ⟨2 * C + |twSpeed a b k|, fun z hz ↦ ?_⟩
  rw [twCoeffA1_def]
  have h1 := abs_add_le (2 * twDiffFirstDeriv a b k (twProfile a b k z)) (twSpeed a b k)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith [hC z hz]

/-- Uniform boundedness of the zeroth-order coefficient `a₀(z)` on `(-∞, 0]`. -/
theorem bounded_twCoeffA0_Iic {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C : ℝ, ∀ z ≤ 0, |twCoeffA0 a b k z| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := bounded_comp_twProfile_Iic (f := twDiffSecondDeriv a b k) hab hul hur hk
    fun u hDu ↦ by
      have hfun : twDiffSecondDeriv a b k =
          fun v ↦ k ^ 2 * quadPhi a b v *
            (2 * quadD a b v * quadPhi a b v + (2 * v - (a + b)) * quadD a b v ^ 2 -
              (2 * v - (a + b)) ^ 2 * quadPhi a b v) / quadD a b v ^ 3 := by
        ext v; rw [twDiffSecondDeriv_def, quadDDeriv_def]
      have hD := continuous_quadD a b; have hPhi := continuous_quadPhi a b
      rw [hfun]
      exact (by fun_prop : Continuous _).continuousAt.div (hD.pow 3).continuousAt
        (pow_ne_zero 3 hDu)
  obtain ⟨C₂, hC₂⟩ := bounded_comp_twProfile_Iic (f := quadRDeriv a b k) hab hul hur hk
    fun u hDu ↦ by
      have hfun : quadRDeriv a b k =
          fun v ↦ -k ^ 2 * quadD a b 0 * (2 * v - (a + b)) / quadD a b v ^ 2 * quadPhi a b v +
            (k ^ 2 * quadD a b 0 / quadD a b v - k ^ 2) * quadD a b v := by
        ext v; rw [quadRDeriv_def, quadDDeriv_def]
      have hD := continuous_quadD a b; have hPhi := continuous_quadPhi a b
      rw [hfun]
      exact (((by fun_prop : Continuous _).continuousAt.div (hD.pow 2).continuousAt
        (pow_ne_zero 2 hDu)).mul hPhi.continuousAt).add
        (((continuous_const.continuousAt.div hD.continuousAt hDu).sub
          continuous_const.continuousAt).mul hD.continuousAt)
  exact ⟨C₁ + C₂, fun z hz ↦ (abs_add_le _ _).trans (add_le_add (hC₁ z hz) (hC₂ z hz))⟩

private theorem continuousOn_twCoeffA1_Iio {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twCoeffA1 a b k) (Iio (twShockPos a b k)) :=
  (continuousOn_const.mul (continuousOn_twDiffFirstDeriv_comp_twProfile_Iio hab hul hur hk)).add
    continuousOn_const

private theorem continuousOn_twCoeffA1_Ioc {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twCoeffA1 a b k) (Ioc (twShockPos a b k) 0) :=
  (continuousOn_const.mul (continuousOn_twDiffFirstDeriv_comp_twProfile_Ioc hab hul hur hk)).add
    continuousOn_const

private theorem continuousOn_twCoeffA0_Iio {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twCoeffA0 a b k) (Iio (twShockPos a b k)) :=
  (continuousOn_twDiffSecondDeriv_comp_twProfile_Iio hab hul hur hk).add
    (continuousOn_quadRDeriv_comp_twProfile_Iio hab hul hur hk)

private theorem continuousOn_twCoeffA0_Ioc {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twCoeffA0 a b k) (Ioc (twShockPos a b k) 0) :=
  (continuousOn_twDiffSecondDeriv_comp_twProfile_Ioc hab hul hur hk).add
    (continuousOn_quadRDeriv_comp_twProfile_Ioc hab hul hur hk)

/-- Square-integrability of `twLinExpr a b k p p₁ p₂` for any `H² ∩ H¹₀` representative. -/
theorem memLp_twLinExpr {a b k : ℝ} {p p₁ p₂ : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (h : IsH2ZeroRep p p₁ p₂) :
    MemLp (twLinExpr a b k p p₁ p₂) 2 (volume.restrict (Iio (0 : ℝ))) := by
  have hzs := twShockPos_neg hab hul hur hk
  obtain ⟨C2, hC2⟩ := bounded_twCoeffA2_Iic hab hul hur hk
  obtain ⟨C1, hC1⟩ := bounded_twCoeffA1_Iic hab hul hur hk
  obtain ⟨C0, hC0⟩ := bounded_twCoeffA0_Iic hab hul hur hk
  have hmul : ∀ {c : ℝ → ℝ} {g : ℝ → ℂ} {C : ℝ},
      AEStronglyMeasurable c (volume.restrict (Iio (0 : ℝ))) →
      (∀ z ≤ 0, |c z| ≤ C) →
      MemLp g 2 (volume.restrict (Iio (0 : ℝ))) →
      MemLp (fun z ↦ (c z : ℂ) * g z) 2 (volume.restrict (Iio (0 : ℝ))) := by
    intro c g C hmc hC hg
    refine hg.of_le_mul (c := C)
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hmc).mul hg.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC z (le_of_lt hz)) (norm_nonneg _)
  have hm2 : AEStronglyMeasurable (twCoeffA2 a b k) (volume.restrict (Iio (0 : ℝ))) :=
    (continuous_quadD_comp_twProfile hab hul hur hk).aestronglyMeasurable
  have hm1 := aestronglyMeasurable_of_shock_split hzs
    (continuousOn_twCoeffA1_Iio hab hul hur hk) (continuousOn_twCoeffA1_Ioc hab hul hur hk)
  have hm0 := aestronglyMeasurable_of_shock_split hzs
    (continuousOn_twCoeffA0_Iio hab hul hur hk) (continuousOn_twCoeffA0_Ioc hab hul hur hk)
  exact ((hmul hm2 hC2 h.2.2.1).add (hmul hm1 hC1 h.2.1)).add (hmul hm0 hC0 h.1)

/-- The Sobolev domain `H²((-∞, 0)) ∩ H¹₀((-∞, 0))` as a `ℂ`-submodule of
`Lp ℂ 2 (volume.restrict (Iio 0))`. -/
def h2ZeroSubmodule : Submodule ℂ (Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))) where
  carrier :=
    {f | ∃ p p₁ p₂, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p ∧ IsH2ZeroRep p p₁ p₂}
  zero_mem' := ⟨0, 0, 0, Lp.coeFn_zero _ _ _, isH2ZeroRep_zero⟩
  add_mem' := by
    rintro f g ⟨p, p₁, p₂, hf, hp⟩ ⟨q, q₁, q₂, hg, hq⟩
    exact ⟨p + q, p₁ + q₁, p₂ + q₂, (Lp.coeFn_add f g).trans (hf.add hg), hp.add hq⟩
  smul_mem' := by
    rintro c f ⟨p, p₁, p₂, hf, hp⟩
    exact ⟨c • p, c • p₁, c • p₂, (Lp.coeFn_smul c f).trans (hf.const_smul c), hp.smul c⟩

theorem mem_h2ZeroSubmodule_iff (f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))) :
    f ∈ h2ZeroSubmodule ↔
      ∃ p p₁ p₂, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p ∧ IsH2ZeroRep p p₁ p₂ := by
  rfl

private theorem twLinExpr_ae_eq_of_rep {a b k : ℝ} {p p₁ p₂ q q₁ q₂ : ℝ → ℂ}
    (hp : IsH2ZeroRep p p₁ p₂) (hq : IsH2ZeroRep q q₁ q₂)
    (hae : p =ᵐ[volume.restrict (Iio (0 : ℝ))] q) :
    twLinExpr a b k p p₁ p₂ =ᵐ[volume.restrict (Iio (0 : ℝ))] twLinExpr a b k q q₁ q₂ := by
  obtain ⟨hp_eq, hp1_eq, hp2_ae⟩ := hp.unique_of_ae_eq hq hae
  filter_upwards [hp2_ae, ae_restrict_mem measurableSet_Iio] with z hz2 hzlt
  rw [twLinExpr_def, twLinExpr_def, hp_eq z (le_of_lt hzlt), hp1_eq z (le_of_lt hzlt), hz2]

private def twLinOpRaw (a b k : ℝ) (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (f : h2ZeroSubmodule) :
    Lp ℂ 2 (volume.restrict (Iio (0 : ℝ))) :=
  let p := f.2.choose
  let p₁ := f.2.choose_spec.choose
  let p₂ := f.2.choose_spec.choose_spec.choose
  (memLp_twLinExpr hab hul hur hk f.2.choose_spec.choose_spec.choose_spec.2).toLp
    (twLinExpr a b k p p₁ p₂)

private theorem coeFn_twLinOpRaw {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (f : h2ZeroSubmodule) {p p₁ p₂ : ℝ → ℂ}
    (hae : (f.1 : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p) (hrep : IsH2ZeroRep p p₁ p₂) :
    (twLinOpRaw a b k hab hul hur hk f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))]
      twLinExpr a b k p p₁ p₂ := by
  have hspec := f.2.choose_spec.choose_spec.choose_spec
  have h1 := MemLp.coeFn_toLp (memLp_twLinExpr hab hul hur hk hspec.2)
  exact h1.trans (twLinExpr_ae_eq_of_rep hspec.2 hrep (hspec.1.symm.trans hae))

/-- The unbounded linearised travelling-wave operator
`L(ū) p = (D(ū) p)_{zz} + c p_z + R'(ū) p` acting on `Lp ℂ 2 (volume.restrict (Iio 0))` with
Sobolev domain `H²((-∞, 0)) ∩ H¹₀((-∞, 0))`. -/
def twLinOp (a b k : ℝ) (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    Lp ℂ 2 (volume.restrict (Iio (0 : ℝ))) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict (Iio (0 : ℝ))) where
  domain := h2ZeroSubmodule
  toFun :=
    { toFun := twLinOpRaw a b k hab hul hur hk
      map_add' := fun f g ↦ by
        obtain ⟨p, p₁, p₂, hf, hp⟩ := f.2
        obtain ⟨q, q₁, q₂, hg, hq⟩ := g.2
        apply Lp.ext
        have hfg : ((f + g : h2ZeroSubmodule).1 : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))]
            (p + q) := (Lp.coeFn_add f.1 g.1).trans (hf.add hg)
        refine (coeFn_twLinOpRaw hab hul hur hk (f + g) hfg (hp.add hq)).trans
          (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [coeFn_twLinOpRaw hab hul hur hk f hf hp,
          coeFn_twLinOpRaw hab hul hur hk g hg hq] with z hfz hgz
        simp only [Pi.add_apply, hfz, hgz, twLinExpr_def]; ring
      map_smul' := fun c f ↦ by
        obtain ⟨p, p₁, p₂, hf, hp⟩ := f.2
        apply Lp.ext
        have hcf : ((c • f : h2ZeroSubmodule).1 : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))]
            (c • p) := (Lp.coeFn_smul c f.1).trans (hf.const_smul c)
        refine (coeFn_twLinOpRaw hab hul hur hk (c • f) hcf (hp.smul c)).trans
          (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
        filter_upwards [coeFn_twLinOpRaw hab hul hur hk f hf hp] with z hfz
        simp only [Pi.smul_apply, smul_eq_mul, hfz, twLinExpr_def]; ring }

theorem twLinOp_domain (a b k : ℝ) (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    (twLinOp a b k hab hul hur hk).domain = h2ZeroSubmodule := by rfl

theorem mem_twLinOp_domain_iff {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))) :
    f ∈ (twLinOp a b k hab hul hur hk).domain ↔
      ∃ p p₁ p₂, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p ∧ IsH2ZeroRep p p₁ p₂ := by
  rfl

/-- Almost-everywhere action of `twLinOp` in terms of any `H² ∩ H¹₀` representative. -/
theorem coeFn_twLinOp_apply {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf : f ∈ (twLinOp a b k hab hul hur hk).domain) {p p₁ p₂ : ℝ → ℂ}
    (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p) (hrep : IsH2ZeroRep p p₁ p₂) :
    (twLinOp a b k hab hul hur hk ⟨f, hf⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))]
      twLinExpr a b k p p₁ p₂ :=
  coeFn_twLinOpRaw hab hul hur hk ⟨f, hf⟩ hae hrep

/-- The spectrum of `twLinOp` is a closed subset of `ℂ`. -/
theorem isClosed_spectrum_twLinOp {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    IsClosed (twLinOp a b k hab hul hur hk).spectrum :=
  LinearPMap.isClosed_spectrum (twLinOp a b k hab hul hur hk)

/-- Every eigenvalue of `twLinOp` lies in its spectrum. -/
theorem mem_spectrum_twLinOp_of_eigenvalue {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf : f ∈ (twLinOp a b k hab hul hur hk).domain) (hf0 : f ≠ 0) {lam : ℂ}
    (heig : twLinOp a b k hab hul hur hk ⟨f, hf⟩ = lam • f) :
    lam ∈ (twLinOp a b k hab hul hur hk).spectrum := by
  rw [LinearPMap.mem_spectrum_iff]
  intro hres
  exact hf0 (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨f, hf⟩ heig))

/-- Exact match between `twLinExpr` and the divergence-form linearised operator
`(D(ū) p)_{zz} + c p_z + R'(ū) p` at every point `z ≠ z_s` where `p` is `C²`. -/
theorem twLinExpr_eq_divergence_form {a b k z : ℝ} {p : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≠ twShockPos a b k) (hp : ContDiffAt ℝ 2 p z) :
    deriv (deriv (fun s ↦ (quadD a b (twProfile a b k s) : ℂ) * p s)) z +
      (twSpeed a b k : ℂ) * deriv p z + (quadRDeriv a b k (twProfile a b k z) : ℂ) * p z =
      twLinExpr a b k p (deriv p) (deriv (deriv p)) z := by
  have hp1_ev : ∀ᶠ s in 𝓝 z, HasDerivAt p (deriv p s) s := by
    filter_upwards [(hp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with s hs
    exact (hs.differentiableAt one_ne_zero).hasDerivAt
  have hp2 : HasDerivAt (deriv p) (deriv (deriv p) z) z := by
    have hcd : ContDiffAt ℝ 1 (deriv p) z := by
      have hfd := (hp.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
      simpa only [fderiv_apply_one_eq_deriv] using hfd
    exact (hcd.differentiableAt one_ne_zero).hasDerivAt
  have hD_ev : ∀ᶠ s in 𝓝 z,
      HasDerivAt (fun t ↦ (quadD a b (twProfile a b k t) : ℂ))
        (twDiffFirstDeriv a b k (twProfile a b k s) : ℂ) s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact (hasDerivAt_quadD_comp_twProfile hab hul hur hk hs).ofReal_comp
  have hD2 : HasDerivAt (fun t ↦ (twDiffFirstDeriv a b k (twProfile a b k t) : ℂ))
      (twDiffSecondDeriv a b k (twProfile a b k z) : ℂ) z :=
    (hasDerivAt_twDiffFirstDeriv_comp_twProfile hab hul hur hk hz).ofReal_comp
  have hfirst_ev : deriv (fun s ↦ (quadD a b (twProfile a b k s) : ℂ) * p s) =ᶠ[𝓝 z]
      fun s ↦ (twDiffFirstDeriv a b k (twProfile a b k s) : ℂ) * p s +
        (quadD a b (twProfile a b k s) : ℂ) * deriv p s := by
    filter_upwards [hD_ev, hp1_ev] with s hDs hps
    exact (hDs.mul hps).deriv
  have hsecond := (hD2.mul hp1_ev.self_of_nhds).add (hD_ev.self_of_nhds.mul hp2)
  rw [(hsecond.congr_of_eventuallyEq hfirst_ev).deriv, twLinExpr_def, twCoeffA2_def, twCoeffA1_def,
    twCoeffA0_def]
  push_cast; ring

private theorem hasDerivAt_of_integral_ae_continuousOn {p₁ p₂ rhs : ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hU_sub : U ⊆ Iio (0 : ℝ))
    (hint : ∀ x y : ℝ, x ≤ y → y ≤ 0 → p₁ y - p₁ x = ∫ t in x..y, p₂ t)
    (hae : p₂ =ᵐ[volume.restrict (Iio (0 : ℝ))] rhs)
    (hcont : ContinuousOn rhs U) {z : ℝ} (hz : z ∈ U) :
    HasDerivAt p₁ (rhs z) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  set a : ℝ := z - ε / 2
  have haz : a < z := by dsimp only [a]; linarith
  have hIcc_sub : Icc a (z + ε / 2) ⊆ U := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [a] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_sub' : uIcc a z ⊆ U := by
    rw [uIcc_of_le haz.le]
    exact (Icc_subset_Icc_right (by linarith)).trans hIcc_sub
  have hrhs_int : IntervalIntegrable rhs volume a z :=
    (hcont.mono hIcc_sub').intervalIntegrable
  have h0 := intervalIntegral.integral_hasDerivAt_right hrhs_int
    (hcont.stronglyMeasurableAtFilter hU z hz) (hcont.continuousAt (hU.mem_nhds hz))
  refine (h0.const_add (p₁ a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds haz (show z < z + ε / 2 by linarith)] with y hy
  have hy0 : y ≤ 0 := (hU_sub (hIcc_sub ⟨hy.1.le, hy.2.le⟩)).le
  have hcongr : ∫ t in a..y, p₂ t = ∫ t in a..y, rhs t := by
    rw [intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le]
    exact integral_congr_ae
      ((Measure.absolutelyContinuous_of_le (restrict_Ioc_le_Iio hy0)).ae_eq hae)
  rw [← hcongr, ← hint a y hy.1.le hy0]; ring

/-- Classical ODE regularity of eigenfunctions of `twLinOp`: on both `(-∞, z_s)` and `(z_s, 0)`,
the unique `H² ∩ H¹₀` representative `(p, p₁, p₂)` satisfies the second-order ODE classically. -/
theorem eigenfunction_classical_ode {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) {f : Lp ℂ 2 (volume.restrict (Iio (0 : ℝ)))}
    (hf : f ∈ (twLinOp a b k hab hul hur hk).domain) {lam : ℂ} {p p₁ p₂ : ℝ → ℂ}
    (hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))] p) (hrep : IsH2ZeroRep p p₁ p₂)
    (heig : twLinOp a b k hab hul hur hk ⟨f, hf⟩ = lam • f) :
    (∀ z < 0, HasDerivAt p (p₁ z) z) ∧
    (∀ z < twShockPos a b k,
      HasDerivAt p₁
        ((lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z - (twCoeffA0 a b k z : ℂ) * p z) /
          (twCoeffA2 a b k z : ℂ)) z) ∧
    (∀ z ∈ Ioo (twShockPos a b k) 0,
      HasDerivAt p₁
        ((lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z - (twCoeffA0 a b k z : ℂ) * p z) /
          (twCoeffA2 a b k z : ℂ)) z) := by
  set rhs : ℝ → ℂ := fun z ↦
    (lam * p z - (twCoeffA1 a b k z : ℂ) * p₁ z - (twCoeffA0 a b k z : ℂ) * p z) /
      (twCoeffA2 a b k z : ℂ)
  have hzs := twShockPos_neg hab hul hur hk
  have hp2_ae : p₂ =ᵐ[volume.restrict (Iio (0 : ℝ))] rhs := by
    have hsmul : (twLinOp a b k hab hul hur hk ⟨f, hf⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Iio (0 : ℝ))]
        fun z ↦ lam * p z := by
      rw [heig]; exact (Lp.coeFn_smul lam f).trans (hae.const_smul lam)
    filter_upwards [(coeFn_twLinOp_apply hab hul hur hk hf hae hrep).symm.trans hsmul] with z hz
    have hA2_ne : (twCoeffA2 a b k z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (quadD_twProfile_pos hab k z).ne'
    dsimp only [rhs]; rw [twLinExpr_def] at hz
    exact eq_div_of_mul_eq hA2_ne (by linear_combination hz)
  have hcont_rhs : ∀ {U : Set ℝ}, U ⊆ Iic (0 : ℝ) →
      ContinuousOn (twCoeffA1 a b k) U → ContinuousOn (twCoeffA0 a b k) U →
      ContinuousOn rhs U := fun hU h1 h0 ↦
    (((continuousOn_const.mul (hrep.continuousOn_val.mono hU)).sub
      ((Complex.continuous_ofReal.comp_continuousOn h1).mul (hrep.continuousOn_deriv.mono hU))).sub
      ((Complex.continuous_ofReal.comp_continuousOn h0).mul (hrep.continuousOn_val.mono hU))).div
      (Complex.continuous_ofReal.comp (continuous_quadD_comp_twProfile hab hul hur hk)).continuousOn
      fun z _ ↦ Complex.ofReal_ne_zero.mpr (quadD_twProfile_pos hab k z).ne'
  refine ⟨fun z hz ↦ hrep.hasDerivAt_val hz, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact hasDerivAt_of_integral_ae_continuousOn isOpen_Iio
      (fun _ ht ↦ (mem_Iio.mp ht).trans hzs) hrep.2.2.2.2.2 hp2_ae
      (hcont_rhs (fun _ ht ↦ ((mem_Iio.mp ht).trans hzs).le)
        (continuousOn_twCoeffA1_Iio hab hul hur hk) (continuousOn_twCoeffA0_Iio hab hul hur hk)) hz
  · have hsub : Ioo (twShockPos a b k) 0 ⊆ Ioc (twShockPos a b k) 0 :=
      fun _ ht ↦ ⟨(mem_Ioo.mp ht).1, (mem_Ioo.mp ht).2.le⟩
    exact hasDerivAt_of_integral_ae_continuousOn isOpen_Ioo (fun _ ht ↦ (mem_Ioo.mp ht).2)
      hrep.2.2.2.2.2 hp2_ae
      (hcont_rhs (fun _ ht ↦ (mem_Ioo.mp ht).2.le)
        ((continuousOn_twCoeffA1_Ioc hab hul hur hk).mono hsub)
        ((continuousOn_twCoeffA0_Ioc hab hul hur hk).mono hsub)) hz

/-! ### Section 3: Far-Field Characteristic Equation, Dispersion Curve, and Regions `B` and `Ω` -/

/-- Principal square root of a complex number chosen with nonnegative real part. -/
def posReSqrt (z : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖z‖ + z.re) / 2),
    (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩

theorem posReSqrt_def (z : ℂ) :
    posReSqrt z =
      ⟨Real.sqrt ((‖z‖ + z.re) / 2),
        (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩ := by rfl

theorem posReSqrt_re_nonneg (z : ℂ) : 0 ≤ (posReSqrt z).re :=
  Real.sqrt_nonneg _

theorem posReSqrt_re_sq (z : ℂ) : (posReSqrt z).re ^ 2 = (‖z‖ + z.re) / 2 :=
  Real.sq_sqrt (by linarith [Complex.abs_re_le_norm z, neg_le_abs z.re])

theorem posReSqrt_sq (z : ℂ) : posReSqrt z ^ 2 = z := by
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [Complex.abs_re_le_norm z, neg_le_abs z.re]
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [Complex.abs_re_le_norm z, le_abs_self z.re]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp only [sq, Complex.mul_re, posReSqrt_def]
    have hsgn : (if 0 ≤ z.im then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
  · simp only [sq, Complex.mul_im, posReSqrt_def]
    have hprod : Real.sqrt ((‖z‖ + z.re) / 2) * Real.sqrt ((‖z‖ - z.re) / 2) = |z.im| / 2 := by
      rw [← Real.sqrt_mul h1,
        show (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 by nlinarith [hnorm_sq],
        Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    split_ifs with him
    · rw [abs_of_nonneg him] at hprod; nlinarith
    · push Not at him; rw [abs_of_neg him] at hprod; nlinarith

/-- Discriminant `(k D(0))² - 4 D(1) (R'(1) - λ)` of the far-field characteristic quadratic. -/
def charDisc (a b k : ℝ) (lam : ℂ) : ℂ :=
  ((k * quadD a b 0 : ℝ) : ℂ) ^ 2 - 4 * (quadD a b 1 : ℂ) * ((quadRDeriv a b k 1 : ℂ) - lam)

theorem charDisc_def (a b k : ℝ) (lam : ℂ) :
    charDisc a b k lam =
      ((k * quadD a b 0 : ℝ) : ℂ) ^ 2 -
        4 * (quadD a b 1 : ℂ) * ((quadRDeriv a b k 1 : ℂ) - lam) := by rfl

/-- Upper characteristic exponent `r₊(λ)` of the far-field linearised equation. -/
def charRootPlus (a b k : ℝ) (lam : ℂ) : ℂ :=
  (((k * quadD a b 0 : ℝ) : ℂ) + posReSqrt (charDisc a b k lam)) / (2 * (quadD a b 1 : ℂ))

theorem charRootPlus_def (a b k : ℝ) (lam : ℂ) :
    charRootPlus a b k lam =
      (((k * quadD a b 0 : ℝ) : ℂ) + posReSqrt (charDisc a b k lam)) /
        (2 * (quadD a b 1 : ℂ)) := by rfl

/-- Lower characteristic exponent `r₋(λ)` of the far-field linearised equation. -/
def charRootMinus (a b k : ℝ) (lam : ℂ) : ℂ :=
  (((k * quadD a b 0 : ℝ) : ℂ) - posReSqrt (charDisc a b k lam)) / (2 * (quadD a b 1 : ℂ))

theorem charRootMinus_def (a b k : ℝ) (lam : ℂ) :
    charRootMinus a b k lam =
      (((k * quadD a b 0 : ℝ) : ℂ) - posReSqrt (charDisc a b k lam)) /
        (2 * (quadD a b 1 : ℂ)) := by rfl

/-- `r₊(λ)` solves the far-field characteristic equation `D(1) r² - k D(0) r + R'(1) = λ`. -/
theorem charRootPlus_solves_charEq {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) (lam : ℂ) :
    (quadD a b 1 : ℂ) * charRootPlus a b k lam ^ 2 -
      ((k * quadD a b 0 : ℝ) : ℂ) * charRootPlus a b k lam +
      (quadRDeriv a b k 1 : ℂ) = lam := by
  have hD1' : (quadD a b 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD1
  have hsq : posReSqrt (charDisc a b k lam) ^ 2 = ((k * quadD a b 0 : ℝ) : ℂ) ^ 2 -
      4 * (quadD a b 1 : ℂ) * ((quadRDeriv a b k 1 : ℂ) - lam) :=
    (posReSqrt_sq _).trans (charDisc_def a b k lam)
  rw [charRootPlus_def]
  field_simp [hD1']
  linear_combination hsq

/-- `r₋(λ)` solves the far-field characteristic equation `D(1) r² - k D(0) r + R'(1) = λ`. -/
theorem charRootMinus_solves_charEq {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) (lam : ℂ) :
    (quadD a b 1 : ℂ) * charRootMinus a b k lam ^ 2 -
      ((k * quadD a b 0 : ℝ) : ℂ) * charRootMinus a b k lam +
      (quadRDeriv a b k 1 : ℂ) = lam := by
  have hD1' : (quadD a b 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD1
  have hsq : posReSqrt (charDisc a b k lam) ^ 2 = ((k * quadD a b 0 : ℝ) : ℂ) ^ 2 -
      4 * (quadD a b 1 : ℂ) * ((quadRDeriv a b k 1 : ℂ) - lam) :=
    (posReSqrt_sq _).trans (charDisc_def a b k lam)
  rw [charRootMinus_def]
  field_simp [hD1']
  linear_combination hsq

/-- Vieta sum identity `r₊(λ) + r₋(λ) = k D(0) / D(1)`. -/
theorem charRootPlus_add_charRootMinus {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) (lam : ℂ) :
    charRootPlus a b k lam + charRootMinus a b k lam =
      ((k * quadD a b 0 / quadD a b 1 : ℝ) : ℂ) := by
  have hD1' : (quadD a b 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD1
  rw [charRootPlus_def, charRootMinus_def]
  push_cast; field_simp [hD1']; ring

/-- Vieta product identity `r₊(λ) r₋(λ) = (R'(1) - λ) / D(1)`. -/
theorem charRootPlus_mul_charRootMinus {a b k : ℝ} (hD1 : quadD a b 1 ≠ 0) (lam : ℂ) :
    charRootPlus a b k lam * charRootMinus a b k lam =
      ((quadRDeriv a b k 1 : ℂ) - lam) / (quadD a b 1 : ℂ) := by
  have hD1' : (quadD a b 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD1
  have hsq : posReSqrt (charDisc a b k lam) ^ 2 = ((k * quadD a b 0 : ℝ) : ℂ) ^ 2 -
      4 * (quadD a b 1 : ℂ) * ((quadRDeriv a b k 1 : ℂ) - lam) :=
    (posReSqrt_sq _).trans (charDisc_def a b k lam)
  rw [charRootPlus_def, charRootMinus_def]
  field_simp [hD1']
  linear_combination -hsq

/-- Parametrized dispersion curve `λ(α) = -α² D(1) + R'(1) - i k D(0) α` obtained by setting
`r = i α` in the far-field characteristic equation. -/
def dispersionCurve (a b k α : ℝ) : ℂ :=
  (-(α ^ 2 * quadD a b 1) + quadRDeriv a b k 1 : ℝ) -
    Complex.I * ((k * quadD a b 0 * α : ℝ) : ℂ)

theorem dispersionCurve_def (a b k α : ℝ) :
    dispersionCurve a b k α =
      (-(α ^ 2 * quadD a b 1) + quadRDeriv a b k 1 : ℝ) -
        Complex.I * ((k * quadD a b 0 * α : ℝ) : ℂ) := by rfl

/-- Evaluating the far-field characteristic polynomial at `r = i α` yields `dispersionCurve`. -/
theorem dispersionCurve_eq_charPoly (a b k α : ℝ) :
    (quadD a b 1 : ℂ) * (Complex.I * (α : ℂ)) ^ 2 -
      ((k * quadD a b 0 : ℝ) : ℂ) * (Complex.I * (α : ℂ)) +
      (quadRDeriv a b k 1 : ℂ) = dispersionCurve a b k α := by
  rw [dispersionCurve_def]; push_cast
  linear_combination (quadD a b 1 : ℂ) * (α : ℂ) ^ 2 * Complex.I_sq

/-- Region `Ω` to the right of the parabolic dispersion curve. -/
def omegaRegion (a b k : ℝ) : Set ℂ :=
  {lam | quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2 < lam.re}

theorem omegaRegion_def (a b k : ℝ) :
    omegaRegion a b k =
      {lam | quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2 < lam.re} := by
  rfl

/-- Region `B` to the left of the parabolic dispersion curve. -/
def leftRegion (a b k : ℝ) : Set ℂ :=
  {lam | lam.re < quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2}

theorem leftRegion_def (a b k : ℝ) :
    leftRegion a b k =
      {lam | lam.re < quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2} := by
  rfl

/-- The image of `dispersionCurve` is the exact parabola separating `B` and `Ω`. -/
theorem dispersionCurve_eq_parabola {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hk : 0 < k)
    (lam : ℂ) :
    lam ∈ Set.range (dispersionCurve a b k) ↔
      lam.re = quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2 := by
  have hD0 : quadD a b 0 ≠ 0 := by rw [quadD_zero]; exact mul_ne_zero ha.ne' (ha.trans hab).ne'
  constructor
  · rintro ⟨α, rfl⟩
    simp only [dispersionCurve_def, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, sub_zero, sub_self, zero_sub]
    field_simp [hk.ne', hD0]; ring
  · intro hre
    refine ⟨-lam.im / (k * quadD a b 0), ?_⟩
    apply Complex.ext
    · simp only [dispersionCurve_def, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero]
      rw [hre]; field_simp [hk.ne', hD0]; ring
    · simp only [dispersionCurve_def, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      field_simp [hk.ne', hD0]; ring

private theorem charDisc_norm_sq_sub {a b k : ℝ} (hk : k ≠ 0) (hD0 : quadD a b 0 ≠ 0) (lam : ℂ) :
    ‖charDisc a b k lam‖ ^ 2 - (2 * (k * quadD a b 0) ^ 2 - (charDisc a b k lam).re) ^ 2 =
      16 * (k * quadD a b 0) ^ 2 * quadD a b 1 *
        (lam.re - (quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2)) := by
  set Δ := charDisc a b k lam
  have hnorm : ‖Δ‖ ^ 2 = Δ.re ^ 2 + Δ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : Δ.re = (k * quadD a b 0) ^ 2 - 4 * quadD a b 1 * (quadRDeriv a b k 1 - lam.re) := by
    dsimp only [Δ]; simp [charDisc_def, sq]
  have him : Δ.im = 4 * quadD a b 1 * lam.im := by
    dsimp only [Δ]; simp [charDisc_def, sq]
  rw [hnorm, hre, him]; field_simp [hk, hD0]; ring

private theorem charRootPlus_re (a b k : ℝ) (lam : ℂ) :
    (charRootPlus a b k lam).re =
      (k * quadD a b 0 + (posReSqrt (charDisc a b k lam)).re) / (2 * quadD a b 1) := by
  rw [charRootPlus_def,
    show (2 : ℂ) * (quadD a b 1 : ℂ) = ((2 * quadD a b 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re]

private theorem charRootMinus_re (a b k : ℝ) (lam : ℂ) :
    (charRootMinus a b k lam).re =
      (k * quadD a b 0 - (posReSqrt (charDisc a b k lam)).re) / (2 * quadD a b 1) := by
  rw [charRootMinus_def,
    show (2 : ℂ) * (quadD a b 1 : ℂ) = ((2 * quadD a b 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]

/-- Characterization of `Ω`: `λ ∈ Ω` if and only if `Re(r₋(λ)) < 0`. -/
theorem mem_omegaRegion_iff_charRoot_re {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hk : 0 < k) (lam : ℂ) :
    lam ∈ omegaRegion a b k ↔ (charRootMinus a b k lam).re < 0 := by
  have hD0 : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha (ha.trans hab)
  have hc0 : 0 < k * quadD a b 0 := mul_pos hk hD0
  have hd1 : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb)) (sub_pos.mpr hb)
  set Δ := charDisc a b k lam
  set s := (posReSqrt Δ).re
  have hs0 : 0 ≤ s := posReSqrt_re_nonneg Δ
  have hsq : s ^ 2 = (‖Δ‖ + Δ.re) / 2 := posReSqrt_re_sq Δ
  have hid := charDisc_norm_sq_sub hk.ne' hD0.ne' lam
  rw [omegaRegion_def, mem_ofPred_eq, charRootMinus_re,
    div_lt_iff₀ (by positivity : 0 < 2 * quadD a b 1), zero_mul, sub_lt_zero]
  constructor
  · intro hP
    have hgt : (2 * (k * quadD a b 0) ^ 2 - Δ.re) ^ 2 < ‖Δ‖ ^ 2 := by
      have := mul_pos (by positivity : 0 < 16 * (k * quadD a b 0) ^ 2 * quadD a b 1)
        (sub_pos.mpr hP)
      linarith
    have hnorm_gt : 2 * (k * quadD a b 0) ^ 2 - Δ.re < ‖Δ‖ := by
      by_cases hneg : 2 * (k * quadD a b 0) ^ 2 - Δ.re < 0
      · exact hneg.trans_le (norm_nonneg Δ)
      · push Not at hneg; nlinarith [norm_nonneg Δ]
    nlinarith
  · intro hs_gt
    have hnorm_gt : 2 * (k * quadD a b 0) ^ 2 - Δ.re < ‖Δ‖ := by nlinarith
    by_cases hneg : 2 * (k * quadD a b 0) ^ 2 - Δ.re < 0
    · have hDre : Δ.re = (k * quadD a b 0) ^ 2 - 4 * quadD a b 1 * (quadRDeriv a b k 1 - lam.re) :=
        by dsimp only [Δ]; simp [charDisc_def, sq]
      have him_nn : 0 ≤ quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2 := by positivity
      nlinarith
    · push Not at hneg
      have hpos : 0 < 16 * (k * quadD a b 0) ^ 2 * quadD a b 1 *
          (lam.re - (quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2)) := by
        nlinarith [norm_nonneg Δ]
      have hsub := pos_of_mul_pos_right hpos
        (by positivity : 0 ≤ 16 * (k * quadD a b 0) ^ 2 * quadD a b 1)
      linarith

/-- Real-part bounds on `r_±(λ)` for `λ ∈ Ω`, including the Sturm--Liouville decay inequality
`2 Re(r₊(λ)) - k D(0) / D(1) > 0`. -/
theorem charRoot_re_of_mem_omegaRegion {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hk : 0 < k) {lam : ℂ} (hlam : lam ∈ omegaRegion a b k) :
    k * quadD a b 0 / quadD a b 1 < (charRootPlus a b k lam).re ∧
      (charRootMinus a b k lam).re < 0 ∧
      0 < 2 * (charRootPlus a b k lam).re - k * quadD a b 0 / quadD a b 1 := by
  have hc0 : 0 < k * quadD a b 0 := by
    rw [quadD_zero]; exact mul_pos hk (mul_pos ha (ha.trans hab))
  have hd1 : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb)) (sub_pos.mpr hb)
  have hminus := (mem_omegaRegion_iff_charRoot_re ha hab hb hk lam).mp hlam
  have hsum : (charRootPlus a b k lam).re + (charRootMinus a b k lam).re =
      k * quadD a b 0 / quadD a b 1 := by
    simpa only [Complex.add_re, Complex.ofReal_re] using
      congrArg Complex.re (charRootPlus_add_charRootMinus (k := k) hd1.ne' lam)
  exact ⟨by linarith, hminus, by linarith [div_pos hc0 hd1]⟩

/-- For `λ ∈ B`, both characteristic exponents `r₊(λ)` and `r₋(λ)` have strictly positive real
part. -/
theorem charRoot_re_pos_of_mem_leftRegion {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hk : 0 < k) {lam : ℂ} (hlam : lam ∈ leftRegion a b k) :
    0 < (charRootPlus a b k lam).re ∧ 0 < (charRootMinus a b k lam).re := by
  have hD0 : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha (ha.trans hab)
  have hc0 : 0 < k * quadD a b 0 := mul_pos hk hD0
  have hd1 : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb)) (sub_pos.mpr hb)
  set Δ := charDisc a b k lam
  set s := (posReSqrt Δ).re
  have hs0 : 0 ≤ s := posReSqrt_re_nonneg Δ
  have hsq : s ^ 2 = (‖Δ‖ + Δ.re) / 2 := posReSqrt_re_sq Δ
  have hid := charDisc_norm_sq_sub hk.ne' hD0.ne' lam
  rw [leftRegion_def, mem_ofPred_eq] at hlam
  have him : 0 ≤ quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2 := by positivity
  have hDre : Δ.re = (k * quadD a b 0) ^ 2 - 4 * quadD a b 1 * (quadRDeriv a b k 1 - lam.re) := by
    dsimp only [Δ]; simp [charDisc_def, sq]
  have hpos_rhs : 0 < 2 * (k * quadD a b 0) ^ 2 - Δ.re := by nlinarith
  have hlt_sq : ‖Δ‖ ^ 2 < (2 * (k * quadD a b 0) ^ 2 - Δ.re) ^ 2 := by
    have := mul_neg_of_pos_of_neg (by positivity : 0 < 16 * (k * quadD a b 0) ^ 2 * quadD a b 1)
      (sub_neg.mpr hlam)
    linarith
  have hnorm_lt : ‖Δ‖ < 2 * (k * quadD a b 0) ^ 2 - Δ.re := by nlinarith [norm_nonneg Δ]
  have hs_lt : s < k * quadD a b 0 := by nlinarith
  rw [charRootPlus_re, charRootMinus_re]
  exact ⟨div_pos (by linarith) (by positivity), div_pos (by linarith) (by positivity)⟩

/-- Exact closed parabolic characterization of `closure (leftRegion a b k)`. -/
theorem closure_leftRegion_eq (a b k : ℝ) :
    closure (leftRegion a b k) =
      {lam | lam.re ≤ quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2} := by
  let g : ℂ → ℝ := fun lam ↦
    lam.re - (quadRDeriv a b k 1 - quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2)
  have hg_cont : Continuous g := Complex.continuous_re.sub
    (continuous_const.sub (continuous_const.mul (Complex.continuous_im.pow 2)))
  refine Set.ext fun lam ↦ ⟨fun hlam ↦ ?_, fun hle ↦ ?_⟩
  · have hsub : leftRegion a b k ⊆ {w : ℂ | g w ≤ 0} := fun w hw ↦ by
      rw [leftRegion_def, mem_ofPred_eq] at hw
      rw [mem_ofPred_eq]; dsimp only [g]; linarith
    have hmem : g lam ≤ 0 := closure_minimal hsub (isClosed_le hg_cont continuous_const) hlam
    rw [mem_ofPred_eq]; dsimp only [g] at hmem; linarith
  · rw [mem_ofPred_eq] at hle
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨lam - ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [leftRegion_def, mem_ofPred_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      linarith
    · rw [dist_comm, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith

/-- Every point in `closure B` has real part bounded above by `R'(1)`. -/
theorem closure_leftRegion_re_le {a b k : ℝ} (hab : a < b) (hb : b < 1) {lam : ℂ}
    (hlam : lam ∈ closure (leftRegion a b k)) : lam.re ≤ quadRDeriv a b k 1 := by
  rw [closure_leftRegion_eq, mem_ofPred_eq] at hlam
  have hd1 : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb)) (sub_pos.mpr hb)
  have hnn : 0 ≤ quadD a b 1 / (k * quadD a b 0) ^ 2 * lam.im ^ 2 := by positivity
  linarith

/-- When `R'(1) < 0`, the entire closed region `closure B` lies strictly in the open left
half-plane. -/
theorem closure_leftRegion_re_neg {a b k : ℝ} (hab : a < b) (hb : b < 1)
    (hR1 : quadRDeriv a b k 1 < 0) {lam : ℂ} (hlam : lam ∈ closure (leftRegion a b k)) :
    lam.re < 0 :=
  (closure_leftRegion_re_le hab hb hlam).trans_lt hR1

/-- The complement of `closure B` is precisely the open region `Ω`. -/
theorem compl_closure_leftRegion_eq_omegaRegion (a b k : ℝ) :
    (closure (leftRegion a b k))ᶜ = omegaRegion a b k := by
  ext lam
  simp only [mem_compl_iff, closure_leftRegion_eq, omegaRegion_def, mem_ofPred_eq, not_le]

/-! ### Section 4: Sturm--Liouville Transformation, Weights, Asymptotics, and Errata Verification -/

/-- Exponential integrating factor `exp(-k D(0) ∫_0^z D(ū(s))⁻¹ ds)` anchored at `z = 0`. -/
def slExpFactor (a b k z : ℝ) : ℝ :=
  Real.exp (-k * quadD a b 0 * ∫ s in (0 : ℝ)..z, (quadD a b (twProfile a b k s))⁻¹)

theorem slExpFactor_def (a b k z : ℝ) :
    slExpFactor a b k z =
      Real.exp (-k * quadD a b 0 * ∫ s in (0 : ℝ)..z, (quadD a b (twProfile a b k s))⁻¹) := by
  rfl

/-- Sturm--Liouville leading weight `S₁(z) = D(ū(z))² exp(-k D(0) ∫_0^z D(ū(s))⁻¹ ds)`. -/
def slWeightS1 (a b k z : ℝ) : ℝ :=
  quadD a b (twProfile a b k z) ^ 2 * slExpFactor a b k z

theorem slWeightS1_def (a b k z : ℝ) :
    slWeightS1 a b k z = quadD a b (twProfile a b k z) ^ 2 * slExpFactor a b k z := by rfl

/-- Sturm--Liouville potential weight `S₂(z) = D(ū) (R'(ū) + D(ū)_{zz}) slExpFactor(z)`. -/
def slWeightS2 (a b k z : ℝ) : ℝ :=
  quadD a b (twProfile a b k z) *
    (quadRDeriv a b k (twProfile a b k z) + twDiffSecondDeriv a b k (twProfile a b k z)) *
    slExpFactor a b k z

theorem slWeightS2_def (a b k z : ℝ) :
    slWeightS2 a b k z =
      quadD a b (twProfile a b k z) *
        (quadRDeriv a b k (twProfile a b k z) + twDiffSecondDeriv a b k (twProfile a b k z)) *
        slExpFactor a b k z := by rfl

/-- Sturm--Liouville spectral weight `S₃(z) = D(ū(z)) exp(-k D(0) ∫_0^z D(ū(s))⁻¹ ds)`. -/
def slWeightS3 (a b k z : ℝ) : ℝ :=
  quadD a b (twProfile a b k z) * slExpFactor a b k z

theorem slWeightS3_def (a b k z : ℝ) :
    slWeightS3 a b k z = quadD a b (twProfile a b k z) * slExpFactor a b k z := by rfl

theorem slExpFactor_pos (a b k z : ℝ) : 0 < slExpFactor a b k z :=
  Real.exp_pos _

theorem slWeightS1_pos {a b : ℝ} (hab : a < b) (k z : ℝ) : 0 < slWeightS1 a b k z :=
  mul_pos (sq_pos_of_pos (quadD_twProfile_pos hab k z)) (slExpFactor_pos a b k z)

theorem slWeightS3_pos {a b : ℝ} (hab : a < b) (k z : ℝ) : 0 < slWeightS3 a b k z :=
  mul_pos (quadD_twProfile_pos hab k z) (slExpFactor_pos a b k z)

private theorem continuous_inv_quadD_comp_twProfile {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    Continuous (fun z ↦ (quadD a b (twProfile a b k z))⁻¹) :=
  (continuous_quadD_comp_twProfile hab hul hur hk).inv₀ fun z ↦ (quadD_twProfile_pos hab k z).ne'

/-- Global continuity of `slExpFactor` on `ℝ`, including across the shock `z = z_s`. -/
theorem continuous_slExpFactor {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) : Continuous (slExpFactor a b k) :=
  Real.continuous_exp.comp (continuous_const.mul (intervalIntegral.continuous_primitive
    (fun u v ↦ (continuous_inv_quadD_comp_twProfile hab hul hur hk).intervalIntegrable u v) 0))

/-- Continuity of `slExpFactor` on `(-∞, 0]`, including across the shock. -/
theorem continuousOn_slExpFactor_Iic {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) : ContinuousOn (slExpFactor a b k) (Iic (0 : ℝ)) :=
  (continuous_slExpFactor hab hul hur hk).continuousOn

/-- Continuity of `S₁` on `(-∞, 0]`, including across the shock. -/
theorem continuousOn_slWeightS1_Iic {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) : ContinuousOn (slWeightS1 a b k) (Iic (0 : ℝ)) :=
  (((continuous_quadD_comp_twProfile hab hul hur hk).pow 2).mul
    (continuous_slExpFactor hab hul hur hk)).continuousOn

/-- Continuity of `S₃` on `(-∞, 0]`, including across the shock. -/
theorem continuousOn_slWeightS3_Iic {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) : ContinuousOn (slWeightS3 a b k) (Iic (0 : ℝ)) :=
  ((continuous_quadD_comp_twProfile hab hul hur hk).mul
    (continuous_slExpFactor hab hul hur hk)).continuousOn

/-- Derivative of the integrating factor `slExpFactor` everywhere on `ℝ`. -/
theorem hasDerivAt_slExpFactor {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (z : ℝ) :
    HasDerivAt (slExpFactor a b k)
      (-k * quadD a b 0 / quadD a b (twProfile a b k z) * slExpFactor a b k z) z := by
  have hinv := continuous_inv_quadD_comp_twProfile hab hul hur hk
  have hint := intervalIntegral.integral_hasDerivAt_right (hinv.intervalIntegrable 0 z)
    (hinv.stronglyMeasurableAtFilter volume (𝓝 z)) hinv.continuousAt
  refine (((Real.hasDerivAt_exp _).comp z (hint.const_mul (-k * quadD a b 0))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [slExpFactor_def, div_eq_mul_inv]; ring

/-- Sturm--Liouville differential identity `(S₁ p₁)' + S₂ p = S₃ L(ū) p` away from the shock. -/
theorem sturm_liouville_identity {a b k z : ℝ} {p p₁ p₂ : ℝ → ℂ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≠ twShockPos a b k) (hp₁ : HasDerivAt p₁ (p₂ z) z) :
    HasDerivAt (fun s ↦ (slWeightS1 a b k s : ℂ) * p₁ s)
      ((slWeightS3 a b k z : ℂ) * twLinExpr a b k p p₁ p₂ z -
        (slWeightS2 a b k z : ℂ) * p z) z := by
  have hDz : quadD a b (twProfile a b k z) ≠ 0 := (quadD_twProfile_pos hab k z).ne'
  have hD_der := hasDerivAt_quadD_comp_twProfile hab hul hur hk hz
  have hD2_der : HasDerivAt (fun s ↦ quadD a b (twProfile a b k s) ^ 2)
      (2 * quadD a b (twProfile a b k z) * twDiffFirstDeriv a b k (twProfile a b k z)) z := by
    refine ((hD_der.mul hD_der).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ sq (quadD a b (twProfile a b k s)))).congr_deriv ?_
    ring
  have hS1_real : HasDerivAt (slWeightS1 a b k)
      (quadD a b (twProfile a b k z) * twCoeffA1 a b k z * slExpFactor a b k z) z := by
    refine ((hD2_der.mul (hasDerivAt_slExpFactor hab hul hur hk z)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (slWeightS1_def a b k s).symm)).congr_deriv ?_
    rw [twCoeffA1_def, twSpeed_def]; field_simp [hDz]
  refine (hS1_real.ofReal_comp.mul hp₁).congr_deriv ?_
  rw [slWeightS1_def, slWeightS2_def, slWeightS3_def, twLinExpr_def, twCoeffA2_def, twCoeffA0_def]
  push_cast; ring

/-- Two-sided far-field exponential asymptotics for `slExpFactor` on `(-∞, 0]`:
`slExpFactor(z) ≍ exp(-(k D(0) / D(1)) z)`. -/
theorem slExpFactor_asymp {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z ≤ 0,
      c₁ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) ≤ slExpFactor a b k z ∧
      slExpFactor a b k z ≤ c₂ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) := by
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha0 (ha0.trans hab)
  have hD1_pos : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)
  have hm_pos : 0 < (b - a) ^ 2 / 2 := by positivity
  set z_s : ℝ := twShockPos a b k
  let q : ℝ → ℝ := fun s ↦ (quadD a b (twProfile a b k s))⁻¹ - (quadD a b 1)⁻¹
  have hq_cont : Continuous q :=
    (continuous_inv_quadD_comp_twProfile hab hul hur hk).sub continuous_const
  have hI_cont : Continuous (fun z ↦ ∫ s in (0 : ℝ)..z, q s) :=
    intervalIntegral.continuous_primitive (fun u v ↦ hq_cont.intervalIntegrable (μ := volume) u v)
      0
  obtain ⟨M₁, hM₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc z_s 0) hI_cont.continuousOn
  obtain ⟨C, hC, hD_exp⟩ := quadD_comp_twProfile_sub_one_le_exp hab hul hur hk
  set C' : ℝ := C / (((b - a) ^ 2 / 2) * quadD a b 1)
  set M₂ : ℝ := |∫ s in (0 : ℝ)..z_s, q s| + (C' / k) * Real.exp (k * z_s)
  set M : ℝ := max (max M₁ M₂) 0
  have hbound_q : ∀ z ≤ 0, |∫ s in (0 : ℝ)..z, q s| ≤ M := by
    intro z hz
    by_cases hle : z_s ≤ z
    · have h1 := hM₁ z ⟨hle, hz⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
    · push Not at hle
      have hsplit : ∫ s in (0 : ℝ)..z, q s = (∫ s in (0 : ℝ)..z_s, q s) - ∫ s in z..z_s, q s := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hq_cont.intervalIntegrable (μ := volume) 0 z)
          (hq_cont.intervalIntegrable (μ := volume) z z_s)]
      have hq_le : ∀ s ∈ Icc z z_s, |q s| ≤ C' * Real.exp (k * s) := fun s hs ↦ by
        have hDs_ge := quadD_twProfile_ge hab k s
        have hDs_pos := hm_pos.trans_le hDs_ge
        have hq_eq : q s = -(quadD a b (twProfile a b k s) - quadD a b 1) /
            (quadD a b (twProfile a b k s) * quadD a b 1) := by
          dsimp only [q]; field_simp [hDs_pos.ne', hD1_pos.ne']; ring
        rw [hq_eq, abs_div, abs_neg, abs_of_pos (mul_pos hDs_pos hD1_pos)]
        calc _ ≤ (C * Real.exp (k * s)) / (((b - a) ^ 2 / 2) * quadD a b 1) :=
              div_le_div₀ (by positivity) (hD_exp s hs.2) (mul_pos hm_pos hD1_pos)
                (mul_le_mul_of_nonneg_right hDs_ge hD1_pos.le)
          _ = C' * Real.exp (k * s) := by dsimp only [C']; ring
      have htail_le : |∫ s in z..z_s, q s| ≤ (C' / k) * Real.exp (k * z_s) := by
        have h1 : |∫ s in z..z_s, q s| ≤ ∫ s in z..z_s, |q s| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := q) hle.le
        have hcont_exp : Continuous (fun s : ℝ ↦ C' * Real.exp (k * s)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have h2 := intervalIntegral.integral_mono_on hle.le (hq_cont.abs.intervalIntegrable z z_s)
          (hcont_exp.intervalIntegrable (μ := volume) z z_s) hq_le
        have hftc : ∫ s in z..z_s, C' * Real.exp (k * s) =
            (C' / k) * Real.exp (k * z_s) - (C' / k) * Real.exp (k * z) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ ↦ (C' / k) * Real.exp (k * s))
            (f' := fun s : ℝ ↦ C' * Real.exp (k * s))
            (fun s _ ↦ (((Real.hasDerivAt_exp (k * s)).comp s
              ((hasDerivAt_id s).const_mul k)).const_mul (C' / k)).congr_deriv
              (by field_simp [hk.ne']))
            (hcont_exp.intervalIntegrable (μ := volume) z z_s)
        have hC'_pos : 0 < C' := div_pos hC (mul_pos hm_pos hD1_pos)
        linarith [show 0 ≤ (C' / k) * Real.exp (k * z) by positivity]
      have htri : |∫ s in (0 : ℝ)..z, q s| ≤ M₂ := by
        rw [hsplit]; linarith [abs_sub (∫ s in (0 : ℝ)..z_s, q s) (∫ s in z..z_s, q s)]
      exact htri.trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
  refine ⟨Real.exp (-(k * quadD a b 0 * M)), Real.exp (k * quadD a b 0 * M),
    Real.exp_pos _, Real.exp_pos _, fun z hz ↦ ?_⟩
  have hsplit_int : ∫ s in (0 : ℝ)..z, (quadD a b (twProfile a b k s))⁻¹ =
      z * (quadD a b 1)⁻¹ + ∫ s in (0 : ℝ)..z, q s := by
    have hfun : (fun s ↦ (quadD a b (twProfile a b k s))⁻¹) = fun s ↦ (quadD a b 1)⁻¹ + q s := by
      ext s; dsimp only [q]; ring
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const
      (hq_cont.intervalIntegrable 0 z), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hexp_eq : slExpFactor a b k z =
      Real.exp (-k * quadD a b 0 * ∫ s in (0 : ℝ)..z, q s) *
        Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) := by
    rw [slExpFactor_def, hsplit_int, ← Real.exp_add]; congr 1; ring
  have habs := abs_le.mp (hbound_q z hz)
  have hkc_pos : 0 < k * quadD a b 0 := mul_pos hk hD0_pos
  rw [hexp_eq]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le⟩

private theorem pow_quadD_mul_slExpFactor_asymp {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) (m : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z ≤ 0,
      c₁ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) ≤
        quadD a b (twProfile a b k z) ^ m * slExpFactor a b k z ∧
      quadD a b (twProfile a b k z) ^ m * slExpFactor a b k z ≤
        c₂ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) := by
  obtain ⟨e₁, e₂, he₁, he₂, hexp⟩ := slExpFactor_asymp hab hul hur hk
  obtain ⟨Dmax, hDmax⟩ := bounded_twCoeffA2_Iic hab hul hur hk
  set Dmin : ℝ := (b - a) ^ 2 / 2
  have hDmin_pos : 0 < Dmin := by positivity
  have hDmax_pos : 0 < Dmax := by
    have h0 := hDmax 0 le_rfl
    rw [twCoeffA2_def, abs_of_pos (quadD_twProfile_pos hab k 0)] at h0
    exact (quadD_twProfile_pos hab k 0).trans_le h0
  refine ⟨Dmin ^ m * e₁, Dmax ^ m * e₂, mul_pos (pow_pos hDmin_pos m) he₁,
    mul_pos (pow_pos hDmax_pos m) he₂, fun z hz ↦ ?_⟩
  have hDz_le : quadD a b (twProfile a b k z) ≤ Dmax := by
    have h := hDmax z hz
    rwa [twCoeffA2_def, abs_of_pos (quadD_twProfile_pos hab k z)] at h
  obtain ⟨hlo, hhi⟩ := hexp z hz
  have hexp_nn : 0 ≤ Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) := (Real.exp_pos _).le
  have he₁_nn : 0 ≤ e₁ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) :=
    mul_nonneg he₁.le hexp_nn
  have hDmax_pow_nn : 0 ≤ Dmax ^ m := pow_nonneg hDmax_pos.le m
  constructor
  · rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ hDmin_pos.le (quadD_twProfile_ge hab k z) m) hlo
      he₁_nn (pow_nonneg (quadD_twProfile_pos hab k z).le m)
  · rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (quadD_twProfile_pos hab k z).le hDz_le m) hhi
      (slExpFactor_pos a b k z).le hDmax_pow_nn

/-- Two-sided far-field exponential asymptotics for `S₁` on `(-∞, 0]`. -/
theorem slWeightS1_asymp {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z ≤ 0,
      c₁ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) ≤ slWeightS1 a b k z ∧
      slWeightS1 a b k z ≤ c₂ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) :=
  pow_quadD_mul_slExpFactor_asymp hab hul hur hk 2

/-- Two-sided far-field exponential asymptotics for `S₃` on `(-∞, 0]`. -/
theorem slWeightS3_asymp {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z ≤ 0,
      c₁ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) ≤ slWeightS3 a b k z ∧
      slWeightS3 a b k z ≤ c₂ * Real.exp (-(k * quadD a b 0 / quadD a b 1) * z) := by
  simpa only [pow_one, slWeightS3_def] using pow_quadD_mul_slExpFactor_asymp hab hul hur hk 1

/-- Verification of the unboundedness of `S₃` as `z → -∞`: `S₃(z) → +∞` exponentially, showing
that `S₃` is not bounded on `(-∞, 0)`. -/
theorem slWeightS3_unbounded_atBot {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    Tendsto (slWeightS3 a b k) atBot atTop := by
  obtain ⟨c₁, _, hc₁, _, hbound⟩ := slWeightS3_asymp hab hul hur hk
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha0 (ha0.trans hab)
  have hD1_pos : 0 < quadD a b 1 := by
    rw [quadD_one]; exact mul_pos (sub_pos.mpr (hab.trans hb1)) (sub_pos.mpr hb1)
  have hrate : 0 < k * quadD a b 0 / quadD a b 1 := div_pos (mul_pos hk hD0_pos) hD1_pos
  have hlin : Tendsto (fun z : ℝ ↦ -(k * quadD a b 0 / quadD a b 1) * z) atBot atTop := by
    simpa [mul_neg, neg_mul] using Tendsto.const_mul_atTop hrate tendsto_neg_atBot_atTop
  refine tendsto_atTop_mono' atBot ?_ ((Real.tendsto_exp_atTop.comp hlin).const_mul_atTop hc₁)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
  exact (hbound z hz).1

/-- Strict upper bound `D(ū(z)) < 1` along the travelling wave profile on `(-∞, 0]`. -/
theorem quadD_twProfile_lt_one {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z ≤ 0) :
    quadD a b (twProfile a b k z) < 1 := by
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  rcases twProfile_mem_shock_domain hab hul hur hk hz with hl | hr
  · have hua : twProfile a b k z < a := hl.2.trans_lt (shockLeft_lt_left hab)
    rw [quadD_def, show (twProfile a b k z - a) * (twProfile a b k z - b) =
        (a - twProfile a b k z) * (b - twProfile a b k z) by ring]
    nlinarith [hl.1]
  · have hbu : b < twProfile a b k z := (right_lt_shockRight hab).trans_le hr.1
    rw [quadD_def]
    nlinarith [hr.2]

/-- Verification of the integrating-factor mismatch: multiplying `L(ū) p` by `S₁ = D(ū)² E`
instead of `S₃ = D(ū) E` introduces an extra factor `D(ū) < 1`, so the two products are strictly
unequal whenever `L(ū) p ≠ 0`. -/
theorem integrating_factor_square_mismatch {a b k z : ℝ} {p p₁ p₂ : ℝ → ℂ}
    (hab : a < b) (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≤ 0) (hne : twLinExpr a b k p p₁ p₂ z ≠ 0) :
    (slWeightS1 a b k z : ℂ) * twLinExpr a b k p p₁ p₂ z ≠
      (slWeightS3 a b k z : ℂ) * twLinExpr a b k p p₁ p₂ z := by
  intro heq
  have hw_real : slWeightS1 a b k z = slWeightS3 a b k z :=
    Complex.ofReal_injective (mul_right_cancel₀ hne heq)
  have hrel : slWeightS1 a b k z = quadD a b (twProfile a b k z) * slWeightS3 a b k z := by
    rw [slWeightS1_def, slWeightS3_def]; ring
  nlinarith [slWeightS3_pos hab k z, quadD_twProfile_lt_one hab hul hur hk hz]

end Papers.arxiv_2309_00204
