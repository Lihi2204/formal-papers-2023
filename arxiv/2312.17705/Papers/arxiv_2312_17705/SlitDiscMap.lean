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

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2312_17705.WalkStrip
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Probability.BrownianMotion.JordanHarmonicMeasure
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.Conformal.Reflection.Line
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Slit-Disc Conformal Map, Symmetric Poisson Extension, and Reflected Strip Harmonic Pullback

This module formalizes the conformal and harmonic machinery underlying Theorem 4.1 of Starr and
Wu (2023):
* the Joukowsky-type conformal map `slitDiscToUHP` (`Ψ(w) = (w + 1)^2 / (4w)`) and its inverse
  `uhpToSlitDisc` (`σ(ζ)`) mapping `ℂ \ [0, 1]` holomorphically into the punctured unit disc
  `ball 0 1 \ {0}`, sending `∞ ↦ 0` and approaching the unit circle along `[0, 1]`;
* the conjugation-symmetric Poisson extension `symmetricDiskHarmonic` on `closedBall 0 1` and
  evaluation of its center value `symmetricDiskHarmonic φ f 0` as the arcsine-law integral;
* the reflected strip harmonic pullback `stripHarmonicPullback` on
  `closure (reflectedStripDomain w)`, its continuity, uniform bound, boundary values,
  reflection/periodicity symmetries, and harmonicity across vertical fold lines via Schwarz
  reflection, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_17705

open Bornology Complex Filter Function InnerProductSpace MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

/-! ## Section 1: Conformal Slit-Disc Map `Ψ` and Inverse `σ` -/

/-- Joukowsky-type map `Ψ(w) = (w + 1)^2 / (4w)` sending `∂𝔻` onto `[0, 1]` and `0 ↦ ∞`. -/
noncomputable def slitDiscToUHP (w : ℂ) : ℂ :=
  (w + 1) ^ 2 / (4 * w)

theorem slitDiscToUHP_def (w : ℂ) :
    slitDiscToUHP w = (w + 1) ^ 2 / (4 * w) := by rfl

@[simp]
theorem slitDiscToUHP_apply (w : ℂ) :
    slitDiscToUHP w = (w + 1) ^ 2 / (4 * w) := by rfl

/-- Inverse slit-disc map `σ(ζ)` defined via `κ = (ζ / (ζ - 1))^(1/2)` as `(κ - 1) / (κ + 1)`
for `ζ ≠ 1` and `1` at `ζ = 1`, mapping `ℂ \ [0, 1]` holomorphically into `ball 0 1 \ {0}` with
`σ(∞) = 0` and continuous boundary values along `[0, 1]`. -/
noncomputable def uhpToSlitDisc (ζ : ℂ) : ℂ :=
  @ite _ (ζ = 1) (Classical.propDecidable _) 1
    (let κ := (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)
     (κ - 1) / (κ + 1))

theorem uhpToSlitDisc_def (ζ : ℂ) :
    uhpToSlitDisc ζ =
      @ite _ (ζ = 1) (Classical.propDecidable _) 1
        ((((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)) - 1) /
          (((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)) + 1)) := by rfl

@[simp]
theorem uhpToSlitDisc_one : uhpToSlitDisc 1 = 1 := by
  rw [uhpToSlitDisc_def]
  exact ite_eq_left_iff.mpr fun h => absurd rfl h

theorem uhpToSlitDisc_of_ne_one {ζ : ℂ} (hζ : ζ ≠ 1) :
    uhpToSlitDisc ζ =
      (((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)) - 1) / (((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)) + 1) := by
  rw [uhpToSlitDisc_def]
  exact ite_eq_right_iff.mpr fun h => absurd h hζ

/-- On the unit circle `e^{iθ}`, `slitDiscToUHP` evaluates to `cos^2(θ / 2)`. -/
theorem slitDiscToUHP_unitCircleParam (θ : ℝ) :
    slitDiscToUHP (Complex.unitCircleParam θ) = (Real.cos (θ / 2) ^ 2 : ℂ) := by
  rw [slitDiscToUHP_def, Complex.unitCircleParam_def, Complex.ofReal_cos, Complex.cos]
  have hhalf : Complex.I * (θ : ℂ) =
      (((θ / 2 : ℝ) : ℂ) * Complex.I) + (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hneg : -(θ / 2 : ℝ) * Complex.I = -(((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hhalf, hneg, Complex.exp_add]
  set u := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hu_inv : Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) = u⁻¹ := Complex.exp_neg _
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  rw [hu_inv]
  field_simp [hu0]
  ring

private lemma ne_one_of_not_mem_Icc {ζ : ℂ} (hζ : ζ ∉ ((↑) : ℝ → ℂ) '' Icc 0 1) : ζ ≠ 1 :=
  fun h => hζ ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using h.symm⟩

/-- For `ζ ∉ [0, 1]`, the Möbius quotient `ζ / (ζ - 1)` lies in `Complex.slitPlane`. -/
theorem slitMem_div_sub_one {ζ : ℂ} (hζ : ζ ∉ ((↑) : ℝ → ℂ) '' Icc 0 1) :
    ζ / (ζ - 1) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  rcases h with ⟨hre, him⟩
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_not_mem_Icc hζ)
  set r : ℝ := (ζ / (ζ - 1)).re
  have hr_eq : ζ / (ζ - 1) = (r : ℂ) :=
    Complex.ext rfl (by simpa only [ofReal_im] using him)
  have hζ_eq : ζ = (r : ℂ) * (ζ - 1) := (div_eq_iff hζ1).mp hr_eq
  have hr1 : 1 - r ≠ 0 := by linarith
  have hr1c : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast hr1
  have hlin : (1 - (r : ℂ)) * ζ = -(r : ℂ) := by linear_combination hζ_eq
  have hsol : ζ = (-(r / (1 - r)) : ℝ) := by
    apply mul_left_cancel₀ hr1c
    rw [hlin]
    push_cast
    field_simp [hr1]
  apply hζ
  refine ⟨-r / (1 - r), ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
  rw [hsol]
  push_cast
  ring

private lemma cpow_half_eq_sqrt_mul_exp {u : ℂ} (hu0 : u ≠ 0) :
    u ^ ((1 : ℂ) / 2) =
      ((Real.sqrt ‖u‖ : ℝ) : ℂ) * Complex.exp (((u.arg / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero hu0, Complex.log]
  have h1 : (Complex.ofReal ‖u‖.log + (u.arg : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
      (((Real.log ‖u‖ * (1 / 2) : ℝ) : ℂ) + ((u.arg / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hu0)]

private lemma re_cpow_half_pos {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu
  have harg := Complex.slitPlane_arg_ne_pi hu
  have hIoc := Complex.arg_mem_Ioc u
  have hlt_pi : u.arg < Real.pi := lt_of_le_of_ne hIoc.2 harg
  rw [cpow_half_eq_sqrt_mul_exp hu0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  exact mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hu0))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hIoc.1], by linarith⟩)

private lemma re_cpow_half_nonneg (u : ℂ) : 0 ≤ (u ^ ((1 : ℂ) / 2)).re := by
  by_cases hu0 : u = 0
  · subst hu0; norm_num
  · rw [cpow_half_eq_sqrt_mul_exp hu0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hIoc := Complex.arg_mem_Ioc u
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hIoc.1], by linarith [hIoc.2]⟩)

private lemma cpow_half_sq (u : ℂ) : (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  by_cases hu : u = 0
  · subst hu; norm_num
  · rw [sq, ← Complex.cpow_add _ _ hu]
    norm_num

private lemma cpow_half_add_one_ne_zero_all (u : ℂ) : u ^ ((1 : ℂ) / 2) + 1 ≠ 0 := by
  intro h0
  have hre := re_cpow_half_nonneg u
  have hre0 : (u ^ ((1 : ℂ) / 2) + 1).re = 0 := by rw [h0, zero_re]
  simp only [add_re, one_re] at hre0
  linarith

private lemma norm_sq_sub_one_div_add_one {κ : ℂ} (hκ : κ + 1 ≠ 0) :
    ‖(κ - 1) / (κ + 1)‖ ^ 2 = (‖κ‖ ^ 2 - 2 * κ.re + 1) / (‖κ‖ ^ 2 + 2 * κ.re + 1) := by
  have hn1 : ‖κ - 1‖ ^ 2 = ‖κ‖ ^ 2 - 2 * κ.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
    ring
  have hn2 : ‖κ + 1‖ ^ 2 = ‖κ‖ ^ 2 + 2 * κ.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero]
    ring
  have _ := hκ
  rw [norm_div, div_pow, hn1, hn2]

/-- `uhpToSlitDisc` is holomorphic on `ℂ \ [0, 1]`. -/
theorem differentiableOn_uhpToSlitDisc :
    DifferentiableOn ℂ uhpToSlitDisc (((↑) : ℝ → ℂ) '' Icc 0 1)ᶜ := by
  have hsub_ne : ∀ ζ ∈ (((↑) : ℝ → ℂ) '' Icc 0 1)ᶜ, ζ - 1 ≠ 0 := fun ζ hζ =>
    sub_ne_zero.mpr (ne_one_of_not_mem_Icc hζ)
  have hquot : DifferentiableOn ℂ (fun ζ : ℂ => ζ / (ζ - 1)) (((↑) : ℝ → ℂ) '' Icc 0 1)ᶜ :=
    differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const 1)) hsub_ne
  have hκ : DifferentiableOn ℂ (fun ζ : ℂ => (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2))
      (((↑) : ℝ → ℂ) '' Icc 0 1)ᶜ :=
    hquot.cpow (differentiableOn_const _) fun ζ hζ => slitMem_div_sub_one hζ
  have hd := (hκ.sub (differentiableOn_const 1)).div (hκ.add (differentiableOn_const 1))
    fun ζ _ => cpow_half_add_one_ne_zero_all _
  exact hd.congr fun ζ hζ => uhpToSlitDisc_of_ne_one (ne_one_of_not_mem_Icc hζ)

/-- On `ℂ`, `uhpToSlitDisc` always lies in `closedBall 0 1`. -/
theorem uhpToSlitDisc_mem_closedBall (ζ : ℂ) :
    uhpToSlitDisc ζ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  by_cases hζ1 : ζ = 1
  · subst hζ1; simp
  · rw [uhpToSlitDisc_of_ne_one hζ1]
    have hre := re_cpow_half_nonneg (ζ / (ζ - 1))
    have hne := cpow_half_add_one_ne_zero_all (ζ / (ζ - 1))
    have hden_pos : 0 < ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2 +
        2 * ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re + 1 := by positivity
    have hsq : ‖((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) - 1) /
        ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_sub_one_div_add_one hne, div_le_one hden_pos]
      linarith
    nlinarith [norm_nonneg (((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) - 1) /
      ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1))]

/-- On `ℂ \ [0, 1]`, `uhpToSlitDisc` takes values inside the open unit disc `ball 0 1`. -/
theorem uhpToSlitDisc_mem_ball {ζ : ℂ} (hζ : ζ ∉ ((↑) : ℝ → ℂ) '' Icc 0 1) :
    uhpToSlitDisc ζ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, uhpToSlitDisc_of_ne_one (ne_one_of_not_mem_Icc hζ)]
  have hre : 0 < ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re :=
    re_cpow_half_pos (slitMem_div_sub_one hζ)
  have hne := cpow_half_add_one_ne_zero_all (ζ / (ζ - 1))
  have hden_pos : 0 < ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2 +
      2 * ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re + 1 := by positivity
  have hsq : ‖((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) - 1) /
      ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1)‖ ^ 2 < 1 := by
    rw [norm_sq_sub_one_div_add_one hne, div_lt_one hden_pos]
    linarith
  nlinarith [norm_nonneg (((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) - 1) /
    ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1))]

/-- On `ℂ \ [0, 1]`, `uhpToSlitDisc` never vanishes. -/
theorem uhpToSlitDisc_ne_zero {ζ : ℂ} (hζ : ζ ∉ ((↑) : ℝ → ℂ) '' Icc 0 1) :
    uhpToSlitDisc ζ ≠ 0 := by
  rw [uhpToSlitDisc_of_ne_one (ne_one_of_not_mem_Icc hζ)]
  have hne := cpow_half_add_one_ne_zero_all (ζ / (ζ - 1))
  intro h0
  have hnum : (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) - 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right hne
  have hκ1 : (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) = 1 := sub_eq_zero.mp hnum
  have hsq : ζ / (ζ - 1) = 1 := by rw [← cpow_half_sq (ζ / (ζ - 1)), hκ1, one_pow]
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_not_mem_Icc hζ)
  have hlin : ζ = ζ - 1 := (div_eq_one_iff_eq hζ1).mp hsq
  exact one_ne_zero (by linear_combination hlin)

/-- Right-inverse identity `Ψ(σ(ζ)) = ζ` on `ℂ \ [0, 1]`. -/
theorem slitDiscToUHP_uhpToSlitDisc {ζ : ℂ} (hζ : ζ ∉ ((↑) : ℝ → ℂ) '' Icc 0 1) :
    slitDiscToUHP (uhpToSlitDisc ζ) = ζ := by
  have hw0 : uhpToSlitDisc ζ ≠ 0 := uhpToSlitDisc_ne_zero hζ
  have hne := cpow_half_add_one_ne_zero_all (ζ / (ζ - 1))
  have hζ_ne1 := ne_one_of_not_mem_Icc hζ
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne1
  set κ := (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)
  have hκ_sq : κ ^ 2 = ζ / (ζ - 1) := cpow_half_sq _
  have hκ1 : κ - 1 ≠ 0 := fun h => hw0 (by
    rw [uhpToSlitDisc_of_ne_one hζ_ne1]
    exact div_eq_zero_iff.mpr (Or.inl h))
  have hκ2_1 : κ ^ 2 - 1 ≠ 0 := by
    rw [show κ ^ 2 - 1 = (κ - 1) * (κ + 1) by ring]
    exact mul_ne_zero hκ1 hne
  rw [slitDiscToUHP_def, uhpToSlitDisc_of_ne_one hζ_ne1]
  change (((κ - 1) / (κ + 1) + 1) ^ 2) / (4 * ((κ - 1) / (κ + 1))) = ζ
  have halg : (((κ - 1) / (κ + 1) + 1) ^ 2) / (4 * ((κ - 1) / (κ + 1))) =
      κ ^ 2 / (κ ^ 2 - 1) := by
    field_simp [hne, hκ1, hκ2_1]
    ring
  rw [halg, hκ_sq]
  have hden : ζ / (ζ - 1) - 1 = 1 / (ζ - 1) := by field_simp [hζ1]; ring
  rw [hden]
  field_simp [hζ1]

/-- Left-inverse identity `σ(Ψ(w)) = w` for `w ∈ ball 0 1` with `w ≠ 0`. -/
theorem uhpToSlitDisc_slitDiscToUHP_of_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
    uhpToSlitDisc (slitDiscToUHP w) = w := by
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [← h, norm_one] at hw_norm; exact lt_irrefl _ hw_norm
  have hsub : slitDiscToUHP w - 1 = (1 - w) ^ 2 / (4 * w) := by
    rw [slitDiscToUHP_def]; field_simp [hw0]; ring
  have hψ_ne1 : slitDiscToUHP w ≠ 1 := fun h => by
    have : slitDiscToUHP w - 1 = 0 := sub_eq_zero.mpr h
    rw [hsub] at this
    exact div_ne_zero (pow_ne_zero 2 hw1) (mul_ne_zero (by norm_num) hw0) this
  have hquot : slitDiscToUHP w / (slitDiscToUHP w - 1) = ((1 + w) / (1 - w)) ^ 2 := by
    rw [hsub, slitDiscToUHP_def]
    field_simp [hw0, hw1]
    ring
  set q : ℂ := (1 + w) / (1 - w)
  have hq_re : 0 < q.re := by
    have hden : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hw1
    have hre : q.re = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
      dsimp [q]
      rw [Complex.div_re, ← add_div, Complex.sq_norm]
      congr 1
      rw [Complex.normSq_apply]
      simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
      ring
    rw [hre]
    exact div_pos (by nlinarith [norm_nonneg w]) hden
  have hκ_eq : (q ^ 2) ^ ((1 : ℂ) / 2) = q := by
    have hmul : (q * q) ^ ((1 : ℂ) / 2) = q ^ ((1 : ℂ) / 2) * q ^ ((1 : ℂ) / 2) :=
      TauCeti.mul_cpow_of_re_pos hq_re hq_re _
    rw [sq, hmul, ← sq, cpow_half_sq]
  rw [uhpToSlitDisc_of_ne_one hψ_ne1, hquot, hκ_eq]
  dsimp [q]
  field_simp [hw1]
  ring

/-- Left-inverse identity `σ(Ψ(w)) = w` for `w ∈ ball 0 1` with `w.im < 0`. -/
theorem uhpToSlitDisc_slitDiscToUHP {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (him : w.im < 0) :
    uhpToSlitDisc (slitDiscToUHP w) = w :=
  uhpToSlitDisc_slitDiscToUHP_of_ne_zero hw fun h0 => by simp [h0] at him

/-- Along the real rays `(-∞, 0)` and `(1, ∞)`, `uhpToSlitDisc` is real-valued. -/
theorem uhpToSlitDisc_ofReal_im_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    (uhpToSlitDisc (x : ℂ)).im = 0 := by
  have hx1 : (x : ℂ) ≠ 1 := fun h => by
    have : x = 1 := Complex.ofReal_injective h
    rcases hx with h0 | h1 <;> linarith
  have hpos : 0 < x / (x - 1) := by
    rcases hx with hx0 | hx1'
    · exact div_pos_of_neg_of_neg hx0 (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hquot : ((x : ℂ) / ((x : ℂ) - 1)) = ((x / (x - 1) : ℝ) : ℂ) := by push_cast; rfl
  have hcpow : (((x / (x - 1) : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) =
      ((Real.sqrt (x / (x - 1)) : ℝ) : ℂ) := by
    have h12 : ((1 : ℂ) / 2) = (((1 / 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [h12, ← Complex.ofReal_cpow hpos.le, Real.sqrt_eq_rpow]
  rw [uhpToSlitDisc_of_ne_one hx1, hquot, hcpow]
  have hreal : (((Real.sqrt (x / (x - 1)) : ℝ) : ℂ) - 1) /
      (((Real.sqrt (x / (x - 1)) : ℝ) : ℂ) + 1) =
      (((Real.sqrt (x / (x - 1)) - 1) / (Real.sqrt (x / (x - 1)) + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.ofReal_im]

/-- Along `(-∞, 0) ∪ (1, ∞)`, the real part of `uhpToSlitDisc (x : ℂ)` lies in `(-1, 1)`. -/
theorem uhpToSlitDisc_ofReal_re_mem_Ioo {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    (uhpToSlitDisc (x : ℂ)).re ∈ Ioo (-1 : ℝ) 1 := by
  have hx_not : (x : ℂ) ∉ ((↑) : ℝ → ℂ) '' Icc 0 1 := by
    rintro ⟨y, ⟨hy0, hy1⟩, hyx⟩
    have hxy : y = x := Complex.ofReal_injective hyx
    subst hxy
    rcases hx with hx0 | hx1 <;> linarith
  have hnorm : ‖uhpToSlitDisc (x : ℂ)‖ < 1 := mem_ball_zero_iff.mp (uhpToSlitDisc_mem_ball hx_not)
  have habs : |(uhpToSlitDisc (x : ℂ)).re| < 1 :=
    (Complex.abs_re_le_norm _).trans_lt hnorm
  exact abs_lt.mp habs

/-- At infinity, `uhpToSlitDisc` tends to `0`. -/
theorem tendsto_uhpToSlitDisc_cobounded :
    Tendsto uhpToSlitDisc (cobounded ℂ) (𝓝 0) := by
  have hinv : Tendsto (fun ζ : ℂ => ζ⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hquot : Tendsto (fun ζ : ℂ => ζ / (ζ - 1)) (cobounded ℂ) (𝓝 1) := by
    have h1 : Tendsto (fun ζ : ℂ => (1 : ℂ) / (1 - ζ⁻¹)) (cobounded ℂ) (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hinv) (by norm_num)
    rw [sub_zero, div_one] at h1
    refine h1.congr' ?_
    have hne : ∀ᶠ ζ : ℂ in cobounded ℂ, 0 < ‖ζ‖ :=
      (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (Ioi_mem_atTop 0)
    filter_upwards [hne] with ζ hζ
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hζ)
    field_simp [hζ0]
  have hκ : Tendsto (fun ζ : ℂ => (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)) (cobounded ℂ) (𝓝 1) := by
    have hc : ContinuousAt (fun u : ℂ => u ^ ((1 : ℂ) / 2)) 1 :=
      (differentiableAt_id.cpow (differentiableAt_const _) Complex.one_mem_slitPlane).continuousAt
    simpa only [Complex.one_cpow, Function.comp_def] using hc.tendsto.comp hquot
  have hlim : Tendsto (fun ζ : ℂ =>
      (((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)) - 1) / (((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)) + 1))
      (cobounded ℂ) (𝓝 ((1 - 1) / (1 + 1))) :=
    (hκ.sub tendsto_const_nhds).div (hκ.add tendsto_const_nhds) (by norm_num)
  rw [sub_self, zero_div] at hlim
  refine hlim.congr' ?_
  have hgt1 : ∀ᶠ ζ : ℂ in cobounded ℂ, 1 < ‖ζ‖ :=
    (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (Ioi_mem_atTop 1)
  filter_upwards [hgt1] with ζ hζ
  exact (uhpToSlitDisc_of_ne_one fun h1 => by rw [h1, norm_one] at hζ; exact lt_irrefl _ hζ).symm

private lemma re_cpow_half_sq (u : ℂ) :
    ((u ^ ((1 : ℂ) / 2)).re) ^ 2 = (‖u‖ + u.re) / 2 := by
  set κ := u ^ ((1 : ℂ) / 2)
  have hsq : κ ^ 2 = u := cpow_half_sq u
  have hre : κ.re ^ 2 - κ.im ^ 2 = u.re := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using this
  have hnorm : κ.re ^ 2 + κ.im ^ 2 = ‖u‖ := by
    have h1 : ‖κ‖ ^ 2 = ‖u‖ := by rw [← norm_pow, hsq]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  linarith

private lemma norm_cpow_half_sq (u : ℂ) : ‖u ^ ((1 : ℂ) / 2)‖ ^ 2 = ‖u‖ := by
  rw [← norm_pow, cpow_half_sq]

private lemma one_add_uhpToSlitDisc_re_div_two_of_ne_one {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    (1 + (uhpToSlitDisc ζ).re) / 2 =
      (‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2 + ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re) /
        ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1‖ ^ 2 := by
  set κ := (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)
  have hden : 0 < Complex.normSq (κ + 1) :=
    Complex.normSq_pos.mpr (cpow_half_add_one_ne_zero_all _)
  rw [uhpToSlitDisc_of_ne_one hζ1]
  change (1 + ((κ - 1) / (κ + 1)).re) / 2 = (‖κ‖ ^ 2 + κ.re) / ‖κ + 1‖ ^ 2
  rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm]
  have h1 : Complex.normSq (κ + 1) ≠ 0 := hden.ne'
  field_simp [h1]
  simp only [Complex.normSq_apply, sub_re, one_re, add_re, sub_im, one_im, add_im, sub_zero,
    add_zero]
  ring

private lemma tendsto_quot_sub_one_lt {x : ℝ} (hx1 : x < 1) :
    Tendsto (fun ζ : ℂ => ζ / (ζ - 1)) (𝓝 (x : ℂ)) (𝓝 ((x / (x - 1) : ℝ) : ℂ)) := by
  have hx_ne : (x : ℂ) - 1 ≠ 0 := fun h0 =>
    hx1.ne (Complex.ofReal_injective (sub_eq_zero.mp h0))
  have ht := Filter.Tendsto.div (f := fun ζ : ℂ => ζ) (g := fun ζ : ℂ => ζ - 1)
    tendsto_id (tendsto_id.sub tendsto_const_nhds) hx_ne
  have hval : (x : ℂ) / ((x : ℂ) - 1) = ((x / (x - 1) : ℝ) : ℂ) := by push_cast; rfl
  rwa [hval] at ht

private lemma tendsto_norm_cpow_half_sq_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun ζ : ℂ => ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2)
      (𝓝 (x : ℂ)) (𝓝 (x / (1 - x))) := by
  have hn := (continuous_norm.tendsto (((x / (x - 1) : ℝ) : ℂ))).comp
    (tendsto_quot_sub_one_lt hx1)
  have h1x : x - 1 ≠ 0 := by linarith
  have h1x' : 1 - x ≠ 0 := by linarith
  have hval : ‖((x / (x - 1) : ℝ) : ℂ)‖ = x / (1 - x) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos hx0 (by linarith))]
    field_simp [h1x, h1x']; ring
  rw [hval] at hn
  exact hn.congr fun ζ => (norm_cpow_half_sq _).symm

private lemma tendsto_re_cpow_half_div_sub_one_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun ζ : ℂ => ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re)
      (𝓝 ((x : ℂ))) (𝓝 0) := by
  have hquot := tendsto_quot_sub_one_lt hx1
  have hnp : x / (x - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hx0 (by linarith)
  have hsq_lim : Tendsto (fun ζ : ℂ => (‖ζ / (ζ - 1)‖ + (ζ / (ζ - 1)).re) / 2)
      (𝓝 (x : ℂ)) (𝓝 0) := by
    have ht := ((continuous_norm.tendsto _).comp hquot |>.add
      ((Complex.continuous_re.tendsto _).comp hquot)).div_const 2
    have hval : (‖((x / (x - 1) : ℝ) : ℂ)‖ + (((x / (x - 1) : ℝ) : ℂ)).re) / 2 = 0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hnp, Complex.ofReal_re]
      ring
    rwa [hval] at ht
  have hsqrt : Tendsto (fun ζ : ℂ => Real.sqrt ((‖ζ / (ζ - 1)‖ + (ζ / (ζ - 1)).re) / 2))
      (𝓝 (x : ℂ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  refine hsqrt.congr fun ζ => ?_
  rw [← re_cpow_half_sq (ζ / (ζ - 1)), Real.sqrt_sq (re_cpow_half_nonneg _)]

/-- `uhpToSlitDisc` is continuous at `(1 : ℂ)` with value `1`. -/
theorem continuousAt_uhpToSlitDisc_one : ContinuousAt uhpToSlitDisc 1 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℝ, 0 < N ∧ 2 / N < ε :=
    ⟨4 / ε + 1, by positivity, by
      rw [div_lt_iff₀ (by positivity)]
      have : (4 / ε + 1) * ε = 4 + ε := by field_simp
      linarith⟩
  let δ : ℝ := min (1 / 2) (1 / (2 * N ^ 2 + 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ0, fun ζ hζ => ?_⟩
  rw [uhpToSlitDisc_one]
  by_cases hζ1 : ζ = 1
  · subst hζ1; simpa using hε
  · rw [dist_eq_norm, uhpToSlitDisc_of_ne_one hζ1]
    set κ := (ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)
    have hne : κ + 1 ≠ 0 := cpow_half_add_one_ne_zero_all (ζ / (ζ - 1))
    have hre : 0 ≤ κ.re := re_cpow_half_nonneg (ζ / (ζ - 1))
    have hdiff : (κ - 1) / (κ + 1) - 1 = (-2 : ℂ) / (κ + 1) := by field_simp [hne]; ring
    rw [hdiff, norm_div, norm_neg, Complex.norm_ofNat]
    have hsub_lt : ‖ζ - 1‖ < δ := by simpa [dist_eq_norm] using hζ
    have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / (2 * N ^ 2 + 1) := min_le_right _ _
    have hζ_norm : 1 / 2 ≤ ‖ζ‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖ζ‖ + ‖(1 : ℂ) - ζ‖ := norm_le_norm_add_norm_sub' 1 ζ
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hsub_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ1)
    have hquot_ge : N ^ 2 ≤ ‖ζ / (ζ - 1)‖ := by
      rw [norm_div, le_div_iff₀ hsub_pos]
      have h1 : ‖ζ - 1‖ * (2 * N ^ 2 + 1) < 1 :=
        (mul_lt_mul_of_pos_right (hsub_lt.trans_le hδ_le2) (by positivity)).trans_eq
          (one_div_mul_cancel (by positivity))
      nlinarith
    have hκ_ge : N ≤ ‖κ‖ := by
      have hsq : N ^ 2 ≤ ‖κ‖ ^ 2 := by rw [norm_cpow_half_sq]; exact hquot_ge
      nlinarith [norm_nonneg κ]
    have hden_ge : N < ‖κ + 1‖ := by
      have hsq : ‖κ + 1‖ ^ 2 = ‖κ‖ ^ 2 + 2 * κ.re + 1 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero]
        ring
      have : (N : ℝ) ^ 2 < ‖κ + 1‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (κ + 1)]
    exact (div_lt_div_of_pos_left two_pos hN.1 hden_ge).trans hN.2

/-- As `ζ` approaches `x ∈ [0, 1]`, `(1 + Re σ(ζ)) / 2 → x`. -/
theorem tendsto_one_add_uhpToSlitDisc_re_div_two {x : ℝ} (hx : x ∈ Icc 0 1) :
    Tendsto (fun ζ : ℂ => (1 + (uhpToSlitDisc ζ).re) / 2)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) (𝓝 x) := by
  rcases hx.2.eq_or_lt with rfl | hx1
  · have hc : ContinuousAt (fun ζ : ℂ => (1 + (uhpToSlitDisc ζ).re) / 2) 1 :=
      ((continuousAt_const.add
        (Complex.continuous_re.continuousAt.comp continuousAt_uhpToSlitDisc_one)).div_const 2)
    have hval : (1 + (uhpToSlitDisc 1).re) / 2 = 1 := by simp [uhpToSlitDisc_one]
    simpa only [ofReal_one, hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hx_ne : (x : ℂ) - 1 ≠ 0 := fun h0 =>
      hx1.ne (Complex.ofReal_injective (sub_eq_zero.mp h0))
    have hnorm := tendsto_norm_cpow_half_sq_lt hx.1 hx1
    have hre := tendsto_re_cpow_half_div_sub_one_lt hx.1 hx1
    have hden_eq (ζ : ℂ) : ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1‖ ^ 2 =
        ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2 +
          2 * ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re + 1 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero]
      ring
    have hden : Tendsto (fun ζ : ℂ => ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1‖ ^ 2)
        (𝓝 (x : ℂ)) (𝓝 (x / (1 - x) + 2 * 0 + 1)) := by
      simp_rw [hden_eq]
      exact (hnorm.add (hre.const_mul 2)).add tendsto_const_nhds
    have hden_ne : x / (1 - x) + 2 * 0 + 1 ≠ 0 := by
      have : 0 ≤ x / (1 - x) := div_nonneg hx.1 (by linarith)
      linarith
    have hfull : Tendsto (fun ζ : ℂ =>
        (‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2 + ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re) /
          ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2) + 1‖ ^ 2) (𝓝 (x : ℂ))
        (𝓝 ((x / (1 - x) + 0) / (x / (1 - x) + 2 * 0 + 1))) :=
      Filter.Tendsto.div (hnorm.add hre) hden hden_ne
    have halg : (x / (1 - x) + 0) / (x / (1 - x) + 2 * 0 + 1) = x := by
      have h1x : 1 - x ≠ 0 := by linarith
      field_simp [h1x]; ring
    rw [halg] at hfull
    have hfull' : Tendsto (fun ζ : ℂ => (1 + (uhpToSlitDisc ζ).re) / 2) (𝓝 (x : ℂ)) (𝓝 x) := by
      refine hfull.congr' ?_
      filter_upwards [isOpen_ne.mem_nhds (sub_ne_zero.mp hx_ne)] with ζ hζ
      exact (one_add_uhpToSlitDisc_re_div_two_of_ne_one hζ).symm
    exact hfull'.mono_left nhdsWithin_le_nhds

/-- As `ζ` approaches `x ∈ [0, 1]`, `‖σ(ζ)‖ → 1`. -/
theorem tendsto_norm_uhpToSlitDisc {x : ℝ} (hx : x ∈ Icc 0 1) :
    Tendsto (fun ζ : ℂ => ‖uhpToSlitDisc ζ‖)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) (𝓝 1) := by
  rcases hx.2.eq_or_lt with rfl | hx1
  · have hc : ContinuousAt (fun ζ : ℂ => ‖uhpToSlitDisc ζ‖) 1 :=
      continuous_norm.continuousAt.comp continuousAt_uhpToSlitDisc_one
    simpa only [ofReal_one, uhpToSlitDisc_one, norm_one] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hx_ne : (x : ℂ) - 1 ≠ 0 := fun h0 =>
      hx1.ne (Complex.ofReal_injective (sub_eq_zero.mp h0))
    have hnorm := tendsto_norm_cpow_half_sq_lt hx.1 hx1
    have hre := tendsto_re_cpow_half_div_sub_one_lt hx.1 hx1
    have hnum : Tendsto (fun ζ : ℂ =>
        ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2 - 2 * ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re + 1)
        (𝓝 (x : ℂ)) (𝓝 (x / (1 - x) - 2 * 0 + 1)) :=
      (hnorm.sub (hre.const_mul 2)).add tendsto_const_nhds
    have hden : Tendsto (fun ζ : ℂ =>
        ‖(ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)‖ ^ 2 + 2 * ((ζ / (ζ - 1)) ^ ((1 : ℂ) / 2)).re + 1)
        (𝓝 (x : ℂ)) (𝓝 (x / (1 - x) + 2 * 0 + 1)) :=
      (hnorm.add (hre.const_mul 2)).add tendsto_const_nhds
    have hden_ne : x / (1 - x) + 2 * 0 + 1 ≠ 0 := by
      have : 0 ≤ x / (1 - x) := div_nonneg hx.1 (by linarith)
      linarith
    have hsq : Tendsto (fun ζ : ℂ => ‖uhpToSlitDisc ζ‖ ^ 2) (𝓝 (x : ℂ)) (𝓝 1) := by
      have hdiv := Filter.Tendsto.div hnum hden hden_ne
      have h1 : (x / (1 - x) - 2 * 0 + 1) / (x / (1 - x) + 2 * 0 + 1) = 1 := by
        have h1' : x / (1 - x) + 1 ≠ 0 := by simpa using hden_ne
        simpa using div_self h1'
      rw [h1] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [isOpen_ne.mem_nhds (sub_ne_zero.mp hx_ne)] with ζ hζ
      exact (uhpToSlitDisc_of_ne_one hζ ▸
        norm_sq_sub_one_div_add_one (cpow_half_add_one_ne_zero_all _)).symm
    have hsqrt : Tendsto (fun ζ : ℂ => Real.sqrt (‖uhpToSlitDisc ζ‖ ^ 2))
        (𝓝 (x : ℂ)) (𝓝 1) := by
      simpa only [Real.sqrt_one, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 1).comp hsq
    exact (hsqrt.congr fun ζ => Real.sqrt_sq (norm_nonneg _)).mono_left nhdsWithin_le_nhds

/-! ## Section 2: Symmetric Poisson Extension `U` on `closedBall 0 1` -/

/-- Conjugation-symmetric boundary data `v ↦ f(φ((1 + v.re) / 2))` on `closedBall 0 1`. -/
noncomputable def symmetricDiskBoundaryData (φ : ℂ → ℂ) (f : ℂ → ℝ) (v : ℂ) : ℝ :=
  f (φ (((1 + v.re) / 2 : ℝ) : ℂ))

theorem symmetricDiskBoundaryData_def (φ : ℂ → ℂ) (f : ℂ → ℝ) (v : ℂ) :
    symmetricDiskBoundaryData φ f v = f (φ (((1 + v.re) / 2 : ℝ) : ℂ)) := by rfl

@[simp]
theorem symmetricDiskBoundaryData_apply (φ : ℂ → ℂ) (f : ℂ → ℝ) (v : ℂ) :
    symmetricDiskBoundaryData φ f v = f (φ (((1 + v.re) / 2 : ℝ) : ℂ)) := by rfl

theorem symmetricDiskBoundaryData_conj (φ : ℂ → ℂ) (f : ℂ → ℝ) (v : ℂ) :
    symmetricDiskBoundaryData φ f (conj v) = symmetricDiskBoundaryData φ f v := by
  simp

/-- Poisson extension `U` of `symmetricDiskBoundaryData φ f` to `closedBall 0 1`. -/
noncomputable def symmetricDiskHarmonic (φ : ℂ → ℂ) (f : ℂ → ℝ) (v : ℂ) : ℝ :=
  @ite _ (‖v‖ < 1) (Classical.propDecidable _)
    (TauCeti.planarPoissonIntegral (symmetricDiskBoundaryData φ f) 0 1 v)
    (symmetricDiskBoundaryData φ f v)

theorem symmetricDiskHarmonic_def (φ : ℂ → ℂ) (f : ℂ → ℝ) (v : ℂ) :
    symmetricDiskHarmonic φ f v =
      @ite _ (‖v‖ < 1) (Classical.propDecidable _)
        (TauCeti.planarPoissonIntegral (symmetricDiskBoundaryData φ f) 0 1 v)
        (symmetricDiskBoundaryData φ f v) := by rfl

theorem symmetricDiskHarmonic_of_norm_lt_one (φ : ℂ → ℂ) (f : ℂ → ℝ) {v : ℂ} (hv : ‖v‖ < 1) :
    symmetricDiskHarmonic φ f v =
      TauCeti.planarPoissonIntegral (symmetricDiskBoundaryData φ f) 0 1 v :=
  ite_eq_left_iff.mpr fun h => absurd hv h

theorem symmetricDiskHarmonic_of_one_le_norm (φ : ℂ → ℂ) (f : ℂ → ℝ) {v : ℂ} (hv : 1 ≤ ‖v‖) :
    symmetricDiskHarmonic φ f v = symmetricDiskBoundaryData φ f v :=
  ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hv)

theorem continuousOn_symmetricDiskBoundaryData {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w)) :
    ContinuousOn (symmetricDiskBoundaryData φ f) (closedBall (0 : ℂ) 1) := by
  have hc_arg : Continuous (fun v : ℂ => (((1 + v.re) / 2 : ℝ) : ℂ)) := by fun_prop
  have hmaps_Icc : MapsTo (fun v : ℂ => (1 + v.re) / 2) (closedBall (0 : ℂ) 1) (Icc 0 1) := by
    intro v hv
    have hnorm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have habs : |v.re| ≤ 1 := (Complex.abs_re_le_norm v).trans hnorm
    have hbd := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩
  have hφ_cont : ContinuousOn (fun v : ℂ => φ (((1 + v.re) / 2 : ℝ) : ℂ))
      (closedBall (0 : ℂ) 1) :=
    hφ.continuousOn.comp hc_arg.continuousOn fun v _ => by simp
  exact hf.comp hφ_cont fun v hv => hφ.bijOn_topArc.mapsTo (hmaps_Icc hv)

private lemma circleAverage_zero_one_eq_unitCircleMeasure (g : ℂ → ℝ) :
    Real.circleAverage g 0 1 = ∫ z, g z ∂Complex.unitCircleMeasure := by
  rw [Real.circleAverage_def, Complex.integral_unitCircleMeasure_eq]
  simp_rw [Complex.unitCircleParam_eq_circleMap]

/-- Conjugation symmetry `U(conj v) = U(v)` for `symmetricDiskHarmonic`. -/
@[simp]
theorem symmetricDiskHarmonic_conj (φ : ℂ → ℂ) (f : ℂ → ℝ) (v : ℂ) :
    symmetricDiskHarmonic φ f (conj v) = symmetricDiskHarmonic φ f v := by
  by_cases hv : ‖v‖ < 1
  · have hvc : ‖conj v‖ < 1 := by simpa using hv
    rw [symmetricDiskHarmonic_of_norm_lt_one φ f hvc,
      symmetricDiskHarmonic_of_norm_lt_one φ f hv,
      TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
      circleAverage_zero_one_eq_unitCircleMeasure,
      circleAverage_zero_one_eq_unitCircleMeasure,
      ← Complex.integral_comp_star_unitCircleMeasure
        (poissonKernel 0 (conj v) • symmetricDiskBoundaryData φ f)]
    refine congrArg (fun g : ℂ → ℝ => ∫ z, g z ∂Complex.unitCircleMeasure) (funext fun z => ?_)
    have hK : poissonKernel 0 (conj v) (star z) = poissonKernel 0 v z := by
      rw [poissonKernel_def, poissonKernel_def]
      simp only [sub_zero, Complex.star_def, ← map_sub, Complex.norm_conj]
    change poissonKernel 0 (conj v) (star z) * symmetricDiskBoundaryData φ f (star z) =
      poissonKernel 0 v z * symmetricDiskBoundaryData φ f z
    rw [hK, Complex.star_def, symmetricDiskBoundaryData_conj]
  · have h1 : 1 ≤ ‖v‖ := not_lt.mp hv
    have h1c : 1 ≤ ‖conj v‖ := by simpa using h1
    rw [symmetricDiskHarmonic_of_one_le_norm φ f h1c,
      symmetricDiskHarmonic_of_one_le_norm φ f h1, symmetricDiskBoundaryData_conj]

/-- `symmetricDiskHarmonic φ f` is harmonic on the open unit disc `ball 0 1`. -/
theorem harmonicOnNhd_symmetricDiskHarmonic {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w)) :
    HarmonicOnNhd (symmetricDiskHarmonic φ f) (ball (0 : ℂ) 1) := by
  have hg_sp : ContinuousOn (symmetricDiskBoundaryData φ f) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact (continuousOn_symmetricDiskBoundaryData hφ hf).mono sphere_subset_closedBall
  have hP : HarmonicOnNhd (TauCeti.planarPoissonIntegral (symmetricDiskBoundaryData φ f) 0 1)
      (sphere (0 : ℂ) 1)ᶜ := by
    simpa only [abs_one] using
      TauCeti.harmonicOnNhd_planarPoissonIntegral hg_sp.circleIntegrable'
  intro v hv
  have hnot : v ∉ sphere (0 : ℂ) 1 := fun hsp =>
    (mem_ball_zero_iff.mp hv).ne (mem_sphere_zero_iff_norm.mp hsp)
  have hev : symmetricDiskHarmonic φ f =ᶠ[𝓝 v]
      TauCeti.planarPoissonIntegral (symmetricDiskBoundaryData φ f) 0 1 := by
    filter_upwards [isOpen_ball.mem_nhds hv] with u hu
    exact symmetricDiskHarmonic_of_norm_lt_one φ f (mem_ball_zero_iff.mp hu)
  exact (harmonicAt_congr_nhds hev).mpr (hP v hnot)

/-- `symmetricDiskHarmonic φ f` is continuous on the closed unit disc `closedBall 0 1`. -/
theorem continuousOn_symmetricDiskHarmonic {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w)) :
    ContinuousOn (symmetricDiskHarmonic φ f) (closedBall (0 : ℂ) 1) := by
  have hg_cl := continuousOn_symmetricDiskBoundaryData hφ hf
  have hg_sp : ContinuousOn (symmetricDiskBoundaryData φ f) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]; exact hg_cl.mono sphere_subset_closedBall
  have hharm := harmonicOnNhd_symmetricDiskHarmonic hφ hf
  rw [← ball_union_sphere]
  intro v hv
  rcases hv with hv | hv
  · exact ((hharm v hv).1.continuousAt).continuousWithinAt
  · have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hv_val : symmetricDiskHarmonic φ f v = symmetricDiskBoundaryData φ f v :=
      symmetricDiskHarmonic_of_one_le_norm φ f hv1.ge
    refine continuousWithinAt_union.mpr ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, hv_val]
      have hv' : v ∈ sphere (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_sp hv'
      rw [abs_one] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (symmetricDiskHarmonic_of_norm_lt_one φ f (mem_ball_zero_iff.mp hu)).symm
    · exact (hg_cl.mono sphere_subset_closedBall v hv).congr
        (fun u hu => symmetricDiskHarmonic_of_one_le_norm φ f
          (mem_sphere_zero_iff_norm.mp hu).ge) hv_val

/-- Center value of `symmetricDiskHarmonic φ f` equals the arcsine integral over `(0, 1)`. -/
theorem symmetricDiskHarmonic_zero {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w)) :
    symmetricDiskHarmonic φ f 0 =
      Real.pi⁻¹ * ∫ x in (0 : ℝ)..1, f (φ (x : ℂ)) / Real.sqrt (x * (1 - x)) := by
  rw [symmetricDiskHarmonic_of_norm_lt_one φ f (by simp),
    TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
  let h : ℝ → ℝ := fun x => f (φ (x : ℂ))
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    hf.comp (hφ.continuousOn.comp continuous_ofReal.continuousOn fun x _ => by simp)
      hφ.bijOn_topArc.mapsTo
  have hcos_Icc (θ : ℝ) : Real.cos (θ / 2) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [Real.cos_sq_le_one (θ / 2), abs_cos_le_one (θ / 2)]⟩
  have hint_eq : ∀ θ : ℝ,
      (poissonKernel 0 0 • symmetricDiskBoundaryData φ f) (circleMap 0 1 θ) =
        h (Real.cos (θ / 2) ^ 2) := by
    intro θ
    rw [← Complex.unitCircleParam_eq_circleMap]
    have hn : ‖Complex.unitCircleParam θ‖ = 1 := Complex.norm_unitCircleParam θ
    have hK : poissonKernel 0 0 (Complex.unitCircleParam θ) = 1 := by
      simp [poissonKernel_def, hn]
    have hre : (1 + (Complex.unitCircleParam θ).re) / 2 = Real.cos (θ / 2) ^ 2 := by
      rw [Complex.unitCircleParam_def, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I_re]
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith
    change poissonKernel 0 0 (Complex.unitCircleParam θ) *
      f (φ (((1 + (Complex.unitCircleParam θ).re) / 2 : ℝ) : ℂ)) = h (Real.cos (θ / 2) ^ 2)
    rw [hK, one_mul, hre]
  have hint_fn : (fun θ : ℝ =>
      (poissonKernel 0 0 • symmetricDiskBoundaryData φ f) (circleMap 0 1 θ)) =
      fun θ : ℝ => h (Real.cos (θ / 2) ^ 2) := funext hint_eq
  rw [hint_fn]
  have hθ_cont : Continuous (fun θ : ℝ => h (Real.cos (θ / 2) ^ 2)) :=
    hh_cont.comp_continuous (by fun_prop) hcos_Icc
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hθ_cont.intervalIntegrable 0 Real.pi)
    (hθ_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  rw [hsplit]
  have hsym : (∫ θ in Real.pi..(2 * Real.pi), h (Real.cos (θ / 2) ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, h (Real.cos (θ / 2) ^ 2) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ => h (Real.cos (θ / 2) ^ 2)) (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    have heven : ∀ u : ℝ, h (Real.cos ((2 * Real.pi - u) / 2) ^ 2) =
        h (Real.cos (u / 2) ^ 2) := fun u => by
      congr 1
      have : (2 * Real.pi - u) / 2 = Real.pi - u / 2 := by ring
      rw [this, Real.cos_pi_sub, neg_sq]
    simp_rw [heven] at hsub
    exact hsub.symm
  rw [hsym, ← two_mul, ← mul_assoc, mul_inv_rev, mul_assoc (Real.pi⁻¹) (2⁻¹) 2,
    inv_mul_cancel₀ two_ne_zero, mul_one]
  congr 1
  let u : ℝ → ℝ := fun θ => Real.cos (θ / 2) ^ 2
  let u' : ℝ → ℝ := fun θ => -(Real.cos (θ / 2) * Real.sin (θ / 2))
  let g : ℝ → ℝ := fun x => h x / Real.sqrt (x * (1 - x))
  have hu_deriv : ∀ θ : ℝ, HasDerivAt u (u' θ) θ := fun θ => by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
      h1.cos
    have h3 := h2.pow 2
    refine h3.congr_deriv ?_
    dsimp [u']
    ring
  have hu'_cont : Continuous u' := by fun_prop
  have hu_img_Icc (θ : ℝ) : u θ ∈ Icc (0 : ℝ) 1 := hcos_Icc θ
  have hu_sqrt {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
      Real.sqrt (u θ * (1 - u θ)) = Real.cos (θ / 2) * Real.sin (θ / 2) := by
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hprod : u θ * (1 - u θ) = (Real.cos (θ / 2) * Real.sin (θ / 2)) ^ 2 := by
      dsimp [u]
      have hsc : 1 - Real.cos (θ / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      rw [hsc]; ring
    rw [hprod, Real.sqrt_sq (mul_pos hcos_pos hsin_pos).le]
  have hcomp_id {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
      (g ∘ u) θ * u' θ = -h (u θ) := by
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hp_ne : Real.cos (θ / 2) * Real.sin (θ / 2) ≠ 0 := (mul_pos hcos_pos hsin_pos).ne'
    dsimp [g, u', Function.comp_apply]
    rw [hu_sqrt hθ]
    field_simp [hp_ne]
  have hg_cont_Ioo : ContinuousOn g (Ioo (0 : ℝ) 1) := by
    refine (hh_cont.mono Ioo_subset_Icc_self).div
      (Real.continuous_sqrt.comp_continuousOn (by fun_prop)) fun x hx => ?_
    have hpos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hg_int : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
    have hb := (Complex.betaIntegral_convergent (u := (1 / 2 : ℂ)) (v := (1 / 2 : ℂ))
      (by norm_num) (by norm_num)).norm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb
    refine (hb.const_mul M).mono' (hg_cont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hnorm_beta : ‖(x : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ =
        (Real.sqrt (x * (1 - x)))⁻¹ := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_cpow_eq_rpow_re_of_pos hx1, Real.sqrt_mul hx0.le,
        mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le,
        ← Real.rpow_neg hx1.le]
      norm_num
    rw [div_eq_mul_inv, ← hnorm_beta]
    exact mul_le_mul_of_nonneg_right (hM x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  have hsub_eps {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < Real.pi / 2) :
      (∫ θ in ε..(Real.pi - ε), h (u θ)) = ∫ x in u (Real.pi - ε)..u ε, g x := by
    have hle : ε ≤ Real.pi - ε := by linarith
    have hu_sub : u '' uIcc ε (Real.pi - ε) ⊆ Ioo (0 : ℝ) 1 := by
      rintro y ⟨θ, hθ, rfl⟩
      rw [uIcc_of_le hle] at hθ
      have hθ0 : 0 < θ := hε0.trans_le hθ.1
      have hθπ : θ < Real.pi := hθ.2.trans_lt (by linarith)
      have hsin_pos : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      refine ⟨sq_pos_of_pos hcos_pos, ?_⟩
      have hsc : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      linarith [sq_pos_of_pos hsin_pos]
    have hcov := intervalIntegral.integral_comp_mul_deriv' (a := ε) (b := Real.pi - ε)
      (fun θ _ => hu_deriv θ) hu'_cont.continuousOn (hg_cont_Ioo.mono hu_sub)
    have hcongr : (∫ θ in ε..(Real.pi - ε), (g ∘ u) θ * u' θ) =
        ∫ θ in ε..(Real.pi - ε), -h (u θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le hle] at hθ
      exact hcomp_id ⟨hε0.trans_le hθ.1, hθ.2.trans_lt (by linarith)⟩
    rw [hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_symm (u (Real.pi - ε)) (u ε)] at hcov
    linarith
  have hlim_lhs : Tendsto (fun ε : ℝ => ∫ θ in ε..(Real.pi - ε), h (u θ))
      (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, h (u θ))) := by
    have hprim : Continuous (fun y : ℝ => ∫ θ in (0 : ℝ)..y, h (u θ)) :=
      intervalIntegral.continuous_primitive (fun a b => hθ_cont.intervalIntegrable a b) 0
    have hdiff : Continuous (fun ε : ℝ =>
        (∫ θ in (0 : ℝ)..(Real.pi - ε), h (u θ)) - ∫ θ in (0 : ℝ)..ε, h (u θ)) :=
      (hprim.comp (continuous_const.sub continuous_id)).sub hprim
    have ht := (hdiff.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h0val : (∫ θ in (0 : ℝ)..(Real.pi - 0), h (u θ)) - ∫ θ in (0 : ℝ)..(0 : ℝ), h (u θ) =
        ∫ θ in (0 : ℝ)..Real.pi, h (u θ) := by simp
    rw [h0val] at ht
    refine ht.congr fun ε => ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hθ_cont.intervalIntegrable 0 ε) (hθ_cont.intervalIntegrable ε (Real.pi - ε))
    linarith
  have hlim_rhs : Tendsto (fun ε : ℝ => ∫ x in u (Real.pi - ε)..u ε, g x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
    have hprim : ContinuousOn (fun y : ℝ => ∫ x in (0 : ℝ)..y, g x) (Icc 0 1) := by
      simpa only [uIcc_of_le (zero_le_one (α := ℝ))] using
        intervalIntegral.continuousOn_primitive_interval' hg_int
          (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    have hu_cont : Continuous u := by fun_prop
    have hu_left : Tendsto (fun ε : ℝ => u (Real.pi - ε)) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun ε => hu_img_Icc _)
      have ht0 : Tendsto (fun ε : ℝ => u (Real.pi - ε)) (𝓝 (0 : ℝ)) (𝓝 (u (Real.pi - 0))) :=
        (hu_cont.comp (continuous_const.sub continuous_id)).continuousAt.tendsto
      rw [show u (Real.pi - 0) = 0 by simp [u]] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have hu_right : Tendsto u (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun ε => hu_img_Icc _)
      have ht1 : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (u 0)) := hu_cont.continuousAt.tendsto
      rw [show u 0 = 1 by simp [u]] at ht1
      exact ht1.mono_left nhdsWithin_le_nhds
    have ht1 : Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..u ε, g x) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..1, g x)) :=
      (hprim 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hu_right
    have ht2 : Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..u (Real.pi - ε), g x) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..0, g x)) :=
      (hprim 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hu_left
    rw [intervalIntegral.integral_same] at ht2
    have hsub_lim := ht1.sub ht2
    rw [sub_zero] at hsub_lim
    refine hsub_lim.congr fun ε => ?_
    have h0_in : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
    have h_lo_in : u (Real.pi - ε) ∈ uIcc (0 : ℝ) 1 :=
      uIcc_of_le (zero_le_one (α := ℝ)) ▸ hu_img_Icc _
    have h_hi_in : u ε ∈ uIcc (0 : ℝ) 1 :=
      uIcc_of_le (zero_le_one (α := ℝ)) ▸ hu_img_Icc _
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (uIcc_subset_uIcc h0_in h_lo_in))
      (hg_int.mono_set (uIcc_subset_uIcc h_lo_in h_hi_in))
    linarith
  have hev_eq : (fun ε : ℝ => ∫ x in u (Real.pi - ε)..u ε, g x) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ∫ θ in ε..(Real.pi - ε), h (u θ)) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    exact (hsub_eps hε.1 hε.2).symm
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq)

/-- Uniform bound on `symmetricDiskHarmonic φ f` over `closedBall 0 1`. -/
theorem norm_symmetricDiskHarmonic_le {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ} {M : ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w))
    (hM : ∀ z ∈ topArc w, |f z| ≤ M) {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1) :
    |symmetricDiskHarmonic φ f v| ≤ M := by
  have hg_bd : ∀ z ∈ closedBall (0 : ℂ) 1, |symmetricDiskBoundaryData φ f z| ≤ M := by
    intro z hz
    have hnorm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hnorm)
    exact hM _ (hφ.bijOn_topArc.mapsTo ⟨by linarith, by linarith⟩)
  by_cases hlt : ‖v‖ < 1
  · rw [symmetricDiskHarmonic_of_norm_lt_one φ f hlt]
    have hg_sp : ContinuousOn (symmetricDiskBoundaryData φ f) (sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact (continuousOn_symmetricDiskBoundaryData hφ hf).mono sphere_subset_closedBall
    have hg_ci : CircleIntegrable (symmetricDiskBoundaryData φ f) 0 1 := hg_sp.circleIntegrable'
    have hball : v ∈ ball (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one, mem_ball_zero_iff]
    have hupper := TauCeti.planarPoissonIntegral_mono hg_ci
      (continuousOn_const.circleIntegrable') hball fun z hz => by
        rw [abs_one] at hz
        exact (le_abs_self _).trans (hg_bd z (sphere_subset_closedBall hz))
    have hlower := TauCeti.planarPoissonIntegral_mono
      (continuousOn_const.circleIntegrable') hg_ci hball fun z hz => by
        rw [abs_one] at hz
        exact neg_le.mp ((neg_le_abs _).trans (hg_bd z (sphere_subset_closedBall hz)))
    rw [TauCeti.planarPoissonIntegral_const hball] at hupper hlower
    exact abs_le.mpr ⟨hlower, hupper⟩
  · rw [symmetricDiskHarmonic_of_one_le_norm φ f (not_lt.mp hlt)]
    exact hg_bd v hv

end Papers.arxiv_2312_17705
