module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Goldwurm, Marco Vignati,
   "Large deviation properties for pattern statistics in primitive rational models",
   arXiv:2306.07877, https://arxiv.org/abs/2306.07877, DOI:
   https://doi.org/10.1016/j.tcs.2024.115055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07877.LargeDeviation
public import Papers.arxiv_2306_07877.QuasiPowerAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Large Deviations for Primitive Rational Models

This module formalizes Section 5 (`\label{sec:ladeprimo}`, Lemma 1 / `\label{tauconx}` and
Theorem 2 / `\label{teo:ladevYdin}`) of Massimiliano Goldwurm and Marco Vignati,
*Large deviation properties for pattern statistics in primitive rational models*
(`arXiv:2306.07877`):

1. **Asymptotic slope bounds `U` and `V`**:
   `logPerronSlopeInf = lim_{t → -∞} β(t)` (`sInf (Set.range R.logPerronSlope)`) and
   `logPerronSlopeSup = lim_{t → +∞} β(t)` (`sSup (Set.range R.logPerronSlope)`), satisfying
   `0 ≤ U < β(0) < V ≤ 1`.
2. **Tilting equation (`\label{tauconx}`, Lemma 1)**:
   for every `x ∈ (U, V)`, there exists a unique `τ_x ∈ ℝ` (`tiltParam x`) such that
   `β(τ_x) = x`, with `τ_x < 0` for `x < β(0)`, `τ_{β(0)} = 0`, and `τ_x > 0` for `x > β(0)`.
3. **Rate function and Theorem 2 (`\label{teo:ladevYdin}`, `primitive_hasLargeDeviationProperty`)**:
   defining `I(x) = -log (y(τ_x) / (λ * exp (x * τ_x)))`, we establish `I(β(0)) = 0`,
   `I(x) > 0` for `x ∈ (U, V)` with `x ≠ β(0)`, and the full large deviation property on
   `(U, V)` for `Y_n = |w|_a` via the Markov upper bound and Esscher tilting + Gaussian CLT
   lower bound.

## Main declarations

* `RationalLinearRep.logPerronSlopeInf`, `RationalLinearRep.logPerronSlopeSup`,
  `RationalLinearRep.zero_le_logPerronSlopeInf`, `RationalLinearRep.logPerronSlopeInf_lt_beta`,
  `RationalLinearRep.beta_lt_logPerronSlopeSup`, `RationalLinearRep.logPerronSlopeSup_le_one`,
  `RationalLinearRep.tendsto_logPerronSlope_atBot`,
  `RationalLinearRep.tendsto_logPerronSlope_atTop`
* `RationalLinearRep.existsUnique_tiltParam`, `RationalLinearRep.tiltParam`,
  `RationalLinearRep.logPerronSlope_tiltParam`,
  `RationalLinearRep.tiltParam_eq_of_logPerronSlope_eq`,
  `RationalLinearRep.tiltParam_beta`, `RationalLinearRep.tiltParam_neg_of_lt`,
  `RationalLinearRep.tiltParam_pos_of_gt`, `RationalLinearRep.strictMonoOn_tiltParam`
* `RationalLinearRep.primitiveRate`, `RationalLinearRep.primitiveRate_def`,
  `RationalLinearRep.primitiveRate_beta`, `RationalLinearRep.primitiveRate_pos_of_ne`,
  `RationalLinearRep.primitive_hasLargeDeviationProperty`

## Source correspondence

Corresponds to Section 5 (lines 471–666) of `main.tex`:
* Limits `\label{limiti}` and bounds `0 ≤ U < β(0) < V ≤ 1` (lines 518–525):
  `logPerronSlopeInf`, `logPerronSlopeSup`, `tendsto_logPerronSlope_atBot`,
  `tendsto_logPerronSlope_atTop`, `zero_le_logPerronSlopeInf`, `logPerronSlopeInf_lt_beta`,
  `beta_lt_logPerronSlopeSup`, `logPerronSlopeSup_le_one`.
* Lemma 1 (`\label{tauconx}`, lines 527–535): `existsUnique_tiltParam`,
  `tiltParam`, `logPerronSlope_tiltParam`, `tiltParam_neg_of_lt`, `tiltParam_beta`,
  `tiltParam_pos_of_gt`.
* Theorem 2 (`\label{teo:ladevYdin}`, lines 554–666, equations `\label{rightail}`): `primitiveRate`,
  `primitiveRate_pos_of_ne`, `primitive_hasLargeDeviationProperty`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators

namespace Papers.arxiv_2306_07877.RationalLinearRep

variable {m : ℕ} (R : RationalLinearRep m)

/-! ### 1. Asymptotic Slope Limits `U` and `V` -/

section SlopeLimits

/-- The lower asymptotic slope limit `U = lim_{t → -∞} β(t) = inf_{t ∈ ℝ} β(t)`. -/
noncomputable def logPerronSlopeInf : ℝ :=
  sInf (Set.range R.logPerronSlope)

/-- The upper asymptotic slope limit `V = lim_{t → +∞} β(t) = sup_{t ∈ ℝ} β(t)`. -/
noncomputable def logPerronSlopeSup : ℝ :=
  sSup (Set.range R.logPerronSlope)

theorem logPerronSlopeInf_def : R.logPerronSlopeInf = sInf (Set.range R.logPerronSlope) := rfl

theorem logPerronSlopeSup_def : R.logPerronSlopeSup = sSup (Set.range R.logPerronSlope) := rfl

theorem bddBelow_range_logPerronSlope (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    BddBelow (Set.range R.logPerronSlope) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact (R.logPerronSlope_mem_Ioo hR hprim t).1.le⟩

theorem bddAbove_range_logPerronSlope (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    BddAbove (Set.range R.logPerronSlope) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact (R.logPerronSlope_mem_Ioo hR hprim t).2.le⟩

/-- `0 ≤ U` (Section 5, line 524). -/
theorem zero_le_logPerronSlopeInf (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    0 ≤ R.logPerronSlopeInf :=
  le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨t, rfl⟩; exact (R.logPerronSlope_mem_Ioo hR hprim t).1.le)

/-- `V ≤ 1` (Section 5, line 524). -/
theorem logPerronSlopeSup_le_one (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.logPerronSlopeSup ≤ 1 :=
  csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨t, rfl⟩; exact (R.logPerronSlope_mem_Ioo hR hprim t).2.le)

theorem logPerronSlopeInf_lt_logPerronSlope (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    R.logPerronSlopeInf < R.logPerronSlope t :=
  lt_of_le_of_lt
    (csInf_le (R.bddBelow_range_logPerronSlope hR hprim) (Set.mem_range_self (t - 1)))
    (R.strictMono_logPerronSlope hR hprim (by linarith))

theorem logPerronSlope_lt_logPerronSlopeSup (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    R.logPerronSlope t < R.logPerronSlopeSup :=
  lt_of_lt_of_le
    (R.strictMono_logPerronSlope hR hprim (by linarith))
    (le_csSup (R.bddAbove_range_logPerronSlope hR hprim) (Set.mem_range_self (t + 1)))

/-- `U < β(0)` (Section 5, line 524). -/
theorem logPerronSlopeInf_lt_beta (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.logPerronSlopeInf < R.logPerronSlope 0 :=
  R.logPerronSlopeInf_lt_logPerronSlope hR hprim 0

/-- `β(0) < V` (Section 5, line 524). -/
theorem beta_lt_logPerronSlopeSup (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.logPerronSlope 0 < R.logPerronSlopeSup :=
  R.logPerronSlope_lt_logPerronSlopeSup hR hprim 0

/-- `U = lim_{t → -∞} β(t)`. -/
theorem tendsto_logPerronSlope_atBot (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    Tendsto R.logPerronSlope atBot (𝓝 R.logPerronSlopeInf) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards with t
    exact ha.trans_le (csInf_le (R.bddBelow_range_logPerronSlope hR hprim) (Set.mem_range_self t))
  · have hex : ∃ y ∈ Set.range R.logPerronSlope, y < b :=
      exists_lt_of_csInf_lt (Set.range_nonempty _) hb
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hex
    filter_upwards [eventually_le_atBot t₀] with t ht
    exact (R.strictMono_logPerronSlope hR hprim |>.monotone ht).trans_lt ht₀

/-- `V = lim_{t → +∞} β(t)`. -/
theorem tendsto_logPerronSlope_atTop (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    Tendsto R.logPerronSlope atTop (𝓝 R.logPerronSlopeSup) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hex : ∃ y ∈ Set.range R.logPerronSlope, a < y :=
      exists_lt_of_lt_csSup (Set.range_nonempty _) ha
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hex
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact ht₀.trans_le (R.strictMono_logPerronSlope hR hprim |>.monotone ht)
  · filter_upwards with t
    exact (le_csSup (R.bddAbove_range_logPerronSlope hR hprim) (Set.mem_range_self t)).trans_lt hb

end SlopeLimits

/-! ### 2. Lemma 1: Unique Tilting Parameter `τ_x` -/

section TiltParam

/-- **Lemma 1 (`\label{tauconx}`, existence and uniqueness)**:
for every `x ∈ (U, V)`, there exists a unique `τ_x ∈ ℝ` such that `β(τ_x) = x`. -/
theorem existsUnique_tiltParam (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    ∃! τ : ℝ, R.logPerronSlope τ = x := by
  have hmono := R.strictMono_logPerronSlope hR hprim
  obtain ⟨t₁, ht₁⟩ :=
    ((R.tendsto_logPerronSlope_atBot hR hprim).eventually (gt_mem_nhds hx.1)).exists
  obtain ⟨t₂, ht₂⟩ :=
    ((R.tendsto_logPerronSlope_atTop hR hprim).eventually (lt_mem_nhds hx.2)).exists
  have ht₁₂ : t₁ ≤ t₂ := by
    by_contra hlt
    push Not at hlt
    linarith [hmono hlt]
  have hcont : ContinuousOn R.logPerronSlope (Set.Icc t₁ t₂) := fun t _ ↦
    (R.analyticAt_logPerronSlope hR hprim t).continuousAt.continuousWithinAt
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc ht₁₂ hcont ⟨ht₁.le, ht₂.le⟩
  exact ⟨τ, hτ, fun τ' hτ' ↦ hmono.injective (hτ'.trans hτ.symm)⟩

/-- The unique tilting parameter `τ_x ∈ ℝ` solving `β(τ_x) = x` for `x ∈ (U, V)`. -/
noncomputable def tiltParam (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ τ : ℝ, R.logPerronSlope τ = x then Classical.choose h else 0

/-- Equation `\label{equaztau}`: `β(τ_x) = x` for every `x ∈ (U, V)`. -/
theorem logPerronSlope_tiltParam (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) :
    R.logPerronSlope (R.tiltParam x) = x := by
  classical
  have hex : ∃ τ : ℝ, R.logPerronSlope τ = x :=
    ExistsUnique.exists (R.existsUnique_tiltParam hR hprim hx)
  simp only [tiltParam, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem tiltParam_eq_of_logPerronSlope_eq (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) {t x : ℝ} (h : R.logPerronSlope t = x) :
    R.tiltParam x = t := by
  classical
  have hex : ∃ τ : ℝ, R.logPerronSlope τ = x := ⟨t, h⟩
  simp only [tiltParam, hex, ↓reduceDIte]
  exact (R.strictMono_logPerronSlope hR hprim).injective ((Classical.choose_spec hex).trans h.symm)

/-- **Lemma 1 (`\label{tauconx}`, center value)**: `τ_{β(0)} = 0`. -/
theorem tiltParam_beta (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.tiltParam (R.logPerronSlope 0) = 0 :=
  R.tiltParam_eq_of_logPerronSlope_eq hR hprim rfl

/-- **Lemma 1 (`\label{tauconx}`, negative regime)**: `τ_x < 0` whenever `x ∈ (U, β(0))`. -/
theorem tiltParam_neg_of_lt (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup)
    (hxb : x < R.logPerronSlope 0) :
    R.tiltParam x < 0 := by
  by_contra hge
  push Not at hge
  have hle := (R.strictMono_logPerronSlope hR hprim).monotone hge
  rw [R.logPerronSlope_tiltParam hR hprim hx] at hle
  linarith

/-- **Lemma 1 (`\label{tauconx}`, positive regime)**: `0 < τ_x` whenever `x ∈ (β(0), V)`. -/
theorem tiltParam_pos_of_gt (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup)
    (hxb : R.logPerronSlope 0 < x) :
    0 < R.tiltParam x := by
  by_contra hle
  push Not at hle
  have hge := (R.strictMono_logPerronSlope hR hprim).monotone hle
  rw [R.logPerronSlope_tiltParam hR hprim hx] at hge
  linarith

theorem strictMonoOn_tiltParam (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    StrictMonoOn R.tiltParam (Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) := by
  intro x hx y hy hxy
  by_contra hge
  push Not at hge
  have hle := (R.strictMono_logPerronSlope hR hprim).monotone hge
  rw [R.logPerronSlope_tiltParam hR hprim hx, R.logPerronSlope_tiltParam hR hprim hy] at hle
  linarith

end TiltParam

/-! ### 3. Rate Function and Theorem 2 -/

section PrimitiveRateAndLDP

/-- The large deviation rate function `I(x) = -log (y(τ_x) / (λ * exp (x * τ_x)))`
(Theorem 2 / `\label{teo:ladevYdin}`). -/
noncomputable def primitiveRate (x : ℝ) : ℝ :=
  -Real.log (R.perronEig (R.tiltParam x) /
    (R.perronEig 0 * Real.exp (x * R.tiltParam x)))

theorem primitiveRate_def (x : ℝ) :
    R.primitiveRate x =
      -Real.log (R.perronEig (R.tiltParam x) /
        (R.perronEig 0 * Real.exp (x * R.tiltParam x))) := rfl

private noncomputable def cumulantSubLinear (x t : ℝ) : ℝ :=
  Real.log (R.perronEig t / (R.perronEig 0 * Real.exp (x * t)))

private lemma cumulantSubLinear_eq (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (x t : ℝ) :
    R.cumulantSubLinear x t =
      Real.log (R.perronEig t) - Real.log (R.perronEig 0) - x * t := by
  have hy_pos : 0 < R.perronEig t := R.perronEig_pos hR hprim t
  have hlam_pos : 0 < R.perronEig 0 := R.perronEig_pos hR hprim 0
  rw [cumulantSubLinear, Real.log_div hy_pos.ne' (mul_pos hlam_pos (Real.exp_pos (x * t))).ne',
    Real.log_mul hlam_pos.ne' (Real.exp_pos (x * t)).ne', Real.log_exp]
  ring

private lemma cumulantSubLinear_zero (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (x : ℝ) : R.cumulantSubLinear x 0 = 0 := by
  simp [cumulantSubLinear_eq R hR hprim]

private lemma hasDerivAt_cumulantSubLinear (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (x t : ℝ) :
    HasDerivAt (R.cumulantSubLinear x) (R.logPerronSlope t - x) t := by
  have hy_pos : 0 < R.perronEig t := R.perronEig_pos hR hprim t
  have hy_diff : DifferentiableAt ℝ R.perronEig t :=
    (R.analyticAt_perronEig hR hprim t).differentiableAt
  have hlog : HasDerivAt (fun s ↦ Real.log (R.perronEig s)) (R.logPerronSlope t) t := by
    rw [logPerronSlope_def]
    exact (hy_diff.hasDerivAt).log hy_pos.ne'
  have hlin : HasDerivAt (fun s ↦ x * s) x t := by
    simpa using (hasDerivAt_id t).const_mul x
  have heq : R.cumulantSubLinear x =
      fun s ↦ Real.log (R.perronEig s) - Real.log (R.perronEig 0) - x * s :=
    funext (cumulantSubLinear_eq R hR hprim x)
  rw [heq]
  exact (hlog.sub_const _).sub hlin

private lemma cumulantSubLinear_tiltParam_lt (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) {x : ℝ}
    (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup) {t : ℝ}
    (ht : t ≠ R.tiltParam x) :
    R.cumulantSubLinear x (R.tiltParam x) < R.cumulantSubLinear x t := by
  have hdiff : Differentiable ℝ (R.cumulantSubLinear x) := fun s ↦
    (R.hasDerivAt_cumulantSubLinear hR hprim x s).differentiableAt
  have hderiv_eq : ∀ s, deriv (R.cumulantSubLinear x) s = R.logPerronSlope s - x := fun s ↦
    (R.hasDerivAt_cumulantSubLinear hR hprim x s).deriv
  have hmono := R.strictMono_logPerronSlope hR hprim
  have hβτ := R.logPerronSlope_tiltParam hR hprim hx
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (R.cumulantSubLinear x) hlt
      hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [hderiv_eq c] at hslope
    have hneg : R.logPerronSlope c - x < 0 := by linarith [hmono hc.2]
    have hpos : 0 < R.tiltParam x - t := sub_pos.mpr hlt
    have hnum : R.cumulantSubLinear x (R.tiltParam x) - R.cumulantSubLinear x t < 0 := by
      have hmul := mul_neg_of_neg_of_pos hneg hpos
      rw [hslope, div_mul_cancel₀ _ hpos.ne'] at hmul
      exact hmul
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (R.cumulantSubLinear x) hgt
      hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [hderiv_eq c] at hslope
    have hpos_d : 0 < R.logPerronSlope c - x := by linarith [hmono hc.1]
    have hpos : 0 < t - R.tiltParam x := sub_pos.mpr hgt
    have hnum : 0 < R.cumulantSubLinear x t - R.cumulantSubLinear x (R.tiltParam x) := by
      have hmul := mul_pos hpos_d hpos
      rw [hslope, div_mul_cancel₀ _ hpos.ne'] at hmul
      exact hmul
    linarith

/-- `I(β(0)) = 0` (Section 5, lines 588–589). -/
theorem primitiveRate_beta (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    R.primitiveRate (R.logPerronSlope 0) = 0 := by
  rw [primitiveRate_def, R.tiltParam_beta hR hprim]
  change -R.cumulantSubLinear (R.logPerronSlope 0) 0 = 0
  rw [cumulantSubLinear_zero R hR hprim]
  ring

/-- `I(x) > 0` for every `x ∈ (U, V)` with `x ≠ β(0)` (Definition 1 & Theorem 2). -/
theorem primitiveRate_pos_of_ne (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {x : ℝ} (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup)
    (hxb : x ≠ R.logPerronSlope 0) :
    0 < R.primitiveRate x := by
  have hτ_ne : R.tiltParam x ≠ 0 := by
    intro h0
    apply hxb
    calc x = R.logPerronSlope (R.tiltParam x) := (R.logPerronSlope_tiltParam hR hprim hx).symm
      _ = R.logPerronSlope 0 := by rw [h0]
  have hlt := R.cumulantSubLinear_tiltParam_lt hR hprim hx (Ne.symm hτ_ne)
  rw [cumulantSubLinear_zero R hR hprim] at hlt
  change 0 < -R.cumulantSubLinear x (R.tiltParam x)
  linarith

private lemma symbolMeasure_map_real_Ici (n : ℕ) (y : ℝ) :
    ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Ici y) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ y ≤ (k : ℝ)), R.symbolProb n k := by
  classical
  rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  exact R.symbolMeasure_real_set n (Nat.cast ⁻¹' Set.Ici y)

private lemma symbolMeasure_map_real_Iic (n : ℕ) (y : ℝ) :
    ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Iic y) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ y), R.symbolProb n k :=
  R.symbolMeasure_map_natCast_real_Iic n y

private lemma exists_cdf_gaussianReal_gt_zero :
    ∃ M : ℝ, 0 < M ∧ ProbabilityTheory.cdf (gaussianReal 0 1) 0 <
      ProbabilityTheory.cdf (gaussianReal 0 1) M :=
  ⟨1, zero_lt_one, TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one⟩

private lemma exists_cdf_gaussianReal_lt_zero :
    ∃ M : ℝ, M < 0 ∧ ProbabilityTheory.cdf (gaussianReal 0 1) M <
      ProbabilityTheory.cdf (gaussianReal 0 1) 0 :=
  ⟨-1, by norm_num, TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)⟩

private lemma exists_mgf_real_eventually_ge_half (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (R.perronEig t / R.perronEig 0) ^ n ≤ (R.mgf n (t : ℂ)).re := by
  obtain ⟨u₀, v₀, u_t, v_t, ε, K, hu₀, hv₀, _, _, _, hu_t, hv_t, _, _, _, hε, hK, hbound⟩ :=
    R.exists_mgf_real_quasiPower_bound hR hprim t
  have hr_pos : 0 < (R.init ⬝ᵥ u_t) * (v_t ⬝ᵥ R.final) /
      ((R.init ⬝ᵥ u₀) * (v₀ ⬝ᵥ R.final)) := by
    have hpos1 : 0 < R.init ⬝ᵥ u_t := by
      have hex : ∃ i, R.init i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.init_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (lt_of_le_of_ne (R.init_nonneg i₀) hi₀.symm) (hu_t i₀))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (R.init_nonneg i) (hu_t i).le)
          (Finset.mem_univ i₀))
    have hpos2 : 0 < v_t ⬝ᵥ R.final := by
      have hex : ∃ i, R.final i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.final_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (hv_t i₀) (lt_of_le_of_ne (R.final_nonneg i₀) hi₀.symm))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv_t i).le (R.final_nonneg i))
          (Finset.mem_univ i₀))
    have hpos3 : 0 < R.init ⬝ᵥ u₀ := by
      have hex : ∃ i, R.init i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.init_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (lt_of_le_of_ne (R.init_nonneg i₀) hi₀.symm) (hu₀ i₀))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (R.init_nonneg i) (hu₀ i).le)
          (Finset.mem_univ i₀))
    have hpos4 : 0 < v₀ ⬝ᵥ R.final := by
      have hex : ∃ i, R.final i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.final_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (hv₀ i₀) (lt_of_le_of_ne (R.final_nonneg i₀) hi₀.symm))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv₀ i).le (R.final_nonneg i))
          (Finset.mem_univ i₀))
    positivity
  set r : ℝ := (R.init ⬝ᵥ u_t) * (v_t ⬝ᵥ R.final) / ((R.init ⬝ᵥ u₀) * (v₀ ⬝ᵥ R.final))
  have hlim : Tendsto (fun n : ℕ ↦ K * ε ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hε.1.le hε.2).const_mul K
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop (1 : ℕ)] with n hKε hn1
  obtain ⟨err, herr_le, herr_eq⟩ := hbound n hn1
  have herr_ge : 1 / 2 ≤ 1 + err := by linarith [(abs_le.mp (herr_le.trans hKε.le)).1]
  have hpow_nn : 0 ≤ (R.perronEig t / R.perronEig 0) ^ n :=
    pow_nonneg (div_nonneg (R.perronEig_pos hR hprim t).le (R.perronEig_pos hR hprim 0).le) n
  rw [herr_eq]
  nlinarith [mul_nonneg hr_pos.le hpow_nn]

private lemma exists_mgf_real_eventually_le_two (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      (R.mgf n (t : ℂ)).re ≤ c * (R.perronEig t / R.perronEig 0) ^ n := by
  obtain ⟨u₀, v₀, u_t, v_t, ε, K, hu₀, hv₀, _, _, _, hu_t, hv_t, _, _, _, hε, hK, hbound⟩ :=
    R.exists_mgf_real_quasiPower_bound hR hprim t
  have hr_pos : 0 < (R.init ⬝ᵥ u_t) * (v_t ⬝ᵥ R.final) /
      ((R.init ⬝ᵥ u₀) * (v₀ ⬝ᵥ R.final)) := by
    have hpos1 : 0 < R.init ⬝ᵥ u_t := by
      have hex : ∃ i, R.init i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.init_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (lt_of_le_of_ne (R.init_nonneg i₀) hi₀.symm) (hu_t i₀))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (R.init_nonneg i) (hu_t i).le)
          (Finset.mem_univ i₀))
    have hpos2 : 0 < v_t ⬝ᵥ R.final := by
      have hex : ∃ i, R.final i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.final_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (hv_t i₀) (lt_of_le_of_ne (R.final_nonneg i₀) hi₀.symm))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv_t i).le (R.final_nonneg i))
          (Finset.mem_univ i₀))
    have hpos3 : 0 < R.init ⬝ᵥ u₀ := by
      have hex : ∃ i, R.init i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.init_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (lt_of_le_of_ne (R.init_nonneg i₀) hi₀.symm) (hu₀ i₀))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (R.init_nonneg i) (hu₀ i).le)
          (Finset.mem_univ i₀))
    have hpos4 : 0 < v₀ ⬝ᵥ R.final := by
      have hex : ∃ i, R.final i ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hR.final_ne_zero (funext hnone)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le
        (mul_pos (hv₀ i₀) (lt_of_le_of_ne (R.final_nonneg i₀) hi₀.symm))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv₀ i).le (R.final_nonneg i))
          (Finset.mem_univ i₀))
    positivity
  set r : ℝ := (R.init ⬝ᵥ u_t) * (v_t ⬝ᵥ R.final) / ((R.init ⬝ᵥ u₀) * (v₀ ⬝ᵥ R.final))
  have hlim : Tendsto (fun n : ℕ ↦ K * ε ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hε.1.le hε.2).const_mul K
  refine ⟨2 * r, mul_pos two_pos hr_pos, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop (1 : ℕ)] with n hKε hn1
  obtain ⟨err, herr_le, herr_eq⟩ := hbound n hn1
  have herr_le2 : 1 + err ≤ 2 := by linarith [(abs_le.mp (herr_le.trans hKε.le)).2]
  have hpow_nn : 0 ≤ (R.perronEig t / R.perronEig 0) ^ n :=
    pow_nonneg (div_nonneg (R.perronEig_pos hR hprim t).le (R.perronEig_pos hR hprim 0).le) n
  rw [herr_eq]
  nlinarith [mul_nonneg hr_pos.le hpow_nn]

private lemma right_tail_eventually_ge_tilt_bound (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) {x : ℝ}
    (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup)
    (hτ_nn : 0 ≤ R.tiltParam x) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (R.perronEig (R.tiltParam x) /
        (R.perronEig 0 * Real.exp ((x + ε) * R.tiltParam x))) ^ n ≤
      ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Ici (x * (n : ℝ))) := by
  set τ : ℝ := R.tiltParam x
  have hβτ : R.logPerronSlope τ = x := R.logPerronSlope_tiltParam hR hprim hx
  have hγ_pos : 0 < R.logPerronCurvature τ := R.logPerronCurvature_pos hR hprim τ
  obtain ⟨M, hM_pos, hM_gt⟩ := exists_cdf_gaussianReal_gt_zero
  set δ : ℝ := (ProbabilityTheory.cdf (gaussianReal 0 1) M -
    ProbabilityTheory.cdf (gaussianReal 0 1) 0) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hM_gt)
  have hcdf0 := R.tilt_tendsto_cdf_gaussianReal hR hprim τ 0
  have hcdfM := R.tilt_tendsto_cdf_gaussianReal hR hprim τ M
  have hsqrt_grow : Tendsto (fun n : ℕ ↦ (ε * (n : ℝ)) /
      Real.sqrt (R.logPerronCurvature τ * (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (ε / Real.sqrt (R.logPerronCurvature τ)) * Real.sqrt (n : ℝ))
        atTop atTop :=
      Filter.Tendsto.const_mul_atTop (div_pos hε (Real.sqrt_pos.mpr hγ_pos))
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have hsq_n : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)).ne'
    have hsγ : Real.sqrt (R.logPerronCurvature τ) ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
    have hdiv_sq : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
      (div_eq_iff hsn).mpr hsq_n
    rw [Real.sqrt_mul hγ_pos.le (n : ℝ)]
    calc (ε / Real.sqrt (R.logPerronCurvature τ)) * Real.sqrt (n : ℝ)
        = (ε / Real.sqrt (R.logPerronCurvature τ)) * ((n : ℝ) / Real.sqrt (n : ℝ)) := by
          rw [hdiv_sq]
      _ = ε * (n : ℝ) / (Real.sqrt (R.logPerronCurvature τ) * Real.sqrt (n : ℝ)) := by
          field_simp [hsn, hsγ]
  obtain ⟨c_mgf, hc_mgf_pos, hmgf_ev⟩ := R.exists_mgf_real_eventually_ge_half hR hprim τ
  refine ⟨δ * c_mgf, mul_pos hδ_pos hc_mgf_pos, ?_⟩
  filter_upwards [hcdf0.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ_pos))),
    hcdfM.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hδ_pos))),
    hsqrt_grow.eventually (eventually_ge_atTop M),
    hmgf_ev,
    eventually_ge_atTop (1 : ℕ)] with n hF0 hFM hM_le hmgf_n hn1
  have hs_pos : 0 < Real.sqrt (R.logPerronCurvature τ * (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hγ_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)))
  have hsum0 : (((R.tilt τ).symbolMeasure n).map (fun k : ℕ ↦
      ((k : ℝ) - x * (n : ℝ)) / Real.sqrt (R.logPerronCurvature τ * (n : ℝ)))).real
      (Set.Iic 0) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
        (R.tilt τ).symbolProb n k := by
    classical
    rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic,
      ← Measure.real, (R.tilt τ).symbolMeasure_real_set]
    refine Finset.sum_congr (by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_preimage, Set.mem_Iic,
        div_le_iff₀ hs_pos, zero_mul, sub_nonpos]) fun _ _ ↦ rfl
  have hsumM : (((R.tilt τ).symbolMeasure n).map (fun k : ℕ ↦
      ((k : ℝ) - x * (n : ℝ)) / Real.sqrt (R.logPerronCurvature τ * (n : ℝ)))).real
      (Set.Iic M) ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
        (R.tilt τ).symbolProb n k := by
    classical
    rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic,
      ← Measure.real, (R.tilt τ).symbolMeasure_real_set]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      (fun _ _ _ ↦ (R.tilt τ).symbolProb_nonneg n _)
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_preimage, Set.mem_Iic,
      div_le_iff₀ hs_pos] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 : M * Real.sqrt (R.logPerronCurvature τ * (n : ℝ)) ≤ ε * (n : ℝ) :=
      (le_div_iff₀ hs_pos).mp hM_le
    linarith [hk.2]
  rw [hβτ] at hF0 hFM
  have hband : δ ≤ ∑ k ∈ (Finset.range (n + 1)).filter
      (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
      (R.tilt τ).symbolProb n k := by
    have hsplit : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
        (R.tilt τ).symbolProb n k ≤
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
          (R.tilt τ).symbolProb n k) +
        (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
          (R.tilt τ).symbolProb n k) := by
      rw [← Finset.sum_union_inter]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
        (fun _ _ _ ↦ (R.tilt τ).symbolProb_nonneg n _)) (Finset.sum_nonneg fun _ _ ↦
          (R.tilt τ).symbolProb_nonneg n _)
      simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
      rcases le_total (k : ℝ) (x * (n : ℝ)) with hle | hge
      · exact Or.inl ⟨hk.1, hle⟩
      · exact Or.inr ⟨hk.1, hge, hk.2⟩
    have h2δ : ProbabilityTheory.cdf (gaussianReal 0 1) M -
        ProbabilityTheory.cdf (gaussianReal 0 1) 0 = 2 * δ := by
      dsimp only [δ]; ring
    linarith [hsum0, hsumM, h2δ]
  rw [R.symbolMeasure_map_real_Ici]
  have hsub_sum : ∑ k ∈ (Finset.range (n + 1)).filter
      (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
      R.symbolProb n k ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ)),
      R.symbolProb n k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩)
      (fun _ _ _ ↦ R.symbolProb_nonneg n _)
  have hterm_ge : δ * ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x + ε) * (n : ℝ)))) ≤
      ∑ k ∈ (Finset.range (n + 1)).filter
        (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
        R.symbolProb n k := by
    calc δ * ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x + ε) * (n : ℝ))))
        ≤ (∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
            (R.tilt τ).symbolProb n k) *
          ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x + ε) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hband (by
            have hmgf_pos : 0 < (R.mgf n (τ : ℂ)).re :=
              lt_of_lt_of_le (mul_pos hc_mgf_pos (pow_pos
                (div_pos (R.perronEig_pos hR hprim τ) (R.perronEig_pos hR hprim 0)) n)) hmgf_n
            positivity)
      _ = ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
            (R.tilt τ).symbolProb n k *
              ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x + ε) * (n : ℝ)))) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (x + ε) * (n : ℝ)),
            R.symbolProb n k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : (k : ℝ) ≤ (x + ε) * (n : ℝ) := (Finset.mem_filter.mp hk).2.2
          rw [R.symbolProb_eq_tilt τ k (hR.totalWeight_pos hn1) ((hR.tilt τ).totalWeight_pos hn1)]
          have hmgf_re : R.hFunReal n τ / R.totalWeight n = (R.mgf n (τ : ℂ)).re := by
            rw [mgf_def, hFun_ofReal, hFun_zero, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [hmgf_re]
          have hmgf_pos : 0 < (R.mgf n (τ : ℂ)).re :=
            lt_of_lt_of_le (mul_pos hc_mgf_pos (pow_pos
              (div_pos (R.perronEig_pos hR hprim τ) (R.perronEig_pos hR hprim 0)) n)) hmgf_n
          have hexp_le : Real.exp (τ * (k : ℝ)) ≤ Real.exp (τ * ((x + ε) * (n : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_le hτ_nn)
          have hdiv_le : (R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x + ε) * (n : ℝ))) ≤
              (R.mgf n (τ : ℂ)).re / Real.exp (τ * (k : ℝ)) :=
            div_le_div_of_nonneg_left hmgf_pos.le (Real.exp_pos _) hexp_le
          calc (R.tilt τ).symbolProb n k *
                ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x + ε) * (n : ℝ))))
              ≤ (R.tilt τ).symbolProb n k *
                  ((R.mgf n (τ : ℂ)).re / Real.exp (τ * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv_le ((R.tilt τ).symbolProb_nonneg n k)
            _ = (R.tilt τ).symbolProb n k * (R.mgf n (τ : ℂ)).re / Real.exp (τ * (k : ℝ)) := by
                ring
  have hpow_rewrite : (R.perronEig τ / R.perronEig 0) ^ n / Real.exp (τ * ((x + ε) * (n : ℝ))) =
      (R.perronEig τ / (R.perronEig 0 * Real.exp ((x + ε) * τ))) ^ n := by
    rw [div_pow, div_pow, mul_pow, ← Real.exp_nat_mul]
    have h1 : (n : ℝ) * ((x + ε) * τ) = τ * ((x + ε) * (n : ℝ)) := by ring
    rw [h1, div_div]
  refine (le_trans ?_ (hterm_ge.trans hsub_sum))
  calc δ * c_mgf * (R.perronEig τ / (R.perronEig 0 * Real.exp ((x + ε) * τ))) ^ n
      = δ * (c_mgf * (R.perronEig τ / R.perronEig 0) ^ n /
          Real.exp (τ * ((x + ε) * (n : ℝ)))) := by
        rw [← hpow_rewrite]; ring
    _ ≤ δ * ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x + ε) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hmgf_n (Real.exp_pos _).le) hδ_pos.le

private lemma left_tail_eventually_ge_tilt_bound (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) {x : ℝ}
    (hx : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup)
    (hτ_np : R.tiltParam x ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (R.perronEig (R.tiltParam x) /
        (R.perronEig 0 * Real.exp ((x - ε) * R.tiltParam x))) ^ n ≤
      ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Iic (x * (n : ℝ))) := by
  set τ : ℝ := R.tiltParam x
  have hβτ : R.logPerronSlope τ = x := R.logPerronSlope_tiltParam hR hprim hx
  have hγ_pos : 0 < R.logPerronCurvature τ := R.logPerronCurvature_pos hR hprim τ
  obtain ⟨M, hM_neg, hM_lt⟩ := exists_cdf_gaussianReal_lt_zero
  set δ : ℝ := (ProbabilityTheory.cdf (gaussianReal 0 1) 0 -
    ProbabilityTheory.cdf (gaussianReal 0 1) M) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hM_lt)
  have hcdf0 := R.tilt_tendsto_cdf_gaussianReal hR hprim τ 0
  have hcdfM := R.tilt_tendsto_cdf_gaussianReal hR hprim τ M
  have hsqrt_grow : Tendsto (fun n : ℕ ↦ (ε * (n : ℝ)) /
      Real.sqrt (R.logPerronCurvature τ * (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (ε / Real.sqrt (R.logPerronCurvature τ)) * Real.sqrt (n : ℝ))
        atTop atTop :=
      Filter.Tendsto.const_mul_atTop (div_pos hε (Real.sqrt_pos.mpr hγ_pos))
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have hsq_n : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)).ne'
    have hsγ : Real.sqrt (R.logPerronCurvature τ) ≠ 0 := (Real.sqrt_pos.mpr hγ_pos).ne'
    have hdiv_sq : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
      (div_eq_iff hsn).mpr hsq_n
    rw [Real.sqrt_mul hγ_pos.le (n : ℝ)]
    calc (ε / Real.sqrt (R.logPerronCurvature τ)) * Real.sqrt (n : ℝ)
        = (ε / Real.sqrt (R.logPerronCurvature τ)) * ((n : ℝ) / Real.sqrt (n : ℝ)) := by
          rw [hdiv_sq]
      _ = ε * (n : ℝ) / (Real.sqrt (R.logPerronCurvature τ) * Real.sqrt (n : ℝ)) := by
          field_simp [hsn, hsγ]
  obtain ⟨c_mgf, hc_mgf_pos, hmgf_ev⟩ := R.exists_mgf_real_eventually_ge_half hR hprim τ
  refine ⟨δ * c_mgf, mul_pos hδ_pos hc_mgf_pos, ?_⟩
  filter_upwards [hcdf0.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hδ_pos))),
    hcdfM.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ_pos))),
    hsqrt_grow.eventually (eventually_ge_atTop (-M)),
    hmgf_ev,
    eventually_ge_atTop (1 : ℕ)] with n hF0 hFM hM_le hmgf_n hn1
  have hs_pos : 0 < Real.sqrt (R.logPerronCurvature τ * (n : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hγ_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)))
  have hsum0 : (((R.tilt τ).symbolMeasure n).map (fun k : ℕ ↦
      ((k : ℝ) - x * (n : ℝ)) / Real.sqrt (R.logPerronCurvature τ * (n : ℝ)))).real
      (Set.Iic 0) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
        (R.tilt τ).symbolProb n k := by
    classical
    rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic,
      ← Measure.real, (R.tilt τ).symbolMeasure_real_set]
    refine Finset.sum_congr (by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_preimage, Set.mem_Iic,
        div_le_iff₀ hs_pos, zero_mul, sub_nonpos]) fun _ _ ↦ rfl
  have hsumM : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (x - ε) * (n : ℝ)),
      (R.tilt τ).symbolProb n k ≤
      (((R.tilt τ).symbolMeasure n).map (fun k : ℕ ↦
        ((k : ℝ) - x * (n : ℝ)) / Real.sqrt (R.logPerronCurvature τ * (n : ℝ)))).real
        (Set.Iic M) := by
    classical
    rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic,
      ← Measure.real, (R.tilt τ).symbolMeasure_real_set]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      (fun _ _ _ ↦ (R.tilt τ).symbolProb_nonneg n _)
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_preimage, Set.mem_Iic,
      div_le_iff₀ hs_pos] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 : (-M) * Real.sqrt (R.logPerronCurvature τ * (n : ℝ)) ≤ ε * (n : ℝ) :=
      (le_div_iff₀ hs_pos).mp hM_le
    linarith [hk.2]
  rw [hβτ] at hF0 hFM
  have hband : δ ≤ ∑ k ∈ (Finset.range (n + 1)).filter
      (fun k : ℕ ↦ (x - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x * (n : ℝ)),
      (R.tilt τ).symbolProb n k := by
    have hsplit : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
        (R.tilt τ).symbolProb n k ≤
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ (x - ε) * (n : ℝ)),
          (R.tilt τ).symbolProb n k) +
        (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ ↦ (x - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x * (n : ℝ)),
          (R.tilt τ).symbolProb n k) := by
      rw [← Finset.sum_union_inter]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
        (fun _ _ _ ↦ (R.tilt τ).symbolProb_nonneg n _)) (Finset.sum_nonneg fun _ _ ↦
          (R.tilt τ).symbolProb_nonneg n _)
      simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
      rcases le_total (k : ℝ) ((x - ε) * (n : ℝ)) with hle | hge
      · exact Or.inl ⟨hk.1, hle⟩
      · exact Or.inr ⟨hk.1, hge, hk.2⟩
    have h2δ : ProbabilityTheory.cdf (gaussianReal 0 1) 0 -
        ProbabilityTheory.cdf (gaussianReal 0 1) M = 2 * δ := by
      dsimp only [δ]; ring
    linarith [hsum0, hsumM, h2δ]
  rw [R.symbolMeasure_map_real_Iic]
  have hsub_sum : ∑ k ∈ (Finset.range (n + 1)).filter
      (fun k : ℕ ↦ (x - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x * (n : ℝ)),
      R.symbolProb n k ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
      R.symbolProb n k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.2⟩)
      (fun _ _ _ ↦ R.symbolProb_nonneg n _)
  have hterm_ge : δ * ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x - ε) * (n : ℝ)))) ≤
      ∑ k ∈ (Finset.range (n + 1)).filter
        (fun k : ℕ ↦ (x - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x * (n : ℝ)),
        R.symbolProb n k := by
    calc δ * ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x - ε) * (n : ℝ))))
        ≤ (∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ (x - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x * (n : ℝ)),
            (R.tilt τ).symbolProb n k) *
          ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x - ε) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hband (by
            have hmgf_pos : 0 < (R.mgf n (τ : ℂ)).re :=
              lt_of_lt_of_le (mul_pos hc_mgf_pos (pow_pos
                (div_pos (R.perronEig_pos hR hprim τ) (R.perronEig_pos hR hprim 0)) n)) hmgf_n
            positivity)
      _ = ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ (x - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x * (n : ℝ)),
            (R.tilt τ).symbolProb n k *
              ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x - ε) * (n : ℝ)))) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k : ℕ ↦ (x - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ x * (n : ℝ)),
            R.symbolProb n k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_ge : (x - ε) * (n : ℝ) ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2.1
          rw [R.symbolProb_eq_tilt τ k (hR.totalWeight_pos hn1) ((hR.tilt τ).totalWeight_pos hn1)]
          have hmgf_re : R.hFunReal n τ / R.totalWeight n = (R.mgf n (τ : ℂ)).re := by
            rw [mgf_def, hFun_ofReal, hFun_zero, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [hmgf_re]
          have hmgf_pos : 0 < (R.mgf n (τ : ℂ)).re :=
            lt_of_lt_of_le (mul_pos hc_mgf_pos (pow_pos
              (div_pos (R.perronEig_pos hR hprim τ) (R.perronEig_pos hR hprim 0)) n)) hmgf_n
          have hexp_le : Real.exp (τ * (k : ℝ)) ≤ Real.exp (τ * ((x - ε) * (n : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk_ge hτ_np)
          have hdiv_le : (R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x - ε) * (n : ℝ))) ≤
              (R.mgf n (τ : ℂ)).re / Real.exp (τ * (k : ℝ)) :=
            div_le_div_of_nonneg_left hmgf_pos.le (Real.exp_pos _) hexp_le
          calc (R.tilt τ).symbolProb n k *
                ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x - ε) * (n : ℝ))))
              ≤ (R.tilt τ).symbolProb n k *
                  ((R.mgf n (τ : ℂ)).re / Real.exp (τ * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiv_le ((R.tilt τ).symbolProb_nonneg n k)
            _ = (R.tilt τ).symbolProb n k * (R.mgf n (τ : ℂ)).re / Real.exp (τ * (k : ℝ)) := by
                ring
  have hpow_rewrite : (R.perronEig τ / R.perronEig 0) ^ n / Real.exp (τ * ((x - ε) * (n : ℝ))) =
      (R.perronEig τ / (R.perronEig 0 * Real.exp ((x - ε) * τ))) ^ n := by
    rw [div_pow, div_pow, mul_pow, ← Real.exp_nat_mul]
    have h1 : (n : ℝ) * ((x - ε) * τ) = τ * ((x - ε) * (n : ℝ)) := by ring
    rw [h1, div_div]
  refine (le_trans ?_ (hterm_ge.trans hsub_sum))
  calc δ * c_mgf * (R.perronEig τ / (R.perronEig 0 * Real.exp ((x - ε) * τ))) ^ n
      = δ * (c_mgf * (R.perronEig τ / R.perronEig 0) ^ n /
          Real.exp (τ * ((x - ε) * (n : ℝ)))) := by
        rw [← hpow_rewrite]; ring
    _ ≤ δ * ((R.mgf n (τ : ℂ)).re / Real.exp (τ * ((x - ε) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hmgf_n (Real.exp_pos _).le) hδ_pos.le

private lemma tendsto_inv_mul_log_const_mul_pow {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log (c * r ^ n)) atTop (𝓝 (Real.log r)) := by
  have hlim0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log c) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log c)
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.log c + Real.log r) atTop
      (𝓝 (0 + Real.log r)) := hlim0.add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [Real.log_mul hc.ne' (pow_pos hr n).ne', Real.log_pow, mul_add]
  field_simp [hnr]

/-- **Theorem 2**: for any admissible linear representation `R` whose
total matrix `A + B` is primitive, the sequence of symbol counts `Y_n = |w|_a` satisfies a large
deviation property on `(U, V)` with rate function `I(x) = -log (y(τ_x) / (λ * exp (x * τ_x)))`. -/
theorem primitive_hasLargeDeviationProperty (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) :
    HasLargeDeviationProperty
      (fun n ↦ (R.symbolMeasure n).map (Nat.cast : ℕ → ℝ))
      (R.logPerronSlope 0) R.logPerronSlopeInf R.logPerronSlopeSup R.primitiveRate where
  beta_pos := (R.logPerronSlope_mem_Ioo hR hprim 0).1
  beta_mem := ⟨R.logPerronSlopeInf_lt_beta hR hprim, R.beta_lt_logPerronSlopeSup hR hprim⟩
  mean_isEquivalent := by
    have htilt0 : R.tilt 0 = R := by ext <;> simp
    simpa [htilt0] using R.tilt_mean_isEquivalent hR hprim 0
  rate_pos := fun _ hx hxb ↦ R.primitiveRate_pos_of_ne hR hprim hx hxb
  left_tail_pos := fun x hx ↦ by
    have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup :=
      ⟨hx.1, hx.2.trans_lt (R.beta_lt_logPerronSlopeSup hR hprim)⟩
    have hτ_np : R.tiltParam x ≤ 0 := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact (R.tiltParam_beta hR hprim).le
      · exact (R.tiltParam_neg_of_lt hR hprim hx_mem hlt).le
    obtain ⟨c, hc, hev⟩ := R.left_tail_eventually_ge_tilt_bound hR hprim hx_mem hτ_np zero_lt_one
    filter_upwards [hev] with n hn
    have hr_pos : 0 < R.perronEig (R.tiltParam x) /
        (R.perronEig 0 * Real.exp ((x - 1) * R.tiltParam x)) :=
      div_pos (R.perronEig_pos hR hprim _)
        (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
    exact lt_of_lt_of_le (mul_pos hc (pow_pos hr_pos n)) hn
  left_tail := fun x hx ↦ by
    have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup :=
      ⟨hx.1, hx.2.trans_lt (R.beta_lt_logPerronSlopeSup hR hprim)⟩
    set τ : ℝ := R.tiltParam x
    have hτ_np : τ ≤ 0 := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact (R.tiltParam_beta hR hprim).le
      · exact (R.tiltParam_neg_of_lt hR hprim hx_mem hlt).le
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hden_ne : R.perronEig 0 * Real.exp ((x - 0) * τ) ≠ 0 :=
        (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _)).ne'
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ Real.log (R.perronEig τ /
            (R.perronEig 0 * Real.exp ((x - ε) * τ)))) 0 :=
        ContinuousAt.log
          (continuousAt_const.div (continuousAt_const.mul
            (Real.continuous_exp.continuousAt.comp
              ((continuousAt_const.sub continuousAt_id).mul continuousAt_const))) hden_ne)
          (div_ne_zero (R.perronEig_pos hR hprim τ).ne' hden_ne)
      have ha0 : a < Real.log (R.perronEig τ / (R.perronEig 0 * Real.exp ((x - 0) * τ))) := by
        simpa [primitiveRate_def] using ha
      obtain ⟨ε, hε_lt⟩ :=
        ((hcont.continuousWithinAt.tendsto.eventually (lt_mem_nhds ha0)).and
          (Filter.Eventually.and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)
            (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))).exists
      obtain ⟨c, hc, hlow_ev⟩ :=
        R.left_tail_eventually_ge_tilt_bound hR hprim hx_mem hτ_np hε_lt.2.1
      set r_ε : ℝ := R.perronEig τ / (R.perronEig 0 * Real.exp ((x - ε) * τ))
      have hr_ε_pos : 0 < r_ε :=
        div_pos (R.perronEig_pos hR hprim τ)
          (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
      have hlim_low := tendsto_inv_mul_log_const_mul_pow hc hr_ε_pos
      filter_upwards [hlow_ev, hlim_low.eventually (lt_mem_nhds hε_lt.1),
        eventually_gt_atTop (0 : ℕ)] with n hlow hlim_n hn0
      have hpos_low : 0 < c * r_ε ^ n := mul_pos hc (pow_pos hr_ε_pos n)
      have hlog_le : Real.log (c * r_ε ^ n) ≤
          Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Iic (x * (n : ℝ)))) :=
        Real.log_le_log hpos_low hlow
      have hmul_le : ((n : ℝ)⁻¹) * Real.log (c * r_ε ^ n) ≤
          ((n : ℝ)⁻¹) * Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (x * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (Nat.cast_nonneg n))
      exact lt_of_lt_of_le hlim_n hmul_le
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · have hb0 : 0 < b := by simpa [R.primitiveRate_beta hR hprim] using hb
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
        have hprob := R.isProbabilityMeasure_symbolMeasure (hR.totalWeight_pos hn1)
        have hle1 : ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (R.logPerronSlope 0 * (n : ℝ))) ≤ 1 := by
          rw [Measure.real]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have hlog_np : Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (R.logPerronSlope 0 * (n : ℝ)))) ≤ 0 :=
          Real.log_nonpos measureReal_nonneg hle1
        have hmul_np : ((n : ℝ)⁻¹) * Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (R.logPerronSlope 0 * (n : ℝ)))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg n)) hlog_np
        exact hmul_np.trans_lt hb0
      · have hτ_neg : τ < 0 := R.tiltParam_neg_of_lt hR hprim hx_mem hlt
        obtain ⟨c_low, hc_low, hlow_ev⟩ :=
          R.left_tail_eventually_ge_tilt_bound hR hprim hx_mem hτ_np zero_lt_one
        obtain ⟨c, hc, hmgf_ev⟩ := R.exists_mgf_real_eventually_le_two hR hprim τ
        set r_0 : ℝ := R.perronEig τ / (R.perronEig 0 * Real.exp (x * τ))
        have hr_0_pos : 0 < r_0 :=
          div_pos (R.perronEig_pos hR hprim τ)
            (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
        have hb0 : Real.log r_0 < b := by simpa [primitiveRate_def, r_0] using hb
        have hlim_up := tendsto_inv_mul_log_const_mul_pow hc hr_0_pos
        filter_upwards [hlow_ev, hmgf_ev, hlim_up.eventually (gt_mem_nhds hb0),
          eventually_ge_atTop (1 : ℕ)] with n hlow_n hmgf_n hlim_n hn1
        have htail_pos : 0 < ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (x * (n : ℝ))) := by
          have hr1_pos : 0 < R.perronEig τ / (R.perronEig 0 * Real.exp ((x - 1) * τ)) :=
            div_pos (R.perronEig_pos hR hprim τ)
              (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
          exact lt_of_lt_of_le (mul_pos hc_low (pow_pos hr1_pos n)) hlow_n
        have htail_le : ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (x * (n : ℝ))) ≤
            (R.mgf n (τ : ℂ)).re / Real.exp (τ * (x * (n : ℝ))) := by
          rw [R.symbolMeasure_map_real_Iic, R.mgf_eq_sum n]
          simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            ← Complex.ofReal_exp, Complex.ofReal_re]
          have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
              R.symbolProb n k ≤
              ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
              R.symbolProb n k * (Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ)))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (k : ℝ) ≤ x * (n : ℝ) := (Finset.mem_filter.mp hk).2
            have hexp_ge : Real.exp (τ * (x * (n : ℝ))) ≤ Real.exp (τ * (k : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk_le hτ_neg.le)
            have h1_le : 1 ≤ Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ))) :=
              (one_le_div (Real.exp_pos _)).mpr hexp_ge
            simpa using mul_le_mul_of_nonneg_left h1_le (R.symbolProb_nonneg n k)
          have h2 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ x * (n : ℝ)),
              R.symbolProb n k * (Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ)))) ≤
              ∑ k ∈ Finset.range (n + 1),
              R.symbolProb n k * (Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ ↦ mul_nonneg (R.symbolProb_nonneg n k) (by positivity))
          refine (h1.trans h2).trans_eq ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm (τ : ℝ) (k : ℝ), mul_div_assoc]
        have hup_le : ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (x * (n : ℝ))) ≤ c * r_0 ^ n := by
          have hpow_rewrite : (R.perronEig τ / R.perronEig 0) ^ n / Real.exp (τ * (x * (n : ℝ))) =
              r_0 ^ n := by
            dsimp only [r_0]
            rw [div_pow, div_pow, mul_pow, ← Real.exp_nat_mul]
            have h1 : (n : ℝ) * (x * τ) = τ * (x * (n : ℝ)) := by ring
            rw [h1, div_div]
          calc ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Iic (x * (n : ℝ)))
              ≤ (R.mgf n (τ : ℂ)).re / Real.exp (τ * (x * (n : ℝ))) := htail_le
            _ ≤ c * (R.perronEig τ / R.perronEig 0) ^ n / Real.exp (τ * (x * (n : ℝ))) :=
                div_le_div_of_nonneg_right hmgf_n (Real.exp_pos _).le
            _ = c * r_0 ^ n := by rw [← hpow_rewrite]; ring
        have hlog_le : Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (x * (n : ℝ)))) ≤ Real.log (c * r_0 ^ n) :=
          Real.log_le_log htail_pos hup_le
        have hmul_le : ((n : ℝ)⁻¹) * Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Iic (x * (n : ℝ)))) ≤ ((n : ℝ)⁻¹) * Real.log (c * r_0 ^ n) :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        exact lt_of_le_of_lt hmul_le hlim_n
  right_tail_pos := fun x hx ↦ by
    have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup :=
      ⟨(R.logPerronSlopeInf_lt_beta hR hprim).trans_le hx.1, hx.2⟩
    have hτ_nn : 0 ≤ R.tiltParam x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact (R.tiltParam_beta hR hprim).ge
      · exact (R.tiltParam_pos_of_gt hR hprim hx_mem hlt).le
    obtain ⟨c, hc, hev⟩ := R.right_tail_eventually_ge_tilt_bound hR hprim hx_mem hτ_nn zero_lt_one
    filter_upwards [hev] with n hn
    have hr_pos : 0 < R.perronEig (R.tiltParam x) /
        (R.perronEig 0 * Real.exp ((x + 1) * R.tiltParam x)) :=
      div_pos (R.perronEig_pos hR hprim _)
        (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
    exact lt_of_lt_of_le (mul_pos hc (pow_pos hr_pos n)) hn
  right_tail := fun x hx ↦ by
    have hx_mem : x ∈ Set.Ioo R.logPerronSlopeInf R.logPerronSlopeSup :=
      ⟨(R.logPerronSlopeInf_lt_beta hR hprim).trans_le hx.1, hx.2⟩
    set τ : ℝ := R.tiltParam x
    have hτ_nn : 0 ≤ τ := by
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact (R.tiltParam_beta hR hprim).ge
      · exact (R.tiltParam_pos_of_gt hR hprim hx_mem hlt).le
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hden_ne : R.perronEig 0 * Real.exp ((x + 0) * τ) ≠ 0 :=
        (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _)).ne'
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ Real.log (R.perronEig τ /
            (R.perronEig 0 * Real.exp ((x + ε) * τ)))) 0 :=
        ContinuousAt.log
          (continuousAt_const.div (continuousAt_const.mul
            (Real.continuous_exp.continuousAt.comp
              ((continuousAt_const.add continuousAt_id).mul continuousAt_const))) hden_ne)
          (div_ne_zero (R.perronEig_pos hR hprim τ).ne' hden_ne)
      have ha0 : a < Real.log (R.perronEig τ / (R.perronEig 0 * Real.exp ((x + 0) * τ))) := by
        simpa [primitiveRate_def] using ha
      obtain ⟨ε, hε_lt⟩ :=
        ((hcont.continuousWithinAt.tendsto.eventually (lt_mem_nhds ha0)).and
          (Filter.Eventually.and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)
            (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))).exists
      obtain ⟨c, hc, hlow_ev⟩ :=
        R.right_tail_eventually_ge_tilt_bound hR hprim hx_mem hτ_nn hε_lt.2.1
      set r_ε : ℝ := R.perronEig τ / (R.perronEig 0 * Real.exp ((x + ε) * τ))
      have hr_ε_pos : 0 < r_ε :=
        div_pos (R.perronEig_pos hR hprim τ)
          (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
      have hlim_low := tendsto_inv_mul_log_const_mul_pow hc hr_ε_pos
      filter_upwards [hlow_ev, hlim_low.eventually (lt_mem_nhds hε_lt.1),
        eventually_gt_atTop (0 : ℕ)] with n hlow hlim_n hn0
      have hpos_low : 0 < c * r_ε ^ n := mul_pos hc (pow_pos hr_ε_pos n)
      have hlog_le : Real.log (c * r_ε ^ n) ≤
          Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Ici (x * (n : ℝ)))) :=
        Real.log_le_log hpos_low hlow
      have hmul_le : ((n : ℝ)⁻¹) * Real.log (c * r_ε ^ n) ≤
          ((n : ℝ)⁻¹) * Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (x * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (Nat.cast_nonneg n))
      exact lt_of_lt_of_le hlim_n hmul_le
    · rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · have hb0 : 0 < b := by simpa [R.primitiveRate_beta hR hprim] using hb
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
        have hprob := R.isProbabilityMeasure_symbolMeasure (hR.totalWeight_pos hn1)
        have hle1 : ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (R.logPerronSlope 0 * (n : ℝ))) ≤ 1 := by
          rw [Measure.real]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have hlog_np : Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (R.logPerronSlope 0 * (n : ℝ)))) ≤ 0 :=
          Real.log_nonpos measureReal_nonneg hle1
        have hmul_np : ((n : ℝ)⁻¹) * Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (R.logPerronSlope 0 * (n : ℝ)))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg n)) hlog_np
        exact hmul_np.trans_lt hb0
      · have hτ_pos : 0 < τ := R.tiltParam_pos_of_gt hR hprim hx_mem hlt
        obtain ⟨c_low, hc_low, hlow_ev⟩ :=
          R.right_tail_eventually_ge_tilt_bound hR hprim hx_mem hτ_nn zero_lt_one
        obtain ⟨c, hc, hmgf_ev⟩ := R.exists_mgf_real_eventually_le_two hR hprim τ
        set r_0 : ℝ := R.perronEig τ / (R.perronEig 0 * Real.exp (x * τ))
        have hr_0_pos : 0 < r_0 :=
          div_pos (R.perronEig_pos hR hprim τ)
            (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
        have hb0 : Real.log r_0 < b := by simpa [primitiveRate_def, r_0] using hb
        have hlim_up := tendsto_inv_mul_log_const_mul_pow hc hr_0_pos
        filter_upwards [hlow_ev, hmgf_ev, hlim_up.eventually (gt_mem_nhds hb0),
          eventually_ge_atTop (1 : ℕ)] with n hlow_n hmgf_n hlim_n hn1
        have htail_pos : 0 < ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (x * (n : ℝ))) := by
          have hr1_pos : 0 < R.perronEig τ / (R.perronEig 0 * Real.exp ((x + 1) * τ)) :=
            div_pos (R.perronEig_pos hR hprim τ)
              (mul_pos (R.perronEig_pos hR hprim 0) (Real.exp_pos _))
          exact lt_of_lt_of_le (mul_pos hc_low (pow_pos hr1_pos n)) hlow_n
        have htail_le : ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (x * (n : ℝ))) ≤
            (R.mgf n (τ : ℂ)).re / Real.exp (τ * (x * (n : ℝ))) := by
          rw [R.symbolMeasure_map_real_Ici, R.mgf_eq_sum n]
          simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            ← Complex.ofReal_exp, Complex.ofReal_re]
          have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ)),
              R.symbolProb n k ≤
              ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ)),
              R.symbolProb n k * (Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ)))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ge : x * (n : ℝ) ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
            have hexp_ge : Real.exp (τ * (x * (n : ℝ))) ≤ Real.exp (τ * (k : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_ge hτ_pos.le)
            have h1_le : 1 ≤ Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ))) :=
              (one_le_div (Real.exp_pos _)).mpr hexp_ge
            simpa using mul_le_mul_of_nonneg_left h1_le (R.symbolProb_nonneg n k)
          have h2 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ x * (n : ℝ) ≤ (k : ℝ)),
              R.symbolProb n k * (Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ)))) ≤
              ∑ k ∈ Finset.range (n + 1),
              R.symbolProb n k * (Real.exp (τ * (k : ℝ)) / Real.exp (τ * (x * (n : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ ↦ mul_nonneg (R.symbolProb_nonneg n k) (by positivity))
          refine (h1.trans h2).trans_eq ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm (τ : ℝ) (k : ℝ), mul_div_assoc]
        have hup_le : ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (x * (n : ℝ))) ≤ c * r_0 ^ n := by
          have hpow_rewrite : (R.perronEig τ / R.perronEig 0) ^ n / Real.exp (τ * (x * (n : ℝ))) =
              r_0 ^ n := by
            dsimp only [r_0]
            rw [div_pow, div_pow, mul_pow, ← Real.exp_nat_mul]
            have h1 : (n : ℝ) * (x * τ) = τ * (x * (n : ℝ)) := by ring
            rw [h1, div_div]
          calc ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Set.Ici (x * (n : ℝ)))
              ≤ (R.mgf n (τ : ℂ)).re / Real.exp (τ * (x * (n : ℝ))) := htail_le
            _ ≤ c * (R.perronEig τ / R.perronEig 0) ^ n / Real.exp (τ * (x * (n : ℝ))) :=
                div_le_div_of_nonneg_right hmgf_n (Real.exp_pos _).le
            _ = c * r_0 ^ n := by rw [← hpow_rewrite]; ring
        have hlog_le : Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (x * (n : ℝ)))) ≤ Real.log (c * r_0 ^ n) :=
          Real.log_le_log htail_pos hup_le
        have hmul_le : ((n : ℝ)⁻¹) * Real.log (((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real
            (Set.Ici (x * (n : ℝ)))) ≤ ((n : ℝ)⁻¹) * Real.log (c * r_0 ^ n) :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (Nat.cast_nonneg n))
        exact lt_of_le_of_lt hmul_le hlim_n

end PrimitiveRateAndLDP

end Papers.arxiv_2306_07877.RationalLinearRep
