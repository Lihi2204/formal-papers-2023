/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_08306.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Truncated Exponentials, Shifted Laguerre Generators, and Shift-Cyclic Spans on $L^2(0, \infty)$

Formalization of Proposition 3.1 (`\label{prop L2}`, `main.tex:295–296`) and shifted Laguerre
generators $f_{\delta, n}(\zeta) = \frac{(\zeta - \delta)^n}{n!} e_\delta(\zeta)$ from Section 3 of
Y. Liang and J. R. Partington, *Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 291–318, arXiv:2309.08306v1), under standard
Lean axioms.

## Main declarations
- `Papers.arxiv_2309_08306.halfLineTruncExp`,
  `Papers.arxiv_2309_08306.halfLineShiftedLaguerre`,
  `Papers.arxiv_2309_08306.halfLineLaplace_halfLineShiftedLaguerre`,
  `Papers.arxiv_2309_08306.halfLineLaplace_halfLineTruncExp`.
- `Papers.arxiv_2309_08306.halfLineSubspaceIio`,
  `Papers.arxiv_2309_08306.cyclicShiftSubspace_halfLineTruncExp_eq_topologicalClosure_span`,
  `Papers.arxiv_2309_08306.cyclicShiftSubspace_halfLineTruncExp_eq_sup`,
  `Papers.arxiv_2309_08306.topologicalClosure_span_halfLineTruncExp_eq_sup`.

## Source correspondence
`main.tex` (arXiv:2309.08306v1), Section 3 (lines 291–312):
Proposition 3.1 (`\label{prop L2}`, lines 295–296).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set Submodule Topology Hardy OperatorTheory TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real
namespace Papers.arxiv_2309_08306
private abbrev I0 : Set ℝ := Ioi (0 : ℝ)
private lemma mI0 : MeasurableSet I0 := measurableSet_Ioi
private abbrev μHalf : Measure ℝ := Measure.restrict volume I0
private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)
private abbrev LinfR := Lp ℂ ∞ (volume : Measure ℝ)
private lemma real_smul_halfLine (r : ℝ) (f : HalfLineL2) : r • f = (r : ℂ) • f := by
  apply Lp.ext; filter_upwards [Lp.coeFn_smul r f, Lp.coeFn_smul (r : ℂ) f] with ζ h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
private lemma integrableOn_finset_range_sum {s : Set ℝ} {m : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k < m, IntegrableOn (f k) s volume) :
    IntegrableOn (fun ζ : ℝ ↦ ∑ k ∈ Finset.range m, f k ζ) s volume := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))
/-! ### Truncated Exponentials and Shifted Laguerre Functions on $L^2(0, \infty)$ -/
section HalfLineGenerators
/-- Square-integrability on $(0, \infty)$ of
$e_\delta(\zeta) = e^{-\zeta}\mathbf{1}_{(\delta,\infty)}(\zeta)$. -/
theorem memLp_halfLineTruncExp (δ : ℝ) :
    MemLp ((Ioi δ).indicator fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) 2
      (Measure.restrict volume (Ioi (0 : ℝ))) := by
  have hmeas : AEStronglyMeasurable
      ((Ioi δ).indicator fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) μHalf :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable).indicator measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun ζ : ℝ ↦ ζ ^ 0 * Real.exp (-(2 * ζ))) I0 :=
    integrableOn_pow_mul_exp_neg_mul_Ioi 0 (two_pos : (0 : ℝ) < 2)
  refine Integrable.mono' hdom (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem mI0] with ζ _
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, one_mul]
  by_cases h : ζ ∈ Ioi δ
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -ζ = -(2 * ζ) by norm_num]
  · simp [indicator_of_notMem h, (Real.exp_pos _).le]
/-- Truncated exponential $e_\delta(\zeta) = e^{-\zeta} \mathbf{1}_{(\delta, \infty)}(\zeta)$ in
$L^2(0, \infty)$. -/
def halfLineTruncExp (δ : ℝ) : HalfLineL2 :=
  (memLp_halfLineTruncExp δ).toLp ((Ioi δ).indicator fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ))
/-- Definitional `MemLp.toLp` representation of `halfLineTruncExp`. -/
theorem halfLineTruncExp_def (δ : ℝ) : halfLineTruncExp δ =
    (memLp_halfLineTruncExp δ).toLp
      ((Ioi δ).indicator fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) := by rfl
/-- Almost-everywhere formula for `halfLineTruncExp` on $(0, \infty)$. -/
theorem ae_halfLineTruncExp (δ : ℝ) :
    (halfLineTruncExp δ : ℝ → ℂ) =ᵐ[Measure.restrict volume (Ioi (0 : ℝ))]
      (Ioi δ).indicator fun ζ : ℝ ↦ ((Real.exp (-ζ) : ℝ) : ℂ) :=
  (memLp_halfLineTruncExp δ).coeFn_toLp
/-- At $\delta = 0$, `halfLineTruncExp 0` coincides with `Hardy.laguerreHalfLine 0`. -/
@[simp, grind =] theorem halfLineTruncExp_zero : halfLineTruncExp 0 = laguerreHalfLine 0 := by
  apply Lp.ext
  filter_upwards [ae_halfLineTruncExp 0, ae_laguerreHalfLine 0, ae_restrict_mem mI0]
    with ζ h1 h2 hζ
  rw [h1, h2, indicator_of_mem hζ]; simp
/-- Square-integrability on $(0, \infty)$ of
$f_{\delta, n}(\zeta) = \frac{(\zeta-\delta)^n}{n!} e_\delta(\zeta)$. -/
theorem memLp_halfLineShiftedLaguerre (δ : ℝ) (n : ℕ) :
    MemLp (fun ζ : ℝ ↦ (((ζ - δ) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
      (Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ) 2
      (Measure.restrict volume (Ioi (0 : ℝ))) := by
  let fn : ℝ → ℂ := fun ζ ↦ (((ζ - δ) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
    (Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ
  have hmeas : AEStronglyMeasurable fn μHalf :=
    ((Complex.continuous_ofReal.comp
      (((continuous_id.sub continuous_const).pow n).div_const _)).aestronglyMeasurable).mul
      (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable).indicator
          measurableSet_Ioi)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : IntegrableOn (fun ζ : ℝ ↦ ∑ k ∈ Finset.range (2 * n + 1),
      ((2 * n).choose k : ℝ) * |δ| ^ (2 * n - k) * (ζ ^ k * Real.exp (-(2 * ζ)))) I0 :=
    integrableOn_finset_range_sum fun k _ ↦
      (integrableOn_pow_mul_exp_neg_mul_Ioi k (two_pos : (0 : ℝ) < 2)).const_mul _
  refine Integrable.mono' hdom (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem mI0] with ζ (hζ : 0 < ζ)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hind : ‖(Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ‖ ≤ Real.exp (-ζ) := by
    by_cases h : ζ ∈ Ioi δ
    · rw [indicator_of_mem h, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    · simp [indicator_of_notMem h, (Real.exp_pos _).le]
  have hfac_pos : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hnorm_le : ‖fn ζ‖ ≤ |ζ - δ| ^ n * Real.exp (-ζ) := by
    dsimp only [fn]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (a := (Nat.factorial n : ℝ)) hfac_pos]
    calc |ζ - δ| ^ n / (Nat.factorial n : ℝ) *
          ‖(Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ‖
        ≤ |ζ - δ| ^ n / 1 * Real.exp (-ζ) := by gcongr; exact_mod_cast Nat.factorial_pos n
      _ = |ζ - δ| ^ n * Real.exp (-ζ) := by ring
  calc ‖fn ζ‖ ^ 2 ≤ (|ζ - δ| ^ n * Real.exp (-ζ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = |ζ - δ| ^ (2 * n) * Real.exp (-(2 * ζ)) := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, ← Real.exp_nat_mul]; ring_nf
    _ ≤ (ζ + |δ|) ^ (2 * n) * Real.exp (-(2 * ζ)) := by
        gcongr
        calc |ζ - δ| = |ζ + (-δ)| := by ring_nf
          _ ≤ |ζ| + |-δ| := abs_add_le _ _
          _ = ζ + |δ| := by rw [abs_of_pos hζ, abs_neg]
    _ = ∑ k ∈ Finset.range (2 * n + 1),
          ((2 * n).choose k : ℝ) * |δ| ^ (2 * n - k) * (ζ ^ k * Real.exp (-(2 * ζ))) := by
        rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Shifted Laguerre generator
$f_{\delta, n}(\zeta) = \frac{(\zeta - \delta)^n}{n!} e_\delta(\zeta)$ in $L^2(0, \infty)$. -/
def halfLineShiftedLaguerre (δ : ℝ) (n : ℕ) : HalfLineL2 :=
  (memLp_halfLineShiftedLaguerre δ n).toLp
    (fun ζ : ℝ ↦ (((ζ - δ) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
      (Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ)
/-- Definitional `MemLp.toLp` representation of `halfLineShiftedLaguerre`. -/
theorem halfLineShiftedLaguerre_def (δ : ℝ) (n : ℕ) : halfLineShiftedLaguerre δ n =
    (memLp_halfLineShiftedLaguerre δ n).toLp
      (fun ζ : ℝ ↦ (((ζ - δ) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        (Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ) := by rfl
/-- Almost-everywhere formula for `halfLineShiftedLaguerre` on $(0, \infty)$. -/
theorem ae_halfLineShiftedLaguerre (δ : ℝ) (n : ℕ) :
    (halfLineShiftedLaguerre δ n : ℝ → ℂ) =ᵐ[Measure.restrict volume (Ioi (0 : ℝ))]
      fun ζ : ℝ ↦ (((ζ - δ) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        (Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ :=
  (memLp_halfLineShiftedLaguerre δ n).coeFn_toLp
/-- At $n = 0$, `halfLineShiftedLaguerre δ 0` reduces to `halfLineTruncExp δ`. -/
@[simp, grind =] theorem halfLineShiftedLaguerre_zero_right (δ : ℝ) :
    halfLineShiftedLaguerre δ 0 = halfLineTruncExp δ := by
  apply Lp.ext
  filter_upwards [ae_halfLineShiftedLaguerre δ 0, ae_halfLineTruncExp δ] with ζ h1 h2
  rw [h1, h2]; simp
/-- At $\delta = 0$, `halfLineShiftedLaguerre 0 n` reduces to `Hardy.laguerreHalfLine n`. -/
@[simp, grind =] theorem halfLineShiftedLaguerre_zero_left (n : ℕ) :
    halfLineShiftedLaguerre 0 n = laguerreHalfLine n := by
  apply Lp.ext
  filter_upwards [ae_halfLineShiftedLaguerre 0 n, ae_laguerreHalfLine n, ae_restrict_mem mI0]
    with ζ h1 h2 hζ
  rw [h1, h2, indicator_of_mem hζ, sub_zero]; push_cast; ring
/-- For $\delta \ge 0$, `halfLineShiftedLaguerre δ n` is $e^{-\delta}$ times the right shift of
`Hardy.laguerreHalfLine n` by $\delta$. -/
theorem halfLineShiftedLaguerre_eq_smul_halfLineShift {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    halfLineShiftedLaguerre δ n =
      Real.exp (-δ) • halfLineShift ⟨δ, hδ⟩ (laguerreHalfLine n) := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  have hlag_vol := (ae_restrict_iff' mI0).mp (ae_laguerreHalfLine n)
  have hshift_ae : ∀ᵐ ζ : ℝ ∂μHalf, δ < ζ → (laguerreHalfLine n : ℝ → ℂ) (ζ - δ) =
      (((ζ - δ) ^ n / (Nat.factorial n : ℝ) * Real.exp (-(ζ - δ)) : ℝ) : ℂ) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [(measurePreserving_add_right volume (-δ)).quasiMeasurePreserving.ae hlag_vol]
      with ζ hζ hgt using hζ (sub_pos.mpr hgt)
  apply Lp.ext
  filter_upwards [ae_halfLineShiftedLaguerre δ n,
    Lp.coeFn_smul (Real.exp (-δ)) (halfLineShift d (laguerreHalfLine n)),
    ae_halfLineShift d (laguerreHalfLine n), hshift_ae] with ζ h1 hsm hsh hlag
  rw [h1, hsm, Pi.smul_apply, hsh, Complex.real_smul]
  change (((ζ - δ) ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
      (Ioi δ).indicator (fun t : ℝ ↦ ((Real.exp (-t) : ℝ) : ℂ)) ζ =
    ((Real.exp (-δ) : ℝ) : ℂ) * if ζ ≤ δ then 0 else (laguerreHalfLine n : ℝ → ℂ) (ζ - δ)
  split_ifs with hle
  · rw [indicator_of_notMem (notMem_Ioi.mpr hle), mul_zero, mul_zero]
  · have hgt : δ < ζ := lt_of_not_ge hle
    rw [hlag hgt, indicator_of_mem (mem_Ioi.mpr hgt), show -ζ = -δ + -(ζ - δ) by ring,
      Real.exp_add]
    push_cast; ring
/-- For $\delta \ge 0$, `halfLineTruncExp δ` is $e^{-\delta}$ times the right shift of
`Hardy.laguerreHalfLine 0` by $\delta$. -/
theorem halfLineTruncExp_eq_smul_halfLineShift {δ : ℝ} (hδ : 0 ≤ δ) :
    halfLineTruncExp δ = Real.exp (-δ) • halfLineShift ⟨δ, hδ⟩ (laguerreHalfLine 0) := by
  simpa using halfLineShiftedLaguerre_eq_smul_halfLineShift hδ 0
/-- Laplace transform evaluation of `halfLineShiftedLaguerre δ n` for $\delta \ge 0$. -/
@[simp, grind =] theorem halfLineLaplace_halfLineShiftedLaguerre {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    halfLineLaplace (halfLineShiftedLaguerre δ n) =
      Real.exp (-δ) • halfPlaneMul ⟨δ, hδ⟩ (halfPlaneRationalPower n) := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  change halfLineLaplace (halfLineShiftedLaguerre δ n) =
    Real.exp (-δ) • halfPlaneMul d (halfPlaneRationalPower n)
  rw [halfLineShiftedLaguerre_eq_smul_halfLineShift hδ n]
  change halfLineLaplace (Real.exp (-δ) • halfLineShift d (laguerreHalfLine n)) = _
  rw [real_smul_halfLine, map_smul, halfLineLaplace_halfLineShift,
    halfLineLaplace_laguerreHalfLine]
  exact Subtype.ext (Complex.coe_smul (Real.exp (-δ))
    ((halfPlaneMul d (halfPlaneRationalPower n) : HalfPlaneHardy) : L2R))
/-- Laplace transform evaluation of `halfLineTruncExp δ` for $\delta \ge 0$. -/
@[simp, grind =] theorem halfLineLaplace_halfLineTruncExp {δ : ℝ} (hδ : 0 ≤ δ) :
    halfLineLaplace (halfLineTruncExp δ) =
      Real.exp (-δ) • halfPlaneMul ⟨δ, hδ⟩ (halfPlaneRationalPower 0) := by
  simpa using halfLineLaplace_halfLineShiftedLaguerre hδ 0
/-- Every truncated exponential `halfLineTruncExp δ` is nonzero in $L^2(0, \infty)$. -/
theorem halfLineTruncExp_ne_zero (δ : ℝ) : halfLineTruncExp δ ≠ 0 := by
  intro h0
  let m : ℝ := max δ 0
  have hsub : Ioc m (m + 1) ⊆ Ioi δ := fun ζ hζ ↦ lt_of_le_of_lt (le_max_left δ 0) hζ.1
  have hsub0 : Ioc m (m + 1) ⊆ I0 := fun ζ hζ ↦ lt_of_le_of_lt (le_max_right δ 0) hζ.1
  have hae : ∀ᵐ ζ : ℝ ∂μHalf, (halfLineTruncExp δ : ℝ → ℂ) ζ = 0 := h0 ▸ Lp.coeFn_zero ℂ 2 μHalf
  have hae_vol : ∀ᵐ ζ : ℝ ∂volume, ζ ∈ Ioc m (m + 1) → Real.exp (-ζ) = 0 := by
    filter_upwards [(ae_restrict_iff' mI0).mp (ae_halfLineTruncExp δ),
      (ae_restrict_iff' mI0).mp hae] with ζ h1 h2 hmem
    have h := (h1 (hsub0 hmem)).symm.trans (h2 (hsub0 hmem))
    rw [indicator_of_mem (hsub hmem)] at h; exact Complex.ofReal_eq_zero.mp h
  have hmeas_pos : 0 < volume (Ioc m (m + 1)) := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hae_res : ∀ᵐ ζ : ℝ ∂volume.restrict (Ioc m (m + 1)), Real.exp (-ζ) = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mpr hae_vol
  have : NeZero (volume.restrict (Ioc m (m + 1))) :=
    ⟨fun h ↦ hmeas_pos.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h)⟩
  obtain ⟨ζ, hζ⟩ := hae_res.exists
  exact Real.exp_ne_zero (-ζ) hζ
end HalfLineGenerators
/-! ### Truncated-Support Half-Line Subspace and Cyclic Span of $e_\delta$ -/
section TruncExpCyclicSubspace
/-- Closed subspace $L^2(0, \delta) \subseteq L^2(0, \infty)$ of functions in `Hardy.HalfLineL2`
vanishing almost everywhere on $(\delta, \infty)$. -/
def halfLineSubspaceIio (δ : ℝ) : Submodule ℂ HalfLineL2 where
  carrier := {f : HalfLineL2 |
    ∀ᵐ ζ : ℝ ∂Measure.restrict volume (Ioi (0 : ℝ)), δ < ζ → (f : ℝ → ℂ) ζ = 0}
  add_mem' {f g} hf hg := by
    change ∀ᵐ ζ : ℝ ∂μHalf, δ < ζ → ((f + g : HalfLineL2) : ℝ → ℂ) ζ = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with ζ hadd h1 h2 hgt
    rw [hadd, Pi.add_apply, h1 hgt, h2 hgt, add_zero]
  zero_mem' := by
    change ∀ᵐ ζ : ℝ ∂μHalf, δ < ζ → ((0 : HalfLineL2) : ℝ → ℂ) ζ = 0
    filter_upwards [Lp.coeFn_zero ℂ 2 μHalf] with ζ h0 _ using h0
  smul_mem' c {f} hf := by
    change ∀ᵐ ζ : ℝ ∂μHalf, δ < ζ → ((c • f : HalfLineL2) : ℝ → ℂ) ζ = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with ζ hsm h1 hgt
    rw [hsm, Pi.smul_apply, h1 hgt, smul_zero]
/-- Definitional carrier characterization of `halfLineSubspaceIio`. -/
theorem halfLineSubspaceIio_def (δ : ℝ) : (halfLineSubspaceIio δ : Set HalfLineL2) =
    {f : HalfLineL2 |
      ∀ᵐ ζ : ℝ ∂Measure.restrict volume (Ioi (0 : ℝ)), δ < ζ → (f : ℝ → ℂ) ζ = 0} := by rfl
/-- Membership in `halfLineSubspaceIio δ` is equivalent to vanishing a.e. on
$(\delta, \infty)$. -/
@[simp, grind =] theorem mem_halfLineSubspaceIio_iff (δ : ℝ) (f : HalfLineL2) :
    f ∈ halfLineSubspaceIio δ ↔
      ∀ᵐ ζ : ℝ ∂Measure.restrict volume (Ioi (0 : ℝ)), δ < ζ → (f : ℝ → ℂ) ζ = 0 := by rfl
/-- For $\delta \le 0$, `halfLineSubspaceIio δ` is the trivial subspace `⊥`. -/
@[simp, grind =] theorem halfLineSubspaceIio_eq_bot_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) :
    halfLineSubspaceIio δ = ⊥ := by
  ext f; rw [mem_halfLineSubspaceIio_iff, Submodule.mem_bot]
  refine ⟨fun hf ↦ Lp.ext ?_, fun h0 ↦ ?_⟩
  · filter_upwards [hf, Lp.coeFn_zero ℂ 2 μHalf, ae_restrict_mem mI0] with ζ h1 h2 hζ
    rw [h2, Pi.zero_apply]; exact h1 (lt_of_le_of_lt hδ hζ)
  · subst h0; filter_upwards [Lp.coeFn_zero ℂ 2 μHalf] with ζ h0 _ using h0
private lemma mem_halfLineSubspaceIio_iff_adjoint_eq_zero {δ : ℝ} (hδ : 0 ≤ δ) (f : HalfLineL2) :
    f ∈ halfLineSubspaceIio δ ↔ (halfLineShift ⟨δ, hδ⟩).adjoint f = 0 := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  change f ∈ halfLineSubspaceIio δ ↔ (halfLineShift d).adjoint f = 0
  rw [mem_halfLineSubspaceIio_iff]; constructor
  · intro hf
    have hvol : ∀ᵐ ζ : ℝ ∂volume, δ < ζ → (f : ℝ → ℂ) ζ = 0 := by
      filter_upwards [(ae_restrict_iff' mI0).mp hf] with ζ hζ hgt
      exact hζ (lt_of_le_of_lt hδ hgt) hgt
    have hsh := (measurePreserving_add_right volume δ).quasiMeasurePreserving.ae hvol
    apply Lp.ext
    filter_upwards [ae_adjoint_halfLineShift d f, Lp.coeFn_zero ℂ 2 μHalf,
      ae_restrict_of_ae hsh, ae_restrict_mem mI0] with ζ hadj h0 h1 (hζ : 0 < ζ)
    rw [hadj, h0, Pi.zero_apply]; exact h1 (by linarith)
  · intro hadj
    have hae : ∀ᵐ u : ℝ ∂μHalf, (f : ℝ → ℂ) (u + δ) = 0 := by
      filter_upwards [ae_adjoint_halfLineShift d f, hadj ▸ Lp.coeFn_zero ℂ 2 μHalf] with u h1 h2
      exact h1.symm.trans h2
    have hsh := (measurePreserving_add_right volume (-δ)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' mI0).mp hae)
    refine ae_restrict_of_ae ?_
    filter_upwards [hsh] with ζ hζ hgt; simpa [sub_add_cancel] using hζ (sub_pos.mpr hgt)
/-- For every $\delta \in \mathbb{R}$, `halfLineSubspaceIio δ` is closed in `Hardy.HalfLineL2`. -/
theorem isClosed_halfLineSubspaceIio (δ : ℝ) :
    IsClosed (halfLineSubspaceIio δ : Set HalfLineL2) := by
  by_cases hδ : 0 ≤ δ
  · have heq : (halfLineSubspaceIio δ : Set HalfLineL2) =
        (LinearMap.ker ((halfLineShift ⟨δ, hδ⟩).adjoint : HalfLineL2 →ₗ[ℂ] HalfLineL2) :
          Set HalfLineL2) := Set.ext fun f ↦ mem_halfLineSubspaceIio_iff_adjoint_eq_zero hδ f
    exact heq ▸ (halfLineShift ⟨δ, hδ⟩).adjoint.isClosed_ker
  · rw [halfLineSubspaceIio_eq_bot_of_nonpos (le_of_not_ge hδ)]; exact isClosed_singleton
private lemma adjoint_halfLineShift_mem_halfLineSubspaceIio {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ≥0)
    {f : HalfLineL2} (hf : f ∈ halfLineSubspaceIio δ) :
    (halfLineShift t).adjoint f ∈ halfLineSubspaceIio δ := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  rw [mem_halfLineSubspaceIio_iff_adjoint_eq_zero hδ] at hf ⊢
  change (halfLineShift d).adjoint f = 0 at hf
  change (halfLineShift d).adjoint ((halfLineShift t).adjoint f) = 0
  have hcomm : (halfLineShift d).adjoint ∘L (halfLineShift t).adjoint =
      (halfLineShift t).adjoint ∘L (halfLineShift d).adjoint := by
    rw [← ContinuousLinearMap.adjoint_comp, ← halfLineShift_add, add_comm, halfLineShift_add,
      ContinuousLinearMap.adjoint_comp]
  simpa [ContinuousLinearMap.comp_apply, hf] using DFunLike.congr_fun hcomm f
private lemma adjoint_apply_self_of_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : Isometry T) (x : H) :
    T.adjoint (T x) = x := by
  simpa [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun ((ContinuousLinearMap.isometry_iff_adjoint_comp_self T).mp hT) x
private lemma sub_halfLineTruncExp_mem_halfLineSubspaceIio {a b δ : ℝ}
    (hab : a ≤ δ) (hbd : b ≤ δ) :
    halfLineTruncExp a - halfLineTruncExp b ∈ halfLineSubspaceIio δ := by
  rw [mem_halfLineSubspaceIio_iff]
  filter_upwards [Lp.coeFn_sub (halfLineTruncExp a) (halfLineTruncExp b),
    ae_halfLineTruncExp a, ae_halfLineTruncExp b] with ζ hsub ha hb hgt
  rw [hsub, Pi.sub_apply, ha, hb, indicator_of_mem (lt_of_le_of_lt hab hgt),
    indicator_of_mem (lt_of_le_of_lt hbd hgt), sub_self]
private lemma halfLineShift_sub_halfLineTruncExp {l δ : ℝ} (hl0 : 0 ≤ l) (hlδ : l ≤ δ) :
    halfLineShift ⟨δ - l, sub_nonneg.mpr hlδ⟩ (halfLineTruncExp l) =
      Real.exp (δ - l) • halfLineTruncExp δ := by
  let s : ℝ≥0 := ⟨δ - l, sub_nonneg.mpr hlδ⟩
  let t : ℝ≥0 := ⟨l, hl0⟩
  let d : ℝ≥0 := ⟨δ, hl0.trans hlδ⟩
  change halfLineShift s (halfLineTruncExp l) = Real.exp (δ - l) • halfLineTruncExp δ
  rw [halfLineTruncExp_eq_smul_halfLineShift hl0,
    halfLineTruncExp_eq_smul_halfLineShift (hl0.trans hlδ)]
  change halfLineShift s (Real.exp (-l) • halfLineShift t (laguerreHalfLine 0)) =
    Real.exp (δ - l) • (Real.exp (-δ) • halfLineShift d (laguerreHalfLine 0))
  have hst : s + t = d := by apply NNReal.coe_injective; change (δ - l) + l = δ; ring
  rw [real_smul_halfLine, map_smul, ← real_smul_halfLine, real_smul_halfLine (Real.exp (-δ)),
    real_smul_halfLine (Real.exp (δ - l)), smul_smul, ← ContinuousLinearMap.comp_apply,
    ← halfLineShift_add, hst, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring_nf
private lemma halfLineTruncExp_mem_cyclicShiftSubspace {l δ : ℝ} (hl0 : 0 ≤ l) (hlδ : l ≤ δ) :
    halfLineTruncExp l ∈ cyclicShiftSubspace (halfLineTruncExp δ) := by
  rcases eq_or_lt_of_le hlδ with rfl | hlt
  · exact mem_cyclicShiftSubspace_self _
  · refine (isNearlySemigroupInvariant_def halfLineShift _).mp
      (isNearlySemigroupInvariant_cyclicShiftSubspace (halfLineTruncExp δ)) (halfLineTruncExp l)
      ⟨⟨δ - l, sub_nonneg.mpr hlδ⟩, by exact_mod_cast sub_pos.mpr hlt, ?_⟩
    rw [halfLineShift_sub_halfLineTruncExp hl0 hlδ, real_smul_halfLine]
    exact Submodule.smul_mem _ _ (mem_cyclicShiftSubspace_self _)
private lemma inner_halfLineTruncExp_right_eq_zero_of_mem_halfLineSubspaceIio (δ : ℝ)
    {g : HalfLineL2} (hg : g ∈ halfLineSubspaceIio δ) : ⟪halfLineTruncExp δ, g⟫_ℂ = 0 := by
  rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_halfLineTruncExp δ, (mem_halfLineSubspaceIio_iff δ g).mp hg] with ζ h1 h2
  by_cases hgt : δ < ζ <;>
    [simp [h2 hgt]; simp [h1, indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt hgt))]]
private lemma sup_span_halfLineTruncExp_zero_eq_sup_delta {δ : ℝ} (hδ : 0 ≤ δ) :
    halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0} =
      halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp δ} := by
  have hdiff := sub_halfLineTruncExp_mem_halfLineSubspaceIio hδ le_rfl
  refine le_antisymm (sup_le le_sup_left (Submodule.span_le.mpr ?_))
    (sup_le le_sup_left (Submodule.span_le.mpr ?_))
  · rintro _ rfl
    simpa using add_mem (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (R := ℂ) (halfLineTruncExp δ)))
  · rintro _ rfl
    simpa using sub_mem
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (R := ℂ) (halfLineTruncExp 0)))
      (Submodule.mem_sup_left hdiff)
private lemma isClosed_sup_halfLineTruncExp {δ : ℝ} (hδ : 0 ≤ δ) :
    IsClosed ((halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0} :
      Submodule ℂ HalfLineL2) : Set HalfLineL2) := by
  rw [sup_span_halfLineTruncExp_zero_eq_sup_delta hδ]
  let e : HalfLineL2 := halfLineTruncExp δ
  have he_norm : ((‖e‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (halfLineTruncExp_ne_zero δ)))
  let P : HalfLineL2 →L[ℂ] HalfLineL2 :=
    ContinuousLinearMap.id ℂ HalfLineL2 - ((((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹ • innerSL ℂ e).smulRight e)
  have hP_e : P e = 0 := by
    have h1 : (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪e, e⟫_ℂ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; exact inv_mul_cancel₀ (by simpa using he_norm)
    change e - (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪e, e⟫_ℂ) • e = 0; rw [h1, one_smul, sub_self]
  have hset : ((halfLineSubspaceIio δ ⊔ Submodule.span ℂ {e} : Submodule ℂ HalfLineL2) :
      Set HalfLineL2) = P ⁻¹' (halfLineSubspaceIio δ : Set HalfLineL2) := by
    ext f; simp only [SetLike.mem_coe, Set.mem_preimage]; constructor
    · intro hf
      rcases Submodule.mem_sup.mp hf with ⟨g, hg, u, hu, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      have hg0 : ⟪e, g⟫_ℂ = 0 :=
        inner_halfLineTruncExp_right_eq_zero_of_mem_halfLineSubspaceIio δ hg
      have hPg : P g = g := by
        change g - (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪e, g⟫_ℂ) • e = g
        rw [hg0, mul_zero, zero_smul, sub_zero]
      rw [map_add, hPg, map_smul, hP_e, smul_zero, add_zero]; exact hg
    · intro hPf
      have hdecomp : f = P f + (((‖e‖ ^ 2 : ℝ) : ℂ)⁻¹ * ⟪e, f⟫_ℂ) • e := by simp [P]
      rw [hdecomp]
      exact add_mem (Submodule.mem_sup_left hPf)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
  exact hset ▸ (isClosed_halfLineSubspaceIio δ).preimage P.continuous
private lemma isNearlySemigroupInvariant_sup_halfLineTruncExp {δ : ℝ} (hδ : 0 < δ) :
    IsNearlySemigroupInvariant halfLineShift
      (halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0}) := by
  rw [isNearlySemigroupInvariant_def]
  intro f ⟨t, _, htf⟩
  rcases Submodule.mem_sup.mp htf with ⟨g, hg, u, hu, htf_eq⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  by_cases hdt : δ < (t : ℝ)
  · have htf_ae : ((g + c • halfLineTruncExp 0 : HalfLineL2) : ℝ → ℂ) =ᵐ[μHalf]
        (halfLineShift t f : ℝ → ℂ) := by rw [htf_eq]
    have hc0 : c = 0 := by
      have hmeas_pos : 0 < volume (Ioo δ (t : ℝ)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hsub0 : Ioo δ (t : ℝ) ⊆ I0 := fun ζ hζ ↦ lt_trans hδ hζ.1
      have hae_vol : ∀ᵐ ζ : ℝ ∂volume, ζ ∈ Ioo δ (t : ℝ) → c * Complex.exp (-ζ) = 0 := by
        filter_upwards [(ae_restrict_iff' mI0).mp htf_ae,
          (ae_restrict_iff' mI0).mp (ae_halfLineShift t f),
          (ae_restrict_iff' mI0).mp (Lp.coeFn_add g (c • halfLineTruncExp 0)),
          (ae_restrict_iff' mI0).mp (Lp.coeFn_smul c (halfLineTruncExp 0)),
          (ae_restrict_iff' mI0).mp (ae_halfLineTruncExp 0),
          (ae_restrict_iff' mI0).mp ((mem_halfLineSubspaceIio_iff δ g).mp hg)]
          with ζ heq hsh hadd hsm he0 hg0 hmem
        have hz0 := hsub0 hmem
        have h1 : (halfLineShift t f : ℝ → ℂ) ζ = 0 := by
          rw [hsh hz0]; exact ite_eq_left_iff.mpr fun h ↦ absurd hmem.2.le h
        have h2 : ((g + c • halfLineTruncExp 0 : HalfLineL2) : ℝ → ℂ) ζ =
            c * Complex.exp (-ζ) := by
          rw [hadd hz0, Pi.add_apply, hg0 hz0 hmem.1, zero_add, hsm hz0, Pi.smul_apply,
            he0 hz0, indicator_of_mem hz0, smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_neg]
        exact h2.symm.trans ((heq hz0).trans h1)
      have hae_res : ∀ᵐ ζ : ℝ ∂volume.restrict (Ioo δ (t : ℝ)), c * Complex.exp (-ζ) = 0 :=
        (ae_restrict_iff' measurableSet_Ioo).mpr hae_vol
      have : NeZero (volume.restrict (Ioo δ (t : ℝ))) :=
        ⟨fun h ↦ hmeas_pos.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h)⟩
      obtain ⟨ζ, hζ⟩ := hae_res.exists
      exact (mul_eq_zero.mp hζ).resolve_right (Complex.exp_ne_zero _)
    have hshift0 : halfLineShift t f = 0 := by
      apply Lp.ext
      filter_upwards [htf_ae, ae_halfLineShift t f, (mem_halfLineSubspaceIio_iff δ g).mp hg,
        Lp.coeFn_zero ℂ 2 μHalf] with ζ heq hsh hg0 h0
      rw [h0, Pi.zero_apply]
      by_cases hle : ζ ≤ δ
      · rw [hsh]; have hzt : ζ ≤ (t : ℝ) := hle.trans hdt.le; simp [hzt]
      · have hgs : ((g + c • halfLineTruncExp 0 : HalfLineL2) : ℝ → ℂ) ζ = 0 := by
          subst hc0; simpa using hg0 (lt_of_not_ge hle)
        exact heq.symm.trans hgs
    rw [(isometry_halfLineShift t).injective (hshift0.trans (map_zero _).symm)]; exact zero_mem _
  · have htd : (t : ℝ) ≤ δ := le_of_not_gt hdt
    let c₁ : ℂ := c * (Real.exp (-(t : ℝ)) : ℂ)
    let f₁ : HalfLineL2 := f - c₁ • halfLineTruncExp 0
    have hte : halfLineTruncExp (t : ℝ) =
        Real.exp (-(t : ℝ)) • halfLineShift t (laguerreHalfLine 0) := by
      have h := halfLineTruncExp_eq_smul_halfLineShift t.coe_nonneg
      rwa [show (⟨(t : ℝ), t.coe_nonneg⟩ : ℝ≥0) = t from Subtype.eta t _] at h
    have hsh_c1 : halfLineShift t (c₁ • halfLineTruncExp 0) = c • halfLineTruncExp (t : ℝ) := by
      rw [map_smul, halfLineTruncExp_zero, hte, real_smul_halfLine, smul_smul]
    have hsh_f1 : halfLineShift t f₁ ∈ halfLineSubspaceIio δ := by
      have heq : halfLineShift t f₁ =
          g + c • (halfLineTruncExp 0 - halfLineTruncExp (t : ℝ)) := by
        rw [show f₁ = f - c₁ • halfLineTruncExp 0 from rfl, map_sub, hsh_c1, ← htf_eq, smul_sub]
        abel
      exact heq ▸ add_mem hg (Submodule.smul_mem _ c
        (sub_halfLineTruncExp_mem_halfLineSubspaceIio hδ.le htd))
    have hf1_mem : f₁ ∈ halfLineSubspaceIio δ := by
      rw [← adjoint_apply_self_of_isometry (isometry_halfLineShift t) f₁]
      exact adjoint_halfLineShift_mem_halfLineSubspaceIio hδ.le t hsh_f1
    rw [show f = f₁ + c₁ • halfLineTruncExp 0 from (sub_add_cancel _ _).symm]
    exact add_mem (Submodule.mem_sup_left hf1_mem)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩))
private lemma clamp_Ioc_inter {δ l u : ℝ} :
    Ioc l u ∩ Ioc 0 δ = Ioc (max 0 (min δ l)) (max 0 (min δ u)) := by
  ext ζ; simp only [mem_inter_iff, mem_Ioc]; constructor
  · rintro ⟨⟨hl, hu⟩, ⟨h0, hd⟩⟩
    exact ⟨max_lt h0 (min_lt_of_right_lt hl), le_max_of_le_right (le_min hd hu)⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 < ζ := lt_of_le_of_lt (le_max_left _ _) h1
    have hdl : min δ l < ζ := lt_of_le_of_lt (le_max_right _ _) h1
    have hmin_u : ζ ≤ min δ u := (le_max_iff.mp h2).resolve_left (not_le.mpr h0)
    have hd : ζ ≤ δ := hmin_u.trans (min_le_left _ _)
    exact ⟨⟨(min_lt_iff.mp hdl).resolve_left (not_lt.mpr hd), hmin_u.trans (min_le_right _ _)⟩,
      ⟨h0, hd⟩⟩
private lemma halfLineSubspaceIio_le_topologicalClosure_span {δ : ℝ} (hδ : 0 < δ) :
    halfLineSubspaceIio δ ≤ (Submodule.span ℂ
      {f : HalfLineL2 | ∃ l : ℝ, 0 ≤ l ∧ l ≤ δ ∧ f = halfLineTruncExp l}).topologicalClosure := by
  set B : Submodule ℂ HalfLineL2 := (Submodule.span ℂ
    {f : HalfLineL2 | ∃ l : ℝ, 0 ≤ l ∧ l ≤ δ ∧ f = halfLineTruncExp l}).topologicalClosure
  let W : Submodule ℂ HalfLineL2 := B ⊓ halfLineSubspaceIio δ
  have : CompleteSpace W :=
    ((Submodule.isClosed_topologicalClosure _).inter
      (isClosed_halfLineSubspaceIio δ)).completeSpace_coe
  have hmemB {l : ℝ} (hl0 : 0 ≤ l) (hlδ : l ≤ δ) : halfLineTruncExp l ∈ B :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl0, hlδ, rfl⟩)
  intro f hf
  let p : HalfLineL2 := W.starProjection f
  have hpW : p ∈ W := Submodule.starProjection_apply_mem W f
  let h : HalfLineL2 := f - p
  have hh_orth : h ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have hh_Iio : h ∈ halfLineSubspaceIio δ := sub_mem hf hpW.2
  have hint_Ioc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbδ : b ≤ δ) :
      ∫ ζ : ℝ in Ioc a b, ((Real.exp (-ζ) : ℝ) : ℂ) * (h : ℝ → ℂ) ζ = 0 := by
    have hdiffW : halfLineTruncExp a - halfLineTruncExp b ∈ W :=
      ⟨sub_mem (hmemB ha0 (hab.trans hbδ)) (hmemB (ha0.trans hab) hbδ),
        sub_halfLineTruncExp_mem_halfLineSubspaceIio (hab.trans hbδ) hbδ⟩
    have hinner0 : ⟪halfLineTruncExp a - halfLineTruncExp b, h⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal W h).mp hh_orth _ hdiffW
    rw [L2.inner_def] at hinner0
    have hres : μHalf.restrict (Ioc a b) = volume.restrict (Ioc a b) :=
      Measure.restrict_restrict_of_subset fun ζ hζ ↦ lt_of_le_of_lt ha0 hζ.1
    rw [← hres, ← integral_indicator measurableSet_Ioc]
    refine (integral_congr_ae ?_).trans hinner0
    filter_upwards [Lp.coeFn_sub (halfLineTruncExp a) (halfLineTruncExp b),
      ae_halfLineTruncExp a, ae_halfLineTruncExp b] with ζ hsub ha hb
    rw [RCLike.inner_apply, hsub, Pi.sub_apply, ha, hb]
    by_cases hza : a < ζ
    · by_cases hzb : ζ ≤ b
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨hza, hzb⟩), indicator_of_mem (mem_Ioi.mpr hza),
          indicator_of_notMem (notMem_Ioi.mpr hzb), sub_zero, Complex.conj_ofReal, mul_comm]
      · rw [indicator_of_notMem (fun hm : ζ ∈ Ioc a b ↦ hzb hm.2),
          indicator_of_mem (mem_Ioi.mpr hza), indicator_of_mem (mem_Ioi.mpr (lt_of_not_ge hzb)),
          sub_self, map_zero, mul_zero]
    · have hlea := le_of_not_gt hza
      rw [indicator_of_notMem (fun hm : ζ ∈ Ioc a b ↦ hza hm.1),
        indicator_of_notMem (notMem_Ioi.mpr hlea),
        indicator_of_notMem (notMem_Ioi.mpr (hlea.trans hab)), sub_self, map_zero, mul_zero]
  let G : ℝ → ℂ := (Ioc 0 δ).indicator fun ζ : ℝ ↦ ((Real.exp (-ζ) : ℝ) : ℂ) * (h : ℝ → ℂ) ζ
  have hG_int : Integrable G volume := by
    have hexp_int : IntegrableOn (fun ζ : ℝ ↦
        ((Real.exp (-ζ) : ℝ) : ℂ) * (h : ℝ → ℂ) ζ) I0 volume := by
      refine ((Lp.memLp (laguerreHalfLine 0)).integrable_mul (Lp.memLp h)).congr ?_
      filter_upwards [ae_laguerreHalfLine 0] with ζ h0; rw [Pi.mul_apply, h0]; simp
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (hexp_int.mono_set fun _ hζ ↦ hζ.1)
  have hG_univ : ∫ ζ : ℝ, G ζ = 0 :=
    (integral_indicator measurableSet_Ioc).trans (hint_Ioc le_rfl hδ.le le_rfl)
  let S : Set (Set ℝ) := {s : Set ℝ | ∃ l u : ℝ, l < u ∧ Ioc l u = s}
  have hpi : IsPiSystem S := by simpa [S] using isPiSystem_Ioc (id : ℝ → ℝ) id
  have hG_S : ∀ s ∈ S, ∫ ζ : ℝ in s, G ζ = 0 := by
    rintro _ ⟨l, u, hlu, rfl⟩
    rw [← integral_indicator measurableSet_Ioc, indicator_indicator, clamp_Ioc_inter,
      integral_indicator measurableSet_Ioc]
    exact hint_Ioc (le_max_left _ _) (max_le_max_left 0 (min_le_min_left δ hlu.le))
      (max_le hδ.le (min_le_left _ _))
  have hG_all := TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl (borel_eq_generateFrom_Ioc ℝ)
    hpi hG_int hG_univ hG_S
  have hG_ae : G =ᵐ[volume] 0 :=
    hG_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hG_all s hs
  have hh0 : h = 0 := by
    apply Lp.ext
    filter_upwards [ae_restrict_of_ae hG_ae, (mem_halfLineSubspaceIio_iff δ h).mp hh_Iio,
      Lp.coeFn_zero ℂ 2 μHalf, ae_restrict_mem mI0] with ζ hG0 hh_gt h0 (hζ : 0 < ζ)
    rw [h0, Pi.zero_apply]
    by_cases hle : ζ ≤ δ
    · have hmul : ((Real.exp (-ζ) : ℝ) : ℂ) * (h : ℝ → ℂ) ζ = 0 := by
        simpa [G, indicator_of_mem (mem_Ioc.mpr ⟨hζ, hle⟩)] using hG0
      exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    · exact hh_gt (lt_of_not_ge hle)
  exact sub_eq_zero.mp hh0 ▸ hpW.1
/-- For $\delta > 0$, the cyclic nearly $\{S(t)^*\}_{t \ge 0}$-invariant subspace generated by
`halfLineTruncExp δ` equals the closed span of $\{e_\lambda : 0 \le \lambda \le \delta\}$. -/
theorem cyclicShiftSubspace_halfLineTruncExp_eq_topologicalClosure_span {δ : ℝ} (hδ : 0 < δ) :
    cyclicShiftSubspace (halfLineTruncExp δ) = (Submodule.span ℂ
      {f : HalfLineL2 | ∃ l : ℝ, 0 ≤ l ∧ l ≤ δ ∧ f = halfLineTruncExp l}).topologicalClosure := by
  let B : Submodule ℂ HalfLineL2 := (Submodule.span ℂ
    {f : HalfLineL2 | ∃ l : ℝ, 0 ≤ l ∧ l ≤ δ ∧ f = halfLineTruncExp l}).topologicalClosure
  let C : Submodule ℂ HalfLineL2 := halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0}
  have hBA : B ≤ cyclicShiftSubspace (halfLineTruncExp δ) :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by
        rintro _ ⟨l, hl0, hlδ, rfl⟩; exact halfLineTruncExp_mem_cyclicShiftSubspace hl0 hlδ)
      (isClosed_cyclicShiftSubspace _)
  have hCB : C ≤ B := sup_le (halfLineSubspaceIio_le_topologicalClosure_span hδ)
    (Submodule.span_le.mpr <| by
      rintro _ rfl
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, le_rfl, hδ.le, rfl⟩))
  have hedC : halfLineTruncExp δ ∈ C := by
    change halfLineTruncExp δ ∈ halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0}
    rw [sup_span_halfLineTruncExp_zero_eq_sup_delta hδ.le]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact le_antisymm
    ((cyclicShiftSubspace_le (isClosed_sup_halfLineTruncExp hδ.le)
      (isNearlySemigroupInvariant_sup_halfLineTruncExp hδ) hedC).trans hCB) hBA
/-- For $\delta > 0$, the cyclic nearly $\{S(t)^*\}_{t \ge 0}$-invariant subspace generated by
`halfLineTruncExp δ` equals $L^2(0, \delta) \sqcup \mathbb{C} e_0$. -/
theorem cyclicShiftSubspace_halfLineTruncExp_eq_sup {δ : ℝ} (hδ : 0 < δ) :
    cyclicShiftSubspace (halfLineTruncExp δ) =
      halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0} := by
  have hAB := cyclicShiftSubspace_halfLineTruncExp_eq_topologicalClosure_span hδ
  have hCB : halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0} ≤
      cyclicShiftSubspace (halfLineTruncExp δ) := by
    rw [hAB]
    exact sup_le (halfLineSubspaceIio_le_topologicalClosure_span hδ)
      (Submodule.span_le.mpr <| by
        rintro _ rfl
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, le_rfl, hδ.le, rfl⟩))
  have hedC : halfLineTruncExp δ ∈
      halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0} := by
    rw [sup_span_halfLineTruncExp_zero_eq_sup_delta hδ.le]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact le_antisymm
    (cyclicShiftSubspace_le (isClosed_sup_halfLineTruncExp hδ.le)
      (isNearlySemigroupInvariant_sup_halfLineTruncExp hδ) hedC) hCB
/-- For $\delta > 0$, the closed linear span of $\{e_\lambda : 0 \le \lambda \le \delta\}$ equals
$L^2(0, \delta) \sqcup \mathbb{C} e_0$. -/
theorem topologicalClosure_span_halfLineTruncExp_eq_sup {δ : ℝ} (hδ : 0 < δ) :
    (Submodule.span ℂ
      {f : HalfLineL2 | ∃ l : ℝ, 0 ≤ l ∧ l ≤ δ ∧ f = halfLineTruncExp l}).topologicalClosure =
        halfLineSubspaceIio δ ⊔ Submodule.span ℂ {halfLineTruncExp 0} :=
  (cyclicShiftSubspace_halfLineTruncExp_eq_topologicalClosure_span hδ).symm.trans
    (cyclicShiftSubspace_halfLineTruncExp_eq_sup hδ)
end TruncExpCyclicSubspace
end Papers.arxiv_2309_08306
