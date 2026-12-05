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

public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Automorphism
public import Papers.arxiv_2309_08306.BoundaryMultipliers
public import Papers.arxiv_2309_08306.HalfPlanePowers

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rational Multipliers, Proposition 3.11, and Examples 3.12–3.13

Formalization of rational Cayley $H^\infty(\mathbb{C}_+)$ multipliers, Proposition 3.11
(`\label{prop G}`), Example 3.12 (`\label{exm invert}`, `\label{M123}`), and Example 3.13
(`\label{s+2n}`) from Section 3 of Y. Liang and J. R. Partington, *Cyclic nearly invariant
subspaces for semigroups of isometries* (`main.tex`,
lines 385–413, arXiv:2309.08306v1), under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2309_08306.halfPlaneShiftFactor`, `Papers.arxiv_2309_08306.halfPlaneInvShift`,
  `Papers.arxiv_2309_08306.halfPlaneRatRatio`,
  `Papers.arxiv_2309_08306.halfPlaneBlaschkeFactor`:
  rational $H^\infty(\mathbb{C}_+)$ multipliers and inner Blaschke factors $(c - s)/(c + s)$.
- `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_halfPlaneModelSpace`,
  `Papers.arxiv_2309_08306.prop_rational_invertible_ker_toeplitz_iff`,
  `Papers.arxiv_2309_08306.halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_ker_of_ae`:
  Proposition 3.11 (`\label{prop G}`).
- `Papers.arxiv_2309_08306.ex312Multiplier`, `Papers.arxiv_2309_08306.ex312Gen`,
  `Papers.arxiv_2309_08306.not_eq_halfPlaneModelSpace_ex312Gen`,
  `Papers.arxiv_2309_08306.exists_ker_toeplitz_ex312Gen`:
  Example 3.12 (`\label{exm invert}`, `\label{M123}`).
- `Papers.arxiv_2309_08306.ex313Gen`, `Papers.arxiv_2309_08306.halfPlaneSpanN_ex313Gen`,
  `Papers.arxiv_2309_08306.diskSpanA_ex313Gen`: Example 3.13 (`\label{s+2n}`).

## Source correspondence
`main.tex` (arXiv:2309.08306v1), Section 3 (lines 385–413).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology Hardy OperatorTheory TauCeti
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)
private abbrev LinfR := Lp ℂ ∞ (volume : Measure ℝ)
private lemma add_re_pos_ne_zero {s b : ℂ} (hs : 0 ≤ s.re) (hb : 0 < b.re) : s + b ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
private lemma one_add_re_pos_ne_zero {b : ℂ} (hb : 0 < b.re) : 1 + b ≠ 0 :=
  add_re_pos_ne_zero zero_le_one hb
private lemma I_mul_add_ne_zero (a : ℂ) (ha : 0 < a.re) (y : ℝ) : Complex.I * (y : ℂ) + a ≠ 0 :=
  add_re_pos_ne_zero (by simp) ha
private lemma add_I_mul_ne_zero (a : ℂ) (ha : 0 < a.re) (y : ℝ) : a + Complex.I * (y : ℂ) ≠ 0 := by
  rw [add_comm]; exact I_mul_add_ne_zero a ha y
private lemma sub_I_mul_ne_zero (a : ℂ) (ha : 0 < a.re) (y : ℝ) : a - Complex.I * (y : ℂ) ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
private lemma star_add_I_mul (a : ℂ) (y : ℝ) (ha : star a = a := by simp [Complex.star_def]) :
    star (a + Complex.I * (y : ℂ)) = a - Complex.I * (y : ℂ) := by simp [ha, sub_eq_add_neg]
private lemma star_I_mul_add (a : ℂ) (y : ℝ) (ha : star a = a := by simp [Complex.star_def]) :
    star (Complex.I * (y : ℂ) + a) = a - Complex.I * (y : ℂ) := by
  simp [ha, sub_eq_add_neg, add_comm]
private lemma star_sub_I_mul (a : ℂ) (y : ℝ) (ha : star a = a := by simp [Complex.star_def]) :
    star (a - Complex.I * (y : ℂ)) = a + Complex.I * (y : ℂ) := by simp [ha, sub_neg_eq_add]
private lemma norm_sub_one_div_add_one_lt_one {b : ℂ} (hb : 0 < b.re) :
    ‖(b - 1) / (b + 1)‖ < 1 := by
  have hb1 : b + 1 ≠ 0 := by rw [add_comm]; exact one_add_re_pos_ne_zero hb
  have hsq : ‖b - 1‖ ^ 2 < ‖b + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; linarith
  have hlt : ‖b - 1‖ < ‖b + 1‖ := by nlinarith [norm_nonneg (b - 1), norm_nonneg (b + 1)]
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hb1)]; exact hlt
private lemma halfPlaneToeplitz_one_apply (g : HalfPlaneHardy) :
    halfPlaneToeplitz (1 : LinfR) g = g := by
  rw [halfPlaneToeplitz_one, ContinuousLinearMap.id_apply]
private lemma halfPlaneToeplitz_add_symbol (a b : LinfR) (g : HalfPlaneHardy) :
    halfPlaneToeplitz (a + b) g = halfPlaneToeplitz a g + halfPlaneToeplitz b g := by
  rw [halfPlaneToeplitz_apply, halfPlaneToeplitz_apply, halfPlaneToeplitz_apply,
    map_add, map_add, add_apply, map_add]
private lemma halfPlaneToeplitz_smul_symbol (c : ℂ) (a : LinfR) (g : HalfPlaneHardy) :
    halfPlaneToeplitz (c • a) g = c • halfPlaneToeplitz a g := by
  rw [halfPlaneToeplitz_apply, halfPlaneToeplitz_apply, map_smul, map_smul, smul_apply, map_smul]
/-! ### Rational Cayley $H^\infty(\mathbb{C}_+)$ Multipliers -/
section RationalCayleyMultipliers

/-- The rational $H^\infty(\mathbb{C}_+)$ multiplier representing $s \mapsto (s + a)/(1 + s)$,
constructed as $\frac{a + 1}{2} \cdot 1 + \frac{a - 1}{2} \cdot \frac{1 - s}{1 + s}$. -/
def halfPlaneShiftFactor (a : ℂ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  ((a + 1) / 2 : ℂ) • (1 : Lp ℂ ∞ (volume : Measure ℝ)) +
    ((a - 1) / 2 : ℂ) • halfPlaneCayleyInner

/-- Definitional formula for `halfPlaneShiftFactor`. -/
theorem halfPlaneShiftFactor_def (a : ℂ) :
    halfPlaneShiftFactor a = ((a + 1) / 2 : ℂ) • (1 : Lp ℂ ∞ (volume : Measure ℝ)) +
      ((a - 1) / 2 : ℂ) • halfPlaneCayleyInner := by rfl

/-- Every `halfPlaneShiftFactor a` belongs to `Hardy.halfPlaneMultiplierAlgebra`. -/
theorem halfPlaneShiftFactor_mem_halfPlaneMultiplierAlgebra (a : ℂ) :
    halfPlaneShiftFactor a ∈ halfPlaneMultiplierAlgebra :=
  add_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _
      ((isHalfPlaneInnerMultiplier_def _).mp isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).1 _)

/-- Almost-everywhere boundary formula for `halfPlaneShiftFactor a` on $\mathbb{R}$. -/
theorem ae_halfPlaneShiftFactor (a : ℂ) :
    (halfPlaneShiftFactor a : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (Complex.I * (y : ℂ) + a) / (1 + Complex.I * (y : ℂ)) := by
  let c₁ : ℂ := (a + 1) / 2; let c₂ : ℂ := (a - 1) / 2
  filter_upwards [Lp.coeFn_add (c₁ • (1 : LinfR)) (c₂ • halfPlaneCayleyInner),
    Lp.coeFn_smul c₁ (1 : LinfR), Lp.coeFn_one (E := ℂ) (μ := volume),
    Lp.coeFn_smul c₂ halfPlaneCayleyInner, ae_halfPlaneCayleyInner] with y hadd hs1 h1 hs2 hc
  rw [halfPlaneShiftFactor_def]
  change (c₁ • (1 : LinfR) + c₂ • halfPlaneCayleyInner) y = _
  rw [hadd, Pi.add_apply, hs1, Pi.smul_apply, h1, Pi.one_apply, hs2, Pi.smul_apply, hc,
    smul_eq_mul, smul_eq_mul, mul_one]
  dsimp only [c₁, c₂]; field_simp [one_add_I_mul_ne_zero y]; ring

/-- Interior $\mathbb{C}_+$ action of `halfPlaneToeplitz (halfPlaneShiftFactor a)`. -/
theorem halfPlaneFunction_halfPlaneToeplitz_halfPlaneShiftFactor (a : ℂ) (g : HalfPlaneHardy)
    {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (halfPlaneShiftFactor a) g).halfPlaneFunction s =
      ((s + a) / (1 + s)) * g.halfPlaneFunction s := by
  rw [halfPlaneShiftFactor_def, halfPlaneToeplitz_add_symbol, halfPlaneToeplitz_smul_symbol,
    halfPlaneToeplitz_smul_symbol, halfPlaneToeplitz_one_apply,
    HalfPlaneHardy.halfPlaneFunction_add _ _ hs, HalfPlaneHardy.halfPlaneFunction_smul,
    HalfPlaneHardy.halfPlaneFunction_smul,
    halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner g hs]
  field_simp [one_add_ne_zero_of_re_pos hs]; ring

private def diskShiftUnit {b : ℂ} (hb : 0 < b.re) : (↥hardyMultiplierAlgebra)ˣ :=
  let x : ↥hardyMultiplierAlgebra :=
    ⟨(-((b - 1) / (b + 1))) • fourierLp (T := 1) ∞ 1,
      Subalgebra.smul_mem _ (isInnerMultiplier_fourierLp_natCast 1).mem_hardyMultiplierAlgebra _⟩
  have hx : ‖x‖ < 1 := by
    change ‖(-((b - 1) / (b + 1))) • fourierLp (T := 1) ∞ 1‖ < 1
    calc ‖(-((b - 1) / (b + 1))) • fourierLp (T := 1) ∞ 1‖
        ≤ ‖-((b - 1) / (b + 1))‖ * ‖fourierLp (T := 1) ∞ 1‖ := norm_smul_le _ _
      _ = ‖(b - 1) / (b + 1)‖ * 1 := by
          rw [norm_neg]
          simp
      _ < 1 := by rw [mul_one]; exact norm_sub_one_div_add_one_lt_one hb
  (isUnit_one_sub_of_norm_lt_one hx).unit

private def diskInvShift (b : ℂ) (hb : 0 < b.re) : LinfT :=
  (2 / (b + 1) : ℂ) • ((diskShiftUnit hb)⁻¹).1.1

private lemma diskInvShift_mem {b : ℂ} (hb : 0 < b.re) :
    diskInvShift b hb ∈ hardyMultiplierAlgebra :=
  Subalgebra.smul_mem _ ((diskShiftUnit hb)⁻¹).1.2 _

private lemma diskShiftFactor_mul_diskInvShift {b : ℂ} (hb : 0 < b.re) :
    (((b + 1) / 2 : ℂ) • (1 : LinfT) + ((b - 1) / 2 : ℂ) • fourierLp (T := 1) ∞ 1) *
      diskInvShift b hb = 1 := by
  have hb1 : b + 1 ≠ 0 := by rw [add_comm]; exact one_add_re_pos_ne_zero hb
  have hunit : (1 + ((b - 1) / (b + 1) : ℂ) • fourierLp (T := 1) ∞ 1) *
      ((diskShiftUnit hb)⁻¹).1.1 = 1 := by
    have hmul := congrArg (fun u : ↥hardyMultiplierAlgebra ↦ u.1)
      (Units.mul_inv (diskShiftUnit hb))
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, show ((diskShiftUnit hb : ↥hardyMultiplierAlgebra) :
        LinfT) = 1 + ((b - 1) / (b + 1) : ℂ) • fourierLp (T := 1) ∞ 1 by
      dsimp only [diskShiftUnit]
      rw [IsUnit.unit_spec, Subalgebra.coe_sub, Subalgebra.coe_one]
      simp [sub_eq_add_neg, neg_smul]] at hmul
    exact hmul
  have hfac : ((b + 1) / 2 : ℂ) • (1 : LinfT) + ((b - 1) / 2 : ℂ) • fourierLp (T := 1) ∞ 1 =
      ((b + 1) / 2 : ℂ) • (1 + ((b - 1) / (b + 1) : ℂ) • fourierLp (T := 1) ∞ 1) := by
    rw [smul_add, smul_smul]; congr 2; field_simp [hb1]
  rw [hfac, diskInvShift, smul_mul_smul_comm, hunit,
    show ((b + 1) / 2 : ℂ) * (2 / (b + 1)) = 1 by field_simp [hb1], one_smul]

/-- The rational $H^\infty(\mathbb{C}_+)$ multiplier representing $s \mapsto (1 + s)/(s + b)$
for $\mathrm{Re}\,b > 0$ (and $0$ otherwise), lifted from `hardyMultiplierAlgebra` via
`isUnit_one_sub_of_norm_lt_one` and `cayleyLinfEquiv`. -/
def halfPlaneInvShift (b : ℂ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  if hb : 0 < b.re then cayleyLinfEquiv (diskInvShift b hb) else 0

/-- Membership of `halfPlaneInvShift b` in `Hardy.halfPlaneMultiplierAlgebra` when
$\mathrm{Re}\,b > 0$. -/
theorem halfPlaneInvShift_mem_halfPlaneMultiplierAlgebra {b : ℂ} (hb : 0 < b.re) :
    halfPlaneInvShift b ∈ halfPlaneMultiplierAlgebra := by
  simp only [halfPlaneInvShift, hb, ↓reduceDIte, mem_halfPlaneMultiplierAlgebra_iff,
    cayleyLinfEquiv.symm_apply_apply]
  exact diskInvShift_mem hb

/-- Inverse identity `halfPlaneShiftFactor b * halfPlaneInvShift b = 1` for $\mathrm{Re}\,b > 0$.
-/
@[simp]
theorem halfPlaneShiftFactor_mul_halfPlaneInvShift {b : ℂ} (hb : 0 < b.re) :
    halfPlaneShiftFactor b * halfPlaneInvShift b = 1 := by
  apply cayleyLinfEquiv.symm.injective
  simp only [cayleyLinfEquiv_symm_mul, cayleyLinfEquiv_symm_one, halfPlaneShiftFactor_def,
    halfPlaneInvShift, hb, ↓reduceDIte, map_add, map_smul,
    cayleyLinfEquiv_symm_halfPlaneCayleyInner, cayleyLinfEquiv.symm_apply_apply]
  exact diskShiftFactor_mul_diskInvShift hb

/-- Inverse identity `halfPlaneInvShift b * halfPlaneShiftFactor b = 1` for $\mathrm{Re}\,b > 0$.
-/
@[simp]
theorem halfPlaneInvShift_mul_halfPlaneShiftFactor {b : ℂ} (hb : 0 < b.re) :
    halfPlaneInvShift b * halfPlaneShiftFactor b = 1 := by
  rw [mul_comm, halfPlaneShiftFactor_mul_halfPlaneInvShift hb]

/-- Almost-everywhere boundary formula for `halfPlaneInvShift b` on $\mathbb{R}$ when
$\mathrm{Re}\,b > 0$. -/
theorem ae_halfPlaneInvShift {b : ℂ} (hb : 0 < b.re) :
    (halfPlaneInvShift b : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (1 + Complex.I * (y : ℂ)) / (Complex.I * (y : ℂ) + b) := by
  have hmul := halfPlaneShiftFactor_mul_halfPlaneInvShift hb
  filter_upwards [Lp.coeFn_mul (halfPlaneShiftFactor b) (halfPlaneInvShift b),
    Lp.coeFn_one (E := ℂ) (μ := volume), ae_halfPlaneShiftFactor b] with y hm h1 hsf
  have hpt := congrFun (congrArg (fun u : LinfR ↦ (u : ℝ → ℂ)) hmul) y
  rw [hm, Pi.mul_apply, h1, Pi.one_apply, hsf] at hpt
  calc (halfPlaneInvShift b : ℝ → ℂ) y
      = ((1 + Complex.I * (y : ℂ)) / (Complex.I * (y : ℂ) + b)) *
          (((Complex.I * (y : ℂ) + b) / (1 + Complex.I * (y : ℂ))) *
            (halfPlaneInvShift b : ℝ → ℂ) y) := by
          field_simp [I_mul_add_ne_zero b hb y, one_add_I_mul_ne_zero y]
    _ = (1 + Complex.I * (y : ℂ)) / (Complex.I * (y : ℂ) + b) := by rw [hpt, mul_one]

/-- Interior $\mathbb{C}_+$ action of `halfPlaneToeplitz (halfPlaneInvShift b)` for
$\mathrm{Re}\,b > 0$. -/
theorem halfPlaneFunction_halfPlaneToeplitz_halfPlaneInvShift {b : ℂ} (hb : 0 < b.re)
    (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (halfPlaneInvShift b) g).halfPlaneFunction s =
      ((1 + s) / (s + b)) * g.halfPlaneFunction s := by
  have hcomp := DFunLike.congr_fun
    (halfPlaneToeplitz_comp_of_mem (halfPlaneShiftFactor b)
      (halfPlaneInvShift_mem_halfPlaneMultiplierAlgebra hb)) g
  rw [ContinuousLinearMap.comp_apply, halfPlaneShiftFactor_mul_halfPlaneInvShift hb,
    halfPlaneToeplitz_one_apply] at hcomp
  have hpt := congrArg (fun f : HalfPlaneHardy ↦ f.halfPlaneFunction s) hcomp
  rw [halfPlaneFunction_halfPlaneToeplitz_halfPlaneShiftFactor b _ hs] at hpt
  calc (halfPlaneToeplitz (halfPlaneInvShift b) g).halfPlaneFunction s
      = ((1 + s) / (s + b)) * (((s + b) / (1 + s)) *
          (halfPlaneToeplitz (halfPlaneInvShift b) g).halfPlaneFunction s) := by
          field_simp [add_re_pos_ne_zero hs.le hb, one_add_ne_zero_of_re_pos hs]
    _ = ((1 + s) / (s + b)) * g.halfPlaneFunction s := by rw [hpt]

/-- The rational $H^\infty(\mathbb{C}_+)$ multiplier representing $s \mapsto (s + a)/(s + b)$
for $\mathrm{Re}\,b > 0$. -/
def halfPlaneRatRatio (a b : ℂ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  halfPlaneShiftFactor a * halfPlaneInvShift b

/-- Definitional formula for `halfPlaneRatRatio`. -/
theorem halfPlaneRatRatio_def (a b : ℂ) :
    halfPlaneRatRatio a b = halfPlaneShiftFactor a * halfPlaneInvShift b := by rfl

/-- When $\mathrm{Re}\,b > 0$, `halfPlaneRatRatio a b` belongs to
`Hardy.halfPlaneMultiplierAlgebra`. -/
theorem halfPlaneRatRatio_mem_halfPlaneMultiplierAlgebra (a : ℂ) {b : ℂ} (hb : 0 < b.re) :
    halfPlaneRatRatio a b ∈ halfPlaneMultiplierAlgebra :=
  mul_mem (halfPlaneShiftFactor_mem_halfPlaneMultiplierAlgebra a)
    (halfPlaneInvShift_mem_halfPlaneMultiplierAlgebra hb)

/-- Invertibility of `halfPlaneRatRatio a b` in $L^\infty(\mathbb{R})$ when $\mathrm{Re}\,a > 0$
and $\mathrm{Re}\,b > 0$. -/
@[simp]
theorem halfPlaneRatRatio_mul_symm {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    halfPlaneRatRatio a b * halfPlaneRatRatio b a = 1 := by
  rw [halfPlaneRatRatio_def, halfPlaneRatRatio_def]
  calc (halfPlaneShiftFactor a * halfPlaneInvShift b) *
        (halfPlaneShiftFactor b * halfPlaneInvShift a)
      = (halfPlaneShiftFactor a * halfPlaneInvShift a) *
          (halfPlaneShiftFactor b * halfPlaneInvShift b) := by ring
    _ = 1 := by
          rw [halfPlaneShiftFactor_mul_halfPlaneInvShift ha,
            halfPlaneShiftFactor_mul_halfPlaneInvShift hb, one_mul]

/-- `halfPlaneRatRatio a b` is a unit in $L^\infty(\mathbb{R})$ when $\mathrm{Re}\,a > 0$ and
$\mathrm{Re}\,b > 0$. -/
theorem isUnit_halfPlaneRatRatio {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IsUnit (halfPlaneRatRatio a b) :=
  ⟨⟨halfPlaneRatRatio a b, halfPlaneRatRatio b a, halfPlaneRatRatio_mul_symm ha hb,
    halfPlaneRatRatio_mul_symm hb ha⟩, rfl⟩

/-- Almost-everywhere boundary formula for `halfPlaneRatRatio a b` on $\mathbb{R}$ when
$\mathrm{Re}\,b > 0$. -/
theorem ae_halfPlaneRatRatio (a : ℂ) {b : ℂ} (hb : 0 < b.re) :
    (halfPlaneRatRatio a b : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (Complex.I * (y : ℂ) + a) / (Complex.I * (y : ℂ) + b) := by
  rw [halfPlaneRatRatio_def]
  filter_upwards [Lp.coeFn_mul (halfPlaneShiftFactor a) (halfPlaneInvShift b),
    ae_halfPlaneShiftFactor a, ae_halfPlaneInvShift hb] with y hm hsa hib
  rw [hm, Pi.mul_apply, hsa, hib]
  field_simp [one_add_I_mul_ne_zero y, I_mul_add_ne_zero b hb y]

/-- Interior $\mathbb{C}_+$ action of `halfPlaneToeplitz (halfPlaneRatRatio a b)` when
$\mathrm{Re}\,b > 0$. -/
theorem halfPlaneFunction_halfPlaneToeplitz_halfPlaneRatRatio (a : ℂ) {b : ℂ} (hb : 0 < b.re)
    (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (halfPlaneRatRatio a b) g).halfPlaneFunction s =
      ((s + a) / (s + b)) * g.halfPlaneFunction s := by
  have hcomp := DFunLike.congr_fun
    (halfPlaneToeplitz_comp_of_mem (halfPlaneShiftFactor a)
      (halfPlaneInvShift_mem_halfPlaneMultiplierAlgebra hb)) g
  rw [halfPlaneRatRatio_def, ← hcomp, ContinuousLinearMap.comp_apply,
    halfPlaneFunction_halfPlaneToeplitz_halfPlaneShiftFactor a _ hs,
    halfPlaneFunction_halfPlaneToeplitz_halfPlaneInvShift hb g hs]
  field_simp [one_add_ne_zero_of_re_pos hs, add_re_pos_ne_zero hs.le hb]

/-- For $c > 0$, the Cayley center $(1 - c)/(1 + c)$ lies in the open unit disc $B(0, 1)$. -/
theorem halfPlaneBlaschkeCenter_mem_ball {c : ℝ} (hc : 0 < c) :
    (1 - (c : ℂ)) / (1 + (c : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff,
    show (1 - (c : ℂ)) / (1 + (c : ℂ)) = ((c : ℂ) - 1) * (-1) / ((c : ℂ) + 1) by ring,
    norm_div, norm_mul, norm_neg, norm_one, mul_one, ← norm_div]
  exact norm_sub_one_div_add_one_lt_one (by rw [Complex.ofReal_re]; exact hc)

/-- The elementary half-plane Blaschke factor $s \mapsto (c - s)/(c + s)$ for $c > 0$, defined
via `Hardy.diskAutomorphismMultiplier`. -/
def halfPlaneBlaschkeFactor (c : ℝ) (hc : 0 < c) : Lp ℂ ∞ (volume : Measure ℝ) :=
  cayleyLinfEquiv
    (diskAutomorphismMultiplier (-1)
      ⟨(1 - (c : ℂ)) / (1 + (c : ℂ)), halfPlaneBlaschkeCenter_mem_ball hc⟩)

/-- Definitional formula for `halfPlaneBlaschkeFactor`. -/
theorem halfPlaneBlaschkeFactor_def (c : ℝ) (hc : 0 < c) :
    halfPlaneBlaschkeFactor c hc = cayleyLinfEquiv
      (diskAutomorphismMultiplier (-1)
        ⟨(1 - (c : ℂ)) / (1 + (c : ℂ)), halfPlaneBlaschkeCenter_mem_ball hc⟩) := by rfl

/-- Under `cayleyLinfEquiv.symm`, `halfPlaneBlaschkeFactor c hc` equals the disc automorphism
multiplier with parameter $u = -1$ and center $(1 - c)/(1 + c)$. -/
@[simp]
theorem cayleyLinfEquiv_symm_halfPlaneBlaschkeFactor (c : ℝ) (hc : 0 < c) :
    cayleyLinfEquiv.symm (halfPlaneBlaschkeFactor c hc) = diskAutomorphismMultiplier (-1)
      ⟨(1 - (c : ℂ)) / (1 + (c : ℂ)), halfPlaneBlaschkeCenter_mem_ball hc⟩ :=
  cayleyLinfEquiv.symm_apply_apply _

/-- Every `halfPlaneBlaschkeFactor c hc` ($c > 0$) is a half-plane inner multiplier. -/
theorem isHalfPlaneInnerMultiplier_halfPlaneBlaschkeFactor (c : ℝ) (hc : 0 < c) :
    IsHalfPlaneInnerMultiplier (halfPlaneBlaschkeFactor c hc) := by
  rw [isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_halfPlaneBlaschkeFactor]
  exact isInnerMultiplier_diskAutomorphismMultiplier _ _

/-- Almost-everywhere boundary formula for `halfPlaneBlaschkeFactor c hc` on $\mathbb{R}$. -/
theorem ae_halfPlaneBlaschkeFactor (c : ℝ) (hc : 0 < c) :
    (halfPlaneBlaschkeFactor c hc : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ((c : ℂ) - Complex.I * (y : ℂ)) / ((c : ℂ) + Complex.I * (y : ℂ)) := by
  let a : Metric.ball (0 : ℂ) 1 :=
    ⟨(1 - (c : ℂ)) / (1 + (c : ℂ)), halfPlaneBlaschkeCenter_mem_ball hc⟩
  filter_upwards [cayleyLinfEquiv_ae (diskAutomorphismMultiplier (-1) a),
    ae_comp_cayleyRealToCircle_iff.mpr (coeFn_diskAutomorphismMultiplier_ae (-1) a)]
    with y hy1 hy2
  rw [halfPlaneBlaschkeFactor_def, hy1, hy2, toCircle_cayleyRealToCircle,
    diskAutomorphism_def, cayleyHalfPlaneToDisk_def, Circle.coe_neg, Circle.coe_one]
  dsimp only [a]
  rw [show starRingEnd ℂ ((1 - (c : ℂ)) / (1 + (c : ℂ))) = (1 - (c : ℂ)) / (1 + (c : ℂ)) by
    simp only [map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal]]
  have h1c : 1 + (c : ℂ) ≠ 0 := one_add_re_pos_ne_zero (by simpa using hc)
  have hiy1 : 1 + Complex.I * (y : ℂ) ≠ 0 := one_add_I_mul_ne_zero y
  have hnum : (1 - (c : ℂ)) / (1 + (c : ℂ)) -
      (1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ)) =
      2 * (Complex.I * (y : ℂ) - (c : ℂ)) / ((1 + (c : ℂ)) * (1 + Complex.I * (y : ℂ))) := by
    field_simp [h1c, hiy1]; ring
  have hden : 1 - (1 - (c : ℂ)) / (1 + (c : ℂ)) *
      ((1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ))) =
      2 * ((c : ℂ) + Complex.I * (y : ℂ)) / ((1 + (c : ℂ)) * (1 + Complex.I * (y : ℂ))) := by
    field_simp [h1c, hiy1]; ring
  rw [hnum, hden]; field_simp [h1c, hiy1, add_I_mul_ne_zero c (by simpa using hc) y]; ring

/-- Identification `halfPlaneBlaschkeFactor c hc = (-1) • halfPlaneRatRatio (-c) c`. -/
theorem halfPlaneBlaschkeFactor_eq_neg_halfPlaneRatRatio (c : ℝ) (hc : 0 < c) :
    halfPlaneBlaschkeFactor c hc = (-1 : ℂ) • halfPlaneRatRatio (-(c : ℂ)) (c : ℂ) := by
  apply Lp.ext
  filter_upwards [ae_halfPlaneBlaschkeFactor c hc,
    Lp.coeFn_smul (-1 : ℂ) (halfPlaneRatRatio (-(c : ℂ)) (c : ℂ)),
    ae_halfPlaneRatRatio (-(c : ℂ)) (b := (c : ℂ)) (by simpa using hc)] with y hb hsm hr
  rw [hb, hsm, Pi.smul_apply, hr, smul_eq_mul]
  field_simp [add_I_mul_ne_zero c (by simpa using hc) y, I_mul_add_ne_zero c (by simpa using hc) y]
  ring

/-- Interior $\mathbb{C}_+$ action of `halfPlaneToeplitz (halfPlaneBlaschkeFactor c hc)`. -/
theorem halfPlaneFunction_halfPlaneToeplitz_halfPlaneBlaschkeFactor (c : ℝ) (hc : 0 < c)
    (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (halfPlaneBlaschkeFactor c hc) g).halfPlaneFunction s =
      (((c : ℂ) - s) / ((c : ℂ) + s)) * g.halfPlaneFunction s := by
  rw [halfPlaneBlaschkeFactor_eq_neg_halfPlaneRatRatio c hc, halfPlaneToeplitz_smul_symbol,
    HalfPlaneHardy.halfPlaneFunction_smul,
    halfPlaneFunction_halfPlaneToeplitz_halfPlaneRatRatio (-(c : ℂ)) (by simpa using hc) g hs]
  have hcs : (c : ℂ) + s ≠ 0 := by rw [add_comm]; exact add_re_pos_ne_zero hs.le (by simpa using hc)
  have hsc : s + (c : ℂ) ≠ 0 := by rwa [add_comm]
  field_simp [hcs, hsc]; ring

end RationalCayleyMultipliers

/-! ### Proposition 3.11 (`\label{prop G}`, `main.tex:386–390`) -/

section Proposition311

/-- For every $n \in \mathbb{N}$ and $\delta > 0$, `halfPlaneModelSpace (halfPlaneModelInner n δ)`
is nontrivial. -/
theorem halfPlaneModelSpace_halfPlaneModelInner_ne_bot (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneModelSpace (halfPlaneModelInner n δ) ≠ ⊥ := by
  rw [← halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace_halfPlaneModelInner n hδ]
  intro hbot
  have h0 : halfPlaneRationalPower 0 ∈ (⊥ : Submodule ℂ HalfPlaneHardy) :=
    hbot ▸ halfPlaneRationalPower_mem_halfPlaneSpanN hδ (Nat.zero_le n)
  exact halfPlaneRationalPower_zero_ne_zero ((Submodule.mem_bot ℂ).mp h0)

/-- Image formula $N(G(s)/(1 + s)^{n+1}) = G K_{\theta_{n,\delta}}$ for invertible
$G \in H^\infty(\mathbb{C}_+)$. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_halfPlaneModelSpace
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {G G_inv : Lp ℂ ∞ (volume : Measure ℝ)}
    (hG : G ∈ halfPlaneMultiplierAlgebra) (hGG : G * G_inv = 1) :
    halfPlaneSpanN δ (halfPlaneToeplitz G (halfPlaneRationalPower n)) =
      (halfPlaneModelSpace (halfPlaneModelInner n δ)).map
        (halfPlaneToeplitz G).toLinearMap := by
  have hu : IsUnit G := ⟨⟨G, G_inv, hGG, mul_comm G G_inv ▸ hGG⟩, rfl⟩
  rw [halfPlaneSpanN_halfPlaneToeplitz_of_isUnit hG hu,
    halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace_halfPlaneModelInner n hδ]

/-- **Proposition 3.11** (`\label{prop G}`, `main.tex:386–390`): for invertible
$G \in H^\infty(\mathbb{C}_+)$ and $h \in L^\infty(\mathbb{R})$,
$N(G(s)/(1 + s)^{n+1}) = \ker T_h$ if and only if $G \in \mathcal{C}(K_{\theta_{n,\delta}})$,
$G^{-1} \in \mathcal{C}(\ker T_h)$, and $h = \overline{\theta_{n,\delta}} (\overline{G}/G)
(\overline{q}/\overline{p})$ a.e. for some outer $p, q \in H^2(\mathbb{C}_+)$. -/
theorem prop_rational_invertible_ker_toeplitz_iff
    {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {G G_inv : Lp ℂ ∞ (volume : Measure ℝ)}
    (hG : G ∈ halfPlaneMultiplierAlgebra) (hG_inv : G_inv ∈ halfPlaneMultiplierAlgebra)
    (hGG : G * G_inv = 1) (h : Lp ℂ ∞ (volume : Measure ℝ)) :
    halfPlaneSpanN δ (halfPlaneToeplitz G (halfPlaneRationalPower n)) =
        LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) ↔
      IsHalfPlaneCarlesonMultiplierFor (G : ℝ → ℂ)
          (halfPlaneModelSpace (halfPlaneModelInner n δ)) ∧
        IsHalfPlaneCarlesonMultiplierFor (fun y ↦ (G y)⁻¹)
          (LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)) ∧
        ∃ p q : HalfPlaneHardy, IsOuterHalfPlane p ∧ IsOuterHalfPlane q ∧
          ∀ᵐ y : ℝ ∂volume,
            h y = star (halfPlaneModelInner n δ y) * (star (G y) / G y) *
              (star ((q : Lp ℂ 2 (volume : Measure ℝ)) y) /
                star ((p : Lp ℂ 2 (volume : Measure ℝ)) y)) := by
  rw [halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_halfPlaneModelSpace n hδ hG hGG]
  exact mul_ker_halfPlaneToeplitz_eq_iff_of_isUnit_multiplier hG ⟨G_inv, hG_inv, hGG⟩
    (isHalfPlaneInnerMultiplier_halfPlaneModelInner n hδ.le)
    (halfPlaneModelSpace_halfPlaneModelInner_ne_bot n hδ)

/-- Sufficient criterion for Proposition 3.11: if $G, G^{-1} \in H^\infty(\mathbb{C}_+)$ with
$G G^{-1} = 1$, $p, q \in H^2(\mathbb{C}_+)$ are outer, and $h = \overline{\theta_{n,\delta}}
(\overline{G}/G) (\overline{q}/\overline{p})$ a.e., then Carleson bounds hold automatically and
$N(G(s)/(1 + s)^{n+1}) = \ker T_h$. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_ker_of_ae
    {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {G G_inv h : Lp ℂ ∞ (volume : Measure ℝ)}
    (hG : G ∈ halfPlaneMultiplierAlgebra) (hG_inv : G_inv ∈ halfPlaneMultiplierAlgebra)
    (hGG : G * G_inv = 1) {p q : HalfPlaneHardy} (hp : IsOuterHalfPlane p)
    (hq : IsOuterHalfPlane q)
    (hh : ∀ᵐ y : ℝ ∂volume,
      h y = star (halfPlaneModelInner n δ y) * (star (G y) / G y) *
        (star ((q : Lp ℂ 2 (volume : Measure ℝ)) y) /
          star ((p : Lp ℂ 2 (volume : Measure ℝ)) y))) :
    halfPlaneSpanN δ (halfPlaneToeplitz G (halfPlaneRationalPower n)) =
      LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) :=
  (prop_rational_invertible_ker_toeplitz_iff hδ hG hG_inv hGG h).mpr
    ⟨isHalfPlaneCarlesonMultiplierFor_coeFn_Linf G _,
      isHalfPlaneCarlesonMultiplierFor_inv_of_mul_eq_one hGG _, p, q, hp, hq, hh⟩

end Proposition311

/-! ### Example 3.12 (`\label{exm invert}`, `\label{M123}`, `main.tex:392–403`) -/

section Example312

/-- Invertible rational multiplier $G(s) = (s + 3)/(s + 2)$ of Example 3.12. -/
def ex312Multiplier : Lp ℂ ∞ (volume : Measure ℝ) := halfPlaneRatRatio 3 2
/-- Multiplicative inverse $G^{-1}(s) = (s + 2)/(s + 3)$ of `ex312Multiplier`. -/
def ex312Inverse : Lp ℂ ∞ (volume : Measure ℝ) := halfPlaneRatRatio 2 3
/-- Cyclic generator $\frac{s + 3}{(1 + s)(s + 2)} \in H^2(\mathbb{C}_+)$ of Example 3.12. -/
def ex312Gen : HalfPlaneHardy := halfPlaneToeplitz ex312Multiplier (halfPlaneRationalPower 0)
/-- Definitional formula for `ex312Multiplier`. -/
theorem ex312Multiplier_def : ex312Multiplier = halfPlaneRatRatio 3 2 := by rfl
/-- Definitional formula for `ex312Inverse`. -/
theorem ex312Inverse_def : ex312Inverse = halfPlaneRatRatio 2 3 := by rfl
/-- Definitional formula for `ex312Gen`. -/
theorem ex312Gen_def :
    ex312Gen = halfPlaneToeplitz ex312Multiplier (halfPlaneRationalPower 0) := by rfl
/-- Holomorphic evaluation `ex312Gen.halfPlaneFunction s = (s + 3) / ((1 + s) * (s + 2))` on
$\mathbb{C}_+$. -/
theorem halfPlaneFunction_ex312Gen {s : ℂ} (hs : 0 < s.re) :
    ex312Gen.halfPlaneFunction s = (s + 3) / ((1 + s) * (s + 2)) := by
  rw [ex312Gen_def, ex312Multiplier_def,
    halfPlaneFunction_halfPlaneToeplitz_halfPlaneRatRatio 3 (by norm_num) _ hs,
    halfPlaneFunction_halfPlaneRationalPower 0 hs]
  simp only [zero_add, pow_one]
  field_simp [one_add_ne_zero_of_re_pos hs, add_re_pos_ne_zero hs.le (b := 2) (by norm_num)]
/-- First equality in Example 3.12: $N\left(\frac{s + 3}{(1 + s)(s + 2)}\right) = G K_\theta$
for $\theta = \mathrm{halfPlaneModelInner}\,0\,\delta$. -/
theorem halfPlaneSpanN_ex312Gen {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ ex312Gen =
      (halfPlaneModelSpace (halfPlaneModelInner 0 δ)).map
        (halfPlaneToeplitz ex312Multiplier).toLinearMap :=
  halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_halfPlaneModelSpace 0 hδ
    (halfPlaneRatRatio_mem_halfPlaneMultiplierAlgebra 3 (by norm_num))
    (halfPlaneRatRatio_mul_symm (a := 3) (b := 2) (by norm_num) (by norm_num))
/-- Non-model-space property in Example 3.12 (`\label{exm invert}`): for every $\delta > 0$ and
every half-plane inner multiplier $\psi$, `halfPlaneSpanN δ ex312Gen ≠ halfPlaneModelSpace ψ`. -/
theorem not_eq_halfPlaneModelSpace_ex312Gen {δ : ℝ} (hδ : 0 < δ) :
    ∀ ψ : Lp ℂ ∞ (volume : Measure ℝ), IsHalfPlaneInnerMultiplier ψ →
      halfPlaneSpanN δ ex312Gen ≠ halfPlaneModelSpace ψ := by
  intro ψ hψ heq
  rw [halfPlaneSpanN_ex312Gen hδ] at heq
  obtain ⟨θG, hθG_alg, _, hθG_ae, _⟩ := crofoot_halfPlaneModelSpace
    (isHalfPlaneInnerMultiplier_halfPlaneModelInner 0 hδ.le) hψ
    (halfPlaneModelSpace_halfPlaneModelInner_ne_bot 0 hδ)
    (halfPlaneRatRatio_mem_halfPlaneMultiplierAlgebra 3 (by norm_num))
    ⟨ex312Inverse, halfPlaneRatRatio_mem_halfPlaneMultiplierAlgebra 2 (by norm_num),
      halfPlaneRatRatio_mul_symm (a := 3) (b := 2) (by norm_num) (by norm_num)⟩ heq
  let b₃ : LinfR := halfPlaneBlaschkeFactor 3 (by norm_num)
  let b₂ : LinfR := halfPlaneBlaschkeFactor 2 (by norm_num)
  have hprod_eq : θG * b₃ = halfPlaneModelInner 0 δ * b₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul θG b₃, Lp.coeFn_mul (halfPlaneModelInner 0 δ) b₂, hθG_ae,
      ae_halfPlaneRatRatio 3 (b := 2) (by norm_num), ae_halfPlaneBlaschkeFactor 3 (by norm_num),
      ae_halfPlaneBlaschkeFactor 2 (by norm_num)] with y hm1 hm2 ht hG hb3 hb2
    rw [hm1, Pi.mul_apply, hm2, Pi.mul_apply, ht]
    change _ * ((b₃ : ℝ → ℂ) y) = _ * ((b₂ : ℝ → ℂ) y)
    rw [hG, hb3, hb2, star_div₀, star_I_mul_add 3 y, star_I_mul_add 2 y]
    simp only [Complex.ofReal_ofNat]
    field_simp [I_mul_add_ne_zero 2 (by norm_num) y, I_mul_add_ne_zero 3 (by norm_num) y,
      add_I_mul_ne_zero 2 (by norm_num) y, add_I_mul_ne_zero 3 (by norm_num) y,
      sub_I_mul_ne_zero 2 (by norm_num) y, sub_I_mul_ne_zero 3 (by norm_num) y]
    ring
  have hpull : cayleyLinfEquiv.symm θG * cayleyLinfEquiv.symm b₃ =
      cayleyLinfEquiv.symm (halfPlaneModelInner 0 δ) * cayleyLinfEquiv.symm b₂ := by
    rw [← cayleyLinfEquiv_symm_mul, ← cayleyLinfEquiv_symm_mul, hprod_eq]
  have hmul_disk {u v : LinfT} (hu : u ∈ hardyMultiplierAlgebra) (hv : v ∈ hardyMultiplierAlgebra)
      {z : ℂ} (hz : ‖z‖ < 1) : (toeplitz (u * v) (hardyBasis 0)).diskFunction z =
        (toeplitz u (hardyBasis 0)).diskFunction z *
          (toeplitz v (hardyBasis 0)).diskFunction z := by
    rw [← toeplitz_comp_of_analytic u v ((mem_hardyMultiplierAlgebra_iff v).mp hv),
      ContinuousLinearMap.comp_apply, diskFunction_toeplitz_apply hu _ hz]
  let z₀ : ℂ := -1 / 2
  have hz₀_lt : ‖z₀‖ < 1 := by
    rw [show z₀ = ((-1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hval := congrArg (fun a : LinfT ↦ (toeplitz a (hardyBasis 0)).diskFunction z₀) hpull
  rw [hmul_disk ((mem_halfPlaneMultiplierAlgebra_iff _).mp hθG_alg)
      ((mem_halfPlaneMultiplierAlgebra_iff _).mp
        ((isHalfPlaneInnerMultiplier_def _).mp
          (isHalfPlaneInnerMultiplier_halfPlaneBlaschkeFactor 3 (by norm_num))).1) hz₀_lt,
    hmul_disk ((mem_halfPlaneMultiplierAlgebra_iff _).mp
        ((isHalfPlaneInnerMultiplier_def _).mp
          (isHalfPlaneInnerMultiplier_halfPlaneModelInner 0 hδ.le)).1)
      ((mem_halfPlaneMultiplierAlgebra_iff _).mp
        ((isHalfPlaneInnerMultiplier_def _).mp
          (isHalfPlaneInnerMultiplier_halfPlaneBlaschkeFactor 2 (by norm_num))).1) hz₀_lt] at hval
  have hb₃_z0 : (toeplitz (cayleyLinfEquiv.symm b₃) (hardyBasis 0)).diskFunction z₀ = 0 := by
    dsimp only [b₃]
    rw [cayleyLinfEquiv_symm_halfPlaneBlaschkeFactor,
      diskFunction_toeplitz_diskAutomorphismMultiplier _ _ (mem_ball_zero_iff.mpr hz₀_lt)]
    have hz_eq : z₀ = ((1 - (3 : ℂ)) / (1 + (3 : ℂ))) := by dsimp only [z₀]; norm_num
    conv_lhs => arg 3; rw [hz_eq]
    exact diskAutomorphism_apply_center _ _
  have hb₂_z0 : (toeplitz (cayleyLinfEquiv.symm b₂) (hardyBasis 0)).diskFunction z₀ = -1 / 5 := by
    dsimp only [b₂]
    rw [cayleyLinfEquiv_symm_halfPlaneBlaschkeFactor,
      diskFunction_toeplitz_diskAutomorphismMultiplier _ _ (mem_ball_zero_iff.mpr hz₀_lt),
      diskAutomorphism_def, Circle.coe_neg, Circle.coe_one]
    dsimp only [z₀]; simp only [map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal]; norm_num
  have hmod_z0 : (toeplitz (cayleyLinfEquiv.symm (halfPlaneModelInner 0 δ))
      (hardyBasis 0)).diskFunction z₀ = z₀ * Complex.exp (-(δ : ℂ) * cayleyDiskToHalfPlane z₀) := by
    rw [halfPlaneModelInner_zero, cayleyLinfEquiv_symm_mul,
      cayleyLinfEquiv_symm_halfPlaneCayleyInner, cayleyLinfEquiv_symm_halfPlaneExpInner,
      hmul_disk ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one)
        (diskExpInner_spec hδ.le).1.mem_hardyMultiplierAlgebra hz₀_lt,
      toeplitz_fourierLp_one_hardyBasis, HardySpace.diskFunction_hardyBasis, pow_one,
      (diskExpInner_spec hδ.le).2 z₀ (mem_ball_zero_iff.mpr hz₀_lt)]
  rw [hb₃_z0, mul_zero, hb₂_z0, hmod_z0] at hval
  exact mul_ne_zero (mul_ne_zero (by dsimp [z₀]; norm_num) (Complex.exp_ne_zero _))
    (by norm_num : (-1 / 5 : ℂ) ≠ 0) hval.symm
/-- Canonical unimodular Toeplitz symbol for Example 3.12:
$h(s) = e^{\delta s} \frac{1 + s}{1 - s} \frac{2 + s}{2 - s} \frac{3 - s}{3 + s}$. -/
def ex312Symbol (δ : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  star (halfPlaneModelInner 0 δ) * (star ex312Multiplier * ex312Inverse)
/-- Definitional formula for `ex312Symbol`. -/
theorem ex312Symbol_def (δ : ℝ) :
    ex312Symbol δ =
      star (halfPlaneModelInner 0 δ) * (star ex312Multiplier * ex312Inverse) := by rfl
private lemma ae_ex312Symbol_core (δ : ℝ) :
    ∀ᵐ y : ℝ ∂volume, ex312Multiplier y ≠ 0 ∧
      ex312Symbol δ y =
        star (halfPlaneModelInner 0 δ y) * (star (ex312Multiplier y) / ex312Multiplier y) := by
  have hGG : ex312Multiplier * ex312Inverse = 1 :=
    halfPlaneRatRatio_mul_symm (a := 3) (b := 2) (by norm_num) (by norm_num)
  filter_upwards
    [Lp.coeFn_mul (star (halfPlaneModelInner 0 δ)) (star ex312Multiplier * ex312Inverse),
      Lp.coeFn_star (halfPlaneModelInner 0 δ), Lp.coeFn_mul (star ex312Multiplier) ex312Inverse,
      Lp.coeFn_star ex312Multiplier, Lp.coeFn_mul ex312Multiplier ex312Inverse,
      Lp.coeFn_one (E := ℂ) (μ := volume)] with y hm1 hsm hm2 hsg hmg h1
  have hpt := congrFun (congrArg (fun u : LinfR ↦ (u : ℝ → ℂ)) hGG) y
  rw [hmg, Pi.mul_apply, h1, Pi.one_apply] at hpt
  refine ⟨left_ne_zero_of_mul_eq_one hpt, ?_⟩
  rw [ex312Symbol_def, hm1, Pi.mul_apply, hsm, Pi.star_apply, hm2, Pi.mul_apply, hsg,
    Pi.star_apply, (inv_eq_of_mul_eq_one_right hpt).symm, div_eq_mul_inv]
private lemma ae_ex312Symbol_eq_ratio (δ : ℝ) :
    ∀ᵐ y : ℝ ∂volume, ex312Symbol δ y =
      star (halfPlaneModelInner 0 δ y) * (star (ex312Multiplier y) / ex312Multiplier y) *
        (star ((halfPlaneRationalPower 0 : L2R) y) /
          star ((halfPlaneRationalPower 0 : L2R) y)) := by
  filter_upwards [ae_ex312Symbol_core δ, ae_halfPlaneRationalPower 0] with y ⟨_, heq⟩ hr0
  have hr0_ne : ((halfPlaneRationalPower 0 : L2R) y) ≠ 0 := by
    rw [hr0, zero_add, pow_one]; exact one_div_ne_zero (one_add_I_mul_ne_zero y)
  rw [heq, div_self (star_ne_zero.mpr hr0_ne), mul_one]
/-- `ex312Symbol δ` is unimodular almost everywhere on $\mathbb{R}$ for $\delta \ge 0$. -/
theorem ae_norm_ex312Symbol {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᵐ y : ℝ ∂volume, ‖ex312Symbol δ y‖ = 1 := by
  have hθ1 := ((isHalfPlaneInnerMultiplier_def _).mp
    (isHalfPlaneInnerMultiplier_halfPlaneModelInner 0 hδ)).2
  filter_upwards [ae_ex312Symbol_core δ, hθ1] with y ⟨hG0, heq⟩ hθy
  rw [heq, norm_mul, norm_div, norm_star, norm_star, hθy, one_mul,
    div_self (norm_ne_zero_iff.mpr hG0)]
/-- Almost-everywhere product decomposition of `ex312Symbol δ` matching `main.tex:401`:
$\overline{\theta}\,\overline{G}/G = e^{\delta s} \frac{1 + s}{1 - s} \frac{2 + s}{2 - s}
\frac{3 - s}{3 + s}$. -/
theorem ae_ex312Symbol_eq (δ : ℝ) :
    ∀ᵐ y : ℝ ∂volume, ex312Symbol δ y =
      star (halfPlaneExpInner δ y) * star (halfPlaneCayleyInner y) *
        star (halfPlaneBlaschkeFactor 2 (by norm_num) y) *
        halfPlaneBlaschkeFactor 3 (by norm_num) y := by
  filter_upwards [ae_ex312Symbol_core δ,
    Lp.coeFn_mul halfPlaneCayleyInner (halfPlaneExpInner δ),
    ae_halfPlaneRatRatio 3 (b := 2) (by norm_num),
    ae_halfPlaneBlaschkeFactor 2 (by norm_num), ae_halfPlaneBlaschkeFactor 3 (by norm_num)]
    with y ⟨_, heq⟩ hmθ hG hb2 hb3
  rw [heq, halfPlaneModelInner_zero, hmθ, Pi.mul_apply, star_mul, ex312Multiplier_def, hG, hb2,
    hb3, star_div₀, star_I_mul_add 3 y, star_I_mul_add 2 y]
  simp only [Complex.ofReal_ofNat, star_div₀, star_sub_I_mul 2 y, star_add_I_mul 2 y]
  field_simp [add_I_mul_ne_zero 2 (by norm_num) y, add_I_mul_ne_zero 3 (by norm_num) y,
    I_mul_add_ne_zero 2 (by norm_num) y, I_mul_add_ne_zero 3 (by norm_num) y,
    sub_I_mul_ne_zero 2 (by norm_num) y, sub_I_mul_ne_zero 3 (by norm_num) y]
  ring
/-- Exact Toeplitz-kernel identification in Example 3.12 (`\label{M123}`):
$N((s + 3)/((1 + s)(s + 2))) = \ker T_{\mathrm{ex312Symbol}\,\delta}$ for $\delta > 0$. -/
theorem halfPlaneSpanN_ex312Gen_eq_ker_ex312Symbol {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ ex312Gen =
      LinearMap.ker (halfPlaneToeplitz (ex312Symbol δ) : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) :=
  halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_ker_of_ae hδ
    (halfPlaneRatRatio_mem_halfPlaneMultiplierAlgebra 3 (b := 2) (by norm_num))
    (halfPlaneRatRatio_mem_halfPlaneMultiplierAlgebra 2 (b := 3) (by norm_num))
    (halfPlaneRatRatio_mul_symm (a := 3) (b := 2) (by norm_num) (by norm_num))
    isOuterHalfPlane_halfPlaneRationalPower_zero isOuterHalfPlane_halfPlaneRationalPower_zero
    (ae_ex312Symbol_eq_ratio δ)
/-- **Example 3.12** (`\label{exm invert}`, `\label{M123}`, `main.tex:392–403`):
$N\left(\frac{s + 3}{(1 + s)(s + 2)}\right)$ is a Toeplitz kernel $\ker T_h$ with outer
$p, q \in H^2(\mathbb{C}_+)$ and unimodular symbol $h = \overline{\theta}\frac{\overline{G}}{G}
\frac{\overline{q}}{\overline{p}}$, while not a model space. -/
theorem exists_ker_toeplitz_ex312Gen {δ : ℝ} (hδ : 0 < δ) :
    ∃ p q : HalfPlaneHardy, IsOuterHalfPlane p ∧ IsOuterHalfPlane q ∧
      ∃ h : Lp ℂ ∞ (volume : Measure ℝ), (∀ᵐ y : ℝ ∂volume, ‖h y‖ = 1) ∧
        (∀ᵐ y : ℝ ∂volume,
          h y = star (halfPlaneModelInner 0 δ y) *
            (star (ex312Multiplier y) / ex312Multiplier y) *
            (star ((q : Lp ℂ 2 (volume : Measure ℝ)) y) /
              star ((p : Lp ℂ 2 (volume : Measure ℝ)) y))) ∧
        halfPlaneSpanN δ ex312Gen =
          LinearMap.ker (halfPlaneToeplitz h : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) :=
  ⟨halfPlaneRationalPower 0, halfPlaneRationalPower 0,
    isOuterHalfPlane_halfPlaneRationalPower_zero, isOuterHalfPlane_halfPlaneRationalPower_zero,
    ex312Symbol δ, ae_norm_ex312Symbol hδ.le, ae_ex312Symbol_eq_ratio δ,
    halfPlaneSpanN_ex312Gen_eq_ker_ex312Symbol hδ⟩
end Example312
/-! ### Example 3.13 (`\label{s+2n}`, `main.tex:405–413`) -/
section Example313
/-- Cyclic generator $\frac{1}{(1 + s)(s + 2)} = \frac{1 + s}{s + 2} \cdot \frac{1}{(1 + s)^2}
\in H^2(\mathbb{C}_+)$ of Example 3.13. -/
def ex313Gen : HalfPlaneHardy :=
  halfPlaneToeplitz (halfPlaneInvShift 2) (halfPlaneRationalPower 1)
/-- Definitional formula for `ex313Gen`. -/
theorem ex313Gen_def :
    ex313Gen = halfPlaneToeplitz (halfPlaneInvShift 2) (halfPlaneRationalPower 1) := by rfl
/-- Holomorphic evaluation `ex313Gen.halfPlaneFunction s = 1 / ((1 + s) * (s + 2))` on
$\mathbb{C}_+$. -/
theorem halfPlaneFunction_ex313Gen {s : ℂ} (hs : 0 < s.re) :
    ex313Gen.halfPlaneFunction s = 1 / ((1 + s) * (s + 2)) := by
  rw [ex313Gen_def,
    halfPlaneFunction_halfPlaneToeplitz_halfPlaneInvShift (b := 2) (by norm_num) _ hs,
    halfPlaneFunction_halfPlaneRationalPower 1 hs]
  field_simp [one_add_ne_zero_of_re_pos hs, add_re_pos_ne_zero hs.le (b := 2) (by norm_num)]
/-- **Example 3.13** (`\label{s+2n}`, `main.tex:405–413`):
$$N\left(\frac{1}{(1 + s)(s + 2)}\right) =
  K_{\frac{1 - s}{1 + s}\frac{2 - s}{2 + s} e^{-\delta s}}.$$ -/
theorem halfPlaneSpanN_ex313Gen {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ ex313Gen =
      halfPlaneModelSpace
        (halfPlaneCayleyInner * halfPlaneBlaschkeFactor 2 (by norm_num) * halfPlaneExpInner δ) := by
  let ψ : LinfR :=
    halfPlaneCayleyInner * halfPlaneBlaschkeFactor 2 (by norm_num) * halfPlaneExpInner δ
  have hker_eq :
      LinearMap.ker (halfPlaneToeplitz (star ψ) : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) =
        halfPlaneModelSpace ψ := by
    ext f
    rw [mem_ker_halfPlaneToeplitz_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      cayleyLinfEquiv_symm_star, ← mem_modelSpace_iff_toeplitz_star_eq_zero,
      ← mem_halfPlaneModelSpace_iff]
  rw [ex313Gen_def, ← hker_eq]
  refine halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq_ker_of_ae hδ
    (halfPlaneInvShift_mem_halfPlaneMultiplierAlgebra (b := 2) (by norm_num))
    (halfPlaneShiftFactor_mem_halfPlaneMultiplierAlgebra 2)
    (halfPlaneInvShift_mul_halfPlaneShiftFactor (b := 2) (by norm_num))
    isOuterHalfPlane_halfPlaneRationalPower_zero isOuterHalfPlane_halfPlaneRationalPower_zero ?_
  filter_upwards [Lp.coeFn_star ψ,
    Lp.coeFn_mul (halfPlaneCayleyInner * halfPlaneBlaschkeFactor 2 (by norm_num))
      (halfPlaneExpInner δ),
    Lp.coeFn_mul halfPlaneCayleyInner (halfPlaneBlaschkeFactor 2 (by norm_num)),
    Lp.coeFn_mul (halfPlaneCayleyInner ^ 2) (halfPlaneExpInner δ),
    Lp.coeFn_pow halfPlaneCayleyInner 2, ae_halfPlaneCayleyInner,
    ae_halfPlaneBlaschkeFactor 2 (by norm_num), ae_halfPlaneInvShift (b := 2) (by norm_num),
    ae_halfPlaneRationalPower 0] with y hsp hm1 hm2 hmθ hsq hcy hb2 hG hr0
  have hr0_ne : ((halfPlaneRationalPower 0 : L2R) y) ≠ 0 := by
    rw [hr0, zero_add, pow_one]; exact one_div_ne_zero (one_add_I_mul_ne_zero y)
  rw [hsp, Pi.star_apply, show ψ = _ from rfl, hm1, Pi.mul_apply, hm2, Pi.mul_apply,
    halfPlaneModelInner_def, show (1 + 1 : ℕ) = 2 from rfl, hmθ, Pi.mul_apply, hsq, Pi.pow_apply,
    hcy, hb2, hG, div_self (star_ne_zero.mpr hr0_ne), mul_one]
  simp only [star_mul, star_pow, star_div₀, Complex.ofReal_ofNat, star_add_I_mul 1 y,
    star_I_mul_add 2 y, star_sub_I_mul 1 y, star_sub_I_mul 2 y, star_add_I_mul 2 y]
  field_simp [one_add_I_mul_ne_zero y, sub_I_mul_ne_zero 1 zero_lt_one y,
    add_I_mul_ne_zero 2 (by norm_num) y, I_mul_add_ne_zero 2 (by norm_num) y,
    sub_I_mul_ne_zero 2 (by norm_num) y]
  ring
/-- Disc counterpart of Example 3.13 (`main.tex:406–412`): under `cayleyHardyEquiv.symm`,
`ex313Gen` has disc function $z \mapsto \sqrt{\pi} (1 + z) / (3 + z)$ on $B(0, 1)$, and
$A((1 + z)/(3 + z)) = K_{z \frac{z + 1/3}{1 + z/3} \phi^\delta}$. -/
theorem diskSpanA_ex313Gen {δ : ℝ} (hδ : 0 < δ) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      (cayleyHardyEquiv.symm ex313Gen).diskFunction z =
        (Real.sqrt Real.pi : ℂ) * ((1 + z) / (3 + z))) ∧
    diskSpanA δ (cayleyHardyEquiv.symm ex313Gen) =
      modelSpace
        (fourierLp (T := 1) ∞ 1 *
          diskAutomorphismMultiplier (-1)
            ⟨(1 - (2 : ℂ)) / (1 + (2 : ℂ)), halfPlaneBlaschkeCenter_mem_ball (by norm_num)⟩ *
          diskExpInner δ) := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one hz_lt
    have hs : 0 < (cayleyDiskToHalfPlane z).re :=
      Complex.mem_openRightHalfPlane_iff.mp (cayleyDiskToHalfPlane_mem_openRightHalfPlane hz)
    have h3z : 3 + z ≠ 0 := fun h0 ↦ by
      have hlt : ‖(3 : ℂ)‖ = ‖z‖ := by
        rw [show (3 : ℂ) = -z from eq_neg_of_add_eq_zero_left h0, norm_neg]
      norm_num at hlt; linarith
    rw [HalfPlaneHardy.diskFunction_cayleyHardyEquiv_symm _ h1z,
      halfPlaneFunction_ex313Gen hs, one_add_cayleyDiskToHalfPlane h1z, cayleyDiskToHalfPlane_def]
    have h2 : (1 - z) / (1 + z) + 2 = (3 + z) / (1 + z) := by field_simp [h1z]; ring
    rw [h2]; field_simp [h1z, h3z]
  · rw [← map_cayleyHardyEquiv_symm_halfPlaneSpanN, halfPlaneSpanN_ex313Gen hδ,
      halfPlaneModelSpace_eq_map]
    ext f
    simp only [Submodule.mem_map, cayleyLinfEquiv_symm_mul,
      cayleyLinfEquiv_symm_halfPlaneCayleyInner, cayleyLinfEquiv_symm_halfPlaneBlaschkeFactor,
      cayleyLinfEquiv_symm_halfPlaneExpInner]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun hf ↦ ⟨_, ⟨f, hf, rfl⟩, cayleyHardyEquiv.symm_apply_apply f⟩⟩
end Example313
end Papers.arxiv_2309_08306
