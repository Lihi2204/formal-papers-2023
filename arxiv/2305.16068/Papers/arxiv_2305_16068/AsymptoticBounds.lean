/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16068.CentnerBounds

import PaperLib.Analysis.NormedSpace.Orthogonality
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Cyclicity and Asymptotic Small-Root Estimates for Linear OPAs in $H^p(\mathbb{D})$

This module formalizes Section 5 (`OPAs_ACT_I_FINAL.tex:675-935`, `\label{roots}`) of Raymond
Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*
(`arXiv:2305.16068`), under standard Lean axioms: `IsCyclicHardy`,
`tendsto_norm_root_of_isCyclic` (`L675-684`), `norm_polyMulHardy_linear_ge`
(`\label{fromdiffquotient2}`, `L722-738`), `exists_delta_root_ge_const_mul_leading`
(`\label{pumpkinpie2}`, `L743-792`), `exists_delta_leading_ge_const_opaZero`
(`\label{ginandtonic2}`, `L801-839`), `norm_eval_zero_le_const_opaZero`
(`\label{whitewine2}`, `L846-892`), and `exists_delta_root_mul_eval_zero_bounds`
(`\label{redbellpepper2}`, `L900-934`).

In `OPAs_ACT_I_FINAL.tex`, Lemma `\label{pumpkinpie2}` (`L743-750`)
and Lemma `\label{ginandtonic2}` (`L801-807`) quantify over arbitrarily small `‖w‖` (which Section
6, `L1292`, conjectures to be vacuous for all $1 < p < \infty$, and Theorems
`\label{rootsbddinnerf}` and `\label{rootsbddevenint}` rule out independently without using these
lemmas). Under the standing normalization `\|f\|_p = 1` (`L711`), this module proves:
- `exists_delta_root_ge_const_mul_leading`: the exact proof-derived constants from
  `\eqref{cranberry2}` (`L785`: `K₁ / (p * K₂)` for `2 < p` and `p * K₁ / (4 * K₂)` for
  `1 < p < 2`).
- `exists_delta_root_ge_tex_const_of_lt_sqrt_eight`: the verbatim compiled constant
  `p * K₁ / (4 * K₂)` of `L747` on the sharp range `2 < p < 2√2`.
- `not_pumpkinpie2_binomial_step_lt_two` and `not_pumpkinpie2_binomial_step_gt_two`: formal
  refutations of the compiled binomial/transcription steps behind `L746` (all `1 < p < 2`),
  `L785 → L791` (all `2 < p`), and `\eqref{stuffing2} → L747` (all `2√2 ≤ p`).
- `exists_delta_leading_ge_const_opaZero`: the verbatim compiled `2 < p` bound (`L805`) and the
  proof-derived `K₁` RHS for `1 < p < 2` (`L804`), paired with
  `not_ginandtonic2_lower_pythag_step_lt_two`, which refutes the invalid `K₂`-lower-Pythagorean
  step on `f = DiskHardySpace.monomial p 0` for all `1 < p < 2`.

## Formalization notes

See `README.md#formalization-notes` for the Section 5 proof-step constant discrepancies in
Lemmas 5.4 (`L746-747`, `L784-791`) and 5.8 (`L804`).
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

/-! ### Elementary Real Power and Complex Phase Helpers -/

section RealAndComplexHelpers

private lemma le_of_rpow_le_rpow {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α)
    (h : x ^ α ≤ y ^ α) : x ≤ y := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx α) h (inv_nonneg.mpr hα.le)
  rwa [← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_inv_cancel₀ hα.ne', Real.rpow_one,
    Real.rpow_one] at h1

private lemma mul_rpow_le_one_of_le {K x α : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hα : 0 < α)
    (hle : x ≤ K⁻¹ ^ α⁻¹) : K * x ^ α ≤ 1 := by
  have hrpow := Real.rpow_le_rpow hx hle hα.le
  rw [← Real.rpow_mul (inv_nonneg.mpr hK.le), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hrpow
  exact (mul_le_mul_of_nonneg_left hrpow hK.le).trans_eq (mul_inv_cancel₀ hK.ne')

private lemma rpow_le_self_of_mem_Icc {u s : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hs : 1 ≤ s) :
    u ^ s ≤ u := by
  simpa using Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 zero_le_one hs

private lemma one_sub_one_sub_rpow_le {α y : ℝ} (hα : 1 ≤ α) (hy1 : y ≤ 1) :
    1 - (1 - y) ^ α ≤ α * y := by
  have h := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hα (sub_nonneg.mpr hy1) zero_le_one
  simp only [Real.one_rpow, mul_one] at h; linarith

private lemma one_add_half_mul_le_one_add_rpow {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 + (α / 2) * x ≤ (1 + x) ^ α := by
  have hx_pos : 0 < 1 + x := by linarith
  have h1le : 1 ≤ 1 + x := by linarith
  set v : ℝ := (1 + x) ^ α
  have hv1 : 1 ≤ v := Real.one_le_rpow h1le hα0.le
  have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow ((one_le_inv₀ hα0).mpr hα1.le)
    zero_le_one (zero_le_one.trans hv1)
  have hvβ : v ^ α⁻¹ = 1 + x := by
    dsimp [v]; rw [← Real.rpow_mul hx_pos.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  have hvβ1 : v ^ (α⁻¹ - 1) ≤ 2 := by
    dsimp [v]; rw [← Real.rpow_mul hx_pos.le, mul_sub, mul_inv_cancel₀ hα0.ne', mul_one]
    exact (Real.rpow_le_rpow_of_exponent_le h1le (by linarith)).trans
      ((Real.rpow_one (1 + x)).le.trans (by linarith))
  rw [Real.one_rpow, hvβ] at htan
  have hstep : x ≤ (2 / α) * (v - 1) := (by linarith : x ≤ α⁻¹ * v ^ (α⁻¹ - 1) * (v - 1)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvβ1 (inv_nonneg.mpr hα0.le))
      (sub_nonneg.mpr hv1)).trans_eq (by ring))
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ α / 2)
  linarith [show (α / 2) * ((2 / α) * (v - 1)) = v - 1 by field_simp [hα0.ne']]

private def conjPhase (z : ℂ) : ℂ := star z / ((‖z‖ : ℝ) : ℂ)

private lemma norm_conjPhase {z : ℂ} (hz : z ≠ 0) : ‖conjPhase z‖ = 1 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [conjPhase, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
    div_self hz_pos.ne']

private lemma conjPhase_mul_self {z : ℂ} (hz : z ≠ 0) :
    conjPhase z * z = ((‖z‖ : ℝ) : ℂ) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [conjPhase, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq,
    Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]

private lemma upperPythagExp_lt_lowerPythagExp {p : ℝ} (hp2 : p ≠ 2) :
    upperPythagExp p < lowerPythagExp p := by
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · rw [upperPythagExp_of_le_two hlt.le, lowerPythagExp_of_le_two hlt.le]; exact hlt
  · rw [upperPythagExp_of_gt_two hgt, lowerPythagExp_of_gt_two hgt]; exact hgt

end RealAndComplexHelpers

/-! ### Cyclicity and Boundary Accumulation of OPA Roots -/

section CyclicRoots

/-- A function `f` in `DiskHardySpace p` is cyclic if polynomial multiples of `f` are dense in
`DiskHardySpace p`. -/
def IsCyclicHardy (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) : Prop :=
  DenseRange (polyMulHardyLM p f)

/-- Definitional equality for `IsCyclicHardy`. -/
theorem isCyclicHardy_def (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    IsCyclicHardy p f = DenseRange (polyMulHardyLM p f) := by
  unfold IsCyclicHardy; rfl

@[simp, grind =]
theorem isCyclicHardy_iff {p : ℝ} [Fact (1 ≤ p)] {f : DiskHardySpace p} :
    IsCyclicHardy p f ↔ DenseRange (polyMulHardyLM p f) := by
  unfold IsCyclicHardy; exact Iff.rfl

/-- The unit constant function `monomial p 0` is cyclic in `DiskHardySpace p`. -/
theorem isCyclicHardy_monomial_zero (p : ℝ) [Fact (1 ≤ p)] :
    IsCyclicHardy p (monomial p 0) := by
  rw [isCyclicHardy_iff]
  refine (dense_span_monomial p).mono ?_
  have hrange : Set.range (polyMulHardyLM p (monomial p 0)) =
      (((⊤ : Submodule ℂ ℂ[X]).map (polyMulHardyLM p (monomial p 0)) :
        Submodule ℂ (DiskHardySpace p)) : Set (DiskHardySpace p)) := by ext g; simp
  rw [hrange, SetLike.coe_subset_coe, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  refine Submodule.mem_map.mpr ⟨X ^ k, Submodule.mem_top, ?_⟩
  ext z hz; simp [hz]

/-- If `f` is cyclic in `DiskHardySpace p` (`1 < p < ∞`) with `f 0 ≠ 0`, `(n k)` is strictly
increasing, and `z k ∈ Metric.ball 0 1` is a root of `opa p (n k) f` for every `k`, then
`‖z k‖ → 1` as `k → ∞`. -/
theorem tendsto_norm_root_of_isCyclic {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {f : DiskHardySpace p} (hcyc : IsCyclicHardy p f) (hf0 : f 0 ≠ 0)
    {n : ℕ → ℕ} (hn : StrictMono n) {z : ℕ → ℂ}
    (hz_ball : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1)
    (hz_root : ∀ k, (opa p (n k) f).eval (z k) = 0) :
    Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 1) := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hp0 : 0 < p := zero_lt_one.trans hp
  have herr_zero : Tendsto
      (fun k ↦ ‖monomial p 0 - polyMulHardy p f (opa p (n k) f)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨P, hP⟩ := (isCyclicHardy_iff.mp hcyc).exists_dist_lt (monomial p 0) hε
    rw [dist_eq_norm, polyMulHardyLM_apply] at hP
    refine ⟨P.natDegree, fun k hk ↦ ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (((eq_opa_iff hp (n k) hf).mp rfl).2 P (hk.trans (hn.id_le k))).trans_lt hP
  have herr_rpow : Tendsto
      (fun k ↦ ‖monomial p 0 - polyMulHardy p f (opa p (n k) f)‖ ^ p) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using
      ((Real.continuous_rpow_const hp0.le).tendsto 0).comp herr_zero
  have hsq_lim : Tendsto (fun k ↦ ‖z k‖ ^ 2) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub herr_rpow)
      tendsto_const_nhds
      (fun k ↦ norm_root_sq_ge_one_sub_norm_rpow f (opa p (n k) f) (hz_ball k) (hz_root k))
      (fun k ↦ by nlinarith [norm_nonneg (z k), mem_ball_zero_iff.mp (hz_ball k)])
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_lim
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg (z k))

end CyclicRoots

/-! ### Linear Polynomial Multiples and Structural OPA Estimates -/

section LinearHelpers

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma polyMulHardy_C (f : DiskHardySpace p) (c : ℂ) :
    polyMulHardy p f (C c) = c • f := by ext z hz; simp [hz]

private lemma polyMulHardy_C_mul (f : DiskHardySpace p) (c : ℂ) (P : ℂ[X]) :
    polyMulHardy p f (C c * P) = c • polyMulHardy p f P := by
  rw [← Polynomial.smul_eq_C_mul, polyMulHardy_smul_right]

/-- Lower bound `(1 - ‖w‖) * ‖a‖ * ‖f‖ ≤ ‖a (z - w) f‖_p` on `DiskHardySpace p` for `‖w‖ < 1`. -/
theorem norm_polyMulHardy_linear_ge (f : DiskHardySpace p) (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - ‖w‖) * ‖a‖ * ‖f‖ ≤ ‖polyMulHardy p f (C a * (X - C w))‖ := by
  set Q : ℂ[X] := C a * (X - C w)
  have hc_nn : 0 ≤ (1 - ‖w‖) * ‖a‖ := mul_nonneg (sub_nonneg.mpr hw.le) (norm_nonneg a)
  let bv : AddCircle (1 : ℝ) → ℂ := (boundaryLp p f : AddCircle (1 : ℝ) → ℂ)
  let qbv : AddCircle (1 : ℝ) → ℂ :=
    (boundaryLp p (polyMulHardy p f Q) : AddCircle (1 : ℝ) → ℂ)
  have hmono : eLpNorm (((1 - ‖w‖) * ‖a‖) • bv) (ENNReal.ofReal p)
        PolydiscHardyCore.unitCircleMeasure ≤
      eLpNorm qbv (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure := by
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable (boundaryLp p f)).const_smul _) ?_
    filter_upwards [boundaryLp_polyMulHardy_ae_eq f Q] with θ hθ
    dsimp only [bv, qbv, Pi.smul_apply] at hθ ⊢
    rw [hθ, norm_smul, Real.norm_of_nonneg hc_nn]
    simp only [Q, eval_mul, eval_sub, eval_C, eval_X, norm_mul]
    have hdiff : 1 - ‖w‖ ≤ ‖circleChar θ - w‖ := by
      simpa [norm_circleChar] using norm_sub_norm_le (circleChar θ) w
    calc (1 - ‖w‖) * ‖a‖ * ‖bv θ‖ = ‖a‖ * (1 - ‖w‖) * ‖bv θ‖ := by ring
      _ ≤ ‖a‖ * ‖circleChar θ - w‖ * ‖bv θ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (norm_nonneg a))
            (norm_nonneg _)
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc_nn] at hmono
  have hreal := ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top hmono
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, ← Lp.norm_def (boundaryLp p f),
    ← Lp.norm_def (boundaryLp p (polyMulHardy p f Q)), (boundaryLp p).norm_map,
    (boundaryLp p).norm_map] at hreal
  exact hreal

/-- Companion upper bound `‖a (z - w) f‖_p ≤ (1 + ‖w‖) * ‖a‖ * ‖f‖` on `DiskHardySpace p`. -/
theorem norm_polyMulHardy_linear_le (f : DiskHardySpace p) (a w : ℂ) :
    ‖polyMulHardy p f (C a * (X - C w))‖ ≤ (1 + ‖w‖) * ‖a‖ * ‖f‖ := by
  have hpoly : C a * (X - C w) = C a * X ^ 1 - C (a * w) := by rw [pow_one, mul_sub, ← C_mul]
  rw [hpoly, polyMulHardy_sub_right, polyMulHardy_C_mul, polyMulHardy_C]
  calc ‖a • polyMulHardy p f (X ^ 1) - (a * w) • f‖
      ≤ ‖a • polyMulHardy p f (X ^ 1)‖ + ‖(a * w) • f‖ := norm_sub_le _ _
    _ = ‖a‖ * ‖f‖ + (‖a‖ * ‖w‖) * ‖f‖ := by
        rw [norm_smul, norm_polyMulHardy_X_pow, norm_smul, norm_mul]
    _ = (1 + ‖w‖) * ‖a‖ * ‖f‖ := by ring

private lemma norm_eval_zero_le_norm (g : DiskHardySpace p) : ‖g 0‖ ≤ ‖g‖ := by
  simpa using norm_apply_le g (mem_ball_self zero_lt_one)

private lemma norm_sub_eval_zero_le_two {f : DiskHardySpace p} (hf1 : ‖f‖ = 1) :
    ‖f - f 0 • monomial p 0‖ ≤ 2 := by
  have hf0 : ‖f 0‖ ≤ 1 := (norm_eval_zero_le_norm f).trans_eq hf1
  calc ‖f - f 0 • monomial p 0‖ ≤ ‖f‖ + ‖f 0 • monomial p 0‖ := norm_sub_le _ _
    _ = 1 + ‖f 0‖ := by rw [hf1, norm_smul, norm_monomial, mul_one]
    _ ≤ 2 := by linarith

private lemma const_isBirkhoffOrthogonal_of_eval_zero (hp : 1 < p) (c : ℂ)
    {g : DiskHardySpace p} (hg0 : g 0 = 0) : IsBirkhoffOrthogonal ℂ (c • monomial p 0) g :=
  ((one_isBirkhoffOrthogonal_iff hp g).mpr hg0).smul_left c

private lemma opa_lowerPythag (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p) :
    ‖monomial p 0 - polyMulHardy p f (opa p n f)‖ ^ lowerPythagExp p +
      lowerPythagConst p * ‖polyMulHardy p f (opa p n f)‖ ^ lowerPythagExp p ≤ 1 := by
  have h := norm_add_rpow_ge_lowerPythag hp
    (one_sub_opa_isBirkhoffOrthogonal hp n f (opa_natDegree_le hp n f))
  rwa [sub_add_cancel, norm_monomial, Real.one_rpow] at h

private lemma opa_upperPythag (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p) :
    1 ≤ ‖monomial p 0 - polyMulHardy p f (opa p n f)‖ ^ upperPythagExp p +
      upperPythagConst p * ‖polyMulHardy p f (opa p n f)‖ ^ upperPythagExp p := by
  have h := norm_add_rpow_le_upperPythag hp
    (one_sub_opa_isBirkhoffOrthogonal hp n f (opa_natDegree_le hp n f))
  rwa [sub_add_cancel, norm_monomial, Real.one_rpow] at h

/-- If `f 0 ≠ 0` and `opa p 1 f = C a * (X - C w)` (`1 < p`), then `a ≠ 0`. -/
theorem leading_ne_zero_of_opa_one_eq_linear (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0)
    {a w : ℂ} (hopa : opa p 1 f = C a * (X - C w)) : a ≠ 0 := by
  intro ha; subst ha; simp only [C_0, zero_mul] at hopa
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hopa0 : (0 : ℂ[X]) = opa p 0 f := (eq_opa_iff hp 0 hf).mpr ⟨by simp, fun R hR ↦ by
    simpa [hopa] using norm_one_sub_opa_le hp 1 f (hR.trans (Nat.zero_le 1))⟩
  exact hf0 ((opa_zero_iff_eval_zero hp f).mp hopa0.symm)

private lemma lowerPythagConst_mul_norm_opa_one_rpow_le (hp : 1 < p) (f : DiskHardySpace p)
    {a w : ℂ} (hopa : opa p 1 f = C a * (X - C w)) (hw : ‖w‖ < 1) :
    lowerPythagConst p * ‖polyMulHardy p f (opa p 1 f)‖ ^ lowerPythagExp p ≤ 2 * ‖w‖ ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set Q : ℂ[X] := opa p 1 f
  have hpyth := opa_lowerPythag hp 1 f
  have hroot := norm_root_sq_ge_one_sub_norm_rpow f Q (mem_ball_zero_iff.mpr hw)
    (by simp [Q, hopa])
  have h1sub_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1sub_le : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
  rcases le_or_gt p 2 with hle | hgt
  · simp only [lowerPythagExp_of_le_two hle, Real.rpow_two] at hpyth ⊢
    have hnorm_pos : 0 < ‖monomial p 0 - polyMulHardy p f Q‖ := by
      by_contra hnp; push Not at hnp
      rw [le_antisymm hnp (norm_nonneg _), Real.zero_rpow hp0.ne'] at hroot; linarith
    have hrpow_ge : (1 - ‖w‖ ^ 2) ^ (2 / p) ≤ ‖monomial p 0 - polyMulHardy p f Q‖ ^ 2 := by
      have h1 : (1 - ‖w‖ ^ 2) ^ (2 / p) ≤ (‖monomial p 0 - polyMulHardy p f Q‖ ^ p) ^ (2 / p) :=
        Real.rpow_le_rpow h1sub_pos.le (by linarith) (by positivity)
      rwa [← Real.rpow_mul hnorm_pos.le, show p * (2 / p) = 2 by field_simp [hp0.ne'],
        Real.rpow_two] at h1
    have hsq_le : (1 - ‖w‖ ^ 2) ^ 2 ≤ (1 - ‖w‖ ^ 2) ^ (2 / p) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge h1sub_pos h1sub_le (div_le_self zero_le_two hp.le)
    linarith [sq_nonneg (‖w‖ ^ 2)]
  · rw [lowerPythagExp_of_gt_two hgt] at hpyth ⊢; linarith [sq_nonneg ‖w‖]

/-- Smallness of the root `‖w‖` forces both `‖Q f‖_p` and `‖a‖` to be arbitrarily small when
`‖f‖ = 1` and `opa p 1 f = C a * (X - C w)` (`OPAs_ACT_I_FINAL.tex:768-778`). -/
theorem exists_delta_norm_opa_one_and_leading_le (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (f : DiskHardySpace p) (a w : ℂ),
        ‖f‖ = 1 → opa p 1 f = C a * (X - C w) → ‖w‖ < δ →
          ‖polyMulHardy p f (opa p 1 f)‖ ≤ ε ∧ ‖a‖ ≤ 2 * ε := by
  have hr_pos := lowerPythagExp_pos p
  have hK1_pos := lowerPythagConst_pos hp
  obtain ⟨r, hr0, _, hr_bd⟩ := Real.exists_pos_le_one_mul_rpow_le 2 zero_lt_two
    (mul_pos hK1_pos (Real.rpow_pos_of_pos hε (lowerPythagExp p)))
  refine ⟨min (1 / 2) r, lt_min (by norm_num) hr0, min_le_left _ _, fun f a w hf1 hopa hw ↦ ?_⟩
  have hw_half : ‖w‖ < 1 / 2 := hw.trans_le (min_le_left _ _)
  have hw1 : ‖w‖ < 1 := by linarith
  have hw_sq : 2 * ‖w‖ ^ 2 ≤ 2 * r ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) (hw.trans_le (min_le_right _ _)).le 2) zero_le_two
  have hqf_le : ‖polyMulHardy p f (opa p 1 f)‖ ≤ ε :=
    le_of_rpow_le_rpow (norm_nonneg _) hε.le hr_pos (le_of_mul_le_mul_left
      ((lowerPythagConst_mul_norm_opa_one_rpow_le hp f hopa hw1).trans (hw_sq.trans hr_bd))
      hK1_pos)
  have hlin := norm_polyMulHardy_linear_ge f a hw1
  rw [← hopa, hf1, mul_one] at hlin
  have hhalf_a : (1 / 2) * ‖a‖ ≤ (1 - ‖w‖) * ‖a‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg a)
  exact ⟨hqf_le, by linarith⟩

end LinearHelpers

/-! ### Asymptotic Rate Comparisons for Small Linear OPA Roots -/

section AsymptoticLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Small-root lower bound comparing `‖w‖` to `‖a‖` for a normalized function `f` in
`DiskHardySpace p` (`1 < p < ∞`, `p ≠ 2`) with `f 0 ≠ 0` and linear OPA
`opa p 1 f = C a * (X - C w)` (`\label{pumpkinpie2}`, `OPAs_ACT_I_FINAL.tex:743-750`,
`\eqref{cranberry2}` at `L785`, using the proof-derived constants under `‖f‖ = 1`). -/
theorem exists_delta_root_ge_const_mul_leading (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ δ > 0, ∀ (f : DiskHardySpace p) (a w : ℂ),
      ‖f‖ = 1 → f 0 ≠ 0 → opa p 1 f = C a * (X - C w) → ‖w‖ < δ →
        (p < 2 →
          (p * lowerPythagConst p / (4 * upperPythagConst p)) * ‖a‖ ^ (2 - p) ≤ ‖w‖ ^ p) ∧
        (2 < p →
          (lowerPythagConst p / (p * upperPythagConst p)) * ‖a‖ ^ (p - 2) ≤ ‖w‖ ^ 2) := by
  set r : ℝ := lowerPythagExp p; set s : ℝ := upperPythagExp p
  set K₁ : ℝ := lowerPythagConst p; set K₂ : ℝ := upperPythagConst p
  have hr_pos : 0 < r := lowerPythagExp_pos p
  have hs_pos : 0 < s := upperPythagExp_pos hp
  have hsr_lt : s < r := upperPythagExp_lt_lowerPythagExp hp2
  have hK1_pos : 0 < K₁ := lowerPythagConst_pos hp
  have hK2_pos : 0 < K₂ := upperPythagConst_pos hp
  set ε : ℝ := (1 / 2) * K₁⁻¹ ^ r⁻¹
  obtain ⟨δ, hδ_pos, _, hδ_small⟩ :=
    exists_delta_norm_opa_one_and_leading_le hp (by positivity : 0 < ε)
  refine ⟨δ, hδ_pos, fun f a w hf1 hf0 hopa hw ↦ ?_⟩
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (leading_ne_zero_of_opa_one_eq_linear hp hf0 hopa)
  obtain ⟨_, ha_le⟩ := hδ_small f a w hf1 hopa hw
  have hK1_a_le_one : K₁ * ‖a‖ ^ r ≤ 1 :=
    mul_rpow_le_one_of_le hK1_pos ha_pos.le hr_pos (by dsimp [ε] at ha_le; linarith)
  have horth_opa := one_sub_opa_isBirkhoffOrthogonal hp 1 f
    ((natDegree_C (-(a * w))).le.trans (Nat.zero_le 1))
  have hsum_eq : monomial p 0 - polyMulHardy p f (opa p 1 f) + polyMulHardy p f (C (-(a * w))) =
      monomial p 0 - polyMulHardy p f (C a * X ^ 1) := by
    have hpoly : opa p 1 f - C (-(a * w)) = C a * X ^ 1 := by
      rw [hopa, pow_one, mul_sub, C_neg, ← C_mul]; ring
    rw [← hpoly, polyMulHardy_sub_right]; abel
  have hup := norm_add_rpow_le_upperPythag hp horth_opa
  rw [hsum_eq, polyMulHardy_C, norm_smul, norm_neg, norm_mul, hf1, mul_one] at hup
  have hQ_rpow_le : ‖monomial p 0 - polyMulHardy p f (opa p 1 f)‖ ^ s ≤ 1 := by
    have h0 := norm_one_sub_opa_le hp 1 f (R := 0) (by simp)
    rw [polyMulHardy_zero_right, sub_zero, norm_monomial] at h0
    exact (Real.rpow_le_rpow (norm_nonneg _) h0 hs_pos.le).trans_eq (Real.one_rpow s)
  have horth_azf : IsBirkhoffOrthogonal ℂ (monomial p 0) (-polyMulHardy p f (C a * X ^ 1)) := by
    refine (one_isBirkhoffOrthogonal_iff hp _).mpr ?_
    rw [DiskHardySpace.neg_apply, polyMulHardy_apply_of_mem _ _ (mem_ball_self zero_lt_one)]; simp
  have hlow := norm_add_rpow_ge_lowerPythag hp horth_azf
  rw [← sub_eq_add_neg, norm_monomial, Real.one_rpow,
    show ‖-polyMulHardy p f (C a * X ^ 1)‖ = ‖a‖ by
      rw [norm_neg, polyMulHardy_C_mul, norm_smul, norm_polyMulHardy_X_pow, hf1, mul_one]] at hlow
  have hlow_s : (1 + K₁ * ‖a‖ ^ r) ^ (s / r) ≤
      ‖monomial p 0 - polyMulHardy p f (C a * X ^ 1)‖ ^ s := by
    have h1 : (1 + K₁ * ‖a‖ ^ r) ^ (s / r) ≤
        (‖monomial p 0 - polyMulHardy p f (C a * X ^ 1)‖ ^ r) ^ (s / r) :=
      Real.rpow_le_rpow (by positivity) hlow (by positivity)
    rwa [← Real.rpow_mul (norm_nonneg _), show r * (s / r) = s by field_simp [hr_pos.ne']] at h1
  have hbin := one_add_half_mul_le_one_add_rpow (div_pos hs_pos hr_pos)
    ((div_lt_one hr_pos).mpr hsr_lt) (by positivity) hK1_a_le_one
  have hcomb : ((s / r) / 2) * K₁ * (‖a‖ ^ (r - s) * ‖a‖ ^ s) ≤ K₂ * (‖a‖ ^ s * ‖w‖ ^ s) := by
    have h1 : ((s / r) / 2) * (K₁ * ‖a‖ ^ r) ≤ K₂ * (‖a‖ * ‖w‖) ^ s := by
      dsimp [s, K₂] at hup hQ_rpow_le hlow_s ⊢; linarith [hbin.trans (hlow_s.trans hup)]
    rw [show ‖a‖ ^ r = ‖a‖ ^ (r - s) * ‖a‖ ^ s by rw [← Real.rpow_add ha_pos, sub_add_cancel],
      Real.mul_rpow ha_pos.le (norm_nonneg w)] at h1
    linarith
  have hunif : (s * K₁ / (2 * r * K₂)) * ‖a‖ ^ (r - s) ≤ ‖w‖ ^ s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos zero_lt_two hr_pos) hK2_pos)]
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos ha_pos s)
    calc s * K₁ * ‖a‖ ^ (r - s) * ‖a‖ ^ s
        = (2 * r) * (((s / r) / 2) * K₁ * (‖a‖ ^ (r - s) * ‖a‖ ^ s)) := by field_simp [hr_pos.ne']
      _ ≤ (2 * r) * (K₂ * (‖a‖ ^ s * ‖w‖ ^ s)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = ‖w‖ ^ s * (2 * r * K₂) * ‖a‖ ^ s := by ring
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · refine ⟨fun _ ↦ ?_, fun hgt' ↦ absurd hgt' hlt.not_gt⟩
    dsimp [r, s, K₁, K₂] at hunif
    rw [lowerPythagExp_of_le_two hlt.le, upperPythagExp_of_le_two hlt.le,
      show 2 * 2 * upperPythagConst p = 4 * upperPythagConst p by ring] at hunif
    exact hunif
  · refine ⟨fun hlt' ↦ absurd hlt' hgt.not_gt, fun _ ↦ ?_⟩
    dsimp [r, s, K₁, K₂] at hunif
    rw [lowerPythagExp_of_gt_two hgt, upperPythagExp_of_gt_two hgt, Real.rpow_two,
      show 2 * lowerPythagConst p / (2 * p * upperPythagConst p) =
        lowerPythagConst p / (p * upperPythagConst p) by ring] at hunif
    exact hunif

/-- Small-root bound comparing the constant OPA `lam = (opa p 0 f).coeff 0` to the leading
coefficient `a` of `opa p 1 f = C a * (X - C w)` (`1 < p < ∞`, `p ≠ 2`) (`\label{ginandtonic2}`,
`OPAs_ACT_I_FINAL.tex:801-807`, using the lower-Pythagorean constant `K₁` for `1 < p < 2`). -/
theorem exists_delta_leading_ge_const_opaZero (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ δ > 0, ∀ (f : DiskHardySpace p) (a w : ℂ),
      ‖f‖ = 1 → f 0 ≠ 0 → opa p 1 f = C a * (X - C w) → ‖w‖ < δ →
        let lam := (opa p 0 f).coeff 0
        (p < 2 → lowerPythagConst p * ‖lam‖ ^ 2 ≤
          (4 * upperPythagConst p / p) * ‖a‖ ^ p * (1 + ‖w‖) ^ p) ∧
        (2 < p → lowerPythagConst p * ‖lam‖ ^ p ≤
          (p * upperPythagConst p) * ‖a‖ ^ 2 * (1 + ‖w‖) ^ 2) := by
  set r : ℝ := lowerPythagExp p; set s : ℝ := upperPythagExp p
  set K₁ : ℝ := lowerPythagConst p; set K₂ : ℝ := upperPythagConst p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr_pos : 0 < r := lowerPythagExp_pos p
  have hs_pos : 0 < s := upperPythagExp_pos hp
  have hsr_lt : s < r := upperPythagExp_lt_lowerPythagExp hp2
  have hK2_pos : 0 < K₂ := upperPythagConst_pos hp
  obtain ⟨δ, hδ_pos, _, hδ_small⟩ :=
    exists_delta_norm_opa_one_and_leading_le hp (by positivity : 0 < K₂⁻¹ ^ s⁻¹)
  refine ⟨δ, hδ_pos, fun f a w hf1 _ hopa hw ↦ ?_⟩
  dsimp only
  set lam : ℂ := (opa p 0 f).coeff 0; set Q : ℂ[X] := opa p 1 f
  have hopa0_eq : opa p 0 f = C lam :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (opa_natDegree_le hp 0 f))
  have hy_le_one : K₂ * ‖polyMulHardy p f Q‖ ^ s ≤ 1 :=
    mul_rpow_le_one_of_le hK2_pos (norm_nonneg _) hs_pos (hδ_small f a w hf1 hopa hw).1
  have hlow0 := opa_lowerPythag hp 0 f
  rw [show ‖polyMulHardy p f (opa p 0 f)‖ = ‖lam‖ by
    rw [hopa0_eq, polyMulHardy_C, norm_smul, hf1, mul_one]] at hlow0
  have hmin_rpow : ‖monomial p 0 - polyMulHardy p f Q‖ ^ r ≤
      ‖monomial p 0 - polyMulHardy p f (opa p 0 f)‖ ^ r :=
    Real.rpow_le_rpow (norm_nonneg _)
      (norm_one_sub_opa_le hp 1 f ((opa_natDegree_le hp 0 f).trans (Nat.zero_le 1))) hr_pos.le
  have hlam_le : K₁ * ‖lam‖ ^ r ≤ 1 - ‖monomial p 0 - polyMulHardy p f Q‖ ^ r := by
    dsimp [r, K₁] at hlow0 hmin_rpow ⊢; linarith
  have hup1 := opa_upperPythag hp 1 f
  set y : ℝ := K₂ * ‖polyMulHardy p f Q‖ ^ s
  have h1y_le : 1 - y ≤ ‖monomial p 0 - polyMulHardy p f Q‖ ^ s := by
    dsimp [s, K₂, y, Q] at hup1 ⊢; linarith
  have hrpow_ge : (1 - y) ^ (r / s) ≤ ‖monomial p 0 - polyMulHardy p f Q‖ ^ r := by
    have h1 : (1 - y) ^ (r / s) ≤ (‖monomial p 0 - polyMulHardy p f Q‖ ^ s) ^ (r / s) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hy_le_one) h1y_le (by positivity)
    rwa [← Real.rpow_mul (norm_nonneg _), show s * (r / s) = r by field_simp [hs_pos.ne']] at h1
  have hbern := one_sub_one_sub_rpow_le ((one_le_div hs_pos).mpr hsr_lt.le) hy_le_one
  have hqf_s : ‖polyMulHardy p f Q‖ ^ s ≤ ‖a‖ ^ s * (1 + ‖w‖) ^ s := by
    have h1 := norm_polyMulHardy_linear_le f a w
    rw [← hopa, hf1, mul_one, mul_comm (1 + ‖w‖)] at h1
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hs_pos.le).trans_eq
      (Real.mul_rpow (norm_nonneg a) (by positivity))
  have hunif : K₁ * ‖lam‖ ^ r ≤ (r / s) * K₂ * (‖a‖ ^ s * (1 + ‖w‖) ^ s) := by
    calc K₁ * ‖lam‖ ^ r ≤ 1 - (1 - y) ^ (r / s) := by linarith
      _ ≤ (r / s) * y := hbern
      _ = (r / s) * K₂ * ‖polyMulHardy p f Q‖ ^ s := by dsimp [y]; ring
      _ ≤ (r / s) * K₂ * (‖a‖ ^ s * (1 + ‖w‖) ^ s) :=
          mul_le_mul_of_nonneg_left hqf_s (by positivity)
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · refine ⟨fun _ ↦ ?_, fun hgt' ↦ absurd hgt' hlt.not_gt⟩
    dsimp [r, s, K₁, K₂] at hunif
    rw [lowerPythagExp_of_le_two hlt.le, upperPythagExp_of_le_two hlt.le, Real.rpow_two] at hunif
    calc lowerPythagConst p * ‖lam‖ ^ 2
        ≤ (2 / p) * upperPythagConst p * (‖a‖ ^ p * (1 + ‖w‖) ^ p) := hunif
      _ ≤ (4 / p) * upperPythagConst p * (‖a‖ ^ p * (1 + ‖w‖) ^ p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hp0.le)
              hK2_pos.le) (by positivity)
      _ = (4 * upperPythagConst p / p) * ‖a‖ ^ p * (1 + ‖w‖) ^ p := by ring
  · refine ⟨fun hlt' ↦ absurd hlt' hgt.not_gt, fun _ ↦ ?_⟩
    dsimp [r, s, K₁, K₂] at hunif
    rw [lowerPythagExp_of_gt_two hgt, upperPythagExp_of_gt_two hgt, Real.rpow_two,
      Real.rpow_two] at hunif
    calc lowerPythagConst p * ‖lam‖ ^ p
        ≤ (p / 2) * upperPythagConst p * (‖a‖ ^ 2 * (1 + ‖w‖) ^ 2) := hunif
      _ ≤ p * upperPythagConst p * (‖a‖ ^ 2 * (1 + ‖w‖) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hK2_pos.le)
            (by positivity)
      _ = (p * upperPythagConst p) * ‖a‖ ^ 2 * (1 + ‖w‖) ^ 2 := by ring

/-- Upper bound on `‖f 0‖` in terms of the constant OPA `lam = (opa p 0 f).coeff 0`
(`1 < p < ∞`, `p ≠ 2`), generalizing Lemma `\label{whitewine2}` to all normalized `f` with
`f 0 ≠ 0`. -/
theorem norm_eval_zero_le_const_opaZero (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ C > 0, ∀ f : DiskHardySpace p, ‖f‖ = 1 → f 0 ≠ 0 →
      let lam := (opa p 0 f).coeff 0
      (p < 2 → ‖f 0‖ ≤ C * ‖lam‖ ^ (p - 1)) ∧ (2 < p → ‖f 0‖ ≤ C * ‖lam‖) := by
  set s : ℝ := upperPythagExp p; set K₂ : ℝ := upperPythagConst p
  have hs1 : 1 < s := upperPythagExp_gt_one hp; have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hs_sub_pos : 0 < s - 1 := sub_pos.mpr hs1; have hK2_pos : 0 < K₂ := upperPythagConst_pos hp
  set M : ℝ := max (2 ^ s * K₂) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _; have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  set c₀ : ℝ := 2 ^ ((s - 1) / s) * (2 * M) ^ (1 / s) * K₂ ^ ((s - 1) / s)
  refine ⟨c₀, by positivity, fun f hf1 hf0 ↦ ?_⟩
  dsimp only
  set lam : ℂ := (opa p 0 f).coeff 0
  have hopa0_eq : opa p 0 f = C lam :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (opa_natDegree_le hp 0 f))
  have hup0 := opa_upperPythag hp 0 f
  rw [show ‖polyMulHardy p f (opa p 0 f)‖ = ‖lam‖ by
    rw [hopa0_eq, polyMulHardy_C, norm_smul, hf1, mul_one]] at hup0
  have hf0_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
  have hf0_le1 : ‖f 0‖ ≤ 1 := (norm_eval_zero_le_norm f).trans_eq hf1
  set t : ℝ := (‖f 0‖ / (2 * M)) ^ ((s - 1)⁻¹)
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := (Real.rpow_le_rpow (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith)) (inv_nonneg.mpr hs_sub_pos.le)).trans_eq
    (Real.one_rpow _)
  set c : ℂ := ((t : ℝ) : ℂ) * conjPhase (f 0)
  have hc_norm : ‖c‖ = t := by
    dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_conjPhase hf0,
      mul_one]
  have hcf0 : c * f 0 = ((t * ‖f 0‖ : ℝ) : ℂ) := by
    dsimp [c]; rw [mul_assoc, conjPhase_mul_self hf0, ← Complex.ofReal_mul]
  have hmin_c := Real.rpow_le_rpow (norm_nonneg _)
    (norm_one_sub_opa_le hp 0 f (R := C c) (by simp)) hs_pos.le
  set g : DiskHardySpace p := f - f 0 • monomial p 0
  have hg0 : g 0 = 0 := by simp [g, monomial_apply_of_mem 0 (mem_ball_self zero_lt_one)]
  have hdecomp : (1 - c * f 0) • monomial p 0 + (-c) • g =
      monomial p 0 - polyMulHardy p f (C c) := by
    dsimp [g]; rw [polyMulHardy_C]; ext z hz; simp [hz]; ring
  have hup_c := norm_add_rpow_le_upperPythag hp
    ((const_isBirkhoffOrthogonal_of_eval_zero hp (1 - c * f 0) hg0).smul_right (-c))
  rw [hdecomp, norm_smul, norm_monomial, mul_one, norm_smul, norm_neg, hc_norm] at hup_c
  have h1sub_cf0 : ‖(1 : ℂ) - c * f 0‖ ^ s ≤ 1 - t * ‖f 0‖ := by
    have hprod_le1 : t * ‖f 0‖ ≤ 1 := by nlinarith
    rw [show ‖(1 : ℂ) - c * f 0‖ = 1 - t * ‖f 0‖ by
      rw [hcf0, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hprod_le1)]]
    exact rpow_le_self_of_mem_Icc (sub_nonneg.mpr hprod_le1)
      (sub_le_self 1 (mul_nonneg ht_pos.le hf0_pos.le)) hs1.le
  have hrem_le : K₂ * (t * ‖g‖) ^ s ≤ M * t ^ s := by
    rw [Real.mul_rpow ht_pos.le (norm_nonneg g)]
    have hg_s : K₂ * ‖g‖ ^ s ≤ M :=
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg g) (norm_sub_eval_zero_le_two hf1) hs_pos.le)
        hK2_pos.le).trans ((mul_comm _ _).le.trans (le_max_left _ _))
    exact (by ring : K₂ * (t ^ s * ‖g‖ ^ s) = (K₂ * ‖g‖ ^ s) * t ^ s).le.trans
      (mul_le_mul_of_nonneg_right hg_s (Real.rpow_nonneg ht_pos.le s))
  have hMt_eq : M * t ^ s = (1 / 2) * (t * ‖f 0‖) := by
    have hts : t ^ s = t * t ^ (s - 1) :=
      (congrArg (t ^ ·) (by ring : s = (s - 1) + 1)).trans
        (by rw [Real.rpow_add_one ht_pos.ne', mul_comm])
    have hts1 : t ^ (s - 1) = ‖f 0‖ / (2 * M) := by
      dsimp [t]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs_sub_pos.ne', Real.rpow_one]
    rw [hts, hts1]; field_simp [hM_pos.ne']
  have hhalf_le : (1 / 2) * (t * ‖f 0‖) ≤ K₂ * ‖lam‖ ^ s := by
    dsimp [s, K₂] at hup0 hmin_c hup_c ⊢; linarith
  have ht_f0 : t * ‖f 0‖ = ‖f 0‖ ^ (s / (s - 1)) / (2 * M) ^ ((s - 1)⁻¹) := by
    dsimp [t]; rw [Real.div_rpow hf0_pos.le (by positivity), div_mul_eq_mul_div,
      ← Real.rpow_add_one hf0_pos.ne']; congr 2; field_simp [hs_sub_pos.ne']; ring
  have hf0_pow : ‖f 0‖ ^ (s / (s - 1)) ≤ 2 * (2 * M) ^ ((s - 1)⁻¹) * (K₂ * ‖lam‖ ^ s) := by
    rw [ht_f0, mul_div_assoc', div_le_iff₀ (by positivity : 0 < (2 * M) ^ ((s - 1)⁻¹))] at hhalf_le
    linarith
  have hbd := Real.rpow_le_rpow (by positivity) hf0_pow (div_pos hs_sub_pos hs_pos).le
  rw [← Real.rpow_mul hf0_pos.le, div_mul_div_cancel₀ hs_sub_pos.ne', div_self hs_pos.ne',
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow zero_le_two (by positivity),
    Real.mul_rpow hK2_pos.le (Real.rpow_nonneg (norm_nonneg lam) s),
    ← Real.rpow_mul (by positivity : 0 ≤ 2 * M), ← Real.rpow_mul (norm_nonneg lam),
    show (s - 1)⁻¹ * ((s - 1) / s) = 1 / s by field_simp [hs_sub_pos.ne'],
    mul_div_cancel₀ _ hs_pos.ne', show 2 ^ ((s - 1) / s) * (2 * M) ^ (1 / s) *
      (K₂ ^ ((s - 1) / s) * ‖lam‖ ^ (s - 1)) = c₀ * ‖lam‖ ^ (s - 1) by dsimp [c₀]; ring] at hbd
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · exact ⟨fun _ ↦ by dsimp [s] at hbd; rwa [upperPythagExp_of_le_two hlt.le] at hbd,
      fun hgt' ↦ absurd hgt' hlt.not_gt⟩
  · refine ⟨fun hlt' ↦ absurd hlt' hgt.not_gt, fun _ ↦ ?_⟩
    dsimp [s] at hbd
    rwa [upperPythagExp_of_gt_two hgt, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hbd

/-- Two-sided small-root comparison between `‖w * f 0‖` and powers of the leading coefficient `‖a‖`
of `opa p 1 f = C a * (X - C w)` (`1 < p < ∞`, `p ≠ 2`). -/
theorem exists_delta_root_mul_eval_zero_bounds (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ δ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ (f : DiskHardySpace p) (a w : ℂ),
      ‖f‖ = 1 → f 0 ≠ 0 → opa p 1 f = Polynomial.C a * (X - Polynomial.C w) → ‖w‖ < δ →
        (p < 2 → C₁ * ‖a‖ ≤ ‖w * f 0‖ ∧ ‖w * f 0‖ ≤ C₂ * ‖a‖ ^ (p - 1)) ∧
        (2 < p → C₁ * ‖a‖ ^ (p - 1) ≤ ‖w * f 0‖ ∧ ‖w * f 0‖ ≤ C₂ * ‖a‖) := by
  set r : ℝ := lowerPythagExp p; set K₁ : ℝ := lowerPythagConst p
  set s : ℝ := upperPythagExp p; set K₂ : ℝ := upperPythagConst p
  have hr1 : 1 < r := lowerPythagExp_gt_one p; have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hs1 : 1 < s := upperPythagExp_gt_one hp; have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hK1_pos : 0 < K₁ := lowerPythagConst_pos hp
  have hK2_pos : 0 < K₂ := upperPythagConst_pos hp
  obtain ⟨δ, hδ_pos, hδ_half, hδ_small⟩ :=
    exists_delta_norm_opa_one_and_leading_le hp (ε := 1 / 2) (by norm_num)
  set C₁ : ℝ := K₁ / (r * 2 ^ r); set C₂ : ℝ := 2 ^ (s + 1) * K₂
  refine ⟨δ, hδ_pos, C₁, by positivity, C₂, by positivity, fun f a w hf1 hf0 hopa hw ↦ ?_⟩
  have hw_half : ‖w‖ ≤ 1 / 2 := hw.le.trans hδ_half
  have hw1 : ‖w‖ < 1 := by linarith
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (leading_ne_zero_of_opa_one_eq_linear hp hf0 hopa)
  obtain ⟨_, ha_le1⟩ := hδ_small f a w hf1 hopa hw; norm_num at ha_le1
  have hlower_bound : C₁ * ‖a‖ ^ (r - 1) ≤ ‖w * f 0‖ := by
    set g : DiskHardySpace p := polyMulHardy p f (X - C w)
    have hpyth_ag := opa_lowerPythag hp 1 f
    rw [show polyMulHardy p f (opa p 1 f) = a • g by rw [hopa, polyMulHardy_C_mul],
      norm_smul] at hpyth_ag
    have hev0_le : ‖(1 : ℂ) - a * g 0‖ ≤ ‖monomial p 0 - a • g‖ := by
      simpa [monomial_apply_of_mem 0 (mem_ball_self zero_lt_one)] using
        norm_eval_zero_le_norm (monomial p 0 - a • g)
    have hev0_rpow_le := Real.rpow_le_rpow (norm_nonneg _) hev0_le hr_pos.le
    have hag_rpow_le : ‖(1 : ℂ) - a * g 0‖ ^ r + K₁ * (‖a‖ * ‖g‖) ^ r ≤ 1 := by
      dsimp [r, K₁] at hpyth_ag ⊢; linarith
    set y : ℝ := 1 - ‖(1 : ℂ) - a * g 0‖
    have hbern := one_sub_one_sub_rpow_le (y := y) hr1.le (sub_le_self 1 (norm_nonneg _))
    rw [show 1 - y = ‖(1 : ℂ) - a * g 0‖ by dsimp [y]; ring] at hbern
    have hy_le_ag0 : y ≤ ‖a‖ * ‖w * f 0‖ := by
      have htri : 1 - ‖(1 : ℂ) - a * g 0‖ ≤ ‖a * g 0‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (1 - a * g 0)
      have hg0_val : g 0 = -(w * f 0) := by
        dsimp [g]; rw [polyMulHardy_apply_of_mem _ _ (mem_ball_self zero_lt_one)]; simp [neg_mul]
      calc y = 1 - ‖(1 : ℂ) - a * g 0‖ := rfl
        _ ≤ ‖a * g 0‖ := htri
        _ = ‖a‖ * ‖w * f 0‖ := by rw [hg0_val, norm_mul, norm_neg]
    have hg_ge_half : 1 / 2 ≤ ‖g‖ := by
      have hlin := norm_polyMulHardy_linear_ge f 1 hw1
      rw [C_1, one_mul, norm_one, mul_one, hf1, mul_one] at hlin; dsimp [g]; linarith
    have hg_rpow : (1 / 2) ^ r ≤ ‖g‖ ^ r := Real.rpow_le_rpow (by positivity) hg_ge_half hr_pos.le
    have hcomb : K₁ * (2 ^ r)⁻¹ * (‖a‖ ^ (r - 1) * ‖a‖) ≤ r * ‖a‖ * ‖w * f 0‖ := by
      have h1 : K₁ * (‖a‖ * ‖g‖) ^ r ≤ r * y := by linarith
      rw [Real.mul_rpow ha_pos.le (norm_nonneg g)] at h1
      calc K₁ * (2 ^ r)⁻¹ * (‖a‖ ^ (r - 1) * ‖a‖)
          = K₁ * (‖a‖ ^ r * (1 / 2 : ℝ) ^ r) := by
              rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel, one_div,
                Real.inv_rpow zero_le_two]; ring
        _ ≤ K₁ * (‖a‖ ^ r * ‖g‖ ^ r) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hg_rpow (Real.rpow_nonneg ha_pos.le r)) hK1_pos.le
        _ ≤ r * (‖a‖ * ‖w * f 0‖) := h1.trans (mul_le_mul_of_nonneg_left hy_le_ag0 hr_pos.le)
        _ = r * ‖a‖ * ‖w * f 0‖ := by ring
    have htwo_pos : (0 : ℝ) < 2 ^ r := by positivity
    rw [show C₁ * ‖a‖ ^ (r - 1) = (K₁ * (2 ^ r)⁻¹ * (‖a‖ ^ (r - 1) * ‖a‖)) / (r * ‖a‖) by
      dsimp [C₁]; field_simp [hr_pos.ne', ha_pos.ne', htwo_pos.ne']]
    exact (div_le_iff₀ (mul_pos hr_pos ha_pos)).mpr (by linarith)
  have hupper_bound : ‖w * f 0‖ ≤ C₂ * ‖a‖ ^ (s - 1) := by
    set Q : ℂ[X] := opa p 1 f
    have hup1 := opa_upperPythag hp 1 f
    have hQf_le_2a : ‖polyMulHardy p f Q‖ ≤ 2 * ‖a‖ := by
      have h1 := norm_polyMulHardy_linear_le f a w
      rw [← hopa, hf1, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) ha_pos.le)
    have hQf_s : K₂ * ‖polyMulHardy p f Q‖ ^ s ≤ 2 ^ s * K₂ * ‖a‖ ^ s :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hQf_le_2a hs_pos.le)
        hK2_pos.le).trans_eq (by rw [Real.mul_rpow zero_le_two ha_pos.le]; ring)
    have hf0_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
    have hf0_le1 : ‖f 0‖ ≤ 1 := (norm_eval_zero_le_norm f).trans_eq hf1
    set u : ℂ := ((‖a‖ : ℝ) : ℂ); set v : ℂ := -(((‖w‖ : ℝ) : ℂ) * conjPhase (f 0))
    set R : ℂ[X] := C u * (X - C v)
    have hR_deg : R.natDegree ≤ 1 := natDegree_mul_le.trans
      ((add_le_add (natDegree_C u).le (natDegree_X_sub_C_le v)).trans_eq (zero_add 1))
    have hmin_R := Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_opa_le hp 1 f hR_deg) hs_pos.le
    have huvf0 : u * v * f 0 = -((‖a‖ * ‖w * f 0‖ : ℝ) : ℂ) := by
      dsimp [u, v]
      rw [mul_neg, neg_mul, neg_inj, mul_assoc, mul_assoc ((‖w‖ : ℝ) : ℂ),
        conjPhase_mul_self hf0, ← Complex.ofReal_mul, ← Complex.ofReal_mul, norm_mul]
    have hv_norm : ‖v‖ = ‖w‖ := by
      dsimp [v]; rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        norm_conjPhase hf0, mul_one]
    set h : DiskHardySpace p :=
      -polyMulHardy p f (C u * X ^ 1) + (u * v) • (f - f 0 • monomial p 0)
    have hh0 : h 0 = 0 := by
      dsimp [h]
      rw [DiskHardySpace.add_apply, DiskHardySpace.neg_apply,
        polyMulHardy_apply_of_mem _ _ (mem_ball_self zero_lt_one),
        DiskHardySpace.smul_apply, DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
        monomial_apply_of_mem 0 (mem_ball_self zero_lt_one)]
      simp
    have hdecomp_R : (1 + u * v * f 0) • monomial p 0 + h =
        monomial p 0 - polyMulHardy p f R := by
      dsimp [h, R]
      have hpoly : C u * (X - C v) = C u * X ^ 1 - C (u * v) := by rw [pow_one, mul_sub, ← C_mul]
      rw [hpoly, polyMulHardy_sub_right, polyMulHardy_C]; ext z hz; simp [hz]; ring
    have hup_R := norm_add_rpow_le_upperPythag hp
      (const_isBirkhoffOrthogonal_of_eval_zero hp (1 + u * v * f 0) hh0)
    rw [hdecomp_R, norm_smul, norm_monomial, mul_one] at hup_R
    have hh_norm : ‖h‖ ≤ 2 * ‖a‖ := by
      have hu_norm : ‖u‖ = ‖a‖ := by
        dsimp [u]; rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      calc ‖h‖ ≤ ‖-polyMulHardy p f (C u * X ^ 1)‖ +
            ‖(u * v) • (f - f 0 • monomial p 0)‖ := norm_add_le _ _
        _ = ‖a‖ + ‖a‖ * ‖w‖ * ‖f - f 0 • monomial p 0‖ := by
            rw [norm_neg, polyMulHardy_C_mul, norm_smul, norm_polyMulHardy_X_pow, hf1, mul_one,
              norm_smul, norm_mul, hu_norm, hv_norm]
        _ ≤ ‖a‖ + ‖a‖ * (1 / 2) * 2 := add_le_add le_rfl
            ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_half ha_pos.le)
              (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
                (norm_sub_eval_zero_le_two hf1) (by positivity)))
        _ = 2 * ‖a‖ := by ring
    have hh_s : K₂ * ‖h‖ ^ s ≤ 2 ^ s * K₂ * ‖a‖ ^ s :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg h) hh_norm hs_pos.le)
        hK2_pos.le).trans_eq (by rw [Real.mul_rpow zero_le_two ha_pos.le]; ring)
    have hawf0_le1 : ‖a‖ * ‖w * f 0‖ ≤ 1 := by
      rw [norm_mul]; have hwf0 : ‖w‖ * ‖f 0‖ ≤ 1 := by nlinarith [norm_nonneg w]
      nlinarith [mul_nonneg (norm_nonneg w) hf0_pos.le]
    have h1add_uvf0 : ‖(1 : ℂ) + u * v * f 0‖ ^ s ≤ 1 - ‖a‖ * ‖w * f 0‖ := by
      rw [show ‖(1 : ℂ) + u * v * f 0‖ = 1 - ‖a‖ * ‖w * f 0‖ by
        rw [huvf0, ← sub_eq_add_neg, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hawf0_le1)]]
      exact rpow_le_self_of_mem_Icc (sub_nonneg.mpr hawf0_le1)
        (sub_le_self 1 (by positivity)) hs1.le
    have hcomb : ‖a‖ * ‖w * f 0‖ ≤ C₂ * (‖a‖ ^ (s - 1) * ‖a‖) := by
      have h3 : ‖a‖ * ‖w * f 0‖ ≤ 2 * (2 ^ s * K₂ * ‖a‖ ^ s) := by
        dsimp [s, K₂, Q] at hup1 hmin_R hup_R ⊢; linarith
      exact h3.trans_eq (by
        dsimp [C₂]
        rw [Real.rpow_add_one two_pos.ne', ← Real.rpow_add_one ha_pos.ne', sub_add_cancel]; ring)
    exact le_of_mul_le_mul_right (by linarith) ha_pos
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun hgt' ↦ absurd hgt' hlt.not_gt⟩
    · dsimp [r] at hlower_bound
      rwa [lowerPythagExp_of_le_two hlt.le, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one] at hlower_bound
    · dsimp [s] at hupper_bound; rwa [upperPythagExp_of_le_two hlt.le] at hupper_bound
  · refine ⟨fun hlt' ↦ absurd hlt' hgt.not_gt, fun _ ↦ ⟨?_, ?_⟩⟩
    · dsimp [r] at hlower_bound; rwa [lowerPythagExp_of_gt_two hgt] at hlower_bound
    · dsimp [s] at hupper_bound
      rwa [upperPythagExp_of_gt_two hgt, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one] at hupper_bound

/-! ### Sharpness and Proof-Step Refutations for Section 5 Constants -/

private lemma one_add_rpow_lt_one_add_mul {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    (1 + u) ^ α < 1 + α * u := by
  set v : ℝ := (1 + u) ^ α
  have hv_gt : 1 < v := Real.one_lt_rpow (by linarith) hα0
  have hβ : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
  have hvβ : v ^ α⁻¹ = 1 + u := by
    dsimp [v]; rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  set m : ℝ := (1 + v) / 2
  have hm_gt : 1 < m := by dsimp [m]; linarith
  have h1 := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hβ.le (by linarith : 0 ≤ m) zero_le_one
  have h2 := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hβ.le (by linarith : 0 ≤ v)
    (by linarith : 0 ≤ m)
  simp only [Real.one_rpow, mul_one] at h1
  have hm_pow : 1 < m ^ (α⁻¹ - 1) := Real.one_lt_rpow hm_gt (sub_pos.mpr hβ)
  have hv_sub_pos : 0 < v - m := by dsimp [m]; linarith
  have hm_sub : m - 1 = v - m := by dsimp [m]; ring
  have hstrict : α⁻¹ * (v - 1) < v ^ α⁻¹ - 1 := by
    have hmul : α⁻¹ * (v - m) < α⁻¹ * m ^ (α⁻¹ - 1) * (v - m) := by
      have := mul_lt_mul_of_pos_left hm_pow (by positivity : 0 < α⁻¹)
      rw [mul_one] at this
      exact mul_lt_mul_of_pos_right this hv_sub_pos
    have hsum : α⁻¹ * (m - 1) + α⁻¹ * (v - m) = α⁻¹ * (v - 1) := by ring
    linarith
  rw [hvβ] at hstrict
  have hmul_α := mul_lt_mul_of_pos_left hstrict hα0
  rw [← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul] at hmul_α
  linarith

/-- On the sharp range `2 < p < 2√2` (`p ^ 2 < 8`), the verbatim compiled constant
`p * K₁ / (4 * K₂)` of Lemma `\label{pumpkinpie2}` (`OPAs_ACT_I_FINAL.tex:747`) holds under the
standing normalization `‖f‖ = 1` (`L711`). -/
theorem exists_delta_root_ge_tex_const_of_lt_sqrt_eight (hp2 : 2 < p) (hp8 : p ^ 2 < 8) :
    ∃ δ > 0, ∀ (f : DiskHardySpace p) (a w : ℂ),
      ‖f‖ = 1 → f 0 ≠ 0 → opa p 1 f = C a * (X - C w) → ‖w‖ < δ →
        (p * lowerPythagConst p / (4 * upperPythagConst p)) * ‖a‖ ^ (p - 2) ≤ ‖w‖ ^ 2 := by
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set K₁ : ℝ := lowerPythagConst p; set K₂ : ℝ := upperPythagConst p
  have hK1_pos : 0 < K₁ := lowerPythagConst_pos hp
  have hK2_pos : 0 < K₂ := upperPythagConst_pos hp
  set α : ℝ := 2 / p
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := (div_lt_one hp0).mpr hp2
  have h8_gt : 1 < 8 / p ^ 2 := (one_lt_div (sq_pos_of_pos hp0)).mpr hp8
  set M : ℝ := (8 / p ^ 2) ^ (1 - α)⁻¹ - 1
  have hM_pos : 0 < M := sub_pos.mpr (Real.one_lt_rpow h8_gt (inv_pos.mpr (sub_pos.mpr hα1)))
  set ε : ℝ := (1 / 2) * (M / K₁) ^ p⁻¹
  obtain ⟨δ, hδ_pos, _, hδ_small⟩ :=
    exists_delta_norm_opa_one_and_leading_le hp (by positivity : 0 < ε)
  refine ⟨δ, hδ_pos, fun f a w hf1 hf0 hopa hw ↦ ?_⟩
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (leading_ne_zero_of_opa_one_eq_linear hp hf0 hopa)
  obtain ⟨_, ha_le⟩ := hδ_small f a w hf1 hopa hw
  have hx_le : K₁ * ‖a‖ ^ p ≤ M := by
    have ha_le' : ‖a‖ ≤ (M / K₁) ^ p⁻¹ := by dsimp [ε] at ha_le; linarith
    have hpow := Real.rpow_le_rpow ha_pos.le ha_le' hp0.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hK1_pos.le).trans_eq (mul_div_cancel₀ M hK1_pos.ne')
  have horth_opa := one_sub_opa_isBirkhoffOrthogonal hp 1 f
    ((natDegree_C (-(a * w))).le.trans (Nat.zero_le 1))
  have hsum_eq : monomial p 0 - polyMulHardy p f (opa p 1 f) + polyMulHardy p f (C (-(a * w))) =
      monomial p 0 - polyMulHardy p f (C a * X ^ 1) := by
    have hpoly : opa p 1 f - C (-(a * w)) = C a * X ^ 1 := by
      rw [hopa, pow_one, mul_sub, C_neg, ← C_mul]; ring
    rw [← hpoly, polyMulHardy_sub_right]; abel
  have hup := norm_add_rpow_le_upperPythag hp horth_opa
  rw [hsum_eq, polyMulHardy_C, norm_smul, norm_neg, norm_mul, hf1, mul_one,
    upperPythagExp_of_gt_two hp2] at hup
  have hQ_sq_le : ‖monomial p 0 - polyMulHardy p f (opa p 1 f)‖ ^ (2 : ℝ) ≤ 1 := by
    have h0 := norm_one_sub_opa_le hp 1 f (R := 0) (by simp)
    rw [polyMulHardy_zero_right, sub_zero, norm_monomial] at h0
    exact (Real.rpow_le_rpow (norm_nonneg _) h0 zero_le_two).trans_eq (Real.one_rpow 2)
  have horth_azf : IsBirkhoffOrthogonal ℂ (monomial p 0) (-polyMulHardy p f (C a * X ^ 1)) := by
    refine (one_isBirkhoffOrthogonal_iff hp _).mpr ?_
    rw [DiskHardySpace.neg_apply, polyMulHardy_apply_of_mem _ _ (mem_ball_self zero_lt_one)]; simp
  have hlow := norm_add_rpow_ge_lowerPythag hp horth_azf
  rw [← sub_eq_add_neg, norm_monomial, lowerPythagExp_of_gt_two hp2, Real.one_rpow,
    show ‖-polyMulHardy p f (C a * X ^ 1)‖ = ‖a‖ by
      rw [norm_neg, polyMulHardy_C_mul, norm_smul, norm_polyMulHardy_X_pow, hf1, mul_one]] at hlow
  have hlow2 : (1 + K₁ * ‖a‖ ^ p) ^ α ≤
      ‖monomial p 0 - polyMulHardy p f (C a * X ^ 1)‖ ^ (2 : ℝ) := by
    have h1 : (1 + K₁ * ‖a‖ ^ p) ^ α ≤
        (‖monomial p 0 - polyMulHardy p f (C a * X ^ 1)‖ ^ p) ^ α :=
      Real.rpow_le_rpow (by positivity) hlow hα0.le
    rwa [← Real.rpow_mul (norm_nonneg _), show p * α = 2 by dsimp [α]; field_simp [hp0.ne']] at h1
  set x : ℝ := K₁ * ‖a‖ ^ p
  have hx_nn : 0 ≤ x := by positivity
  have h1x_le : (1 + x) ^ (1 - α) ≤ 8 / p ^ 2 := by
    have h1 := Real.rpow_le_rpow (by linarith) (show 1 + x ≤ 1 + M by linarith)
      (sub_nonneg.mpr hα1.le)
    have h1M : 1 + M = (8 / p ^ 2) ^ (1 - α)⁻¹ := by dsimp [M]; ring
    rw [h1M, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (sub_pos.mpr hα1).ne',
      Real.rpow_one] at h1
    exact h1
  set v : ℝ := (1 + x) ^ α
  have hv_ge : 1 ≤ v := Real.one_le_rpow (by linarith) hα0.le
  have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow ((one_le_inv₀ hα0).mpr hα1.le)
    zero_le_one (zero_le_one.trans hv_ge)
  have hvβ : v ^ α⁻¹ = 1 + x := by
    dsimp [v]; rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  have hvβ1 : v ^ (α⁻¹ - 1) = (1 + x) ^ (1 - α) := by
    dsimp [v]; rw [← Real.rpow_mul (by linarith), mul_sub, mul_inv_cancel₀ hα0.ne', mul_one]
  rw [hvβ, hvβ1, Real.one_rpow] at htan
  have hbin : 1 + (p / 4) * x ≤ v := by
    have hslope : α⁻¹ * (1 + x) ^ (1 - α) ≤ 4 / p := by
      have hmul := mul_le_mul_of_nonneg_left h1x_le (inv_nonneg.mpr hα0.le)
      exact hmul.trans_eq (by dsimp [α]; field_simp [hp0.ne']; ring)
    have hx_bound : x ≤ (4 / p) * (v - 1) := by
      have h1 : x ≤ α⁻¹ * (1 + x) ^ (1 - α) * (v - 1) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hv_ge))
    have hmul := mul_le_mul_of_nonneg_left hx_bound (by positivity : 0 ≤ p / 4)
    have hcancel : (p / 4) * ((4 / p) * (v - 1)) = v - 1 := by field_simp [hp0.ne']
    linarith
  have hcomb : (p / 4) * K₁ * (‖a‖ ^ (p - 2) * ‖a‖ ^ 2) ≤ K₂ * (‖a‖ ^ 2 * ‖w‖ ^ 2) := by
    have h1 : (p / 4) * x ≤ K₂ * (‖a‖ * ‖w‖) ^ (2 : ℝ) := by
      dsimp [K₂, v] at hup hQ_sq_le hlow2 hbin ⊢; linarith [hbin.trans (hlow2.trans hup)]
    rw [show x = K₁ * (‖a‖ ^ (p - 2) * ‖a‖ ^ 2) by
        dsimp [x]; rw [← Real.rpow_two ‖a‖, ← Real.rpow_add ha_pos, sub_add_cancel],
      Real.mul_rpow ha_pos.le (norm_nonneg w), Real.rpow_two, Real.rpow_two] at h1
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 4 * K₂)]
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos ha_pos)
  calc p * K₁ * ‖a‖ ^ (p - 2) * ‖a‖ ^ 2
      = 4 * ((p / 4) * K₁ * (‖a‖ ^ (p - 2) * ‖a‖ ^ 2)) := by ring
    _ ≤ 4 * (K₂ * (‖a‖ ^ 2 * ‖w‖ ^ 2)) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
    _ = ‖w‖ ^ 2 * (4 * K₂) * ‖a‖ ^ 2 := by ring

omit [Fact (1 ≤ p)] in
/-- **Refutation of the `1 < p < 2` binomial step for Lemma `\label{pumpkinpie2}`
(`OPAs_ACT_I_FINAL.tex:746`)**: for every `1 < p < 2` and every `x > 0`, the `\eqref{stuffing2}`
analogue `((1 + K₁ x)^{p/2} - 1) / K₂` is strictly smaller than `(p K₁ / K₂) x`, so the stated
constant `p K₁ / K₂` of `L746` cannot follow from `\eqref{stuffing2}`. -/
theorem not_pumpkinpie2_binomial_step_lt_two (hp1 : 1 < p) (hp2 : p < 2) {x : ℝ} (hx : 0 < x) :
    ¬ ((p * lowerPythagConst p / upperPythagConst p) * x ≤
      ((1 + lowerPythagConst p * x) ^ (p / 2) - 1) / upperPythagConst p) := by
  have hK1_pos : 0 < lowerPythagConst p := lowerPythagConst_pos hp1
  have hK2_pos : 0 < upperPythagConst p := upperPythagConst_pos hp1
  have hu : 0 < lowerPythagConst p * x := mul_pos hK1_pos hx
  have hlt := one_add_rpow_lt_one_add_mul (by linarith : 0 < p / 2) (by linarith : p / 2 < 1) hu
  intro hle
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hK2_pos] at hle
  nlinarith

omit [Fact (1 ≤ p)] in
/-- **Refutation of the `2 < p` transcription and binomial steps for Lemma `\label{pumpkinpie2}`
(`OPAs_ACT_I_FINAL.tex:747, 784-791`)**:
1. For every `2 < p`, the constant `K₁ / (p K₂)` obtained by dividing `\eqref{cranberry2}` (`L785`)
   by `|a|²` (`L791`) is strictly smaller than the stated constant `p K₁ / (4 K₂)` of `L747`.
2. For every `p` with `8 ≤ p²` (in particular `p = 4`) and every `x > 0`, the `\eqref{stuffing2}`
   bound `((1 + K₁ x)^{2/p} - 1) / K₂` is strictly smaller than `(p K₁ / (4 K₂)) x`. -/
theorem not_pumpkinpie2_binomial_step_gt_two (hp2 : 2 < p) :
    lowerPythagConst p / (p * upperPythagConst p) <
      p * lowerPythagConst p / (4 * upperPythagConst p) ∧
    (8 ≤ p ^ 2 → ∀ x : ℝ, 0 < x →
      ¬ ((p * lowerPythagConst p / (4 * upperPythagConst p)) * x ≤
        ((1 + lowerPythagConst p * x) ^ (2 / p) - 1) / upperPythagConst p)) := by
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hK1_pos : 0 < lowerPythagConst p := lowerPythagConst_pos hp
  have hK2_pos : 0 < upperPythagConst p := upperPythagConst_pos hp
  refine ⟨?_, fun hp8 x hx hle ↦ ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 4 < p ^ 2 := by nlinarith
    nlinarith [mul_pos hK1_pos hK2_pos]
  · have hu : 0 < lowerPythagConst p * x := mul_pos hK1_pos hx
    have hlt := one_add_rpow_lt_one_add_mul (by positivity : 0 < 2 / p)
      ((div_lt_one hp0).mpr hp2) hu
    have hcoef : 2 / p ≤ p / 4 := by
      rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
    have hmul : (p * lowerPythagConst p / 4) * x ≤ (1 + lowerPythagConst p * x) ^ (2 / p) - 1 := by
      have h1 : (p * lowerPythagConst p / (4 * upperPythagConst p)) * x =
          ((p * lowerPythagConst p / 4) * x) / upperPythagConst p := by ring
      rw [h1, div_le_div_iff_of_pos_right hK2_pos] at hle; exact hle
    have h2 : (2 / p) * (lowerPythagConst p * x) ≤ (p * lowerPythagConst p / 4) * x := by
      have := mul_le_mul_of_nonneg_right hcoef hu.le
      linarith
    linarith

/-- **Refutation of the `K₂` lower-Pythagorean step in Lemma `\label{ginandtonic2}`
(`OPAs_ACT_I_FINAL.tex:804`)**: for every `1 < p < 2`, `K₁ < K₂`, and on the normalized Hardy
function `f = DiskHardySpace.monomial p 0` (`‖f‖ = 1`, `f 0 ≠ 0`), the `K₂`-weighted lower
Pythagorean inequality `K₂ * ‖lam‖² ≤ 1 - ‖1 - lam • f‖²` fails. -/
theorem not_ginandtonic2_lower_pythag_step_lt_two (hp1 : 1 < p) (hp2 : p < 2) :
    let f : DiskHardySpace p := DiskHardySpace.monomial p 0
    let lam : ℂ := (opa p 0 f).coeff 0
    lowerPythagConst p < upperPythagConst p ∧
    ‖f‖ = 1 ∧ f 0 ≠ 0 ∧
    ¬ (upperPythagConst p * ‖lam‖ ^ 2 ≤
      1 - ‖DiskHardySpace.monomial p 0 - polyMulHardy p f (opa p 0 f)‖ ^ 2) := by
  intro f lam
  have hK1_lt : lowerPythagConst p < 1 := by
    rw [lowerPythagConst_of_le_two hp2.le]; linarith
  have h2_lt : (2 : ℝ) ^ (p - 1) < 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (show p - 1 < 1 by linarith)
    simpa using h
  have h2_gt : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.one_lt_rpow one_lt_two (by linarith)
  have hK2_gt : 1 < upperPythagConst p := by
    rw [upperPythagConst_of_le_two hp2.le]
    exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
  have hf1 : ‖f‖ = 1 := norm_monomial p 0
  have hf0 : f 0 ≠ 0 := by
    dsimp [f]; rw [monomial_apply_of_mem 0 (mem_ball_self zero_lt_one), pow_zero]; exact one_ne_zero
  have hf_ne : f ≠ 0 := fun h ↦ by rw [h, norm_zero] at hf1; norm_num at hf1
  have hopa1 : opa p 0 f = 1 := by
    symm; rw [eq_opa_iff hp1 0 hf_ne]
    refine ⟨by simp, fun R _ ↦ ?_⟩
    rw [polyMulHardy_one_right, sub_self, norm_zero]; exact norm_nonneg _
  refine ⟨hK1_lt.trans hK2_gt, hf1, hf0, fun hle ↦ ?_⟩
  have hlam : lam = 1 := by dsimp [lam]; rw [hopa1]; simp
  rw [hopa1, polyMulHardy_one_right, sub_self, norm_zero, hlam, norm_one] at hle
  norm_num at hle; linarith

end AsymptoticLemmas

end Papers.arxiv_2305_16068
