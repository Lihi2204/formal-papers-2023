module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2310_12548.CuntzCalculus
import Papers.arxiv_2310_12548.OrderZeroMatrixUnits

/-!
# Functional-Calculus and Polynomial-Transfer Helpers for Order-Zero Perturbation

Auxiliary scalar functions, continuous functional calculus norm estimates, and polynomial
transfer inequalities supporting the proof of Theorem 2.15
(`Papers.arxiv_2310_12548.exists_orderZero_cpc_perturb`) in
`Papers/arxiv_2310_12548/OrderZeroPerturb.lean`. All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12548.oz_norm_sub_tri`, `Papers.arxiv_2310_12548.oz_norm_sub_tri3`,
  `Papers.arxiv_2310_12548.oz_norm_mul_le_left`, `Papers.arxiv_2310_12548.oz_norm_mul_le_right`,
  `Papers.arxiv_2310_12548.oz_norm_mul3_one`: norm and contraction inequalities used across the
  order-zero perturbation chain.
- `Papers.arxiv_2310_12548.ozLiftFun`, `Papers.arxiv_2310_12548.ozG1Fun`,
  `Papers.arxiv_2310_12548.ozKFun`, `Papers.arxiv_2310_12548.ozPFun`: regularized scalar
  functions for the polar-decomposition and cut-down perturbation steps.
- `Papers.arxiv_2310_12548.ozW`, `Papers.arxiv_2310_12548.ozS`: images of matrix units
  under an order-zero map and their symmetrized diagonal compressions.
- `Papers.arxiv_2310_12548.exists_delta_oz_cfc_transfer`: uniform continuous-functional-calculus
  transfer inequality across order-zero matrix units.
-/

public section
noncomputable section

open Filter Topology WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

/-! ### Scalar Functions and Norm Helpers -/

section Helpers

/-- Triangle inequality in difference form: `‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖`. -/
lemma oz_norm_sub_tri {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
  simpa [sub_add_sub_cancel] using norm_add_le (u - v) (v - w)

/-- Three-step triangle inequality in difference form. -/
lemma oz_norm_sub_tri3 {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  (oz_norm_sub_tri a c d).trans (add_le_add (oz_norm_sub_tri a b c) le_rfl)

/-- Left multiplication by a contraction does not increase the norm. -/
lemma oz_norm_mul_le_left {A : Type*} [NonUnitalSeminormedRing A] {a b : A}
    (ha : ‖a‖ ≤ 1) : ‖a * b‖ ≤ ‖b‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _))

/-- Right multiplication by a contraction does not increase the norm. -/
lemma oz_norm_mul_le_right {A : Type*} [NonUnitalSeminormedRing A] {a b : A}
    (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ ‖a‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_one _))

/-- Two-sided multiplication by contractions does not increase the norm. -/
lemma oz_norm_mul3_one {A : Type*} [NonUnitalSeminormedRing A] {a b c : A}
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a * b * c‖ ≤ ‖b‖ :=
  (oz_norm_mul_le_right hc).trans (oz_norm_mul_le_left ha)

/-- The square root of a positive contraction is a contraction. -/
lemma oz_sqrt_contraction_le_one {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) (ha1 : ‖a‖ ≤ 1) : ‖CFC.sqrt a‖ ≤ 1 := by
  have hsq : ‖CFC.sqrt a‖ * ‖CFC.sqrt a‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self a ha]
    exact ha1
  nlinarith [norm_nonneg (CFC.sqrt a)]

/-- Expresses `CFC.sqrt (CStarAlgebra.cutDown η a)` directly via real non-unital CFC. -/
lemma oz_sqrt_cutDown_eq {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (_ha : 0 ≤ a) {η : ℝ} (hη : 0 < η) :
    CFC.sqrt (CStarAlgebra.cutDown η a) =
      cfcₙ (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun η t)) a := by
  have hcd_nn : 0 ≤ CStarAlgebra.cutDown η a := CStarAlgebra.cutDown_nonneg η a
  rw [cfcₙ_sqrt_eq_cfcₙ_real hcd_nn, CStarAlgebra.cutDown_def,
    show (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun η t)) =
      (fun t : ℝ ↦ Real.sqrt (max t 0)) ∘ (CStarAlgebra.cutFun η) by
    ext t; simp [max_eq_left (CStarAlgebra.cutFun_nonneg η t)]]
  exact (cfcₙ_comp (fun t : ℝ ↦ Real.sqrt (max t 0)) (CStarAlgebra.cutFun η) a
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn (by simp)
    (CStarAlgebra.continuous_cutFun η).continuousOn
    (CStarAlgebra.cutFun_zero_of_nonneg hη.le)).symm

/-- Regularized scalar function `t ↦ (max t 0)^(1/4) / max ((max t 0)^(1/2)) η₅` used to
rescale `y` so that `ỹ* ỹ ≈ (y* y)^(1/2)`. -/
def ozLiftFun (η₅ t : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (max t 0)) / max (Real.sqrt (max t 0)) η₅

/-- Function-level unfolding lemma for `ozLiftFun`. -/
theorem ozLiftFun_def (η₅ : ℝ) :
    ozLiftFun η₅ = fun t ↦ Real.sqrt (Real.sqrt (max t 0)) / max (Real.sqrt (max t 0)) η₅ := by
  rfl

/-- Pointwise evaluation lemma for `ozLiftFun`. -/
theorem ozLiftFun_apply (η₅ t : ℝ) :
    ozLiftFun η₅ t = Real.sqrt (Real.sqrt (max t 0)) / max (Real.sqrt (max t 0)) η₅ := by
  rfl

/-- Continuity of `ozLiftFun η₅` for `0 < η₅`. -/
lemma continuous_ozLiftFun {η₅ : ℝ} (hη₅ : 0 < η₅) : Continuous (ozLiftFun η₅) :=
  (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (continuous_id.max continuous_const))).div
    ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).max continuous_const)
    fun _ ↦ ne_of_gt (lt_of_lt_of_le hη₅ (le_max_right _ _))

/-- `ozLiftFun η₅` vanishes at `0`. -/
lemma ozLiftFun_zero (η₅ : ℝ) : ozLiftFun η₅ 0 = 0 := by
  rw [ozLiftFun_apply, max_eq_left le_rfl, Real.sqrt_zero, Real.sqrt_zero, zero_div]

private lemma ozLiftFun_mul_sq_eq {η₅ : ℝ} (hη₅ : 0 < η₅) {u : ℝ} (hu : η₅ ^ 2 ≤ u) :
    u * (ozLiftFun η₅ u) ^ 2 = Real.sqrt u := by
  have hu0 : 0 ≤ u := (sq_nonneg η₅).trans hu
  have hsq : η₅ ≤ Real.sqrt u := (Real.sqrt_sq hη₅.le) ▸ Real.sqrt_le_sqrt hu
  have hsq_pos : 0 < Real.sqrt u := hη₅.trans_le hsq
  rw [ozLiftFun_apply, max_eq_left hu0, max_eq_left hsq, div_pow,
    Real.sq_sqrt (Real.sqrt_nonneg u)]
  field_simp; rw [Real.sq_sqrt hu0]

/-- Norm bound `‖cfcₙ (ozLiftFun η₅) a‖ ≤ 1 / √η₅` for positive `a`. -/
lemma norm_cfcₙ_ozLiftFun_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) {η₅ : ℝ} (hη₅ : 0 < η₅) :
    ‖cfcₙ (ozLiftFun η₅) a‖ ≤ 1 / Real.sqrt η₅ := by
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := quasispectrum_nonneg_of_nonneg a ha t ht
  rw [ozLiftFun_apply, Real.norm_of_nonneg (by positivity), max_eq_left ht0,
    div_le_div_iff₀ (lt_of_lt_of_le hη₅ (le_max_right _ _)) (Real.sqrt_pos.mpr hη₅)]
  by_cases h5 : η₅ ≤ Real.sqrt t
  · rw [max_eq_left h5]
    calc Real.sqrt (Real.sqrt t) * Real.sqrt η₅
          ≤ Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h5) (Real.sqrt_nonneg _)
      _ = 1 * Real.sqrt t := by rw [one_mul, Real.mul_self_sqrt (Real.sqrt_nonneg t)]
  · push Not at h5; rw [max_eq_right h5.le, one_mul]
    calc Real.sqrt (Real.sqrt t) * Real.sqrt η₅ ≤ Real.sqrt η₅ * Real.sqrt η₅ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h5.le) (Real.sqrt_nonneg _)
      _ = η₅ := Real.mul_self_sqrt hη₅.le

/-- Regularized scalar function `t ↦ plateauFun η₅ t / max (√(max t 0)) (√η₅)`. -/
def ozG1Fun (η₅ t : ℝ) : ℝ :=
  CStarAlgebra.plateauFun η₅ t / max (Real.sqrt (max t 0)) (Real.sqrt η₅)

/-- Function-level unfolding lemma for `ozG1Fun`. -/
theorem ozG1Fun_def (η₅ : ℝ) :
    ozG1Fun η₅ = fun t ↦
      CStarAlgebra.plateauFun η₅ t / max (Real.sqrt (max t 0)) (Real.sqrt η₅) := by
  rfl

/-- Pointwise evaluation lemma for `ozG1Fun`. -/
theorem ozG1Fun_apply (η₅ t : ℝ) :
    ozG1Fun η₅ t = CStarAlgebra.plateauFun η₅ t / max (Real.sqrt (max t 0)) (Real.sqrt η₅) := by
  rfl

/-- Continuity of `ozG1Fun η₅` for `0 < η₅`. -/
lemma continuous_ozG1Fun {η₅ : ℝ} (hη₅ : 0 < η₅) : Continuous (ozG1Fun η₅) :=
  (CStarAlgebra.continuous_plateauFun η₅).div
    ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).max continuous_const)
    fun _ ↦ ne_of_gt (lt_of_lt_of_le (Real.sqrt_pos.mpr hη₅) (le_max_right _ _))

/-- `ozG1Fun η₅` vanishes at `0`. -/
lemma ozG1Fun_zero (η₅ : ℝ) : ozG1Fun η₅ 0 = 0 := by
  rw [ozG1Fun_apply, CStarAlgebra.plateauFun_zero, zero_div]

/-- Nonnegativity of `ozG1Fun η₅` for `0 < η₅`. -/
lemma ozG1Fun_nonneg {η₅ : ℝ} (hη₅ : 0 < η₅) (t : ℝ) : 0 ≤ ozG1Fun η₅ t :=
  div_nonneg (CStarAlgebra.plateauFun_nonneg η₅ t)
    (lt_of_lt_of_le (Real.sqrt_pos.mpr hη₅) (le_max_right _ _)).le

/-- Norm bound `‖cfcₙ (ozG1Fun η₆) a‖ ≤ 1 / √η₆` for positive `a`. -/
lemma norm_cfcₙ_ozG1Fun_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) {η₆ : ℝ} (hη₆ : 0 < η₆) :
    ‖cfcₙ (ozG1Fun η₆) a‖ ≤ 1 / Real.sqrt η₆ := by
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := quasispectrum_nonneg_of_nonneg a ha t ht
  rw [Real.norm_of_nonneg (ozG1Fun_nonneg hη₆ t), ozG1Fun_apply, max_eq_left ht0]
  exact div_le_div₀ zero_le_one (CStarAlgebra.plateauFun_le_one η₆ t)
    (Real.sqrt_pos.mpr hη₆) (le_max_right _ _)

/-- Regularized scalar function `t ↦ √(cutFun η₄ t) / max t η₄`. -/
def ozKFun (η₄ t : ℝ) : ℝ :=
  Real.sqrt (CStarAlgebra.cutFun η₄ t) / max t η₄

/-- Function-level unfolding lemma for `ozKFun`. -/
theorem ozKFun_def (η₄ : ℝ) :
    ozKFun η₄ = fun t ↦ Real.sqrt (CStarAlgebra.cutFun η₄ t) / max t η₄ := by
  rfl

/-- Pointwise evaluation lemma for `ozKFun`. -/
theorem ozKFun_apply (η₄ t : ℝ) :
    ozKFun η₄ t = Real.sqrt (CStarAlgebra.cutFun η₄ t) / max t η₄ := by
  rfl

/-- Continuity of `ozKFun η₄` for `0 < η₄`. -/
lemma continuous_ozKFun {η₄ : ℝ} (hη₄ : 0 < η₄) : Continuous (ozKFun η₄) :=
  (Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun η₄)).div
    (continuous_id.max continuous_const) fun _ ↦ ne_of_gt (lt_of_lt_of_le hη₄ (le_max_right _ _))

/-- `ozKFun η₄` vanishes at `0` for `0 < η₄`. -/
lemma ozKFun_zero {η₄ : ℝ} (hη₄ : 0 < η₄) : ozKFun η₄ 0 = 0 := by
  rw [ozKFun_apply, CStarAlgebra.cutFun_zero_of_nonneg hη₄.le, Real.sqrt_zero, zero_div]

/-- Norm bound `‖cfcₙ (ozKFun η₄) a‖ ≤ 1 / √η₄` for positive `a`. -/
lemma norm_cfcₙ_ozKFun_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) {η₄ : ℝ} (hη₄ : 0 < η₄) :
    ‖cfcₙ (ozKFun η₄) a‖ ≤ 1 / Real.sqrt η₄ := by
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := quasispectrum_nonneg_of_nonneg a ha t ht
  rw [ozKFun_apply, Real.norm_of_nonneg (by positivity)]
  by_cases htη : t ≤ η₄
  · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr htη), Real.sqrt_zero, zero_div]
    positivity
  · push Not at htη
    rw [CStarAlgebra.cutFun_apply, max_eq_left (sub_nonneg.mpr htη.le), max_eq_left htη.le,
      div_le_div_iff₀ (hη₄.trans htη) (Real.sqrt_pos.mpr hη₄)]
    calc Real.sqrt (t - η₄) * Real.sqrt η₄ ≤ Real.sqrt t * Real.sqrt t :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt htη.le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 1 * t := by rw [one_mul, Real.mul_self_sqrt ht0]

/-- Regularized scalar function `t ↦ cutFun η₄ t / max t η₄`. -/
def ozPFun (η₄ t : ℝ) : ℝ := CStarAlgebra.cutFun η₄ t / max t η₄

/-- Function-level unfolding lemma for `ozPFun`. -/
theorem ozPFun_def (η₄ : ℝ) :
    ozPFun η₄ = fun t ↦ CStarAlgebra.cutFun η₄ t / max t η₄ := by
  rfl

/-- Pointwise evaluation lemma for `ozPFun`. -/
theorem ozPFun_apply (η₄ t : ℝ) :
    ozPFun η₄ t = CStarAlgebra.cutFun η₄ t / max t η₄ := by
  rfl

/-- Continuity of `ozPFun η₄` for `0 < η₄`. -/
lemma continuous_ozPFun {η₄ : ℝ} (hη₄ : 0 < η₄) : Continuous (ozPFun η₄) :=
  (CStarAlgebra.continuous_cutFun η₄).div (continuous_id.max continuous_const) fun _ ↦
    ne_of_gt (lt_of_lt_of_le hη₄ (le_max_right _ _))

/-- `ozPFun η₄` vanishes at `0` for `0 < η₄`. -/
lemma ozPFun_zero {η₄ : ℝ} (hη₄ : 0 < η₄) : ozPFun η₄ 0 = 0 := by
  rw [ozPFun_apply, CStarAlgebra.cutFun_zero_of_nonneg hη₄.le, zero_div]

/-- `ozPFun η₄` takes values in `[0, 1]` for `0 < η₄`. -/
lemma ozPFun_range {η₄ : ℝ} (hη₄ : 0 < η₄) (t : ℝ) : 0 ≤ ozPFun η₄ t ∧ ozPFun η₄ t ≤ 1 := by
  have hden : 0 < max t η₄ := lt_of_lt_of_le hη₄ (le_max_right _ _)
  refine ⟨div_nonneg (CStarAlgebra.cutFun_nonneg η₄ t) hden.le, (div_le_one hden).mpr ?_⟩
  by_cases ht : t ≤ η₄
  · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr ht)]; exact hden.le
  · push Not at ht
    rw [CStarAlgebra.cutFun_apply, max_eq_left (sub_nonneg.mpr ht.le), max_eq_left ht.le]
    linarith

/-- Pointwise identity `t * ozKFun η₄ t = √(cutFun η₄ t)`. -/
lemma t_mul_ozKFun_eq_sqrt_cutFun {η₄ : ℝ} (hη₄ : 0 < η₄) {t : ℝ} :
    t * ozKFun η₄ t = Real.sqrt (CStarAlgebra.cutFun η₄ t) := by
  rw [ozKFun_apply]
  by_cases htη : t ≤ η₄
  · simp [CStarAlgebra.cutFun_apply, htη]
  · push Not at htη
    rw [max_eq_left htη.le, mul_div_cancel₀ _ (hη₄.trans htη).ne']

/-- Pointwise identity `t * (ozKFun η₄ t) ^ 2 = ozPFun η₄ t`. -/
lemma t_mul_ozKFun_sq {η₄ : ℝ} (hη₄ : 0 < η₄) {t : ℝ} :
    t * (ozKFun η₄ t) ^ 2 = ozPFun η₄ t := by
  rw [ozKFun_apply, ozPFun_apply]
  by_cases htη : t ≤ η₄
  · simp [CStarAlgebra.cutFun_apply, htη]
  · push Not at htη
    rw [CStarAlgebra.cutFun_apply, max_eq_left (sub_nonneg.mpr htη.le), max_eq_left htη.le,
      div_pow, Real.sq_sqrt (sub_nonneg.mpr htη.le)]
    have ht_pos : 0 < t := hη₄.trans htη
    field_simp

/-- Pointwise factorization identity relating `ozLiftFun`, `ozG1Fun`, `√(cutFun)`, and `ozKFun`. -/
lemma ozLiftFun_mul_ozG1Fun_mul_sqrt_cutFun {η₄ η₅ η₆ : ℝ} (hη₄ : 0 < η₄)
    (hη₆ : 0 < η₆) (h54 : η₅ ≤ η₄) (h64 : η₆ ≤ η₄) {t : ℝ} (ht : 0 ≤ t) :
    ozLiftFun η₅ (t ^ 2) * ozG1Fun η₆ t * Real.sqrt (CStarAlgebra.cutFun η₄ t) =
      ozKFun η₄ t := by
  by_cases htη : t ≤ η₄
  · simp [ozKFun_apply, CStarAlgebra.cutFun_apply, htη]
  · push Not at htη
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (hη₄.trans htη)
    rw [ozLiftFun_apply, ozG1Fun_apply, ozKFun_apply,
      max_eq_left (sq_nonneg t), Real.sqrt_sq ht, max_eq_left ht,
      max_eq_left (h54.trans htη.le), max_eq_left (Real.sqrt_le_sqrt (h64.trans htη.le)),
      CStarAlgebra.plateauFun_apply, max_eq_left (div_nonneg ht hη₆.le),
      min_eq_right ((one_le_div hη₆).mpr (h64.trans htη.le)), max_eq_left htη.le]
    field_simp

/-- CFC factorization `cfcₙ (ozLiftFun η₅) (a * a) * cfcₙ (ozG1Fun η₆) a * √(cutDown η₄ a)
= cfcₙ (ozKFun η₄) a` for positive `a`. -/
lemma cfcₙ_ozLiftFun_mul_ozG1Fun_mul_sqrt_cutDown {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a : A} (ha : 0 ≤ a) {η₄ η₅ η₆ : ℝ}
    (hη₄ : 0 < η₄) (hη₅ : 0 < η₅) (hη₆ : 0 < η₆) (h54 : η₅ ≤ η₄) (h64 : η₆ ≤ η₄) :
    cfcₙ (ozLiftFun η₅) (a * a) * cfcₙ (ozG1Fun η₆) a *
      CFC.sqrt (CStarAlgebra.cutDown η₄ a) = cfcₙ (ozKFun η₄) a := by
  have hsa : IsSelfAdjoint a := ha.isSelfAdjoint
  have hsq_eq : a * a = cfcₙ (fun t : ℝ ↦ t ^ 2) a := by
    conv_lhs => rw [← cfcₙ_id' ℝ a hsa,
      ← cfcₙ_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) a continuousOn_id rfl continuousOn_id rfl]
    exact cfcₙ_congr fun t _ ↦ (sq t).symm
  have hL_comp : cfcₙ (ozLiftFun η₅) (a * a) = cfcₙ (fun t : ℝ ↦ ozLiftFun η₅ (t ^ 2)) a := by
    rw [hsq_eq]
    exact (cfcₙ_comp (ozLiftFun η₅) (fun t : ℝ ↦ t ^ 2) a
      (continuous_ozLiftFun hη₅).continuousOn (ozLiftFun_zero η₅)
      (continuous_pow 2).continuousOn (by simp) (ha := hsa)).symm
  have hL_c : Continuous (fun t : ℝ ↦ ozLiftFun η₅ (t ^ 2)) :=
    (continuous_ozLiftFun hη₅).comp (continuous_pow 2)
  have hH_c : Continuous (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun η₄ t)) :=
    Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun η₄)
  rw [hL_comp, oz_sqrt_cutDown_eq ha hη₄,
    ← cfcₙ_mul (fun t : ℝ ↦ ozLiftFun η₅ (t ^ 2)) (ozG1Fun η₆) a
      hL_c.continuousOn (by simp [ozLiftFun_zero η₅]) (continuous_ozG1Fun hη₆).continuousOn
      (ozG1Fun_zero η₆),
    ← cfcₙ_mul (fun t : ℝ ↦ ozLiftFun η₅ (t ^ 2) * ozG1Fun η₆ t)
      (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun η₄ t)) a
      (hL_c.mul (continuous_ozG1Fun hη₆)).continuousOn (by simp [ozLiftFun_zero η₅])
      hH_c.continuousOn (by simp [CStarAlgebra.cutFun_zero_of_nonneg hη₄.le])]
  exact cfcₙ_congr fun t ht ↦ ozLiftFun_mul_ozG1Fun_mul_sqrt_cutFun hη₄ hη₆ h54 h64
    (quasispectrum_nonneg_of_nonneg a ha t ht)

/-- Pointwise bound `t * (1 - ozPFun η₄ t) ≤ η₄`. -/
lemma oz_one_sub_ozPFun_mul_le {η₄ : ℝ} (hη₄ : 0 < η₄) {t : ℝ} :
    t * (1 - ozPFun η₄ t) ≤ η₄ := by
  rw [ozPFun_apply]
  by_cases htη : t ≤ η₄
  · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr htη), zero_div, sub_zero, mul_one]
    exact htη
  · push Not at htη
    rw [CStarAlgebra.cutFun_apply, max_eq_left (sub_nonneg.mpr htη.le), max_eq_left htη.le,
      mul_sub, mul_one, mul_div_cancel₀ _ (hη₄.trans htη).ne']
    linarith

/-- Rescaling `y` by `cfcₙ (ozLiftFun η₅) (y* y)` yields `ỹ* ỹ` within `η₅` of `√(y* y)`. -/
lemma norm_sqrt_sub_b_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {y : A} {η₅ : ℝ} (hη₅ : 0 < η₅) :
    let u := star y * y; let yTilde := y * cfcₙ (ozLiftFun η₅) u;
    ‖CFC.sqrt u - star yTilde * yTilde‖ ≤ η₅ := by
  intro u yTilde
  have hu_nn : 0 ≤ u := star_mul_self_nonneg y
  have hb_eq : star yTilde * yTilde = cfcₙ (fun t : ℝ ↦ t * (ozLiftFun η₅ t) ^ 2) u := by
    have hcomm : Commute (cfcₙ (ozLiftFun η₅) u) u :=
      (Commute.refl u).cfcₙ (by rw [hu_nn.isSelfAdjoint.star_eq]) (ozLiftFun η₅)
    have hb1 : star yTilde * yTilde = u * cfcₙ (ozLiftFun η₅) u * cfcₙ (ozLiftFun η₅) u := by
      dsimp [yTilde, u]
      rw [star_mul, (IsSelfAdjoint.cfcₙ (f := ozLiftFun η₅)).star_eq]
      calc cfcₙ (ozLiftFun η₅) (star y * y) * star y * (y * cfcₙ (ozLiftFun η₅) (star y * y))
          = cfcₙ (ozLiftFun η₅) u * u * cfcₙ (ozLiftFun η₅) u := by dsimp [u]; noncomm_ring
        _ = u * cfcₙ (ozLiftFun η₅) u * cfcₙ (ozLiftFun η₅) u := by rw [hcomm.eq]
    rw [hb1]
    have hcf := (continuous_ozLiftFun hη₅).continuousOn (s := quasispectrum ℝ u)
    conv_lhs => enter [1, 1]; rw [← cfcₙ_id' ℝ u hu_nn.isSelfAdjoint]
    rw [← cfcₙ_mul (fun t : ℝ ↦ t) (ozLiftFun η₅) u continuousOn_id rfl hcf (ozLiftFun_zero η₅),
      ← cfcₙ_mul (fun t : ℝ ↦ t * ozLiftFun η₅ t) (ozLiftFun η₅) u
        (continuousOn_id.mul hcf) (by simp) hcf (ozLiftFun_zero η₅)]
    exact cfcₙ_congr fun _ _ ↦ by ring
  rw [cfcₙ_sqrt_eq_cfcₙ_real hu_nn, hb_eq, ← cfcₙ_sub (fun t : ℝ ↦ Real.sqrt (max t 0))
    (fun t : ℝ ↦ t * (ozLiftFun η₅ t) ^ 2) u
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn (by simp)
    (continuousOn_id.mul ((continuous_ozLiftFun hη₅).continuousOn.pow 2)) (by simp)]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg u hu_nn t ht
  rw [Real.norm_eq_abs, max_eq_left ht0]
  by_cases h : η₅ ^ 2 ≤ t
  · rw [ozLiftFun_mul_sq_eq hη₅ h, sub_self, abs_zero]; exact hη₅.le
  · push Not at h
    have huf_le : t * (ozLiftFun η₅ t) ^ 2 ≤ Real.sqrt t := by
      rw [ozLiftFun_apply, max_eq_left ht0, div_pow, Real.sq_sqrt (Real.sqrt_nonneg t)]
      have hden : 0 < (max (Real.sqrt t) η₅) ^ 2 :=
        sq_pos_of_pos (lt_of_lt_of_le hη₅ (le_max_right _ _))
      have h1 : t / (max (Real.sqrt t) η₅) ^ 2 ≤ 1 := by
        rw [div_le_one hden]
        calc t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht0).symm
          _ ≤ (max (Real.sqrt t) η₅) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg t) (le_max_left (Real.sqrt t) η₅) 2
      calc t * (Real.sqrt t / (max (Real.sqrt t) η₅) ^ 2)
          = (t / (max (Real.sqrt t) η₅) ^ 2) * Real.sqrt t := by ring
        _ ≤ 1 * Real.sqrt t := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg t)
        _ = Real.sqrt t := one_mul _
    have hsq_lt : Real.sqrt t < η₅ := (Real.sqrt_sq hη₅.le) ▸ Real.sqrt_lt_sqrt ht0 h
    rw [abs_of_nonneg (sub_nonneg.mpr huf_le)]
    have hnn : 0 ≤ t * (ozLiftFun η₅ t) ^ 2 := mul_nonneg ht0 (sq_nonneg _)
    linarith

/-- The regularized polar factor `ỹ * cfcₙ (ozG1Fun η₅) (ỹ* ỹ)` is a contraction. -/
lemma norm_yTilde_mul_ozG1_le_one {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (yTilde : A) {η₅ : ℝ} (hη₅ : 0 < η₅) :
    let b := star yTilde * yTilde; ‖yTilde * cfcₙ (ozG1Fun η₅) b‖ ≤ 1 := by
  intro b
  have hb_nn : 0 ≤ b := star_mul_self_nonneg yTilde
  let q : A := cfcₙ (ozG1Fun η₅) b
  have hsq : ‖yTilde * q‖ * ‖yTilde * q‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, star_mul, (IsSelfAdjoint.cfcₙ : IsSelfAdjoint q).star_eq]
    have hprod : q * star yTilde * (yTilde * q) = q * b * q := by dsimp [b]; noncomm_ring
    have hcg := (continuous_ozG1Fun hη₅).continuousOn (s := quasispectrum ℝ b)
    have h0 := ozG1Fun_zero η₅
    rw [hprod]; dsimp [q]
    conv_lhs => enter [1, 1, 2]; rw [← cfcₙ_id' ℝ b hb_nn.isSelfAdjoint]
    rw [← cfcₙ_mul (ozG1Fun η₅) (fun t : ℝ ↦ t) b hcg h0 continuousOn_id rfl,
      ← cfcₙ_mul (fun t : ℝ ↦ ozG1Fun η₅ t * t) (ozG1Fun η₅) b
        (hcg.mul continuousOn_id) (by simp [h0]) hcg h0]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb_nn t ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ozG1Fun_nonneg hη₅ t) ht0)
      (ozG1Fun_nonneg hη₅ t))]
    rw [ozG1Fun_apply, max_eq_left ht0]
    have hden : 0 < max (Real.sqrt t) (Real.sqrt η₅) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hη₅) (le_max_right _ _)
    have h1 : (CStarAlgebra.plateauFun η₅ t) ^ 2 ≤ 1 := by
      have hpl := CStarAlgebra.plateauFun_nonneg η₅ t
      have hpu := CStarAlgebra.plateauFun_le_one η₅ t
      nlinarith
    have h2 : (Real.sqrt t / max (Real.sqrt t) (Real.sqrt η₅)) ^ 2 ≤ 1 := by
      have hf : Real.sqrt t / max (Real.sqrt t) (Real.sqrt η₅) ≤ 1 :=
        (div_le_one hden).mpr (le_max_left _ _)
      have hf0 : 0 ≤ Real.sqrt t / max (Real.sqrt t) (Real.sqrt η₅) :=
        div_nonneg (Real.sqrt_nonneg t) hden.le
      nlinarith
    calc (CStarAlgebra.plateauFun η₅ t / max (Real.sqrt t) (Real.sqrt η₅)) * t *
            (CStarAlgebra.plateauFun η₅ t / max (Real.sqrt t) (Real.sqrt η₅))
        = (CStarAlgebra.plateauFun η₅ t) ^ 2 *
            (Real.sqrt t / max (Real.sqrt t) (Real.sqrt η₅)) ^ 2 := by
          conv_lhs => enter [1, 2]; rw [← Real.sq_sqrt ht0]
          ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (yTilde * q)]

/-- Approximate polar-factorization error `‖ỹ - ỹ * (cfcₙ (ozG1Fun η₅) b * √b)‖ ≤ √η₅`. -/
lemma norm_yTilde_sub_mul_sqrt_ozG1_le {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (yTilde : A) {η₅ : ℝ} (hη₅ : 0 < η₅) :
    let b := star yTilde * yTilde;
    ‖yTilde - yTilde * (cfcₙ (ozG1Fun η₅) b * CFC.sqrt b)‖ ≤ Real.sqrt η₅ := by
  intro b
  have hb_nn : 0 ≤ b := star_mul_self_nonneg yTilde
  let wFun : ℝ → ℝ := fun t ↦ ozG1Fun η₅ t * Real.sqrt (max t 0)
  have hwFun_c : Continuous wFun :=
    (continuous_ozG1Fun hη₅).mul (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
  have hwFun0 : wFun 0 = 0 := by dsimp [wFun]; rw [ozG1Fun_zero, zero_mul]
  have hw_eq : cfcₙ (ozG1Fun η₅) b * CFC.sqrt b = cfcₙ wFun b := by
    dsimp [wFun]; rw [cfcₙ_sqrt_eq_cfcₙ_real hb_nn,
      ← cfcₙ_mul (ozG1Fun η₅) (fun t : ℝ ↦ Real.sqrt (max t 0)) b
        (continuous_ozG1Fun hη₅).continuousOn (ozG1Fun_zero η₅)
        (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn (by simp)]
  have hw_bd (t : ℝ) (ht0 : 0 ≤ t) : 0 ≤ wFun t ∧ wFun t ≤ 1 := by
    dsimp [wFun]; rw [ozG1Fun_apply, max_eq_left ht0]
    have hden : 0 < max (Real.sqrt t) (Real.sqrt η₅) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hη₅) (le_max_right _ _)
    refine ⟨mul_nonneg (div_nonneg (CStarAlgebra.plateauFun_nonneg η₅ t) hden.le)
      (Real.sqrt_nonneg t), ?_⟩
    rw [div_mul_eq_mul_div, div_le_one hden]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg t)
      (CStarAlgebra.plateauFun_le_one η₅ t)).trans (le_max_left _ _)
  have hsq : ‖yTilde - yTilde * (cfcₙ (ozG1Fun η₅) b * CFC.sqrt b)‖ *
      ‖yTilde - yTilde * (cfcₙ (ozG1Fun η₅) b * CFC.sqrt b)‖ ≤ η₅ := by
    rw [← CStarRing.norm_star_mul_self, hw_eq]
    let remFun : ℝ → ℝ := fun t ↦ (1 - wFun t) * t * (1 - wFun t)
    have hrem0 : remFun 0 = 0 := by dsimp [remFun]; simp [hwFun0]
    have hprod_eq :
        star (yTilde - yTilde * cfcₙ wFun b) * (yTilde - yTilde * cfcₙ wFun b) = cfcₙ remFun b := by
      apply Unitization.inr_injective (R := ℂ)
      have hdiff_inr : ((yTilde - yTilde * cfcₙ wFun b : A) : Unitization ℂ A) =
          (yTilde : Unitization ℂ A) *
            ((1 : Unitization ℂ A) - cfc wFun (b : Unitization ℂ A)) := by
        rw [Unitization.inr_sub, Unitization.inr_mul,
          Unitization.real_cfcₙ_eq_cfc_inr b wFun hwFun0, mul_sub, mul_one]
      rw [Unitization.inr_mul, Unitization.inr_star, hdiff_inr, star_mul, star_sub, star_one,
        (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc wFun (b : Unitization ℂ A))).star_eq,
        Unitization.real_cfcₙ_eq_cfc_inr b remFun hrem0]
      have hb_eq : star (yTilde : Unitization ℂ A) * (yTilde : Unitization ℂ A) =
          (b : Unitization ℂ A) := by rw [← Unitization.inr_star, ← Unitization.inr_mul]
      calc ((1 : Unitization ℂ A) - cfc wFun (b : Unitization ℂ A)) *
              star (yTilde : Unitization ℂ A) *
              ((yTilde : Unitization ℂ A) *
                ((1 : Unitization ℂ A) - cfc wFun (b : Unitization ℂ A)))
          = ((1 : Unitization ℂ A) - cfc wFun (b : Unitization ℂ A)) * (b : Unitization ℂ A) *
              ((1 : Unitization ℂ A) - cfc wFun (b : Unitization ℂ A)) := by
            rw [← hb_eq]; noncomm_ring
        _ = cfc remFun (b : Unitization ℂ A) := by
            have h1w : ContinuousOn (fun t : ℝ ↦ (1 : ℝ → ℝ) t - wFun t)
                (spectrum ℝ (b : Unitization ℂ A)) := continuousOn_const.sub hwFun_c.continuousOn
            rw [← cfc_one ℝ (b : Unitization ℂ A) (ha := hb_nn.isSelfAdjoint.inr ℂ),
              ← cfc_sub (1 : ℝ → ℝ) wFun (b : Unitization ℂ A) continuousOn_const
                hwFun_c.continuousOn]
            conv_lhs =>
              enter [1, 2]
              rw [← cfc_id' ℝ (b : Unitization ℂ A) (hb_nn.isSelfAdjoint.inr ℂ)]
            rw [← cfc_mul (fun t : ℝ ↦ (1 : ℝ → ℝ) t - wFun t) (fun t : ℝ ↦ t)
                (b : Unitization ℂ A) h1w continuousOn_id,
              ← cfc_mul (fun t : ℝ ↦ ((1 : ℝ → ℝ) t - wFun t) * t)
                (fun t : ℝ ↦ (1 : ℝ → ℝ) t - wFun t) (b : Unitization ℂ A)
                (h1w.mul continuousOn_id) h1w]
            exact cfc_congr fun _ _ ↦ rfl
    rw [hprod_eq]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg b hb_nn t ht
    have hwb := hw_bd t ht0
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hwb.2) ht0)
      (sub_nonneg.mpr hwb.2))]
    by_cases ht5 : η₅ ≤ t
    · have hw1 : wFun t = 1 := by
        dsimp [wFun]; rw [ozG1Fun_apply]
        have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (hη₅.trans_le ht5)
        rw [max_eq_left ht0, max_eq_left (Real.sqrt_le_sqrt ht5), CStarAlgebra.plateauFun_apply,
          max_eq_left (div_nonneg ht0 hη₅.le), min_eq_right ((one_le_div hη₅).mpr ht5),
          one_div, inv_mul_cancel₀ hsq_pos.ne']
      rw [hw1, sub_self, zero_mul, zero_mul]; exact hη₅.le
    · push Not at ht5
      have h1w_sq : (1 - wFun t) ^ 2 ≤ 1 := by nlinarith [hwb.1, sub_nonneg.mpr hwb.2]
      calc remFun t = t * (1 - wFun t) ^ 2 := by dsimp [remFun]; ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left h1w_sq ht0
        _ ≤ η₅ := by linarith
  nlinarith [norm_nonneg (yTilde - yTilde * (cfcₙ (ozG1Fun η₅) b * CFC.sqrt b)),
    Real.sqrt_nonneg η₅, Real.mul_self_sqrt hη₅.le]

end Helpers

/-! ### Polynomial Transfer and Order-Zero Conjugation Identities -/

section PolynomialTransfer

/-- Image `φ₀(e_{a,b})` of the `(a, b)` matrix unit under `φ₀`. -/
def ozW {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (a b : Fin n) : A :=
  φ₀ (CStarMatrix.stdBasis a b)

/-- Function-level unfolding lemma for `ozW`. -/
theorem ozW_def {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) :
    ozW φ₀ = fun a b ↦ φ₀ (CStarMatrix.stdBasis a b) := by
  rfl

/-- Pointwise evaluation lemma for `ozW`. -/
theorem ozW_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (a b : Fin n) :
    ozW φ₀ a b = φ₀ (CStarMatrix.stdBasis a b) := by
  rfl

/-- Symmetrized diagonal compression `√(φ₀(e_{a,a})) * x * √(φ₀(e_{a,a}))`. -/
def ozS {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (x : A) (a : Fin n) : A :=
  CFC.sqrt (ozW φ₀ a a) * x * CFC.sqrt (ozW φ₀ a a)

/-- Function-level unfolding lemma for `ozS`. -/
theorem ozS_def {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (x : A) :
    ozS φ₀ x = fun a ↦ CFC.sqrt (ozW φ₀ a a) * x * CFC.sqrt (ozW φ₀ a a) := by
  rfl

/-- Pointwise evaluation lemma for `ozS`. -/
theorem ozS_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (x : A) (a : Fin n) :
    ozS φ₀ x a = CFC.sqrt (ozW φ₀ a a) * x * CFC.sqrt (ozW φ₀ a a) := by
  rfl

/-- Norm bound `‖ozW φ₀ a b‖ ≤ 1` for contractive `φ₀`. -/
lemma ozW_norm {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A} (hcontr : φ₀.IsContractive)
    (a b : Fin n) : ‖ozW φ₀ a b‖ ≤ 1 :=
  (hcontr _).trans_eq (CStarMatrix.norm_stdBasis a b)

/-- Norm bound `‖ozW φ₀ a b * x‖ ≤ 1` for contractive `φ₀` and `‖x‖ ≤ 1`. -/
lemma ozWx_norm {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A} (hcontr : φ₀.IsContractive) {x : A}
    (hx : ‖x‖ ≤ 1) (a b : Fin n) : ‖ozW φ₀ a b * x‖ ≤ 1 :=
  (oz_norm_mul_le_left (ozW_norm hcontr a b)).trans hx

/-- Positivity of the diagonal image `ozW φ₀ a a`. -/
lemma ozW_diag_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (a : Fin n) :
    0 ≤ ozW φ₀ a a :=
  map_nonneg φ₀ (CStarMatrix.stdBasis_diag_nonneg a)

/-- Adjoint identity `star (ozW φ₀ a b) = ozW φ₀ b a`. -/
lemma ozW_star {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) (a b : Fin n) :
    star (ozW φ₀ a b) = ozW φ₀ b a := by
  rw [ozW_apply, ozW_apply, ← cp_map_star, CStarMatrix.star_stdBasis]

/-- Positivity of `ozS φ₀ x a` when `0 ≤ x`. -/
lemma ozS_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} (φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A) {x : A}
    (hx : 0 ≤ x) (a : Fin n) : 0 ≤ ozS φ₀ x a := by
  have hsq : ozS φ₀ x a =
      (CFC.sqrt (ozW φ₀ a a) * CFC.sqrt x) * star (CFC.sqrt (ozW φ₀ a a) * CFC.sqrt x) := by
    rw [star_mul, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (ozW φ₀ a a)).isSelfAdjoint.star_eq, ozS_apply]
    calc CFC.sqrt (ozW φ₀ a a) * x * CFC.sqrt (ozW φ₀ a a)
        = CFC.sqrt (ozW φ₀ a a) * (CFC.sqrt x * CFC.sqrt x) * CFC.sqrt (ozW φ₀ a a) := by
          rw [CFC.sqrt_mul_sqrt_self x hx]
      _ = _ := by noncomm_ring
  exact hsq ▸ mul_star_self_nonneg _

/-- Norm bound `‖ozS φ₀ x a‖ ≤ 1` for contractive `φ₀` and `‖x‖ ≤ 1`. -/
lemma ozS_norm {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A} (hcontr : φ₀.IsContractive) {x : A}
    (hx : ‖x‖ ≤ 1) (a : Fin n) : ‖ozS φ₀ x a‖ ≤ 1 := by
  have hs := oz_sqrt_contraction_le_one (ozW_diag_nonneg φ₀ a) (ozW_norm hcontr a a)
  exact (oz_norm_mul3_one hs hs).trans hx

/-- Difference bound `‖ozS φ₀ x a - ozW φ₀ a a * x‖ ≤ ‖√(ozW φ₀ a a) * x - x * √(ozW φ₀ a a)‖`. -/
lemma ozS_sub_norm_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hcontr : φ₀.IsContractive) (x : A) (a : Fin n) :
    ‖ozS φ₀ x a - ozW φ₀ a a * x‖ ≤ ‖CFC.sqrt (ozW φ₀ a a) * x - x * CFC.sqrt (ozW φ₀ a a)‖ := by
  have hs := oz_sqrt_contraction_le_one (ozW_diag_nonneg φ₀ a) (ozW_norm hcontr a a)
  have heq : ozS φ₀ x a - ozW φ₀ a a * x =
      CFC.sqrt (ozW φ₀ a a) * (x * CFC.sqrt (ozW φ₀ a a) - CFC.sqrt (ozW φ₀ a a) * x) := by
    rw [ozS_apply]
    conv_lhs => enter [2, 1]; rw [← CFC.sqrt_mul_sqrt_self (ozW φ₀ a a) (ozW_diag_nonneg φ₀ a)]
    noncomm_ring
  rw [heq]
  simpa [norm_sub_rev] using
    oz_norm_mul_le_left (b := x * CFC.sqrt (ozW φ₀ a a) - CFC.sqrt (ozW φ₀ a a) * x) hs

private lemma norm_pow_sub_comm_le {U : Type*} [CStarAlgebra U] [Nontrivial U] {a b : U}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (r : ℕ) :
    ‖a ^ r - b ^ r‖ ≤ (r : ℝ) * ‖a - b‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : a ^ (r + 1) - b ^ (r + 1) = a * (a ^ r - b ^ r) + (a - b) * b ^ r := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hb_pow : ‖b ^ r‖ ≤ 1 := (norm_pow_le b r).trans (pow_le_one₀ (norm_nonneg b) hb)
    rw [hsplit]
    calc ‖a * (a ^ r - b ^ r) + (a - b) * b ^ r‖
        ≤ ‖a * (a ^ r - b ^ r)‖ + ‖(a - b) * b ^ r‖ := norm_add_le _ _
      _ ≤ ‖a ^ r - b ^ r‖ + ‖a - b‖ :=
          add_le_add (oz_norm_mul_le_left ha) (oz_norm_mul_le_right hb_pow)
      _ ≤ ((r + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; linarith

private lemma norm_comm_prod_sub_le {U : Type*} [NonUnitalSeminormedRing U] {A₀ B₀ C₀ D₀ X : U}
    (hAB : A₀ * B₀ = C₀ * D₀) (hA₀ : ‖A₀‖ ≤ 1) (hC₀ : ‖C₀‖ ≤ 1) (hX : ‖X‖ ≤ 1)
    {δ : ℝ} (hB₀X : ‖B₀ * X - X * B₀‖ ≤ δ) (hD₀X : ‖D₀ * X - X * D₀‖ ≤ δ) :
    ‖(A₀ * X) * (B₀ * X) - (C₀ * X) * (D₀ * X)‖ ≤ 2 * δ := by
  have heq : (A₀ * X) * (B₀ * X) - (C₀ * X) * (D₀ * X) =
      A₀ * (X * B₀ - B₀ * X) * X + C₀ * (D₀ * X - X * D₀) * X := by
    have h : A₀ * B₀ * (X * X) - C₀ * D₀ * (X * X) = 0 := by rw [hAB, sub_self]
    calc (A₀ * X) * (B₀ * X) - (C₀ * X) * (D₀ * X)
        = ((A₀ * X) * (B₀ * X) - (C₀ * X) * (D₀ * X)) -
            (A₀ * B₀ * (X * X) - C₀ * D₀ * (X * X)) := by rw [h, sub_zero]
      _ = _ := by noncomm_ring
  rw [heq]
  have t1 : ‖A₀ * (X * B₀ - B₀ * X) * X‖ ≤ δ :=
    (oz_norm_mul3_one hA₀ hX).trans (by rwa [norm_sub_rev])
  have t2 : ‖C₀ * (D₀ * X - X * D₀) * X‖ ≤ δ :=
    (oz_norm_mul3_one hC₀ hX).trans hD₀X
  exact (norm_add_le _ _).trans (by linarith)

private lemma oz_poly_transfer_monomial_approx {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} [NeZero n]
    {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) (hcontr : φ₀.IsContractive) {x : A} (hx_nn : 0 ≤ x)
    (hx_norm : ‖x‖ ≤ 1) {δ : ℝ}
    (hx_comm : ∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ)
    (j k : Fin n) (m : ℕ) :
    ‖(ozW φ₀ j 0 * x) * (cfcₙ (fun t : ℝ ↦ t ^ (m + 1)) (ozS φ₀ x 0)) * (ozW φ₀ 0 k * x) -
      (ozW φ₀ j k * x) * (cfcₙ (fun t : ℝ ↦ t ^ (m + 2)) (ozS φ₀ x k))‖ ≤
      (2 * (m : ℝ) + 7) * δ + (2 * (m : ℝ) + 4) *
        (‖CFC.sqrt (ozW φ₀ 0 0) * x - x * CFC.sqrt (ozW φ₀ 0 0)‖ +
          ‖CFC.sqrt (ozW φ₀ k k) * x - x * CFC.sqrt (ozW φ₀ k k)‖) := by
  have hδ : 0 < δ := (norm_nonneg _).trans_lt (hx_comm 0 0)
  rw [← Unitization.norm_inr (𝕜 := ℂ)]
  rcases subsingleton_or_nontrivial (Unitization ℂ A) with hsub | hnontriv
  · rw [Subsingleton.elim (((_ : A) : Unitization ℂ A)) 0, norm_zero]; positivity
  have : Nontrivial (Unitization ℂ A) := hnontriv
  let W (a b : Fin n) : Unitization ℂ A := ((ozW φ₀ a b : A) : Unitization ℂ A)
  let X : Unitization ℂ A := (x : Unitization ℂ A)
  let S (a : Fin n) : Unitization ℂ A := ((ozS φ₀ x a : A) : Unitization ℂ A)
  have hpow_inr (a : Fin n) (r : ℕ) :
      ((cfcₙ (fun t : ℝ ↦ t ^ (r + 1)) (ozS φ₀ x a) : A) : Unitization ℂ A) = S a ^ (r + 1) := by
    rw [Unitization.real_cfcₙ_eq_cfc_inr _ _ (by simp [zero_pow (Nat.succ_ne_zero r)]),
      cfc_pow (fun t : ℝ ↦ t) (r + 1) _ continuousOn_id
        (ha := (ozS_nonneg φ₀ hx_nn a).isSelfAdjoint.inr ℂ),
      cfc_id' ℝ ((ozS φ₀ x a : A) : Unitization ℂ A) ((ozS_nonneg φ₀ hx_nn a).isSelfAdjoint.inr ℂ)]
  have hW_norm (a b : Fin n) : ‖W a b‖ ≤ 1 :=
    (Unitization.norm_inr _).trans_le (ozW_norm hcontr a b)
  have hX_norm : ‖X‖ ≤ 1 := (Unitization.norm_inr _).trans_le hx_norm
  have hS_norm (a : Fin n) : ‖S a‖ ≤ 1 :=
    (Unitization.norm_inr _).trans_le (ozS_norm hcontr hx_norm a)
  have hWX_norm (a b : Fin n) : ‖W a b * X‖ ≤ 1 := (oz_norm_mul_le_left (hW_norm a b)).trans hX_norm
  have hWX_comm (a b : Fin n) : ‖W a b * X - X * W a b‖ ≤ δ := by
    dsimp [W, X]; rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_sub,
      Unitization.norm_inr]; exact (hx_comm a b).le
  have hSX_diff (a : Fin n) :
      ‖S a - W a a * X‖ ≤ ‖CFC.sqrt (ozW φ₀ a a) * x - x * CFC.sqrt (ozW φ₀ a a)‖ := by
    dsimp [S, W, X]; rw [← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
    exact ozS_sub_norm_le hcontr x a
  have h00_0k : W 0 0 * W 0 k = W 0 k * W k k := by
    simp only [W, ozW_apply, ← Unitization.inr_mul, orderZero_diag_mul_offDiag_eq hoz 0 k]
  have hjk_kk : W j 0 * W 0 k = W j k * W k k := by
    simp only [W, ozW_apply, ← Unitization.inr_mul, orderZero_stdBasis_mul_stdBasis hoz j 0 k]
  have hstep_0k := norm_comm_prod_sub_le h00_0k (hW_norm 0 0) (hW_norm 0 k) hX_norm
    (hWX_comm 0 k) (hWX_comm k k)
  have hbase := norm_comm_prod_sub_le hjk_kk (hW_norm j 0) (hW_norm j k) hX_norm
    (hWX_comm 0 k) (hWX_comm k k)
  have hcomm_pow (r : ℕ) :
      ‖(W 0 0 * X) ^ r * (W 0 k * X) - (W 0 k * X) * (W k k * X) ^ r‖ ≤ (2 * (r : ℝ)) * δ := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hsplit : (W 0 0 * X) ^ (r + 1) * (W 0 k * X) - (W 0 k * X) * (W k k * X) ^ (r + 1) =
          (W 0 0 * X) * ((W 0 0 * X) ^ r * (W 0 k * X) - (W 0 k * X) * (W k k * X) ^ r) +
          ((W 0 0 * X) * (W 0 k * X) - (W 0 k * X) * (W k k * X)) * (W k k * X) ^ r := by
        rw [pow_succ', pow_succ']; noncomm_ring
      have hpow_kk : ‖(W k k * X) ^ r‖ ≤ 1 :=
        (norm_pow_le _ r).trans (pow_le_one₀ (norm_nonneg _) (hWX_norm k k))
      rw [hsplit]
      have t1 := (oz_norm_mul_le_left (hWX_norm 0 0)).trans ih
      have t2 := (oz_norm_mul_le_right hpow_kk).trans hstep_0k
      calc ‖_ + _‖ ≤ _ := norm_add_le _ _
        _ ≤ 2 * (r : ℝ) * δ + 2 * δ := add_le_add t1 t2
        _ = 2 * ((r + 1 : ℕ) : ℝ) * δ := by push_cast; ring
  have hpow_m2 : (W k k * X) ^ (m + 2) = (W k k * X) * (W k k * X) ^ (m + 1) := by rw [pow_succ']
  have hlhs_eq :
      ((((ozW φ₀ j 0 * x) * cfcₙ (fun t : ℝ ↦ t ^ (m + 1)) (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
        (ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t ^ (m + 2)) (ozS φ₀ x k) : A) : Unitization ℂ A)) =
      (W j 0 * X) * (S 0 ^ (m + 1) - (W 0 0 * X) ^ (m + 1)) * (W 0 k * X) +
      (W j 0 * X) * ((W 0 0 * X) ^ (m + 1) * (W 0 k * X) - (W 0 k * X) * (W k k * X) ^ (m + 1)) +
      ((W j 0 * X) * (W 0 k * X) - (W j k * X) * (W k k * X)) * (W k k * X) ^ (m + 1) +
      (W j k * X) * ((W k k * X) ^ (m + 2) - S k ^ (m + 2)) := by
    rw [Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul,
      Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_mul, hpow_inr 0 m,
      show (fun t : ℝ ↦ t ^ (m + 2)) = (fun t : ℝ ↦ t ^ ((m + 1) + 1)) from rfl,
      hpow_inr k (m + 1)]
    dsimp [W, X, S]; rw [hpow_m2]; noncomm_ring
  rw [hlhs_eq]
  have hpow0 := (norm_pow_sub_comm_le (hS_norm 0) (hWX_norm 0 0) (m + 1)).trans
    (mul_le_mul_of_nonneg_left (hSX_diff 0) (by positivity))
  have hpowk := (norm_pow_sub_comm_le (hS_norm k) (hWX_norm k k) (m + 2)).trans
    (mul_le_mul_of_nonneg_left (hSX_diff k) (by positivity))
  have hpow_kk_1 : ‖(W k k * X) ^ (m + 1)‖ ≤ 1 :=
    (norm_pow_le _ (m + 1)).trans (pow_le_one₀ (norm_nonneg _) (hWX_norm k k))
  have t1 : ‖(W j 0 * X) * (S 0 ^ (m + 1) - (W 0 0 * X) ^ (m + 1)) * (W 0 k * X)‖ ≤
      ((m + 1 : ℕ) : ℝ) * ‖CFC.sqrt (ozW φ₀ 0 0) * x - x * CFC.sqrt (ozW φ₀ 0 0)‖ :=
    (oz_norm_mul3_one (hWX_norm j 0) (hWX_norm 0 k)).trans hpow0
  have t2 : ‖(W j 0 * X) * ((W 0 0 * X) ^ (m + 1) * (W 0 k * X) -
        (W 0 k * X) * (W k k * X) ^ (m + 1))‖ ≤ (2 * ((m + 1 : ℕ) : ℝ)) * δ :=
    (oz_norm_mul_le_left (hWX_norm j 0)).trans (hcomm_pow (m + 1))
  have t3 : ‖((W j 0 * X) * (W 0 k * X) - (W j k * X) * (W k k * X)) * (W k k * X) ^ (m + 1)‖ ≤
      2 * δ := (oz_norm_mul_le_right hpow_kk_1).trans hbase
  have t4 : ‖(W j k * X) * ((W k k * X) ^ (m + 2) - S k ^ (m + 2))‖ ≤
      ((m + 2 : ℕ) : ℝ) * ‖CFC.sqrt (ozW φ₀ k k) * x - x * CFC.sqrt (ozW φ₀ k k)‖ := by
    refine (oz_norm_mul_le_left (hWX_norm j k)).trans ?_
    rw [norm_sub_rev]
    exact hpowk
  have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
  refine hsum.trans ?_
  have h0_nn : 0 ≤ ‖CFC.sqrt (ozW φ₀ 0 0) * x - x * CFC.sqrt (ozW φ₀ 0 0)‖ := norm_nonneg _
  have hk_nn : 0 ≤ ‖CFC.sqrt (ozW φ₀ k k) * x - x * CFC.sqrt (ozW φ₀ k k)‖ := norm_nonneg _
  push_cast; nlinarith

private lemma exists_poly_transfer_bounds (p : Polynomial ℝ) :
    ∃ A₀ B₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧
      ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        {n : ℕ} [NeZero n] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A},
        φ₀.IsOrderZero → φ₀.IsContractive → ∀ {x : A}, 0 ≤ x → ‖x‖ ≤ 1 → ∀ {δ : ℝ},
        (∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ) →
        ∀ j k : Fin n,
        let q : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0;
        ‖(ozW φ₀ j 0 * x) * cfcₙ q (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
          (ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t * q t) (ozS φ₀ x k)‖ ≤
          A₀ * δ + B₀ * (‖CFC.sqrt (ozW φ₀ 0 0) * x - x * CFC.sqrt (ozW φ₀ 0 0)‖ +
            ‖CFC.sqrt (ozW φ₀ k k) * x - x * CFC.sqrt (ozW φ₀ k k)‖) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨A₁, B₁, hA₁, hB₁, h1⟩ := ih₁
    obtain ⟨A₂, B₂, hA₂, hB₂, h2⟩ := ih₂
    refine ⟨A₁ + A₂, B₁ + B₂, add_nonneg hA₁ hA₂, add_nonneg hB₁ hB₂,
      fun {A} _ _ _ {n} _ {φ₀} hoz hcontr {x} hx_nn hx_norm {δ} hx_comm j k ↦ ?_⟩
    have hq₁ : Continuous (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) := p₁.continuous.sub continuous_const
    have hq₂ : Continuous (fun t : ℝ ↦ p₂.eval t - p₂.eval 0) := p₂.continuous.sub continuous_const
    have hf_add : (fun t : ℝ ↦ (p₁ + p₂).eval t - (p₁ + p₂).eval 0) =
        fun t : ℝ ↦ (p₁.eval t - p₁.eval 0) + (p₂.eval t - p₂.eval 0) := by
      ext t; simp only [Polynomial.eval_add]; ring
    have hg_add : (fun t : ℝ ↦ t * ((p₁ + p₂).eval t - (p₁ + p₂).eval 0)) =
        fun t : ℝ ↦ (t * (p₁.eval t - p₁.eval 0)) + (t * (p₂.eval t - p₂.eval 0)) := by
      ext t; simp only [Polynomial.eval_add]; ring
    dsimp only []
    rw [hf_add, hg_add,
      cfcₙ_add (fun t : ℝ ↦ p₁.eval t - p₁.eval 0) (fun t : ℝ ↦ p₂.eval t - p₂.eval 0)
        (ozS φ₀ x 0) hq₁.continuousOn (by simp) hq₂.continuousOn (by simp),
      cfcₙ_add (fun t : ℝ ↦ t * (p₁.eval t - p₁.eval 0)) (fun t : ℝ ↦ t * (p₂.eval t - p₂.eval 0))
        (ozS φ₀ x k) (continuous_id.mul hq₁).continuousOn (by simp)
        (continuous_id.mul hq₂).continuousOn (by simp)]
    have hsplit : (ozW φ₀ j 0 * x) * (cfcₙ (fun t ↦ p₁.eval t - p₁.eval 0) (ozS φ₀ x 0) +
          cfcₙ (fun t ↦ p₂.eval t - p₂.eval 0) (ozS φ₀ x 0)) * (ozW φ₀ 0 k * x) -
          (ozW φ₀ j k * x) * (cfcₙ (fun t ↦ t * (p₁.eval t - p₁.eval 0)) (ozS φ₀ x k) +
          cfcₙ (fun t ↦ t * (p₂.eval t - p₂.eval 0)) (ozS φ₀ x k)) =
        ((ozW φ₀ j 0 * x) * cfcₙ (fun t ↦ p₁.eval t - p₁.eval 0) (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
          (ozW φ₀ j k * x) * cfcₙ (fun t ↦ t * (p₁.eval t - p₁.eval 0)) (ozS φ₀ x k)) +
        ((ozW φ₀ j 0 * x) * cfcₙ (fun t ↦ p₂.eval t - p₂.eval 0) (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
          (ozW φ₀ j k * x) * cfcₙ (fun t ↦ t * (p₂.eval t - p₂.eval 0)) (ozS φ₀ x k)) := by
      noncomm_ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add (h1 hoz hcontr hx_nn hx_norm hx_comm j k)
      (h2 hoz hcontr hx_nn hx_norm hx_comm j k)).trans_eq (by ring))
  | monomial m c =>
    cases m with
    | zero =>
      refine ⟨0, 0, le_rfl, le_rfl, fun {A} _ _ _ {n} _ {φ₀} _ _ {x} _ _ {δ} _ j k ↦ ?_⟩
      dsimp only []
      have hf0 : (fun t : ℝ ↦ (Polynomial.monomial 0 c).eval t -
          (Polynomial.monomial 0 c).eval 0) = (0 : ℝ → ℝ) := by ext t; simp
      have hg0 : (fun t : ℝ ↦ t * ((Polynomial.monomial 0 c).eval t -
          (Polynomial.monomial 0 c).eval 0)) = (0 : ℝ → ℝ) := by ext t; simp
      rw [hf0, hg0]
      simp only [cfcₙ_zero, mul_zero, zero_mul, sub_zero, norm_zero, add_zero, le_refl]
    | succ m =>
      refine ⟨|c| * (2 * (m : ℝ) + 7), |c| * (2 * (m : ℝ) + 4), by positivity, by positivity,
        fun {A} _ _ _ {n} _ {φ₀} hoz hcontr {x} hx_nn hx_norm {δ} hx_comm j k ↦ ?_⟩
      dsimp only []
      have hfm : (fun t : ℝ ↦ (Polynomial.monomial (m + 1) c).eval t -
          (Polynomial.monomial (m + 1) c).eval 0) = fun t : ℝ ↦ c * t ^ (m + 1) := by
        ext t; simp [zero_pow (Nat.succ_ne_zero m)]
      have hgm : (fun t : ℝ ↦ t * ((Polynomial.monomial (m + 1) c).eval t -
          (Polynomial.monomial (m + 1) c).eval 0)) = fun t : ℝ ↦ c * t ^ (m + 2) := by
        ext t; simp [zero_pow (Nat.succ_ne_zero m), pow_succ]; ring
      rw [hfm, hgm,
        cfcₙ_const_mul c (fun t : ℝ ↦ t ^ (m + 1)) _ (continuous_pow (m + 1)).continuousOn
          (by simp),
        cfcₙ_const_mul c (fun t : ℝ ↦ t ^ (m + 2)) _ (continuous_pow (m + 2)).continuousOn
          (by simp),
        mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left
        (oz_poly_transfer_monomial_approx hoz hcontr hx_nn hx_norm hx_comm j k m)
        (abs_nonneg c)).trans_eq (by ring)

/-- Uniform continuous-functional-calculus transfer inequality across order-zero matrix units
for any function `f` continuous on `[-2, 2]` with `f 0 = 0`. -/
lemma exists_delta_oz_cfc_transfer {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-2) 2))
    (hf0 : f 0 = 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] {n : ℕ} [NeZero n] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A},
      φ₀.IsOrderZero → φ₀.IsContractive → ∀ {x : A}, 0 ≤ x → ‖x‖ ≤ 1 →
      (∀ j k : Fin n, ‖ozW φ₀ j k * x - x * ozW φ₀ j k‖ < δ) → ∀ j k : Fin n,
      ‖(ozW φ₀ j 0 * x) * cfcₙ f (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
        (ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t * f t) (ozS φ₀ x k)‖ < θ := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 f hf (θ / 16) (by positivity)
  obtain ⟨A₀, B₀, hA₀, hB₀, hpoly⟩ := exists_poly_transfer_bounds p
  obtain ⟨δ_sq, hδ_sq, hsqrt_comm⟩ := exists_delta_norm_cfcₙ_comm_lt (M := 2) zero_lt_two
    (f := fun t : ℝ ↦ Real.sqrt (max t 0))
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn (by simp)
    (ε := θ / (8 * (B₀ + 1))) (by positivity)
  let δ : ℝ := min δ_sq (θ / (4 * (A₀ + 1)))
  refine ⟨δ, by positivity, fun {A} _ _ _ {n} _ {φ₀} hoz hcontr {x} hx_nn hx_norm hx_comm j k ↦ ?_⟩
  let q : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0
  have hq_c : Continuous q := p.continuous.sub continuous_const
  have hq_bound : ∀ t ∈ Set.Icc (-2 : ℝ) 2, |f t - q t| ≤ θ / 8 := fun t ht ↦ by
    have hp0 := hp 0 ⟨by norm_num, by norm_num⟩
    have hpt := hp t ht
    rw [abs_sub_comm] at hpt
    have hdiff : f t - q t = (f t - p.eval t) + (p.eval 0 - f 0) := by dsimp [q]; rw [hf0]; ring
    rw [hdiff]; exact ((abs_add_le _ _).trans (add_le_add hpt.le hp0.le)).trans_eq (by ring)
  have hs_mem (a : Fin n) : ∀ t ∈ quasispectrum ℝ (ozS φ₀ x a), t ∈ Set.Icc (-2 : ℝ) 2 :=
    fun t ht ↦ by
      have hn := quasispectrum.norm_le_norm_of_mem ht
      rw [Real.norm_eq_abs, abs_le] at hn
      have h1 := ozS_norm hcontr hx_norm a
      exact ⟨by linarith, by linarith⟩
  have hq_diff₀ : ‖cfcₙ f (ozS φ₀ x 0) - cfcₙ q (ozS φ₀ x 0)‖ ≤ θ / 8 := by
    rw [← cfcₙ_sub f q (ozS φ₀ x 0) (hf.mono (hs_mem 0)) hf0 hq_c.continuousOn (by simp [q])]
    exact norm_cfcₙ_le fun t ht ↦ (Real.norm_eq_abs _).symm ▸ hq_bound t (hs_mem 0 t ht)
  have hq_diffₖ :
      ‖cfcₙ (fun t : ℝ ↦ t * f t) (ozS φ₀ x k) - cfcₙ (fun t : ℝ ↦ t * q t) (ozS φ₀ x k)‖ ≤
        θ / 4 := by
    rw [← cfcₙ_sub (fun t : ℝ ↦ t * f t) (fun t : ℝ ↦ t * q t) (ozS φ₀ x k)
      (continuousOn_id.mul (hf.mono (hs_mem k))) (by simp [hf0])
      (continuous_id.mul hq_c).continuousOn (by simp [q])]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht_mem := hs_mem k t ht
    calc ‖t * f t - t * q t‖ = |t| * |f t - q t| := by rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      _ ≤ 2 * (θ / 8) := mul_le_mul (abs_le.mpr ht_mem) (hq_bound t ht_mem) (abs_nonneg _)
          zero_le_two
      _ = θ / 4 := by ring
  have hsqrt_comm_bd (a : Fin n) :
      ‖CFC.sqrt (ozW φ₀ a a) * x - x * CFC.sqrt (ozW φ₀ a a)‖ < θ / (8 * (B₀ + 1)) := by
    rw [cfcₙ_sqrt_eq_cfcₙ_real (ozW_diag_nonneg φ₀ a)]
    exact hsqrt_comm (ozW_diag_nonneg φ₀ a).isSelfAdjoint ((ozW_norm hcontr a a).trans one_le_two)
      (hx_norm.trans one_le_two) ((hx_comm a a).trans_le (min_le_left _ _))
  have hpb := hpoly hoz hcontr hx_nn hx_norm hx_comm j k
  have hsplit : (ozW φ₀ j 0 * x) * cfcₙ f (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
        (ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t * f t) (ozS φ₀ x k) =
      (ozW φ₀ j 0 * x) * (cfcₙ f (ozS φ₀ x 0) - cfcₙ q (ozS φ₀ x 0)) * (ozW φ₀ 0 k * x) +
      ((ozW φ₀ j 0 * x) * cfcₙ q (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
        (ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t * q t) (ozS φ₀ x k)) +
      (ozW φ₀ j k * x) *
        (cfcₙ (fun t : ℝ ↦ t * q t) (ozS φ₀ x k) - cfcₙ (fun t : ℝ ↦ t * f t) (ozS φ₀ x k)) := by
    noncomm_ring
  rw [hsplit]
  have h1 := (oz_norm_mul3_one (ozWx_norm hcontr hx_norm j 0) (ozWx_norm hcontr hx_norm 0 k)).trans
    hq_diff₀
  have h3 : ‖(ozW φ₀ j k * x) *
      (cfcₙ (fun t : ℝ ↦ t * q t) (ozS φ₀ x k) - cfcₙ (fun t : ℝ ↦ t * f t) (ozS φ₀ x k))‖ ≤
      θ / 4 := by
    refine (oz_norm_mul_le_left (ozWx_norm hcontr hx_norm j k)).trans ?_
    rw [norm_sub_rev]
    exact hq_diffₖ
  have h2 : ‖(ozW φ₀ j 0 * x) * cfcₙ q (ozS φ₀ x 0) * (ozW φ₀ 0 k * x) -
        (ozW φ₀ j k * x) * cfcₙ (fun t : ℝ ↦ t * q t) (ozS φ₀ x k)‖ < θ / 2 := by
    have hδ_lt : A₀ * δ < θ / 4 := by
      have h1' : δ ≤ θ / (4 * (A₀ + 1)) := min_le_right _ _
      have h2' : A₀ * (θ / (4 * (A₀ + 1))) < θ / 4 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact (mul_le_mul_of_nonneg_left h1' hA₀).trans_lt h2'
    have hθ_lt : B₀ * (‖CFC.sqrt (ozW φ₀ 0 0) * x - x * CFC.sqrt (ozW φ₀ 0 0)‖ +
        ‖CFC.sqrt (ozW φ₀ k k) * x - x * CFC.sqrt (ozW φ₀ k k)‖) < θ / 4 := by
      have hsum : ‖CFC.sqrt (ozW φ₀ 0 0) * x - x * CFC.sqrt (ozW φ₀ 0 0)‖ +
          ‖CFC.sqrt (ozW φ₀ k k) * x - x * CFC.sqrt (ozW φ₀ k k)‖ < 2 * (θ / (8 * (B₀ + 1))) :=
        (add_lt_add (hsqrt_comm_bd 0) (hsqrt_comm_bd k)).trans_eq (two_mul _).symm
      have h2' : B₀ * (2 * (θ / (8 * (B₀ + 1)))) < θ / 4 := by
        rw [show B₀ * (2 * (θ / (8 * (B₀ + 1)))) = (B₀ * θ) / (4 * (B₀ + 1)) by field_simp; ring,
          div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact (mul_le_mul_of_nonneg_left hsum.le hB₀).trans_lt h2'
    exact hpb.trans_lt (by linarith)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

end PolynomialTransfer

end Papers.arxiv_2310_12548
