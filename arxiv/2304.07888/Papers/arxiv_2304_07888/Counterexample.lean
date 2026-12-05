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
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2304_07888.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to Localized Initial Conditions for the Master Operator

This module formalizes Counterexample 1 and the accompanying separated-variables construction
`u(x, t) = X(x) T(t)` from Sections 1 and 2 of `arXiv:2304.07888` under standard Lean axioms. For
`Ω = B_1(0) = (-1, 1) ⊂ ℝ^1` and `s = 1 / 2`, we construct explicit globally `C^∞` bounded
spatial and temporal profiles `counterexampleX ε` and `counterexampleT ε` matching Figures 1--3
and prove that for all sufficiently small `ε ∈ (0, 1)`, the space-time product
`counterexampleU ε (x, t) = counterexampleX ε (x 0) * counterexampleT ε t` satisfies
`(∂_t - Δ)^{1/2} u(x, t) ≥ 0` on `Ω × (0, 1]`, `u ≥ 0` on `Ωᶜ × (0, 1)` and on `Ω × (-∞, 0]`,
and `u ≤ 0` on `Ωᶜ × (-∞, 0]`, while attaining the strictly negative interior value
`u(0, 1 / 2) = -ε^2 < 0`. This demonstrates that in the maximum principle on bounded parabolic
cylinders, the initial nonnegativity hypothesis `u ≥ 0` must be imposed on all of
`ℝ^n × (-∞, t_1]` rather than merely on `Ω × (-∞, t_1]`.

## Main declarations

* `Papers.«arxiv-2304.07888».phiOuter`, `Papers.«arxiv-2304.07888».phiInner`,
  `Papers.«arxiv-2304.07888».psiPast`, `Papers.«arxiv-2304.07888».psiActive`:
  smooth cutoff and bump building blocks constructed from `Real.smoothTransition` and
  `expNegInvGlue`.
* `Papers.«arxiv-2304.07888».counterexampleX`, `Papers.«arxiv-2304.07888».counterexampleT`,
  `Papers.«arxiv-2304.07888».counterexampleU`:
  separated-variables spatial, temporal, and space-time counterexample profiles, together with
  `counterexampleX_spec`, `counterexampleT_spec`, global smoothness, slow-increase membership,
  and region-by-region sign laws.
* `Papers.«arxiv-2304.07888».exists_eps_counterexample_masterOperator_nonneg`,
  `Papers.«arxiv-2304.07888».counterexample_masterOperator_nonneg`:
  Section 2 Counterexample 1 establishing `(∂_t - Δ)^{1/2} u ≥ 0` throughout `B_1(0) × (0, 1]`
  for sufficiently small `ε ∈ (0, 1)`.
* `Papers.«arxiv-2304.07888».exists_initial_exterior_counterexample`:
  combined theorem packaging smoothness, parabolic Hölder and slowly-increasing regularity,
  `(∂_t - Δ)^{1/2} u ≥ 0` on `B_1(0) × (0, 1]`, nonnegativity on `B_1(0)ᶜ × (0, 1)` and
  `B_1(0) × (-∞, 0]`, nonpositivity on `B_1(0)ᶜ × (-∞, 0]`, and `u(0, 1 / 2) = -ε^2 < 0`.

## Source correspondence

* Spatial and temporal profiles `X(x)`, `T(t)`, and Figures 1--3 (`\eqref{X}`, `\eqref{T}`,
  `\eqref{A100}`, `\eqref{A101}`): `main.tex:284-439`.
* Counterexample 1 and singular-integral positivity estimate (`\eqref{example}`, `\eqref{I}`,
  `\eqref{II}`, `\eqref{III}`): `main.tex:639-702`.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. One-Dimensional Euclidean Norm and Smooth Profile Components -/

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private theorem norm_fin1_eq (x : E1) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private theorem mem_ball_zero_one_fin1_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ x 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_fin1_eq, abs_lt, mem_Ioo]

private theorem expNegInvGlue_of_pos {u : ℝ} (hu : 0 < u) :
    expNegInvGlue u = Real.exp (-u⁻¹) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)

private theorem smoothTransition_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Real.smoothTransition y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.pos_of_pos hy.1, Real.smoothTransition.lt_one_of_lt_one hy.2⟩

private theorem smoothTransition_mem_Icc (y : ℝ) :
    Real.smoothTransition y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg y, Real.smoothTransition.le_one y⟩

/-- Smooth outer spatial profile vanishing on `[-1, 1]`, strictly in `(0, 1)` on
`(-2, -1) ∪ (1, 2)`, and equal to `1` on `(-∞, -2] ∪ [2, +∞)`. -/
def phiOuter (x : ℝ) : ℝ :=
  Real.smoothTransition (x - 1) + Real.smoothTransition (-1 - x)

theorem phiOuter_def :
    phiOuter = fun x : ℝ ↦ Real.smoothTransition (x - 1) + Real.smoothTransition (-1 - x) := by
  rfl

@[simp]
theorem phiOuter_apply (x : ℝ) :
    phiOuter x = Real.smoothTransition (x - 1) + Real.smoothTransition (-1 - x) := by
  rfl

/-- Global `C^∞` smoothness of `phiOuter`. -/
theorem contDiff_phiOuter : ContDiff ℝ (⊤ : ℕ∞) phiOuter := by
  rw [phiOuter_def]
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- `phiOuter` vanishes identically on `[-1, 1]`. -/
theorem phiOuter_eq_zero_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    phiOuter x = 0 := by
  rw [phiOuter_apply, Real.smoothTransition.zero_of_nonpos (x := x - 1) (by linarith [hx.2]),
    Real.smoothTransition.zero_of_nonpos (x := -1 - x) (by linarith [hx.1]), add_zero]

/-- `phiOuter` takes values strictly in `(0, 1)` on `(-2, -1) ∪ (1, 2)`. -/
theorem phiOuter_mem_Ioo_of_mem_union {x : ℝ}
    (hx : x ∈ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2) :
    phiOuter x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [phiOuter_apply]
  rcases hx with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (x := x - 1) (by linarith [hx.2]), zero_add]
    exact smoothTransition_mem_Ioo ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rw [Real.smoothTransition.zero_of_nonpos (x := -1 - x) (by linarith [hx.1]), add_zero]
    exact smoothTransition_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- `phiOuter` equals `1` on `(-∞, -2] ∪ [2, +∞)`. -/
theorem phiOuter_eq_one_of_mem_tails {x : ℝ}
    (hx : x ∈ Set.Iic (-2 : ℝ) ∪ Set.Ici 2) :
    phiOuter x = 1 := by
  rw [phiOuter_apply]
  rcases hx with hx | hx
  · have hx' : x ≤ -2 := hx
    rw [Real.smoothTransition.zero_of_nonpos (x := x - 1) (by linarith),
      Real.smoothTransition.one_of_one_le (x := -1 - x) (by linarith), zero_add]
  · have hx' : 2 ≤ x := hx
    rw [Real.smoothTransition.one_of_one_le (x := x - 1) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := -1 - x) (by linarith), add_zero]

/-- `phiOuter` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem phiOuter_mem_Icc (x : ℝ) : phiOuter x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [phiOuter_apply]
  rcases le_total x 0 with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos (x := x - 1) (by linarith), zero_add]
    exact smoothTransition_mem_Icc _
  · rw [Real.smoothTransition.zero_of_nonpos (x := -1 - x) (by linarith), add_zero]
    exact smoothTransition_mem_Icc _

/-- Smooth inner spatial bump supported in `(-1, 1)` with peak `phiInner 0 = 1`. -/
def phiInner (x : ℝ) : ℝ :=
  expNegInvGlue (x + 1) * expNegInvGlue (1 - x) / (expNegInvGlue 1) ^ 2

theorem phiInner_def :
    phiInner =
      fun x : ℝ ↦ expNegInvGlue (x + 1) * expNegInvGlue (1 - x) / (expNegInvGlue 1) ^ 2 := by
  rfl

@[simp]
theorem phiInner_apply (x : ℝ) :
    phiInner x = expNegInvGlue (x + 1) * expNegInvGlue (1 - x) / (expNegInvGlue 1) ^ 2 := by
  rfl

/-- Global `C^∞` smoothness of `phiInner`. -/
theorem contDiff_phiInner : ContDiff ℝ (⊤ : ℕ∞) phiInner := by
  rw [phiInner_def]
  exact ((expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).div_const _

/-- `phiInner` vanishes outside `(-1, 1)`. -/
theorem phiInner_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    phiInner x = 0 := by
  rw [phiInner_apply]
  rcases le_or_gt x (-1) with hle | hgt
  · rw [expNegInvGlue.zero_of_nonpos (x := x + 1) (by linarith), zero_mul, zero_div]
  · have hge : 1 ≤ x := not_lt.mp fun hlt ↦ hx ⟨hgt, hlt⟩
    rw [expNegInvGlue.zero_of_nonpos (x := 1 - x) (by linarith), mul_zero, zero_div]

/-- Peak normalization `phiInner 0 = 1`. -/
theorem phiInner_zero : phiInner 0 = 1 := by
  have hpos : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos zero_lt_one
  rw [phiInner_apply, zero_add, sub_zero, ← sq, div_self (sq_pos_of_pos hpos).ne']

/-- Strict positivity and unit upper bound of `phiInner` on `(-1, 1)`. -/
theorem phiInner_mem_Ioc_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    phiInner x ∈ Set.Ioc (0 : ℝ) 1 := by
  have h1 : 0 < x + 1 := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < (expNegInvGlue 1) ^ 2 := sq_pos_of_pos (expNegInvGlue.pos_of_pos zero_lt_one)
  rw [phiInner_apply]
  refine ⟨div_pos (mul_pos (expNegInvGlue.pos_of_pos h1) (expNegInvGlue.pos_of_pos h2)) hd, ?_⟩
  rw [div_le_one hd, expNegInvGlue_of_pos h1, expNegInvGlue_of_pos h2,
    expNegInvGlue_of_pos zero_lt_one, ← Real.exp_add, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hprod : 0 < (x + 1) * (1 - x) := mul_pos h1 h2
  have hsum : -(x + 1)⁻¹ + -(1 - x)⁻¹ = -(2 / ((x + 1) * (1 - x))) := by
    field_simp [h1.ne', h2.ne']
    ring
  have hrhs : (2 : ℕ) * -(1 : ℝ)⁻¹ = -2 := by norm_num
  rw [hsum, hrhs]
  have hle : (2 : ℝ) ≤ 2 / ((x + 1) * (1 - x)) := by
    rw [le_div_iff₀ hprod]
    nlinarith [sq_nonneg x]
  linarith

/-- `phiInner` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem phiInner_mem_Icc (x : ℝ) : phiInner x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · exact Ioc_subset_Icc_self (phiInner_mem_Ioc_of_mem_Ioo hx)
  · rw [phiInner_eq_zero_of_notMem_Ioo hx]
    exact ⟨le_rfl, zero_le_one⟩

/-- Compact support of `phiInner`. -/
theorem hasCompactSupport_phiInner : HasCompactSupport phiInner :=
  HasCompactSupport.intro isCompact_Icc fun _ hx ↦
    phiInner_eq_zero_of_notMem_Ioo fun h ↦ hx (Ioo_subset_Icc_self h)

/-- Smooth past temporal step equal to `1` on `(-∞, -2]`, strictly in `(0, 1)` on `(-2, -1)`,
and `0` on `[-1, +∞)`. -/
def psiPast (t : ℝ) : ℝ :=
  Real.smoothTransition (-1 - t)

theorem psiPast_def : psiPast = fun t : ℝ ↦ Real.smoothTransition (-1 - t) := by rfl

@[simp]
theorem psiPast_apply (t : ℝ) : psiPast t = Real.smoothTransition (-1 - t) := by rfl

/-- Global `C^∞` smoothness of `psiPast`. -/
theorem contDiff_psiPast : ContDiff ℝ (⊤ : ℕ∞) psiPast := by
  rw [psiPast_def]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `psiPast` vanishes for `t ≥ -1`. -/
theorem psiPast_eq_zero_of_ge {t : ℝ} (ht : -1 ≤ t) : psiPast t = 0 := by
  rw [psiPast_apply, Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- `psiPast` takes values strictly in `(0, 1)` on `(-2, -1)`. -/
theorem psiPast_mem_Ioo_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) (-1)) :
    psiPast t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [psiPast_apply]
  exact smoothTransition_mem_Ioo ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- `psiPast` equals `1` for `t ≤ -2`. -/
theorem psiPast_eq_one_of_le {t : ℝ} (ht : t ≤ -2) : psiPast t = 1 := by
  rw [psiPast_apply, Real.smoothTransition.one_of_one_le (by linarith)]

/-- `psiPast` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem psiPast_mem_Icc (t : ℝ) : psiPast t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [psiPast_apply]
  exact smoothTransition_mem_Icc _

/-- Smooth active-time bump supported in `(1 / 8, 7 / 8)` with peak `psiActive (1 / 2) = 1`. -/
def psiActive (t : ℝ) : ℝ :=
  expNegInvGlue (t - 1 / 8) * expNegInvGlue (7 / 8 - t) / (expNegInvGlue (3 / 8)) ^ 2

theorem psiActive_def :
    psiActive = fun t : ℝ ↦
      expNegInvGlue (t - 1 / 8) * expNegInvGlue (7 / 8 - t) / (expNegInvGlue (3 / 8)) ^ 2 := by
  rfl

@[simp]
theorem psiActive_apply (t : ℝ) :
    psiActive t =
      expNegInvGlue (t - 1 / 8) * expNegInvGlue (7 / 8 - t) / (expNegInvGlue (3 / 8)) ^ 2 := by
  rfl

/-- Global `C^∞` smoothness of `psiActive`. -/
theorem contDiff_psiActive : ContDiff ℝ (⊤ : ℕ∞) psiActive := by
  rw [psiActive_def]
  exact ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).div_const _

/-- `psiActive` vanishes outside `(1 / 8, 7 / 8)`. -/
theorem psiActive_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) :
    psiActive t = 0 := by
  rw [psiActive_apply]
  rcases le_or_gt t (1 / 8) with hle | hgt
  · rw [expNegInvGlue.zero_of_nonpos (x := t - 1 / 8) (by linarith), zero_mul, zero_div]
  · have hge : 7 / 8 ≤ t := not_lt.mp fun hlt ↦ ht ⟨hgt, hlt⟩
    rw [expNegInvGlue.zero_of_nonpos (x := 7 / 8 - t) (by linarith), mul_zero, zero_div]

/-- Peak normalization `psiActive (1 / 2) = 1`. -/
theorem psiActive_half : psiActive (1 / 2) = 1 := by
  have hpos : 0 < expNegInvGlue (3 / 8) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [psiActive_apply]
  have h1 : (1 / 2 : ℝ) - 1 / 8 = 3 / 8 := by norm_num
  have h2 : (7 / 8 : ℝ) - 1 / 2 = 3 / 8 := by norm_num
  rw [h1, h2, ← sq, div_self (sq_pos_of_pos hpos).ne']

/-- Strict positivity and unit upper bound of `psiActive` on `(1 / 8, 7 / 8)`. -/
theorem psiActive_mem_Ioc_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8)) :
    psiActive t ∈ Set.Ioc (0 : ℝ) 1 := by
  set a : ℝ := t - 1 / 8
  set b : ℝ := 7 / 8 - t
  have ha : 0 < a := by simp only [a]; linarith [ht.1]
  have hb : 0 < b := by simp only [b]; linarith [ht.2]
  have h38 : (0 : ℝ) < 3 / 8 := by norm_num
  have hd : 0 < (expNegInvGlue (3 / 8)) ^ 2 := sq_pos_of_pos (expNegInvGlue.pos_of_pos h38)
  rw [psiActive_apply]
  change expNegInvGlue a * expNegInvGlue b / (expNegInvGlue (3 / 8)) ^ 2 ∈ Set.Ioc 0 1
  refine ⟨div_pos (mul_pos (expNegInvGlue.pos_of_pos ha) (expNegInvGlue.pos_of_pos hb)) hd, ?_⟩
  rw [div_le_one hd, expNegInvGlue_of_pos ha, expNegInvGlue_of_pos hb,
    expNegInvGlue_of_pos h38, ← Real.exp_add, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hab_sum : a + b = 3 / 4 := by simp only [a, b]; ring
  have hinv_sum : -a⁻¹ + -b⁻¹ = -((3 / 4) / (a * b)) := by
    field_simp [ha.ne', hb.ne']
    linarith
  have hrhs : (2 : ℕ) * -(3 / 8 : ℝ)⁻¹ = -(16 / 3) := by norm_num
  rw [hinv_sum, hrhs]
  have hle : (16 / 3 : ℝ) ≤ (3 / 4) / (a * b) := by
    rw [le_div_iff₀ hab_pos]
    have hsq : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rw [hab_sum] at hsq
    linarith
  linarith

/-- `psiActive` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem psiActive_mem_Icc (t : ℝ) : psiActive t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases ht : t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8)
  · exact Ioc_subset_Icc_self (psiActive_mem_Ioc_of_mem_Ioo ht)
  · rw [psiActive_eq_zero_of_notMem_Ioo ht]
    exact ⟨le_rfl, zero_le_one⟩

/-- Compact support of `psiActive`. -/
theorem hasCompactSupport_psiActive : HasCompactSupport psiActive :=
  HasCompactSupport.intro (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 7 / 8)) fun _ ht ↦
    psiActive_eq_zero_of_notMem_Ioo fun h ↦ ht (Ioo_subset_Icc_self h)

/-! ### 2. Separated-Variables Counterexample Profiles `X`, `T`, and `u` -/

/-- Spatial profile `X_ε(x) = phiOuter x - ε * phiInner x` realizing `\eqref{X}` and Figure 1. -/
def counterexampleX (ε x : ℝ) : ℝ :=
  phiOuter x - ε * phiInner x

theorem counterexampleX_def (ε : ℝ) :
    counterexampleX ε = fun x : ℝ ↦ phiOuter x - ε * phiInner x := by rfl

@[simp]
theorem counterexampleX_apply (ε x : ℝ) :
    counterexampleX ε x = phiOuter x - ε * phiInner x := by rfl

/-- Temporal profile `T_ε(t) = ε * psiActive t - psiPast t` realizing `\eqref{T}` and Figure 2. -/
def counterexampleT (ε t : ℝ) : ℝ :=
  ε * psiActive t - psiPast t

theorem counterexampleT_def (ε : ℝ) :
    counterexampleT ε = fun t : ℝ ↦ ε * psiActive t - psiPast t := by rfl

@[simp]
theorem counterexampleT_apply (ε t : ℝ) :
    counterexampleT ε t = ε * psiActive t - psiPast t := by rfl

/-- Space-time separated-variables counterexample `u_ε(x, t) = X_ε(x_1) T_ε(t)` on
`EuclideanSpace ℝ (Fin 1) × ℝ`. -/
def counterexampleU (ε : ℝ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  counterexampleX ε (p.1 0) * counterexampleT ε p.2

theorem counterexampleU_def (ε : ℝ) :
    counterexampleU ε =
      fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        counterexampleX ε (p.1 0) * counterexampleT ε p.2 := by
  rfl

@[simp]
theorem counterexampleU_apply (ε : ℝ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    counterexampleU ε p = counterexampleX ε (p.1 0) * counterexampleT ε p.2 := by rfl

/-- Global `C^∞` smoothness of `counterexampleX ε`. -/
theorem contDiff_counterexampleX (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (counterexampleX ε) := by
  rw [counterexampleX_def]
  exact contDiff_phiOuter.sub (contDiff_const.mul contDiff_phiInner)

/-- Global `C^∞` smoothness of `counterexampleT ε`. -/
theorem contDiff_counterexampleT (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (counterexampleT ε) := by
  rw [counterexampleT_def]
  exact (contDiff_const.mul contDiff_psiActive).sub contDiff_psiPast

private theorem contDiff_coord0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E1 ↦ x 0) := by
  change ContDiff ℝ (⊤ : ℕ∞) ⇑(EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ)
  exact (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff

/-- Global `C^∞` smoothness of `counterexampleU ε` on `ℝ^1 × ℝ`. -/
theorem contDiff_counterexampleU (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (counterexampleU ε) := by
  rw [counterexampleU_def]
  exact ((contDiff_counterexampleX ε).comp (contDiff_coord0.comp contDiff_fst)).mul
    ((contDiff_counterexampleT ε).comp contDiff_snd)

/-- Complete interval specification of `counterexampleX ε` matching `\eqref{X}` and Figure 1
for every `ε ∈ (0, 1)`. -/
theorem counterexampleX_spec {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, counterexampleX ε x ∈ Set.Icc (-ε) 0) ∧
    (∀ x ∈ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo 1 2, counterexampleX ε x ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Iic (-2 : ℝ) ∪ Set.Ici 2, counterexampleX ε x = 1) ∧
    counterexampleX ε 0 = -ε := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hinner := phiInner_mem_Icc x
    rw [counterexampleX_apply, phiOuter_eq_zero_of_mem_Icc hx, zero_sub]
    exact ⟨by nlinarith [hε.1, hinner.2], by nlinarith [hε.1, hinner.1]⟩
  · intro x hx
    have hnot : x ∉ Set.Ioo (-1 : ℝ) 1 := by
      rcases hx with hx | hx <;> intro h <;> linarith [hx.1, hx.2, h.1, h.2]
    rw [counterexampleX_apply, phiInner_eq_zero_of_notMem_Ioo hnot, mul_zero, sub_zero]
    exact phiOuter_mem_Ioo_of_mem_union hx
  · intro x hx
    have hnot : x ∉ Set.Ioo (-1 : ℝ) 1 := by
      rcases hx with hx | hx
      · intro h; have hx' : x ≤ -2 := hx; linarith [h.1]
      · intro h; have hx' : 2 ≤ x := hx; linarith [h.2]
    rw [counterexampleX_apply, phiOuter_eq_one_of_mem_tails hx,
      phiInner_eq_zero_of_notMem_Ioo hnot, mul_zero, sub_zero]
  · rw [counterexampleX_apply, phiOuter_eq_zero_of_mem_Icc ⟨by norm_num, by norm_num⟩,
      phiInner_zero, mul_one, zero_sub]

/-- Complete interval specification of `counterexampleT ε` matching `\eqref{T}` and Figure 2
for every `ε ∈ (0, 1)`. -/
theorem counterexampleT_spec {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), counterexampleT ε t ∈ Set.Ioc 0 ε) ∧
    (∀ t ∈ Set.Ioo (-2 : ℝ) (-1), counterexampleT ε t ∈ Set.Ioo (-1 : ℝ) 0) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) (1 / 8) ∪ Set.Icc (7 / 8) 1, counterexampleT ε t = 0) ∧
    (∀ t ∈ Set.Iic (-2 : ℝ), counterexampleT ε t = -1) ∧
    counterexampleT ε (1 / 2) = ε := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hact := psiActive_mem_Ioc_of_mem_Ioo ht
    rw [counterexampleT_apply, psiPast_eq_zero_of_ge (by linarith [ht.1]), sub_zero]
    exact ⟨mul_pos hε.1 hact.1, by nlinarith [hε.1, hact.2]⟩
  · intro t ht
    have hnot : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8) := fun h ↦ by linarith [ht.2, h.1]
    have hpast := psiPast_mem_Ioo_of_mem_Ioo ht
    rw [counterexampleT_apply, psiActive_eq_zero_of_notMem_Ioo hnot, mul_zero, zero_sub]
    exact ⟨by linarith [hpast.2], by linarith [hpast.1]⟩
  · intro t ht
    have hnot : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8) := by
      rcases ht with ht | ht <;> intro h <;> linarith [ht.1, ht.2, h.1, h.2]
    have hge : -1 ≤ t := by
      rcases ht with ht | ht <;> linarith [ht.1]
    rw [counterexampleT_apply, psiActive_eq_zero_of_notMem_Ioo hnot, psiPast_eq_zero_of_ge hge,
      mul_zero, sub_zero]
  · intro t ht
    have ht' : t ≤ -2 := ht
    have hnot : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8) := fun h ↦ by linarith [h.1]
    rw [counterexampleT_apply, psiActive_eq_zero_of_notMem_Ioo hnot, psiPast_eq_one_of_le ht',
      mul_zero, zero_sub]
  · rw [counterexampleT_apply, psiActive_half, psiPast_eq_zero_of_ge (by norm_num), mul_one,
      sub_zero]

/-- Uniform bound `|counterexampleX ε x| ≤ 1` for `ε ∈ (0, 1)`. -/
theorem abs_counterexampleX_le_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    |counterexampleX ε x| ≤ 1 := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · have hmem := (counterexampleX_spec hε).1 x hx
    rw [abs_le]
    exact ⟨by linarith [hmem.1, hε.2], by linarith [hmem.2]⟩
  · have hnot : x ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hx (Ioo_subset_Icc_self h)
    have hout := phiOuter_mem_Icc x
    rw [counterexampleX_apply, phiInner_eq_zero_of_notMem_Ioo hnot, mul_zero, sub_zero, abs_le]
    exact ⟨by linarith [hout.1], hout.2⟩

/-- Uniform bound `|counterexampleT ε t| ≤ 1` for `ε ∈ (0, 1)`. -/
theorem abs_counterexampleT_le_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    |counterexampleT ε t| ≤ 1 := by
  rcases lt_or_ge t (-1) with ht | ht
  · have hnot : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8) := fun h ↦ by linarith [h.1]
    have hpast := psiPast_mem_Icc t
    rw [counterexampleT_apply, psiActive_eq_zero_of_notMem_Ioo hnot, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg hpast.1]
    exact hpast.2
  · have hact := psiActive_mem_Icc t
    rw [counterexampleT_apply, psiPast_eq_zero_of_ge ht, sub_zero, abs_le]
    exact ⟨by nlinarith [hε.1, hact.1], by nlinarith [hε.1, hε.2, hact.2]⟩

/-- Uniform space-time bound `|counterexampleU ε p| ≤ 1` for `ε ∈ (0, 1)`. -/
theorem abs_counterexampleU_le_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (p : EuclideanSpace ℝ (Fin 1) × ℝ) :
    |counterexampleU ε p| ≤ 1 := by
  rw [counterexampleU_apply, abs_mul]
  calc
    |counterexampleX ε (p.1 0)| * |counterexampleT ε p.2|
      ≤ 1 * 1 := mul_le_mul (abs_counterexampleX_le_one hε _) (abs_counterexampleT_le_one hε _)
        (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- Membership of `counterexampleU ε` in `ParabolicHolder.IsLocalParabolicHolder α Set.univ`
for every `α > 0`. -/
theorem isLocalParabolicHolder_counterexampleU (ε : ℝ) {α : ℝ} (hα : 0 < α) :
    ParabolicHolder.IsLocalParabolicHolder α Set.univ (counterexampleU ε) :=
  ParabolicHolder.IsLocalParabolicHolder.of_contDiff hα (contDiff_counterexampleU ε)

/-- Membership of `counterexampleU ε` in `FractionalHeat.MemSlowlyIncreasing s` for `ε ∈ (0, 1)`
and `s > 0`. -/
theorem memSlowlyIncreasing_counterexampleU {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : 0 < s) :
    FractionalHeat.MemSlowlyIncreasing s (counterexampleU ε) :=
  FractionalHeat.MemSlowlyIncreasing.of_bounded hs
    (contDiff_counterexampleU ε).continuous.aestronglyMeasurable
    (abs_counterexampleU_le_one hε)

/-- Exterior active-time nonnegativity `u_ε(x, t) ≥ 0` on `B_1(0)ᶜ × [-1, +∞)` (covering
`B_1(0)ᶜ × (0, 1)` in `\eqref{A100}`). -/
theorem counterexampleU_nonneg_of_notMem_ball_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    {t : ℝ} (ht : -1 ≤ t) :
    0 ≤ counterexampleU ε (x, t) := by
  have hx' : x 0 ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hx ((mem_ball_zero_one_fin1_iff x).mpr h)
  rw [counterexampleU_apply, counterexampleX_apply, phiInner_eq_zero_of_notMem_Ioo hx', mul_zero,
    sub_zero, counterexampleT_apply, psiPast_eq_zero_of_ge ht, sub_zero]
  exact mul_nonneg (phiOuter_mem_Icc (x 0)).1 (mul_nonneg hε.1.le (psiActive_mem_Icc t).1)

/-- Interior past nonnegativity `u_ε(x, t) ≥ 0` on `B_1(0) × (-∞, 0]` (`\eqref{A100}`). -/
theorem counterexampleU_nonneg_of_mem_ball_nonpos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    {t : ℝ} (ht : t ≤ 0) :
    0 ≤ counterexampleU ε (x, t) := by
  have hx_icc : x 0 ∈ Set.Icc (-1 : ℝ) 1 :=
    Ioo_subset_Icc_self ((mem_ball_zero_one_fin1_iff x).mp hx)
  have ht_not : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8) := fun h ↦ by linarith [h.1]
  have hx_nonpos : counterexampleX ε (x 0) ≤ 0 := ((counterexampleX_spec hε).1 (x 0) hx_icc).2
  have ht_nonpos : counterexampleT ε t ≤ 0 := by
    rw [counterexampleT_apply, psiActive_eq_zero_of_notMem_Ioo ht_not, mul_zero, zero_sub]
    linarith [(psiPast_mem_Icc t).1]
  rw [counterexampleU_apply]
  exact mul_nonneg_of_nonpos_of_nonpos hx_nonpos ht_nonpos

/-- Exterior past nonpositivity `u_ε(x, t) ≤ 0` on `B_1(0)ᶜ × (-∞, 0]` (`\eqref{A101}`). -/
theorem counterexampleU_nonpos_of_notMem_ball_nonpos
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) {t : ℝ} (ht : t ≤ 0) :
    counterexampleU ε (x, t) ≤ 0 := by
  have hx' : x 0 ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hx ((mem_ball_zero_one_fin1_iff x).mpr h)
  have ht_not : t ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8) := fun h ↦ by linarith [h.1]
  rw [counterexampleU_apply, counterexampleX_apply, phiInner_eq_zero_of_notMem_Ioo hx', mul_zero,
    sub_zero, counterexampleT_apply, psiActive_eq_zero_of_notMem_Ioo ht_not, mul_zero, zero_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (phiOuter_mem_Icc (x 0)).1
    (neg_nonpos.mpr (psiPast_mem_Icc t).1)

/-- Exact interior value `counterexampleU ε (0, 1 / 2) = -ε^2` inside `B_1(0) × (0, 1]`. -/
theorem counterexampleU_zero_half (ε : ℝ) :
    counterexampleU ε (0, 1 / 2) = -ε ^ 2 := by
  have h0 : ((0 : E1) 0) = 0 := rfl
  rw [counterexampleU_apply, h0, counterexampleX_apply,
    phiOuter_eq_zero_of_mem_Icc ⟨by norm_num, by norm_num⟩, phiInner_zero,
    counterexampleT_apply, psiActive_half, psiPast_eq_zero_of_ge (by norm_num)]
  ring

/-! ### 3. Polynomial-in-`ε` Decomposition and Master Operator Positivity -/

private def gZero (q : E1 × ℝ) : ℝ :=
  -phiOuter (q.1 0) * psiPast q.2

private def hInnerPast (q : E1 × ℝ) : ℝ :=
  phiInner (q.1 0) * psiPast q.2

private def hActiveOnly (q : E1 × ℝ) : ℝ :=
  psiActive q.2

private def hCutoffActive (q : E1 × ℝ) : ℝ :=
  (1 - phiOuter (q.1 0)) * psiActive q.2

private def gTwo (q : E1 × ℝ) : ℝ :=
  phiInner (q.1 0) * psiActive q.2

private def gOne (q : E1 × ℝ) : ℝ :=
  hInnerPast q + (hActiveOnly q - hCutoffActive q)

private theorem counterexampleU_eq_poly (ε : ℝ) :
    counterexampleU ε = gZero + ε • gOne - (ε ^ 2) • gTwo := by
  ext q
  simp only [counterexampleU_apply, counterexampleX_apply, counterexampleT_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, gZero, gOne, hInnerPast, hActiveOnly,
    hCutoffActive, gTwo]
  ring

private theorem contDiff_gZero : ContDiff ℝ (⊤ : ℕ∞) gZero :=
  (contDiff_phiOuter.comp (contDiff_coord0.comp contDiff_fst)).neg.mul
    (contDiff_psiPast.comp contDiff_snd)

private theorem contDiff_hInnerPast : ContDiff ℝ (⊤ : ℕ∞) hInnerPast :=
  (contDiff_phiInner.comp (contDiff_coord0.comp contDiff_fst)).mul
    (contDiff_psiPast.comp contDiff_snd)

private theorem contDiff_hActiveOnly : ContDiff ℝ (⊤ : ℕ∞) hActiveOnly :=
  contDiff_psiActive.comp contDiff_snd

private theorem contDiff_hCutoffActive : ContDiff ℝ (⊤ : ℕ∞) hCutoffActive :=
  (contDiff_const.sub (contDiff_phiOuter.comp (contDiff_coord0.comp contDiff_fst))).mul
    (contDiff_psiActive.comp contDiff_snd)

private theorem contDiff_gTwo : ContDiff ℝ (⊤ : ℕ∞) gTwo :=
  (contDiff_phiInner.comp (contDiff_coord0.comp contDiff_fst)).mul
    (contDiff_psiActive.comp contDiff_snd)

private theorem contDiff_gOne : ContDiff ℝ (⊤ : ℕ∞) gOne :=
  contDiff_hInnerPast.add (contDiff_hActiveOnly.sub contDiff_hCutoffActive)

private theorem memSlowlyIncreasing_of_smooth_bdd {u : E1 × ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) {M : ℝ} (hb : ∀ q, |u q| ≤ M) :
    FractionalHeat.MemSlowlyIncreasing (1 / 2) u :=
  FractionalHeat.MemSlowlyIncreasing.of_bounded (by norm_num) hu.continuous.aestronglyMeasurable hb

private theorem memSlowlyIncreasing_gZero :
    FractionalHeat.MemSlowlyIncreasing (1 / 2) gZero := by
  refine memSlowlyIncreasing_of_smooth_bdd contDiff_gZero (M := 1) fun q ↦ ?_
  have h1 := phiOuter_mem_Icc (q.1 0)
  have h2 := psiPast_mem_Icc q.2
  rw [gZero, neg_mul, abs_neg, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
  nlinarith [h1.2, h2.1, h2.2]

private theorem memSlowlyIncreasing_hInnerPast :
    FractionalHeat.MemSlowlyIncreasing (1 / 2) hInnerPast := by
  refine memSlowlyIncreasing_of_smooth_bdd contDiff_hInnerPast (M := 1) fun q ↦ ?_
  have h1 := phiInner_mem_Icc (q.1 0)
  have h2 := psiPast_mem_Icc q.2
  rw [hInnerPast, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
  nlinarith [h1.2, h2.1, h2.2]

private theorem memSlowlyIncreasing_hActiveOnly :
    FractionalHeat.MemSlowlyIncreasing (1 / 2) hActiveOnly := by
  refine memSlowlyIncreasing_of_smooth_bdd contDiff_hActiveOnly (M := 1) fun q ↦ ?_
  have h := psiActive_mem_Icc q.2
  rw [hActiveOnly, abs_of_nonneg h.1]
  exact h.2

private theorem memSlowlyIncreasing_hCutoffActive :
    FractionalHeat.MemSlowlyIncreasing (1 / 2) hCutoffActive := by
  refine memSlowlyIncreasing_of_smooth_bdd contDiff_hCutoffActive (M := 1) fun q ↦ ?_
  have h1 := phiOuter_mem_Icc (q.1 0)
  have h2 := psiActive_mem_Icc q.2
  rw [hCutoffActive, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1.2), abs_of_nonneg h2.1]
  nlinarith [h1.1, h2.1, h2.2]

private theorem memSlowlyIncreasing_gTwo :
    FractionalHeat.MemSlowlyIncreasing (1 / 2) gTwo := by
  refine memSlowlyIncreasing_of_smooth_bdd contDiff_gTwo (M := 1) fun q ↦ ?_
  have h1 := phiInner_mem_Icc (q.1 0)
  have h2 := psiActive_mem_Icc q.2
  rw [gTwo, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
  nlinarith [h1.2, h2.1, h2.2]

private theorem memSlowlyIncreasing_gOne :
    FractionalHeat.MemSlowlyIncreasing (1 / 2) gOne :=
  memSlowlyIncreasing_hInnerPast.add
    (memSlowlyIncreasing_hActiveOnly.sub memSlowlyIncreasing_hCutoffActive)

private theorem exists_pos_le_masterOperator_gZero :
    ∃ c₀ > 0, ∀ x ∈ Metric.ball (0 : E1) 1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      c₀ ≤ FractionalHeat.masterOperator (1 / 2) gZero (x, t) := by
  let B : Set E1 := Metric.ball ((5 / 2 : ℝ) • basisLast 1) (1 / 2)
  have hvolB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hm_pos : 0 < FractionalHeat.masterConst 1 (1 / 2) :=
    FractionalHeat.masterConst_pos 1 (by norm_num) (by norm_num)
  set k₀ : ℝ := Real.exp (-2) / 16
  have hk₀_pos : 0 < k₀ := by positivity
  refine ⟨FractionalHeat.masterConst 1 (1 / 2) * (volume.real B * k₀), by positivity,
    fun x hx t ht ↦ ?_⟩
  have hx_ioo : x 0 ∈ Set.Ioo (-1 : ℝ) 1 := (mem_ball_zero_one_fin1_iff x).mp hx
  have hg0_xt : gZero (x, t) = 0 := by
    rw [gZero, phiOuter_eq_zero_of_mem_Icc (Ioo_subset_Icc_self hx_ioo), neg_zero, zero_mul]
  have hg0_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ gZero :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_gZero
  have hslice_int := FractionalHeat.integrableOn_masterOperator_slices (s := 1 / 2) (α := 1)
    (by norm_num) (by norm_num) (by norm_num) hg0_loc memSlowlyIncreasing_gZero (mem_univ (x, t))
  rw [FractionalHeat.masterOperator_apply, finrank_euclideanSpace_fin]
  refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
  set S : ℝ → ℝ := fun τ ↦
    ∫ y : E1, (gZero (x, t) - gZero (y, τ)) * FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)
  have hS_nn : 0 ≤ᵐ[volume.restrict (Set.Iio t)] S := by
    refine (ae_restrict_iff' measurableSet_Iio).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    have hδ : 0 < t - τ := sub_pos.mpr hτ
    refine integral_nonneg fun y ↦ mul_nonneg ?_
      (FractionalHeat.masterKernel_nonneg hδ.le (x - y))
    rw [hg0_xt, zero_sub, gZero, neg_mul, neg_neg]
    exact mul_nonneg (phiOuter_mem_Icc (y 0)).1 (psiPast_mem_Icc τ).1
  have hsub_t : Set.Icc (-3 : ℝ) (-2) ⊆ Set.Iio t := fun τ hτ ↦
    lt_of_le_of_lt hτ.2 (lt_of_le_of_lt (by norm_num) ht.1)
  have hmono_t : ∫ τ in Set.Icc (-3 : ℝ) (-2), S τ ≤ ∫ τ in Set.Iio t, S τ :=
    setIntegral_mono_set hslice_int hS_nn hsub_t.eventuallySubset
  have hslice_low : ∀ τ ∈ Set.Icc (-3 : ℝ) (-2), volume.real B * k₀ ≤ S τ := by
    intro τ hτ
    have hδ_ge : 2 ≤ t - τ := by linarith [ht.1, hτ.2]
    have hδ_le : t - τ ≤ 4 := by linarith [ht.2, hτ.1]
    have hδ_pos : 0 < t - τ := by linarith
    have hy_int : Integrable
        (fun y : E1 ↦ (gZero (x, t) - gZero (y, τ)) *
          FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)) volume := by
      have hk : Integrable
          (fun y : E1 ↦ FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)) volume :=
        (FractionalHeat.integrable_masterKernel (1 / 2) hδ_pos).comp_sub_left x
      have hmeas : AEStronglyMeasurable
          (fun y : E1 ↦ (gZero (x, t) - gZero (y, τ)) *
            FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)) volume :=
        ((continuous_const.sub (contDiff_gZero.continuous.comp
          (continuous_id.prodMk continuous_const))).mul
          ((FractionalHeat.continuous_masterKernel (1 / 2) (t - τ)).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
      refine hk.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
      have h1 := phiOuter_mem_Icc (y 0)
      have h2 := psiPast_mem_Icc τ
      have hdiff_nn : 0 ≤ gZero (x, t) - gZero (y, τ) := by
        rw [hg0_xt, zero_sub, gZero, neg_mul, neg_neg]
        exact mul_nonneg h1.1 h2.1
      have hdiff_le : gZero (x, t) - gZero (y, τ) ≤ 1 := by
        rw [hg0_xt, zero_sub, gZero, neg_mul, neg_neg]
        nlinarith [h1.2, h2.1, h2.2]
      rw [Real.norm_of_nonneg (mul_nonneg hdiff_nn
        (FractionalHeat.masterKernel_nonneg hδ_pos.le _))]
      exact mul_le_of_le_one_left (FractionalHeat.masterKernel_nonneg hδ_pos.le _) hdiff_le
    have hy_nn : 0 ≤ᵐ[volume] fun y : E1 ↦ (gZero (x, t) - gZero (y, τ)) *
        FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y) := by
      refine Filter.Eventually.of_forall fun y ↦ mul_nonneg ?_
        (FractionalHeat.masterKernel_nonneg hδ_pos.le _)
      rw [hg0_xt, zero_sub, gZero, neg_mul, neg_neg]
      exact mul_nonneg (phiOuter_mem_Icc (y 0)).1 (psiPast_mem_Icc τ).1
    have hB_le : (∫ y in B, (gZero (x, t) - gZero (y, τ)) *
          FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)) ≤ S τ := by
      simpa [S] using setIntegral_le_integral hy_int hy_nn
    have hpt_B : ∀ y ∈ B, k₀ ≤ (gZero (x, t) - gZero (y, τ)) *
        FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y) := by
      intro y hy
      have h0_eq : (0 : Fin 1) = lastIdx 1 := Fin.ext (by simp)
      have hb0 : basisLast 1 0 = 1 := by simp [basisLast_apply, h0_eq]
      have hy_dist : |y 0 - 5 / 2| < 1 / 2 := by
        have h := Metric.mem_ball.mp hy
        rw [dist_eq_norm, norm_fin1_eq] at h
        simpa [hb0] using h
      rw [abs_lt] at hy_dist
      have hy_ge2 : 2 ≤ y 0 := by linarith [hy_dist.1]
      have hy_le3 : y 0 ≤ 3 := by linarith [hy_dist.2]
      have hg_val : gZero (x, t) - gZero (y, τ) = 1 := by
        rw [hg0_xt, zero_sub, gZero, phiOuter_eq_one_of_mem_tails (Or.inr hy_ge2),
          psiPast_eq_one_of_le hτ.2]
        ring
      rw [hg_val, one_mul, FractionalHeat.masterKernel_apply, finrank_euclideanSpace_fin]
      have hxy_le : ‖x - y‖ ≤ 4 := by
        rw [norm_fin1_eq]
        change |x 0 - y 0| ≤ 4
        rw [abs_le]
        exact ⟨by linarith [hx_ioo.1, hy_le3], by linarith [hx_ioo.2, hy_ge2]⟩
      have hsq_le : ‖x - y‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (x - y)]
      have hexp_ge : Real.exp (-2) ≤ Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ))) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_le_iff_add_nonneg]
        have hdiv_le : ‖x - y‖ ^ 2 / (4 * (t - τ)) ≤ 16 / (4 * 2) :=
          div_le_div₀ (by norm_num) hsq_le (by norm_num) (by linarith)
        linarith
      have hexp2 : ((1 : ℕ) : ℝ) / 2 + 1 + 1 / 2 = 2 := by norm_num
      rw [hexp2, Real.rpow_two]
      have hden_le : (t - τ) ^ 2 ≤ 16 := by nlinarith
      exact div_le_div₀ (Real.exp_nonneg _) hexp_ge (sq_pos_of_pos hδ_pos) hden_le
    have hconst_B : volume.real B * k₀ = ∫ _ in B, k₀ := by
      rw [setIntegral_const, smul_eq_mul]
    rw [hconst_B]
    exact (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hy_int.integrableOn
      measurableSet_ball hpt_B).trans hB_le
  have hconst_Icc : volume.real B * k₀ = ∫ _ in Set.Icc (-3 : ℝ) (-2), volume.real B * k₀ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    ring
  rw [hconst_Icc]
  exact (setIntegral_mono_on (integrableOn_const (by simp)) (hslice_int.mono_set hsub_t)
    measurableSet_Icc hslice_low).trans hmono_t

private theorem subLeft_setIntegral_Iio (t a : ℝ) (f : ℝ → ℝ) :
    (∫ τ in Set.Iio (t - a), f (t - τ)) = ∫ δ in Set.Ioi a, f δ := by
  let φ := Homeomorph.subLeft t
  have hpre : φ ⁻¹' Set.Ioi a = Set.Iio (t - a) := by
    ext τ
    simp only [mem_preimage, φ, Homeomorph.subLeft_apply, mem_Ioi, mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmp_base : MeasurePreserving φ volume volume := by
    change MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume
    rw [funext (sub_eq_add_neg t)]
    exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)
  have hmp : MeasurePreserving φ (volume.restrict (Set.Iio (t - a)))
      (volume.restrict (Set.Ioi a)) :=
    hpre ▸ hmp_base.restrict_preimage measurableSet_Ioi
  rw [← hmp.integral_comp φ.measurableEmbedding f]
  rfl

private theorem subLeft_setIntegral_Iio_zero (t : ℝ) (f : ℝ → ℝ) :
    (∫ τ in Set.Iio t, f (t - τ)) = ∫ δ in Set.Ioi (0 : ℝ), f δ := by
  simpa using subLeft_setIntegral_Iio t 0 f

private theorem exists_abs_masterOperator_hInnerPast_le :
    ∃ M₁ ≥ 0, ∀ x : E1, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |FractionalHeat.masterOperator (1 / 2) hInnerPast (x, t)| ≤ M₁ := by
  set Ck : ℝ := (4 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2)
  have hCk_pos : 0 < Ck := Real.rpow_pos_of_pos (by positivity) _
  set M₁ : ℝ := FractionalHeat.masterConst 1 (1 / 2) * (2 * Ck)
  have hmc_nn : 0 ≤ FractionalHeat.masterConst 1 (1 / 2) :=
    FractionalHeat.masterConst_nonneg 1 (1 / 2)
  refine ⟨M₁, mul_nonneg hmc_nn (by positivity), fun x t ht ↦ ?_⟩
  have hxt_zero : hInnerPast (x, t) = 0 := by
    rw [hInnerPast, psiPast_eq_zero_of_ge (by linarith [ht.1]), mul_zero]
  have hloc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ hInnerPast :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_hInnerPast
  have hslice_int := FractionalHeat.integrableOn_masterOperator_slices (s := 1 / 2) (α := 1)
    (by norm_num) (by norm_num) (by norm_num) hloc memSlowlyIncreasing_hInnerPast (mem_univ (x, t))
  set S : ℝ → ℝ := fun τ ↦
    ∫ y : E1, (hInnerPast (x, t) - hInnerPast (y, τ)) *
      FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)
  have hpart : Set.Iic (-1 : ℝ) ∪ Set.Ioo (-1 : ℝ) t = Set.Iio t :=
    Iic_union_Ioo_eq_Iio (by linarith [ht.1])
  have hdisj : Disjoint (Set.Iic (-1 : ℝ)) (Set.Ioo (-1 : ℝ) t) :=
    Set.disjoint_left.mpr fun τ h1 h2 ↦ not_lt_of_ge h1 h2.1
  have hS_zero : ∀ τ ∈ Set.Ioo (-1 : ℝ) t, S τ = 0 := by
    intro τ hτ
    have hp0 : psiPast τ = 0 := psiPast_eq_zero_of_ge hτ.1.le
    have hy0 : ∀ y : E1, hInnerPast (y, τ) = 0 := fun y ↦ by rw [hInnerPast, hp0, mul_zero]
    simp [S, hxt_zero, hy0]
  have hsplit : ∫ τ in Set.Iio t, S τ = ∫ τ in Set.Iic (-1 : ℝ), S τ := by
    rw [← hpart, setIntegral_union hdisj measurableSet_Ioo
      (hslice_int.mono_set (hpart ▸ subset_union_left))
      (hslice_int.mono_set (hpart ▸ subset_union_right)),
      setIntegral_eq_zero_of_forall_eq_zero hS_zero, add_zero]
  rw [FractionalHeat.masterOperator_apply, finrank_euclideanSpace_fin, abs_mul,
    abs_of_nonneg hmc_nn]
  refine mul_le_mul_of_nonneg_left ?_ hmc_nn
  change |∫ τ in Set.Iio t, S τ| ≤ 2 * Ck
  rw [hsplit]
  have hsub_far : Set.Iic (-1 : ℝ) ⊆ Set.Iio (t - 1) := fun τ hτ ↦ by
    have hτ' : τ ≤ -1 := hτ
    change τ < t - 1
    linarith [ht.1]
  have hrpow_int : IntegrableOn (fun τ : ℝ ↦ Ck * (t - τ) ^ (-(3 / 2 : ℝ)))
      (Set.Iio (t - 1)) volume := by
    have h1 : IntegrableOn (fun δ : ℝ ↦ δ ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    let φ := Homeomorph.subLeft t
    have hpre : φ ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (t - 1) := by
      ext τ; simp only [mem_preimage, φ, Homeomorph.subLeft_apply, mem_Ioi, mem_Iio]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hmp : MeasurePreserving φ volume volume := by
      change MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume
      rw [funext (sub_eq_add_neg t)]
      exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)
    have hcomp := (hmp.integrableOn_comp_preimage φ.measurableEmbedding).mpr h1
    rw [hpre] at hcomp
    exact hcomp.const_mul Ck
  have hS_bound : ∀ τ ∈ Set.Iic (-1 : ℝ), |S τ| ≤ Ck * (t - τ) ^ (-(3 / 2 : ℝ)) := by
    intro τ hτ
    have hτ' : τ ≤ -1 := hτ
    have hδ : 0 < t - τ := by linarith [ht.1]
    have hk_int : Integrable
        (fun y : E1 ↦ FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)) volume :=
      (FractionalHeat.integrable_masterKernel (1 / 2) hδ).comp_sub_left x
    calc
      |S τ| ≤ ∫ y : E1, |(hInnerPast (x, t) - hInnerPast (y, τ)) *
          FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y : E1, FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hk_int
          (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (FractionalHeat.masterKernel_nonneg hδ.le _), hxt_zero,
          zero_sub, abs_neg]
        have h1 := phiInner_mem_Icc (y 0)
        have h2 := psiPast_mem_Icc τ
        have hle1 : |hInnerPast (y, τ)| ≤ 1 := by
          rw [hInnerPast, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
          nlinarith [h1.2, h2.1, h2.2]
        exact mul_le_of_le_one_left (FractionalHeat.masterKernel_nonneg hδ.le _) hle1
      _ = ∫ z : E1, FractionalHeat.masterKernel (1 / 2) (t - τ) z :=
        integral_sub_left_eq_self _ volume x
      _ = Ck * (t - τ) ^ (-(3 / 2 : ℝ)) := by
        rw [FractionalHeat.integral_masterKernel (1 / 2) hδ, finrank_euclideanSpace_fin]
        congr 2
        norm_num
  have hfar_eval : ∫ τ in Set.Iio (t - 1), Ck * (t - τ) ^ (-(3 / 2 : ℝ)) = 2 * Ck := by
    rw [integral_const_mul, subLeft_setIntegral_Iio t 1 (fun δ : ℝ ↦ δ ^ (-(3 / 2 : ℝ))),
      integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.one_rpow]
    ring
  have hdom_nn : 0 ≤ᵐ[volume.restrict (Set.Iio (t - 1))]
      fun τ : ℝ ↦ Ck * (t - τ) ^ (-(3 / 2 : ℝ)) := by
    refine (ae_restrict_iff' measurableSet_Iio).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    have hδ : 0 < t - τ := by have : τ < t - 1 := hτ; linarith
    exact mul_nonneg hCk_pos.le (Real.rpow_nonneg hδ.le _)
  calc
    |∫ τ in Set.Iic (-1 : ℝ), S τ|
      ≤ ∫ τ in Set.Iic (-1 : ℝ), |S τ| := abs_integral_le_integral_abs
    _ ≤ ∫ τ in Set.Iic (-1 : ℝ), Ck * (t - τ) ^ (-(3 / 2 : ℝ)) :=
      setIntegral_mono_on (hslice_int.mono_set (hpart ▸ subset_union_left)).norm
        (hrpow_int.mono_set hsub_far) measurableSet_Iic hS_bound
    _ ≤ ∫ τ in Set.Iio (t - 1), Ck * (t - τ) ^ (-(3 / 2 : ℝ)) :=
      setIntegral_mono_set hrpow_int hdom_nn hsub_far.eventuallySubset
    _ = 2 * Ck := hfar_eval

private theorem exists_abs_masterOperator_hActiveOnly_le :
    ∃ M₂ ≥ 0, ∀ p : E1 × ℝ,
      |FractionalHeat.masterOperator (1 / 2) hActiveOnly p| ≤ M₂ := by
  have hd_cs : HasCompactSupport (deriv psiActive) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs ↦ ?_
    have hev : psiActive =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      rcases not_and_or.mp hs with hlt | hgt
      · filter_upwards [gt_mem_nhds (not_le.mp hlt)] with u hu
        exact psiActive_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1]
      · filter_upwards [lt_mem_nhds (not_le.mp hgt)] with u hu
        exact psiActive_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.2]
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨L₀, hL₀⟩ :=
    (contDiff_psiActive.iterate_deriv 1).continuous.bounded_above_of_compact_support hd_cs
  set L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right L₀ 0
  have hderiv_le : ∀ s : ℝ, ‖deriv psiActive s‖ ≤ L :=
    fun s ↦ (hL₀ s).trans (le_max_left L₀ 0)
  set Ck : ℝ := (4 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2)
  have hCk_pos : 0 < Ck := Real.rpow_pos_of_pos (by positivity) _
  have hmc_nn : 0 ≤ FractionalHeat.masterConst 1 (1 / 2) :=
    FractionalHeat.masterConst_nonneg 1 (1 / 2)
  set M₂ : ℝ := FractionalHeat.masterConst 1 (1 / 2) * (Ck * (2 * L + 2))
  refine ⟨M₂, mul_nonneg hmc_nn (mul_nonneg hCk_pos.le (by positivity)), fun ⟨x, t⟩ ↦ ?_⟩
  rw [FractionalHeat.masterOperator_apply, finrank_euclideanSpace_fin, abs_mul,
    abs_of_nonneg hmc_nn]
  refine mul_le_mul_of_nonneg_left ?_ hmc_nn
  have hslice : ∀ τ ∈ Set.Iio t,
      (∫ y : E1, (hActiveOnly (x, t) - hActiveOnly (y, τ)) *
        FractionalHeat.masterKernel (1 / 2) (t - τ) (x - y)) =
      Ck * ((psiActive t - psiActive τ) * (t - τ) ^ (-(3 / 2 : ℝ))) := by
    intro τ hτ
    have hδ : 0 < t - τ := sub_pos.mpr hτ
    simp only [hActiveOnly]
    rw [integral_const_mul, integral_sub_left_eq_self _ volume x,
      FractionalHeat.integral_masterKernel (1 / 2) hδ, finrank_euclideanSpace_fin]
    have hexp : -((1 : ℝ) + 1 / 2) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Iio hslice, integral_const_mul, abs_mul,
    abs_of_nonneg hCk_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ hCk_pos.le
  let g : ℝ → ℝ := fun δ ↦ (psiActive t - psiActive (t - δ)) * δ ^ (-(3 / 2 : ℝ))
  have hchg : (∫ τ in Set.Iio t, (psiActive t - psiActive τ) * (t - τ) ^ (-(3 / 2 : ℝ))) =
      ∫ δ in Set.Ioi (0 : ℝ), g δ := by
    have h1 := subLeft_setIntegral_Iio_zero t g
    refine (setIntegral_congr_fun measurableSet_Iio fun τ _ ↦ ?_).trans h1
    simp [g]
  rw [hchg]
  have hnear_dom : IntegrableOn (fun δ : ℝ ↦ L * δ ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul L
  have hfar_dom : IntegrableOn (fun δ : ℝ ↦ δ ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuous_const.sub (contDiff_psiActive.continuous.comp
      (continuous_const.sub continuous_id))).continuousOn.mul
      (continuousOn_id.rpow_const fun δ hδ ↦ Or.inl (mem_Ioi.mp hδ).ne')
  have hg_near_bound : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, |g δ| ≤ L * δ ^ (-(1 / 2 : ℝ)) := by
    intro δ hδ
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ (contDiff_psiActive.differentiable (by simp)).differentiableAt)
      (fun s _ ↦ hderiv_le s) (mem_univ (t - δ)) (mem_univ t)
    have hsub : t - (t - δ) = δ := by ring
    rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ.1] at hmvt
    dsimp only [g]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ.1 _)]
    have hpow : δ * δ ^ (-(3 / 2 : ℝ)) = δ ^ (-(1 / 2 : ℝ)) := by
      calc
        δ * δ ^ (-(3 / 2 : ℝ)) = δ ^ (1 : ℝ) * δ ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = δ ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hδ.1]; congr 1; norm_num
    calc
      |psiActive t - psiActive (t - δ)| * δ ^ (-(3 / 2 : ℝ))
        ≤ (L * δ) * δ ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmvt (Real.rpow_nonneg hδ.1.le _)
      _ = L * δ ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hpow]
  have hg_far_bound : ∀ δ ∈ Set.Ioi (1 : ℝ), |g δ| ≤ δ ^ (-(3 / 2 : ℝ)) := by
    intro δ hδ
    have hδ_pos : 0 < δ := zero_lt_one.trans hδ
    have h1 := psiActive_mem_Icc t
    have h2 := psiActive_mem_Icc (t - δ)
    have habs : |psiActive t - psiActive (t - δ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    dsimp only [g]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hδ_pos _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hδ_pos.le _) habs
  have hg_near_int : IntegrableOn g (Set.Ioc 0 1) volume :=
    hnear_dom.mono' ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hg_near_bound))
  have hg_far_int : IntegrableOn g (Set.Ioi 1) volume :=
    hfar_dom.mono' ((hg_cont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hg_far_bound))
  have hsplit_ioi : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 :=
    Ioc_union_Ioi_eq_Ioi zero_le_one
  have hdisj_ioi : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun δ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hnear_eval : ∫ δ in Set.Ioc (0 : ℝ) 1, L * δ ^ (-(1 / 2 : ℝ)) = 2 * L := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))), Real.one_rpow,
      Real.zero_rpow (by norm_num)]
    ring
  have hfar_eval : ∫ δ in Set.Ioi (1 : ℝ), δ ^ (-(3 / 2 : ℝ)) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.one_rpow]
    norm_num
  rw [← hsplit_ioi, setIntegral_union hdisj_ioi measurableSet_Ioi hg_near_int hg_far_int]
  calc
    |(∫ δ in Set.Ioc 0 1, g δ) + (∫ δ in Set.Ioi 1, g δ)|
      ≤ |∫ δ in Set.Ioc 0 1, g δ| + |∫ δ in Set.Ioi 1, g δ| := abs_add_le _ _
    _ ≤ (∫ δ in Set.Ioc 0 1, |g δ|) + (∫ δ in Set.Ioi 1, |g δ|) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
    _ ≤ (∫ δ in Set.Ioc 0 1, L * δ ^ (-(1 / 2 : ℝ))) +
          (∫ δ in Set.Ioi 1, δ ^ (-(3 / 2 : ℝ))) :=
        add_le_add (setIntegral_mono_on hg_near_int.norm hnear_dom measurableSet_Ioc hg_near_bound)
          (setIntegral_mono_on hg_far_int.norm hfar_dom measurableSet_Ioi hg_far_bound)
    _ = 2 * L + 2 := by rw [hnear_eval, hfar_eval]

private theorem exists_abs_masterOperator_unit_tensor_le {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf_supp : Function.support f ⊆ Set.Ioo (-1 : ℝ) 1)
    (hg_supp : Function.support g ⊆ Set.Ioo (-1 : ℝ) 1) :
    ∃ M ≥ 0, ∀ p : E1 × ℝ,
      |FractionalHeat.masterOperator (1 / 2) (fun q : E1 × ℝ ↦ f (q.1 0) * g q.2) p| ≤ M := by
  let Lproj : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hL_le : ‖Lproj‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul, Real.norm_eq_abs, norm_fin1_eq]
    exact le_rfl
  let η : E1 × ℝ → ℝ := fun q ↦ f (Lproj q.1) * g q.2
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η :=
    (hf.comp (Lproj.contDiff.comp contDiff_fst)).mul (hg.comp contDiff_snd)
  have hη_supp : Function.support η ⊆ Metric.ball (0 : E1) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    intro q hq
    rw [Function.mem_support] at hq
    have hfq : f (q.1 0) ≠ 0 := fun h0 ↦ hq (by simp [η, Lproj, h0])
    have hgq : g q.2 ≠ 0 := fun h0 ↦ hq (by simp [η, h0])
    exact ⟨(mem_ball_zero_one_fin1_iff q.1).mpr (hf_supp (Function.mem_support.mpr hfq)),
      hg_supp (Function.mem_support.mpr hgq)⟩
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.intro isCompact_Icc fun x hx ↦
      Function.notMem_support.mp fun h ↦ hx (Ioo_subset_Icc_self (hf_supp h))
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.intro isCompact_Icc fun t ht ↦
      Function.notMem_support.mp fun h ↦ ht (Ioo_subset_Icc_self (hg_supp h))
  have hf2_cs : HasCompactSupport (fun x : ℝ ↦ ‖iteratedFDeriv ℝ 2 f x‖) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ ?_
    have hev : f =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      rcases not_and_or.mp hx with hlt | hgt
      · filter_upwards [gt_mem_nhds (not_le.mp hlt)] with u hu
        exact Function.notMem_support.mp fun h ↦ by linarith [(hf_supp h).1]
      · filter_upwards [lt_mem_nhds (not_le.mp hgt)] with u hu
        exact Function.notMem_support.mp fun h ↦ by linarith [(hf_supp h).2]
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  have hg1_cs : HasCompactSupport (deriv g) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ ?_
    have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      rcases not_and_or.mp ht with hlt | hgt
      · filter_upwards [gt_mem_nhds (not_le.mp hlt)] with u hu
        exact Function.notMem_support.mp fun h ↦ by linarith [(hg_supp h).1]
      · filter_upwards [lt_mem_nhds (not_le.mp hgt)] with u hu
        exact Function.notMem_support.mp fun h ↦ by linarith [(hg_supp h).2]
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨Af0, hAf0⟩ := hf.continuous.bounded_above_of_compact_support hf_cs
  obtain ⟨Bg0, hBg0⟩ := hg.continuous.bounded_above_of_compact_support hg_cs
  obtain ⟨Af2, hAf2⟩ := (hf.iteratedFDeriv_right (m := (0 : ℕ∞)) (i := 2)
    (by simp)).continuous.norm.bounded_above_of_compact_support hf2_cs
  obtain ⟨Bg1, hBg1⟩ :=
    (hg.iterate_deriv 1).continuous.bounded_above_of_compact_support hg1_cs
  set Af : ℝ := max Af0 0
  set Bg : ℝ := max Bg0 0
  set A2 : ℝ := max Af2 0
  set B1 : ℝ := max Bg1 0
  have hAf_nn : 0 ≤ Af := le_max_right Af0 0
  have hBg_nn : 0 ≤ Bg := le_max_right Bg0 0
  have hA2_nn : 0 ≤ A2 := le_max_right Af2 0
  have hB1_nn : 0 ≤ B1 := le_max_right Bg1 0
  set M₀ : ℝ := Af * Bg
  set Mt : ℝ := Af * B1
  set Mxx : ℝ := Bg * A2
  refine ⟨FractionalHeat.cutoffBoundFactor 1 (1 / 2) * (M₀ + Mt + Mxx),
    mul_nonneg (FractionalHeat.cutoffBoundFactor_pos 1 (by norm_num) (by norm_num)).le
      (by positivity), fun p ↦ ?_⟩
  have hbound := FractionalHeat.abs_masterOperator_cutoff_le (E := E1) (s := 1 / 2)
    (by norm_num) (by norm_num) hη_smooth hη_supp
    (by positivity : 0 ≤ M₀) (by positivity : 0 ≤ Mt) (by positivity : 0 ≤ Mxx)
    (fun q ↦ by
      simp only [η, abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hAf0 (Lproj q.1)).trans (le_max_left _ _))
        ((Real.norm_eq_abs _ ▸ hBg0 q.2).trans (le_max_left _ _)) (abs_nonneg _) hAf_nn)
    (fun q ↦ by
      change |deriv (fun τ ↦ f (Lproj q.1) * g τ) q.2| ≤ Af * B1
      rw [deriv_const_mul _ (hg.differentiable (by simp)).differentiableAt, abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hAf0 (Lproj q.1)).trans (le_max_left _ _))
        ((Real.norm_eq_abs _ ▸ hBg1 q.2).trans (le_max_left _ _)) (abs_nonneg _) hAf_nn)
    (fun q ↦ by
      have hrew : (fun y : E1 ↦ η (y, q.2)) = g q.2 • (f ∘ Lproj) := by
        ext y; simp [η, mul_comm]
      have hcd2 : ContDiffAt ℝ 2 (f ∘ Lproj) q.1 :=
        ((hf.comp Lproj.contDiff).contDiffAt (x := q.1)).of_le (by simp)
      rw [hrew, iteratedFDeriv_const_smul_apply hcd2, norm_smul, Real.norm_eq_abs,
        Lproj.iteratedFDeriv_comp_right hf q.1 (i := 2) (by simp)]
      have hcomp_le :
          ‖(iteratedFDeriv ℝ 2 f (Lproj q.1)).compContinuousLinearMap fun _ ↦ Lproj‖ ≤ A2 := by
        calc
          ‖(iteratedFDeriv ℝ 2 f (Lproj q.1)).compContinuousLinearMap fun _ ↦ Lproj‖
            ≤ ‖iteratedFDeriv ℝ 2 f (Lproj q.1)‖ * ∏ _ : Fin 2, ‖Lproj‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ A2 * 1 := by
              refine mul_le_mul ((Real.norm_of_nonneg
                (norm_nonneg (iteratedFDeriv ℝ 2 f (Lproj q.1))) ▸
                hAf2 (Lproj q.1)).trans (le_max_left _ _)) ?_
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hA2_nn
              simp only [Finset.prod_const, Finset.card_fin]
              exact pow_le_one₀ (norm_nonneg _) hL_le
          _ = A2 := mul_one A2
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hBg0 q.2).trans (le_max_left _ _)) hcomp_le
        (norm_nonneg _) hBg_nn) p
  simpa [η, Lproj, finrank_euclideanSpace_fin] using hbound

private theorem exists_abs_masterOperator_tensor_le {R : ℝ} (hR : 0 < R) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf_supp : Function.support f ⊆ Set.Ioo (-R) R)
    (hg_supp : Function.support g ⊆ Set.Ioo (-R ^ 2) (R ^ 2)) :
    ∃ M ≥ 0, ∀ p : E1 × ℝ,
      |FractionalHeat.masterOperator (1 / 2) (fun q : E1 × ℝ ↦ f (q.1 0) * g q.2) p| ≤ M := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  let f₁ : ℝ → ℝ := fun x ↦ f (R * x)
  let g₁ : ℝ → ℝ := fun t ↦ g (R ^ 2 * t)
  have hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ := hf.comp (contDiff_const.mul contDiff_id)
  have hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁ := hg.comp (contDiff_const.mul contDiff_id)
  have hf₁_supp : Function.support f₁ ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro x hx
    have hmem := hf_supp (Function.mem_support.mpr (Function.mem_support.mp hx))
    exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
  have hg₁_supp : Function.support g₁ ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro t ht
    have hmem := hg_supp (Function.mem_support.mpr (Function.mem_support.mp ht))
    exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    exists_abs_masterOperator_unit_tensor_le hf₁ hg₁ hf₁_supp hg₁_supp
  refine ⟨R⁻¹ * M₀, mul_nonneg (inv_nonneg.mpr hR.le) hM₀_nn, fun p ↦ ?_⟩
  let u : E1 × ℝ → ℝ := fun q ↦ f (q.1 0) * g q.2
  let q₀ : E1 × ℝ := (R⁻¹ • p.1, (R ^ 2)⁻¹ * p.2)
  have hscale := FractionalHeat.masterOperator_parabolicScale (1 / 2) hR u q₀
  have hq₀1 : R • q₀.1 = p.1 := by simp [q₀, smul_inv_smul₀ hR.ne']
  have hq₀2 : R ^ 2 * q₀.2 = p.2 := by simp [q₀, mul_inv_cancel_left₀ hR2.ne']
  have hfun : (fun q : E1 × ℝ ↦ u (R • q.1, R ^ 2 * q.2)) =
      fun q : E1 × ℝ ↦ f₁ (q.1 0) * g₁ q.2 := by
    ext q
    simp [u, f₁, g₁]
  have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hq₀1, hq₀2, Prod.mk.eta, hfun, hexp, Real.rpow_one] at hscale
  have hrel : FractionalHeat.masterOperator (1 / 2) u p =
      R⁻¹ * FractionalHeat.masterOperator (1 / 2)
        (fun q : E1 × ℝ ↦ f₁ (q.1 0) * g₁ q.2) q₀ := by
    rw [hscale, inv_mul_cancel_left₀ hR.ne']
  change |FractionalHeat.masterOperator (1 / 2) u p| ≤ R⁻¹ * M₀
  rw [hrel, abs_mul, abs_of_pos (inv_pos.mpr hR)]
  exact mul_le_mul_of_nonneg_left (hM₀ q₀) (inv_nonneg.mpr hR.le)

private theorem exists_abs_masterOperator_hCutoffActive_le :
    ∃ M₃ ≥ 0, ∀ p : E1 × ℝ,
      |FractionalHeat.masterOperator (1 / 2) hCutoffActive p| ≤ M₃ := by
  refine exists_abs_masterOperator_tensor_le (R := 3) (by norm_num)
    (contDiff_const.sub contDiff_phiOuter) contDiff_psiActive ?_ ?_
  · intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have htails : x ∈ Set.Iic (-2 : ℝ) ∪ Set.Ici 2 := by
      rcases le_or_gt x (-2) with hle | hgt
      · exact Or.inl hle
      · refine Or.inr (le_of_not_gt fun hlt ↦ hnot ⟨by linarith, by linarith⟩)
    exact hx (by change 1 - phiOuter x = 0; rw [phiOuter_eq_one_of_mem_tails htails, sub_self])
  · intro t ht
    have hmem : t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) := by
      by_contra hnot
      exact (Function.mem_support.mp ht) (psiActive_eq_zero_of_notMem_Ioo hnot)
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private theorem exists_abs_masterOperator_gTwo_le :
    ∃ M₄ ≥ 0, ∀ p : E1 × ℝ,
      |FractionalHeat.masterOperator (1 / 2) gTwo p| ≤ M₄ := by
  refine exists_abs_masterOperator_tensor_le (R := 1) zero_lt_one
    contDiff_phiInner contDiff_psiActive ?_ ?_
  · intro x hx
    by_contra hnot
    exact (Function.mem_support.mp hx) (phiInner_eq_zero_of_notMem_Ioo hnot)
  · intro t ht
    have hmem : t ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) := by
      by_contra hnot
      exact (Function.mem_support.mp ht) (psiActive_eq_zero_of_notMem_Ioo hnot)
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Quantitative small-`ε` positivity theorem for Counterexample 1: there exists `ε₀ ∈ (0, 1)`
such that for every `ε ∈ (0, ε₀)`, `(∂_t - Δ)^{1/2} (counterexampleU ε) (x, t) ≥ 0` throughout
`B_1(0) × (0, 1]`. -/
theorem exists_eps_counterexample_masterOperator_nonneg :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₀,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          0 ≤ FractionalHeat.masterOperator (1 / 2) (counterexampleU ε) (x, t) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_le_masterOperator_gZero
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_abs_masterOperator_hInnerPast_le
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_abs_masterOperator_hActiveOnly_le
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_abs_masterOperator_hCutoffActive_le
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := exists_abs_masterOperator_gTwo_le
  set K : ℝ := M₁ + M₂ + M₃ + M₄ + 1
  have hK_pos : 0 < K := by positivity
  set ε₀ : ℝ := min (1 / 2) (c₀ / K)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hc₀_pos hK_pos)
  have hε₀_lt : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt⟩, fun ε hε x hx t ht ↦ ?_⟩
  have hε_lt1 : ε < 1 := hε.2.trans hε₀_lt
  have hloc_g0 : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ gZero :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_gZero
  have hloc_h1 : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ hInnerPast :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_hInnerPast
  have hloc_h2 : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ hActiveOnly :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_hActiveOnly
  have hloc_h3 : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ hCutoffActive :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_hCutoffActive
  have hloc_g1 : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ gOne :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_gOne
  have hloc_g2 : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ gTwo :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one contDiff_gTwo
  have hlin1 : FractionalHeat.masterOperator (1 / 2) (counterexampleU ε) (x, t) =
      FractionalHeat.masterOperator (1 / 2) gZero (x, t) +
        ε * FractionalHeat.masterOperator (1 / 2) gOne (x, t) -
        ε ^ 2 * FractionalHeat.masterOperator (1 / 2) gTwo (x, t) := by
    rw [counterexampleU_eq_poly ε,
      FractionalHeat.masterOperator_sub (by norm_num) (by norm_num) (by norm_num)
        (hloc_g0.add (hloc_g1.smul ε))
        (memSlowlyIncreasing_gZero.add (memSlowlyIncreasing_gOne.smul ε))
        (hloc_g2.smul (ε ^ 2)) (memSlowlyIncreasing_gTwo.smul (ε ^ 2)) (mem_univ (x, t)),
      FractionalHeat.masterOperator_add (by norm_num) (by norm_num) (by norm_num)
        hloc_g0 memSlowlyIncreasing_gZero (hloc_g1.smul ε)
        (memSlowlyIncreasing_gOne.smul ε) (mem_univ (x, t)),
      FractionalHeat.masterOperator_smul, FractionalHeat.masterOperator_smul]
  have hlin_g1 : FractionalHeat.masterOperator (1 / 2) gOne (x, t) =
      FractionalHeat.masterOperator (1 / 2) hInnerPast (x, t) +
        (FractionalHeat.masterOperator (1 / 2) hActiveOnly (x, t) -
          FractionalHeat.masterOperator (1 / 2) hCutoffActive (x, t)) := by
    change FractionalHeat.masterOperator (1 / 2) (hInnerPast + (hActiveOnly - hCutoffActive))
        (x, t) = _
    rw [FractionalHeat.masterOperator_add (by norm_num) (by norm_num) (by norm_num)
        hloc_h1 memSlowlyIncreasing_hInnerPast (hloc_h2.sub hloc_h3)
        (memSlowlyIncreasing_hActiveOnly.sub memSlowlyIncreasing_hCutoffActive) (mem_univ (x, t)),
      FractionalHeat.masterOperator_sub (by norm_num) (by norm_num) (by norm_num)
        hloc_h2 memSlowlyIncreasing_hActiveOnly hloc_h3 memSlowlyIncreasing_hCutoffActive
        (mem_univ (x, t))]
  have hg1_abs : |FractionalHeat.masterOperator (1 / 2) gOne (x, t)| ≤ M₁ + M₂ + M₃ := by
    rw [hlin_g1]
    have b1 := (abs_le.mp (hM₁ x t ht)).1
    have u1 := (abs_le.mp (hM₁ x t ht)).2
    have b2 := (abs_le.mp (hM₂ (x, t))).1
    have u2 := (abs_le.mp (hM₂ (x, t))).2
    have b3 := (abs_le.mp (hM₃ (x, t))).1
    have u3 := (abs_le.mp (hM₃ (x, t))).2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hg1_low : -(M₁ + M₂ + M₃) ≤ FractionalHeat.masterOperator (1 / 2) gOne (x, t) :=
    (abs_le.mp hg1_abs).1
  have hg2_up : FractionalHeat.masterOperator (1 / 2) gTwo (x, t) ≤ M₄ :=
    (abs_le.mp (hM₄ (x, t))).2
  have hε_le : ε ≤ c₀ / K := hε.2.le.trans (min_le_right _ _)
  have hεK : ε * K ≤ c₀ := (le_div_iff₀ hK_pos).mp hε_le
  have hε2_le : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε_lt1]
  rw [hlin1]
  have hlow0 := hc₀ x hx t ht
  nlinarith

/-- **Counterexample 1**: there exists `ε ∈ (0, 1)` such that the separated-variables profile
`u(x, t) = X_ε(x) T_ε(t)` satisfies `(∂_t - Δ)^{1/2} u(x, t) ≥ 0` on `B_1(0) × (0, 1]`. -/
theorem counterexample_masterOperator_nonneg :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          0 ≤ FractionalHeat.masterOperator (1 / 2) (counterexampleU ε) (x, t) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_eps_counterexample_masterOperator_nonneg
  exact ⟨ε₀ / 2, ⟨by linarith [hε₀.1], by linarith [hε₀.2]⟩,
    h (ε₀ / 2) ⟨by linarith [hε₀.1], by linarith [hε₀.1]⟩⟩

/-- **Failure of the maximum principle under localized initial conditions**: there exists
`ε₀ ∈ (0, 1)` such that for every `ε ∈ (0, ε₀)`, `counterexampleU ε` is globally `C^∞`, slowly
increasing, and locally parabolically Hölder, satisfies `(∂_t - Δ)^{1/2} u ≥ 0` on
`B_1(0) × (0, 1]`, `u ≥ 0` on `B_1(0)ᶜ × (0, 1)`, `u ≥ 0` on `B_1(0) × (-∞, 0]`, and `u ≤ 0`
on `B_1(0)ᶜ × (-∞, 0]`, yet takes the strictly negative interior value `u(0, 1 / 2) = -ε^2 < 0`
in `B_1(0) × (0, 1]`. -/
theorem exists_initial_exterior_counterexample :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₀,
      ContDiff ℝ (⊤ : ℕ∞) (counterexampleU ε) ∧
      ParabolicHolder.IsLocalParabolicHolder 1 Set.univ (counterexampleU ε) ∧
      FractionalHeat.MemSlowlyIncreasing (1 / 2) (counterexampleU ε) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          0 ≤ FractionalHeat.masterOperator (1 / 2) (counterexampleU ε) (x, t)) ∧
      (∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          0 ≤ counterexampleU ε (x, t)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ∀ t ≤ (0 : ℝ),
          0 ≤ counterexampleU ε (x, t)) ∧
      (∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ∀ t ≤ (0 : ℝ),
          counterexampleU ε (x, t) ≤ 0) ∧
      counterexampleU ε (0, 1 / 2) = -ε ^ 2 ∧
      counterexampleU ε (0, 1 / 2) < 0 := by
  obtain ⟨ε₀, hε₀, hmaster⟩ := exists_eps_counterexample_masterOperator_nonneg
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hε_ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀.2⟩
  refine ⟨contDiff_counterexampleU ε,
    isLocalParabolicHolder_counterexampleU ε zero_lt_one,
    memSlowlyIncreasing_counterexampleU hε_ioo (by norm_num),
    hmaster ε hε,
    fun x hx t ht ↦ counterexampleU_nonneg_of_notMem_ball_pos hε_ioo hx (by linarith [ht.1]),
    fun x hx t ht ↦ counterexampleU_nonneg_of_mem_ball_nonpos hε_ioo hx ht,
    fun x hx t ht ↦ counterexampleU_nonpos_of_notMem_ball_nonpos hx ht,
    counterexampleU_zero_half ε,
    by rw [counterexampleU_zero_half]; nlinarith [sq_pos_of_pos hε.1]⟩

end

end Papers.arxiv_2304_07888
