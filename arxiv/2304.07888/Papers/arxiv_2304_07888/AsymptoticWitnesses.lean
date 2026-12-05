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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2304_07888.Defs
public import Papers.arxiv_2304_07888.ExteriorDensity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Entire `s = 1 / 2` Gibbons Witness and Step 2 Non-Compactness Counterexamples

This module establishes two complementary collections of explicit witnesses for the Gibbons
conjecture for the fractional heat master equation `(∂_t - Δ)^s u = f(t, u)` in
`arXiv:2304.07888`, formalized under standard Lean axioms:

1. **Canonical entire `s = 1 / 2` solution witness (`gibbonsWitnessU`, `gibbonsWitnessF`)**:
   the stationary one-dimensional profile `u(x, t) = (2 / π) arctan(x_n)` in arbitrary dimension
   `n ≥ 1` satisfies global `C^∞` and local parabolic Hölder regularity, `|u| < 1`, uniform
   convergence `u(x', x_n, t) → ±1` as `x_n → ±∞`, strict monotonicity in `x_n`, one-dimensional
   symmetry, and the exact PDE `(∂_t - Δ)^{1 / 2} u = (1 / π) sin(π u)` with continuous, bounded,
   uniformly equicontinuous, tail-nonincreasing nonlinearity `f(t, u) = (1 / π) sin(π u)`.
2. **Counterexamples to Section 4 Step 2 without uniform-in-`t` equicontinuity/boundedness**:
   explicit genuine-carrier witnesses refuting the unguarded compactness and continuity assertions
   in Step 2 of Section 4 (`\eqref{Main6}`, `\eqref{Main10}`, `\eqref{Main13}`, `\eqref{Main16}`):
   * `unboundedTimeF` (`not_tendsto_f_sub_of_continuous_tailNonincreasing`): `f(t, u) =
     (1 + t^2)(u - u^3)` is continuous and tail-nonincreasing yet violates `f(t_k, a_k) -
     f(t_k, b_k) → 0` when `a_k - b_k → 0` and `t_k → +∞`.
   * `fastTimeU` (`not_strict_sup_neg_of_tendstoUniformlyLastCoord`,
     `not_arzela_ascoli_subseq_of_tendstoUniformlyLastCoord`): `u(x, t) = (2 / π) arctan((1 + t^2)
     x_n)` satisfies all standing regularity, bound, and uniform asymptotic conditions with
     `w_λ < 0` everywhere, yet `sup_{|x_n| ≤ a} w_λ = 0` and translates `(x, t) ↦ u(x, t + k + 5)`
     admit no uniformly convergent or continuous-pointwise-limit subsequence on
     `B_2(0) × (-4, -1)`.
   * `periodicSpikeU` (`not_uniform_lam_continuity_on_slab_times_univ`): a globally smooth bounded
     profile satisfying `TendstoUniformlyLastCoord` and `sup_{|x_n| ≤ 2} w_1 < 0` for
     `λ₀ = 1`, yet taking strictly positive values of `w_λ` inside `{|x_n| ≤ 2} × ℝ` for every
     `λ ∈ (0, 1)`.

## Main declarations

* `Papers.«arxiv-2304.07888».gibbonsWitnessU`, `Papers.«arxiv-2304.07888».gibbonsWitnessF`,
  `Papers.«arxiv-2304.07888».contDiff_gibbonsWitnessU`,
  `Papers.«arxiv-2304.07888».abs_gibbonsWitnessU_le_one`,
  `Papers.«arxiv-2304.07888».tendstoUniformlyLastCoord_gibbonsWitnessU`,
  `Papers.«arxiv-2304.07888».strictMono_lastCoord_gibbonsWitnessU`,
  `Papers.«arxiv-2304.07888».gibbonsWitnessU_eq_splitCoords_zero`,
  `Papers.«arxiv-2304.07888».uniformEquicontinuousOn_gibbonsWitnessF`,
  `Papers.«arxiv-2304.07888».isTailNonincreasing_gibbonsWitnessF`,
  `Papers.«arxiv-2304.07888».masterOperator_gibbonsWitnessU`.
* `Papers.«arxiv-2304.07888».unboundedTimeF`,
  `Papers.«arxiv-2304.07888».not_tendsto_f_sub_of_continuous_tailNonincreasing`.
* `Papers.«arxiv-2304.07888».fastTimeU`,
  `Papers.«arxiv-2304.07888».not_strict_sup_neg_of_tendstoUniformlyLastCoord`,
  `Papers.«arxiv-2304.07888».not_arzela_ascoli_subseq_of_tendstoUniformlyLastCoord`.
* `Papers.«arxiv-2304.07888».periodicSpikeU`,
  `Papers.«arxiv-2304.07888».not_uniform_lam_continuity_on_slab_times_univ`.

## Source correspondence

* Theorem 1.1 (`\label{Mainresult}`): `main.tex:447-468`.
* Section 4 Step 2 compactness and continuity steps (`\eqref{Main6}`, `\eqref{Main10}`,
  `\eqref{Main13}`, `\eqref{Main16}`): `main.tex:1097-1280`.

## Formalization notes

See `README.md#formalization-notes` for the Step 2 non-compactness counterexamples when
`f(t, u)` is only assumed continuous on `ℝ × [-1, 1]` and tail-nonincreasing without
uniform-in-`t` equicontinuity or boundedness hypotheses.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. Canonical Entire `s = 1 / 2` Gibbons Witness -/

/-- Canonical entire `s = 1 / 2` Gibbons solution witness `u(x, t) = (2 / π) arctan(x_n)` on
`ℝ^n × ℝ` for `[NeZero n]`. -/
def gibbonsWitnessU {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (lastCoord p.1)

theorem gibbonsWitnessU_def {n : ℕ} [NeZero n] :
    (gibbonsWitnessU (n := n)) = fun p ↦ (2 / Real.pi) * Real.arctan (lastCoord p.1) := by
  rfl

@[simp]
theorem gibbonsWitnessU_apply {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    gibbonsWitnessU p = (2 / Real.pi) * Real.arctan (lastCoord p.1) := by
  rfl

/-- Canonical autonomous nonlinearity `f(t, u) = (1 / π) sin(π u)` paired with
`gibbonsWitnessU` for `s = 1 / 2`. -/
def gibbonsWitnessF (_t u : ℝ) : ℝ :=
  (1 / Real.pi) * Real.sin (Real.pi * u)

theorem gibbonsWitnessF_def :
    gibbonsWitnessF = fun _t u ↦ (1 / Real.pi) * Real.sin (Real.pi * u) := by
  rfl

@[simp]
theorem gibbonsWitnessF_apply (t u : ℝ) :
    gibbonsWitnessF t u = (1 / Real.pi) * Real.sin (Real.pi * u) := by
  rfl

private def lastCoordCLM (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (lastIdx n)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

private theorem lastCoordCLM_apply (n : ℕ) [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    lastCoordCLM n p = lastCoord p.1 := by
  rw [lastCoord_apply]
  rfl

/-- `gibbonsWitnessU` is globally `C^∞` on `ℝ^n × ℝ`. -/
theorem contDiff_gibbonsWitnessU {n : ℕ} [NeZero n] :
    ContDiff ℝ (⊤ : ℕ∞) (gibbonsWitnessU (n := n)) := by
  have heq : (gibbonsWitnessU (n := n)) =
      fun p ↦ (2 / Real.pi) • Real.arctan (lastCoordCLM n p) := by
    ext p
    simp [gibbonsWitnessU_apply, lastCoordCLM_apply, smul_eq_mul]
  rw [heq]
  exact ((Real.contDiff_arctan.comp (lastCoordCLM n).contDiff).const_smul (2 / Real.pi))

/-- `gibbonsWitnessU` belongs to `IsLocalParabolicHolder α Set.univ` for every `α > 0`. -/
theorem isLocalParabolicHolder_gibbonsWitnessU {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) :
    ParabolicHolder.IsLocalParabolicHolder α Set.univ (gibbonsWitnessU (n := n)) :=
  ParabolicHolder.IsLocalParabolicHolder.of_contDiff hα contDiff_gibbonsWitnessU

/-- Strict interior bound `|gibbonsWitnessU p| < 1` everywhere on `ℝ^n × ℝ`. -/
theorem abs_gibbonsWitnessU_lt_one {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |gibbonsWitnessU p| < 1 := by
  rw [gibbonsWitnessU_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have harc : |Real.arctan (lastCoord p.1)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  calc
    (2 / Real.pi) * |Real.arctan (lastCoord p.1)| < (2 / Real.pi) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left harc (by positivity)
    _ = 1 := by field_simp [Real.pi_ne_zero]

/-- Uniform bound `|gibbonsWitnessU p| ≤ 1` everywhere on `ℝ^n × ℝ`. -/
theorem abs_gibbonsWitnessU_le_one {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |gibbonsWitnessU p| ≤ 1 :=
  (abs_gibbonsWitnessU_lt_one p).le

/-- Membership of `gibbonsWitnessU` in `FractionalHeat.MemSlowlyIncreasing s` for any `s > 0`. -/
theorem memSlowlyIncreasing_gibbonsWitnessU {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s) :
    FractionalHeat.MemSlowlyIncreasing s (gibbonsWitnessU (n := n)) :=
  FractionalHeat.MemSlowlyIncreasing.of_bounded hs
    contDiff_gibbonsWitnessU.continuous.aestronglyMeasurable
    (M := 1) abs_gibbonsWitnessU_le_one

private theorem tendsto_two_div_pi_mul_arctan_atTop :
    Tendsto (fun y : ℝ ↦ (2 / Real.pi) * Real.arctan y) atTop (𝓝 1) := by
  have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  simpa [h1] using
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (2 / Real.pi)

private theorem tendsto_two_div_pi_mul_arctan_atBot :
    Tendsto (fun y : ℝ ↦ (2 / Real.pi) * Real.arctan y) atBot (𝓝 (-1)) := by
  have h1 : (2 / Real.pi) * (-(Real.pi / 2)) = -1 := by field_simp [Real.pi_ne_zero]
  simpa [h1] using
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul (2 / Real.pi)

private theorem tendstoUniformlyLastCoord_of_arctan_bounds {n : ℕ} [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (htop : ∀ M₁ : ℝ, ∃ M > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      M ≤ lastCoord x → ∃ y : ℝ, M₁ ≤ y ∧ u (x, t) = (2 / Real.pi) * Real.arctan y)
    (hbot : ∀ M₂ : ℝ, ∃ M > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      lastCoord x ≤ -M → ∃ y : ℝ, y ≤ M₂ ∧ u (x, t) = (2 / Real.pi) * Real.arctan y) :
    TendstoUniformlyLastCoord u := by
  rw [tendstoUniformlyLastCoord_iff_eps]
  intro ε hε
  rcases eventually_atTop.mp
      (Metric.tendsto_nhds.mp tendsto_two_div_pi_mul_arctan_atTop ε hε) with ⟨M₁, hM₁⟩
  rcases eventually_atBot.mp
      (Metric.tendsto_nhds.mp tendsto_two_div_pi_mul_arctan_atBot ε hε) with ⟨M₂, hM₂⟩
  rcases htop M₁ with ⟨A₁, hA₁, htop'⟩
  rcases hbot M₂ with ⟨A₂, hA₂, hbot'⟩
  refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), fun x t hx ↦ ?_, fun x t hx ↦ ?_⟩
  · rcases htop' x t ((le_max_left A₁ A₂).trans hx) with ⟨y, hy, hu⟩
    simpa [hu, Real.dist_eq] using hM₁ y hy
  · have hx₂ : lastCoord x ≤ -A₂ := by
      have hle : A₂ ≤ max A₁ A₂ := le_max_right _ _
      linarith
    rcases hbot' x t hx₂ with ⟨y, hy, hu⟩
    simpa [hu, Real.dist_eq, sub_neg_eq_add] using hM₂ y hy

/-- Uniform asymptotic convergence `gibbonsWitnessU(x', x_n, t) → ±1` as `x_n → ±∞`. -/
theorem tendstoUniformlyLastCoord_gibbonsWitnessU {n : ℕ} [NeZero n] :
    TendstoUniformlyLastCoord (gibbonsWitnessU (n := n)) := by
  refine tendstoUniformlyLastCoord_of_arctan_bounds ?_ ?_
  · intro M₁
    refine ⟨max M₁ 1, by positivity, fun x _ hx ↦ ⟨lastCoord x, (le_max_left _ _).trans hx, rfl⟩⟩
  · intro M₂
    refine ⟨max (-M₂) 1, by positivity, fun x _ hx ↦ ⟨lastCoord x, ?_, rfl⟩⟩
    have hle : -M₂ ≤ max (-M₂) 1 := le_max_left _ _
    linarith

/-- Strict monotonicity of `gibbonsWitnessU` in the vertical coordinate `x_n`. -/
theorem strictMono_lastCoord_gibbonsWitnessU {n : ℕ} [NeZero n]
    (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) :
    StrictMono (fun xn : ℝ ↦ gibbonsWitnessU (splitCoords x' xn, t)) := by
  intro a b hab
  simp only [gibbonsWitnessU_apply, lastCoord_splitCoords]
  exact mul_lt_mul_of_pos_left (Real.arctan_lt_arctan_iff.mpr hab) (by positivity)

/-- Strict vertical sliding negativity `vertSlideDiff gibbonsWitnessU λ < 0` for all `λ > 0`. -/
theorem vertSlideDiff_gibbonsWitnessU_neg {n : ℕ} [NeZero n] {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    vertSlideDiff (gibbonsWitnessU (n := n)) lam p < 0 := by
  simp only [vertSlideDiff_apply, gibbonsWitnessU_apply, lastCoord_add, lastCoord_smul,
    lastCoord_basisLast, mul_one, sub_neg]
  exact mul_lt_mul_of_pos_left (Real.arctan_lt_arctan_iff.mpr (by linarith)) (by positivity)

/-- One-dimensional symmetry of `gibbonsWitnessU`: it depends solely on `lastCoord x`. -/
theorem gibbonsWitnessU_eq_splitCoords_zero {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gibbonsWitnessU (x, t) = gibbonsWitnessU (splitCoords (n := n) 0 (lastCoord x), 0) := by
  simp [gibbonsWitnessU_apply]

/-- Joint continuity of `gibbonsWitnessF` on `ℝ × ℝ`. -/
theorem continuous_gibbonsWitnessF :
    Continuous (fun p : ℝ × ℝ ↦ gibbonsWitnessF p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ ↦ (1 / Real.pi) * Real.sin (Real.pi * p.2))
  fun_prop

/-- Uniform global bound `|gibbonsWitnessF t u| ≤ 1 / π`. -/
theorem abs_gibbonsWitnessF_le (t u : ℝ) :
    |gibbonsWitnessF t u| ≤ 1 / Real.pi := by
  rw [gibbonsWitnessF_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  calc
    (1 / Real.pi) * |Real.sin (Real.pi * u)| ≤ (1 / Real.pi) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = 1 / Real.pi := mul_one _

/-- Boundedness above of `|gibbonsWitnessF|` on `ℝ × [-1, 1]`. -/
theorem bddAbove_gibbonsWitnessF :
    BddAbove ((fun p : ℝ × ℝ ↦ |gibbonsWitnessF p.1 p.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)) :=
  ⟨1 / Real.pi, by rintro y ⟨p, _, rfl⟩; exact abs_gibbonsWitnessF_le p.1 p.2⟩

/-- Global `1`-Lipschitz continuity of `gibbonsWitnessF t` in `u`, uniformly in `t ∈ ℝ`. -/
theorem lipschitzWith_gibbonsWitnessF (t : ℝ) :
    LipschitzWith 1 (gibbonsWitnessF t) := by
  intro u v
  rw [edist_dist, edist_dist, gibbonsWitnessF_apply, gibbonsWitnessF_apply,
    Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have hsin :
      |Real.sin (Real.pi * u) - Real.sin (Real.pi * v)| ≤ |Real.pi * u - Real.pi * v| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (Real.pi * u) (Real.pi * v)
  have hle : (1 / Real.pi) * |Real.sin (Real.pi * u) - Real.sin (Real.pi * v)| ≤ |u - v| := by
    calc
      (1 / Real.pi) * |Real.sin (Real.pi * u) - Real.sin (Real.pi * v)|
        ≤ (1 / Real.pi) * |Real.pi * u - Real.pi * v| :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = (1 / Real.pi) * (Real.pi * |u - v|) := by
          rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
      _ = |u - v| := by field_simp [Real.pi_ne_zero]
  simpa [ENNReal.coe_one, one_mul] using ENNReal.ofReal_le_ofReal hle

/-- Uniform equicontinuity of `{gibbonsWitnessF t}_{t ∈ ℝ}` on `[-1, 1]`. -/
theorem uniformEquicontinuousOn_gibbonsWitnessF :
    UniformEquicontinuousOn gibbonsWitnessF (Set.Icc (-1 : ℝ) 1) :=
  LipschitzOnWith.uniformEquicontinuousOn gibbonsWitnessF 1
    (fun t ↦ (lipschitzWith_gibbonsWitnessF t).lipschitzOnWith)

private theorem antitoneOn_sin_pi_mul_right :
    AntitoneOn (fun u : ℝ ↦ Real.sin (Real.pi * u)) (Set.Icc (1 / 2 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
  intro u hu
  rw [interior_Icc] at hu
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x))
      (Real.cos (Real.pi * u) * Real.pi) u :=
    (Real.hasDerivAt_sin (Real.pi * u)).comp u hlin
  rw [hderiv.deriv]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ Real.pi_pos.le
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [hu.1, Real.pi_pos])
    (by nlinarith [hu.2, Real.pi_pos])

private theorem antitoneOn_sin_pi_mul_left :
    AntitoneOn (fun u : ℝ ↦ Real.sin (Real.pi * u)) (Set.Icc (-1 : ℝ) (-1 / 2)) := by
  intro u hu v hv huv
  have hneg := antitoneOn_sin_pi_mul_right (a := -v) (b := -u)
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
    (by linarith)
  dsimp only at hneg
  rw [mul_neg, mul_neg, Real.sin_neg, Real.sin_neg] at hneg
  linarith

/-- `gibbonsWitnessF` satisfies `IsTailNonincreasing gibbonsWitnessF (1 / 2)`. -/
theorem isTailNonincreasing_gibbonsWitnessF :
    IsTailNonincreasing gibbonsWitnessF (1 / 2) := by
  rw [isTailNonincreasing_iff]
  refine ⟨by norm_num, fun t ↦ ⟨?_, ?_⟩⟩
  · intro u hu v hv huv
    simp only [gibbonsWitnessF_apply]
    have hle : Real.sin (Real.pi * v) ≤ Real.sin (Real.pi * u) :=
      antitoneOn_sin_pi_mul_left ⟨hu.1, by linarith [hu.2]⟩ ⟨hv.1, by linarith [hv.2]⟩ huv
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · intro u hu v hv huv
    simp only [gibbonsWitnessF_apply]
    have hle : Real.sin (Real.pi * v) ≤ Real.sin (Real.pi * u) :=
      antitoneOn_sin_pi_mul_right ⟨by linarith [hu.1], hu.2⟩ ⟨by linarith [hv.1], hv.2⟩ huv
    exact mul_le_mul_of_nonneg_left hle (by positivity)

/-! ### 2. Exact PDE Evaluation `(∂_t - Δ)^{1/2} u = (1 / π) sin(π u)` -/

private theorem splitCoords_succ_eq {m : ℕ} (z' : EuclideanSpace ℝ (Fin m)) (zn : ℝ) :
    splitCoords (n := m + 1) z' zn =
      (WithLp.equiv 2 _).symm
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
          (zn, WithLp.equiv 2 _ z')) := by
  ext i
  rw [splitCoords_apply]
  change (if h : i.1 < m + 1 - 1 then z' ⟨i.1, h⟩ else zn) =
    (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) zn
      (WithLp.equiv 2 _ z')) i
  by_cases hi : i.1 < m
  · have hi' : i.1 < m + 1 - 1 := by omega
    rw [dite_eq_left hi']
    let j : Fin m := ⟨i.1, hi⟩
    have hj : (Fin.last m).succAbove j = i := by
      ext
      simp [Fin.succAbove, Fin.lt_def, j, hi]
    conv_rhs => rw [← hj, Fin.insertNth_apply_succAbove]
    rfl
  · have hilast : i = Fin.last m := by
      ext
      simp only [Fin.val_last]
      omega
    have hi' : ¬ i.1 < m + 1 - 1 := by omega
    rw [dite_eq_right hi']
    conv_rhs => rw [hilast, Fin.insertNth_apply_same]

private theorem heatKernel_splitCoords {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (z' : EuclideanSpace ℝ (Fin m)) (zn : ℝ) :
    TauCeti.heatKernel δ (splitCoords (n := m + 1) z' zn) =
      TauCeti.heatKernel δ zn * TauCeti.heatKernel δ z' := by
  rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Module.finrank_self,
    norm_splitCoords_sq, Real.norm_eq_abs, sq_abs]
  have h4pi : 0 < 4 * Real.pi * δ := by positivity
  have hpow : (4 * Real.pi * δ) ^ (-((m + 1 : ℕ) : ℝ) / 2) =
      (4 * Real.pi * δ) ^ (-(1 : ℝ) / 2) * (4 * Real.pi * δ) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add h4pi]
    congr 1
    push_cast
    ring
  have hexp : Real.exp (-(‖z'‖ ^ 2 + zn ^ 2) / (4 * δ)) =
      Real.exp (-zn ^ 2 / (4 * δ)) * Real.exp (-‖z'‖ ^ 2 / (4 * δ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpow, hexp]
  ring

private theorem masterOperator_lastCoord_eq_oneD_succ {m : ℕ} {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α) {g : ℝ → ℝ}
    (hg_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (fun q : ℝ × ℝ ↦ g q.1))
    (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ y : ℝ, |g y| ≤ M)
    (hE_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ
      (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ g (lastCoord p.1)))
    (x : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    FractionalHeat.masterOperator s
        (fun p : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ g (lastCoord p.1)) (x, t) =
      FractionalHeat.masterOperator (E := ℝ) s (fun q : ℝ × ℝ ↦ g q.1) (lastCoord x, t) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E' := EuclideanSpace ℝ (Fin m)
  let u : E × ℝ → ℝ := fun p ↦ g (lastCoord p.1)
  let u₁ : ℝ × ℝ → ℝ := fun q ↦ g q.1
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀
      ((hg_cont.comp ((continuous_lastCoord (m + 1)).comp continuous_fst)).aestronglyMeasurable)
      (M := M) (fun p ↦ hg_bdd _)
  have hu₁_slow : FractionalHeat.MemSlowlyIncreasing s u₁ :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀
      ((hg_cont.comp continuous_fst).aestronglyMeasurable) (M := M) (fun q ↦ hg_bdd _)
  rw [FractionalHeat.masterOperator_eq_symm_integral hs₀ hs₁ hα hE_loc hu_slow (mem_univ (x, t)),
    FractionalHeat.masterOperator_eq_symm_integral (E := ℝ) hs₀ hs₁ hα hg_loc hu₁_slow
      (mem_univ (lastCoord x, t))]
  have hprodE : (volume : Measure E).prod (volume.restrict (Set.Iio t)) =
      (volume : Measure (E × ℝ)).restrict (Set.univ ×ˢ Set.Iio t) := by
    change (volume : Measure E).prod (volume.restrict (Set.Iio t)) =
      ((volume : Measure E).prod volume).restrict (Set.univ ×ˢ Set.Iio t)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hprod1 : (volume : Measure ℝ).prod (volume.restrict (Set.Iio t)) =
      (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Set.Iio t) := by
    change (volume : Measure ℝ).prod (volume.restrict (Set.Iio t)) =
      ((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Set.Iio t)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hjointE : Integrable
      (fun q : E × ℝ ↦ ((2 * u (x, t) - u (x + q.1, q.2) - u (x - q.1, q.2)) / 2) *
        FractionalHeat.masterKernel s (t - q.2) q.1)
      ((volume : Measure E).prod (volume.restrict (Set.Iio t))) :=
    hprodE ▸ FractionalHeat.integrableOn_symm_masterKernel hs₀ hs₁ hα hE_loc hu_slow
      (mem_univ (x, t))
  have hjoint1 : Integrable
      (fun q : ℝ × ℝ ↦ ((2 * u₁ (lastCoord x, t) - u₁ (lastCoord x + q.1, q.2) -
        u₁ (lastCoord x - q.1, q.2)) / 2) * FractionalHeat.masterKernel s (t - q.2) q.1)
      ((volume : Measure ℝ).prod (volume.restrict (Set.Iio t))) :=
    hprod1 ▸ FractionalHeat.integrableOn_symm_masterKernel (E := ℝ) hs₀ hs₁ hα hg_loc hu₁_slow
      (mem_univ (lastCoord x, t))
  have hfubE := hprodE ▸ integral_prod_symm _ hjointE
  have hfub1 := hprod1 ▸ integral_prod_symm _ hjoint1
  change FractionalHeat.masterConst (Module.finrank ℝ E) s *
      ∫ q : E × ℝ in Set.univ ×ˢ Set.Iio t,
        ((2 * u (x, t) - u (x + q.1, q.2) - u (x - q.1, q.2)) / 2) *
          FractionalHeat.masterKernel s (t - q.2) q.1 =
    FractionalHeat.masterConst (Module.finrank ℝ ℝ) s *
      ∫ q : ℝ × ℝ in Set.univ ×ˢ Set.Iio t,
        ((2 * u₁ (lastCoord x, t) - u₁ (lastCoord x + q.1, q.2) -
          u₁ (lastCoord x - q.1, q.2)) / 2) *
          FractionalHeat.masterKernel s (t - q.2) q.1
  rw [hfubE, hfub1, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦ ?_
  have hδ : 0 < t - τ := sub_pos.mpr (mem_Iio.mp hτ)
  let diff1 : ℝ → ℝ := fun zn ↦
    (2 * g (lastCoord x) - g (lastCoord x + zn) - g (lastCoord x - zn)) / 2
  have hdiff1_bdd : ∀ zn : ℝ, |diff1 zn| ≤ 2 * M := fun zn ↦ by
    have h0 := abs_le.mp (hg_bdd (lastCoord x))
    have h1 := abs_le.mp (hg_bdd (lastCoord x + zn))
    have h2 := abs_le.mp (hg_bdd (lastCoord x - zn))
    exact abs_le.mpr ⟨by dsimp only [diff1]; linarith, by dsimp only [diff1]; linarith⟩
  have hintE_slice : Integrable (fun z : E ↦ diff1 (lastCoord z) *
      (FractionalHeat.masterConst (Module.finrank ℝ E) s *
        FractionalHeat.masterKernel (E := E) s (t - τ) z)) volume := by
    have hmeas : AEStronglyMeasurable (fun z : E ↦ diff1 (lastCoord z) *
        (FractionalHeat.masterConst (Module.finrank ℝ E) s *
          FractionalHeat.masterKernel (E := E) s (t - τ) z)) volume :=
      (((Continuous.sub continuous_const
          (hg_cont.comp (continuous_const.add (continuous_lastCoord (m + 1))))).sub
        (hg_cont.comp (continuous_const.sub (continuous_lastCoord (m + 1))))).div_const 2 |>.mul
        (continuous_const.mul
          (FractionalHeat.continuous_masterKernel s (t - τ)))).aestronglyMeasurable
    refine ((FractionalHeat.integrable_masterKernel (E := E) s hδ).const_mul
      (2 * M * FractionalHeat.masterConst (Module.finrank ℝ E) s)).mono' hmeas
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hker_nn := mul_nonneg (FractionalHeat.masterConst_nonneg (Module.finrank ℝ E) s)
      (FractionalHeat.masterKernel_nonneg (E := E) (s := s) hδ.le z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
    calc
      |diff1 (lastCoord z)| * (FractionalHeat.masterConst (Module.finrank ℝ E) s *
          FractionalHeat.masterKernel (E := E) s (t - τ) z)
        ≤ (2 * M) * (FractionalHeat.masterConst (Module.finrank ℝ E) s *
            FractionalHeat.masterKernel (E := E) s (t - τ) z) :=
          mul_le_mul_of_nonneg_right (hdiff1_bdd _) hker_nn
      _ = _ := by ring
  have hlhs_eq : FractionalHeat.masterConst (Module.finrank ℝ E) s *
        ∫ z : E, ((2 * u (x, t) - u (x + z, τ) - u (x - z, τ)) / 2) *
          FractionalHeat.masterKernel (E := E) s (t - τ) z =
      ∫ z : E, diff1 (lastCoord z) * (FractionalHeat.masterConst (Module.finrank ℝ E) s *
        FractionalHeat.masterKernel (E := E) s (t - τ) z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [u, diff1]; rw [lastCoord_add, lastCoord_sub]; ring
  rw [hlhs_eq]
  let e1 : E ≃ᵐ (Fin (m + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  let e3 : ℝ × (Fin m → ℝ) ≃ᵐ ℝ × E' :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))
  let e : E ≃ᵐ ℝ × E' := (e1.trans e2).trans e3
  have hmp : MeasurePreserving e volume volume :=
    (((MeasurePreserving.id volume).prod
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
        (Fin.last m))).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
  have he_symm : ∀ q : ℝ × E', e.symm q = splitCoords (n := m + 1) q.2 q.1 := fun q ↦ by
    change (WithLp.equiv 2 _).symm
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
        (q.1, WithLp.equiv 2 _ q.2)) = splitCoords (n := m + 1) q.2 q.1
    exact (splitCoords_succ_eq q.2 q.1).symm
  let Fprod : ℝ × E' → ℝ := fun q ↦
    (diff1 q.1 * (FractionalHeat.masterConst (Module.finrank ℝ ℝ) s *
      FractionalHeat.masterKernel (E := ℝ) s (t - τ) q.1)) *
      TauCeti.heatKernel (t - τ) q.2
  have hF_comp : (fun q : ℝ × E' ↦
      diff1 (lastCoord (e.symm q)) * (FractionalHeat.masterConst (Module.finrank ℝ E) s *
        FractionalHeat.masterKernel (E := E) s (t - τ) (e.symm q))) = Fprod := by
    ext ⟨zn, z'⟩
    dsimp only [Fprod]
    rw [he_symm (zn, z'), lastCoord_splitCoords,
      FractionalHeat.masterConst_mul_masterKernel_eq hδ, heatKernel_splitCoords hδ,
      FractionalHeat.masterConst_mul_masterKernel_eq hδ]
    ring
  have hprod_int : Integrable Fprod ((volume : Measure ℝ).prod (volume : Measure E')) :=
    hF_comp ▸ hmp.symm.integrable_comp_of_integrable hintE_slice
  have htrans : (∫ z : E, diff1 (lastCoord z) *
        (FractionalHeat.masterConst (Module.finrank ℝ E) s *
          FractionalHeat.masterKernel (E := E) s (t - τ) z)) =
      ∫ q : ℝ × E', Fprod q := by
    rw [← hF_comp, ← hmp.symm.integral_comp e.symm.measurableEmbedding]
  change _ = _
  rw [htrans, show (volume : Measure (ℝ × E')) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod _ hprod_int]
  simp_rw [Fprod, integral_const_mul, TauCeti.integral_heatKernel hδ, mul_one]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun zn ↦ ?_)
  simp only [u₁, diff1]; ring

private theorem fractionalKernelConst_one_one :
    MeasureTheory.fractionalKernelConst 1 1 = 1 / Real.pi := by
  rw [MeasureTheory.fractionalKernelConst_def]
  norm_num
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← mul_inv,
    Real.mul_self_sqrt Real.pi_pos.le]

private theorem arctan_second_diff_even (x₀ z : ℝ) :
    (Real.arctan (x₀ + (-z)) + Real.arctan (x₀ - (-z)) - 2 * Real.arctan x₀) / (-z) ^ 2 =
      (Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀) / z ^ 2 := by
  ring_nf

private theorem hasDerivAt_arctan_second_diff (x₀ z : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Real.arctan (x₀ + y) + Real.arctan (x₀ - y) - 2 * Real.arctan x₀)
      (1 / (1 + (x₀ + z) ^ 2) - 1 / (1 + (x₀ - z) ^ 2)) z := by
  have ha : HasDerivAt (fun y : ℝ ↦ x₀ + y) 1 z := by simpa using (hasDerivAt_id z).const_add x₀
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.arctan (x₀ + y)) (1 / (1 + (x₀ + z) ^ 2)) z :=
    ((Real.hasDerivAt_arctan (x₀ + z)).comp z ha).congr_deriv (by ring)
  have hb : HasDerivAt (fun y : ℝ ↦ x₀ - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub x₀
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.arctan (x₀ - y)) (-(1 / (1 + (x₀ - z) ^ 2))) z :=
    ((Real.hasDerivAt_arctan (x₀ - z)).comp z hb).congr_deriv (by ring)
  simpa [sub_eq_add_neg] using (h1.add h2).sub_const (2 * Real.arctan x₀)

private theorem abs_arctan_second_diff_le (x₀ z : ℝ) :
    |Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀| ≤ 2 * Real.pi := by
  have harc1 := abs_le.mp (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan (x₀ + z)).le, (Real.arctan_lt_pi_div_two (x₀ + z)).le⟩)
  have harc2 := abs_le.mp (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan (x₀ - z)).le, (Real.arctan_lt_pi_div_two (x₀ - z)).le⟩)
  have harc0 := abs_le.mp (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan x₀).le, (Real.arctan_lt_pi_div_two x₀).le⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem integrableOn_arctan_second_diff_Ioi (x₀ : ℝ) :
    IntegrableOn
      (fun z : ℝ ↦
        (Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀) / z ^ 2)
      (Set.Ioi 0) volume := by
  let u : ℝ → ℝ := fun z ↦ Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀
  let u' : ℝ → ℝ := fun z ↦ 1 / (1 + (x₀ + z) ^ 2) - 1 / (1 + (x₀ - z) ^ 2)
  let h : ℝ → ℝ := fun z ↦ u z / z ^ 2
  have hu_cont : Continuous u := by
    change Continuous (fun z ↦ Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀)
    fun_prop
  have hu_near : ∀ z ∈ Set.Ioc (0 : ℝ) 1, |u z| ≤ 4 * |x₀| * z ^ 2 := fun z hz ↦ by
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) z, ‖u' t‖ ≤ 4 * |x₀| * z := fun t ht ↦ by
      have hd1 : 1 ≤ 1 + (x₀ + t) ^ 2 := by linarith [sq_nonneg (x₀ + t)]
      have hd2 : 1 ≤ 1 + (x₀ - t) ^ 2 := by linarith [sq_nonneg (x₀ - t)]
      have hdprod : 1 ≤ (1 + (x₀ + t) ^ 2) * (1 + (x₀ - t) ^ 2) := by nlinarith
      have heq : u' t = (-4 * x₀ * t) / ((1 + (x₀ + t) ^ 2) * (1 + (x₀ - t) ^ 2)) := by
        simp only [u']; field_simp; ring
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hdprod)]
      calc
        |-4 * x₀ * t| / ((1 + (x₀ + t) ^ 2) * (1 + (x₀ - t) ^ 2))
          ≤ |-4 * x₀ * t| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hdprod
        _ = 4 * |x₀| * |t| := by
            rw [div_one, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 4 * |x₀| * z := by
            rw [abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have hmvt := (convex_Icc (0 : ℝ) z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_arctan_second_diff x₀ t).hasDerivWithinAt) hbd
      (left_mem_Icc.mpr hz.1.le) (right_mem_Icc.mpr hz.1.le)
    rw [show Real.arctan (x₀ + 0) + Real.arctan (x₀ - 0) - 2 * Real.arctan x₀ = 0 by simp; ring,
      sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg hz.1.le] at hmvt
    dsimp only [u]
    nlinarith
  have hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi 0)) :=
    (hu_cont.measurable.div (continuous_id.pow 2).measurable).aestronglyMeasurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 4 * |x₀|) (by simp)).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hz.1),
      div_le_iff₀ (sq_pos_of_pos hz.1)]
    exact hu_near z hz
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      (2 * Real.pi)).mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun z hz ↦ ?_))
    have hz_pos : 0 < z := zero_lt_one.trans (mem_Ioi.mp hz)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hz_pos),
      Real.rpow_neg hz_pos.le, ← div_eq_mul_inv]
    norm_num
    exact div_le_div_of_nonneg_right (abs_arctan_second_diff_le x₀ z) (sq_pos_of_pos hz_pos).le

private theorem integral_Ioi_arctan_second_diff (x₀ : ℝ) :
    ∫ z in Set.Ioi (0 : ℝ),
      (Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀) / z ^ 2 =
      -Real.pi * x₀ / (1 + x₀ ^ 2) := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀; simp [Real.arctan_neg]
  let u : ℝ → ℝ := fun z ↦ Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀
  let u' : ℝ → ℝ := fun z ↦ 1 / (1 + (x₀ + z) ^ 2) - 1 / (1 + (x₀ - z) ^ 2)
  let F : ℝ → ℝ := fun z ↦
    (x₀ * (Real.arctan (x₀ + z) - Real.arctan (x₀ - z)) +
      (1 / 2) * (Real.log (1 + (x₀ + z) ^ 2) - Real.log (1 + (x₀ - z) ^ 2))) / (1 + x₀ ^ 2)
  let F' : ℝ → ℝ := fun z ↦ 4 * x₀ / ((1 + (x₀ + z) ^ 2) * (1 + (x₀ - z) ^ 2))
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (F' z) z := fun z ↦ by
    have hp1 : 0 < 1 + (x₀ + z) ^ 2 := by positivity
    have hp2 : 0 < 1 + (x₀ - z) ^ 2 := by positivity
    have h0 : 0 < 1 + x₀ ^ 2 := by positivity
    have ha : HasDerivAt (fun y : ℝ ↦ x₀ + y) 1 z := by simpa using (hasDerivAt_id z).const_add x₀
    have ha1 : HasDerivAt (fun y : ℝ ↦ Real.arctan (x₀ + y)) (1 / (1 + (x₀ + z) ^ 2)) z :=
      ((Real.hasDerivAt_arctan (x₀ + z)).comp z ha).congr_deriv (by ring)
    have hb : HasDerivAt (fun y : ℝ ↦ x₀ - y) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub x₀
    have ha2 : HasDerivAt (fun y : ℝ ↦ Real.arctan (x₀ - y)) (-(1 / (1 + (x₀ - z) ^ 2))) z :=
      ((Real.hasDerivAt_arctan (x₀ - z)).comp z hb).congr_deriv (by ring)
    have hl1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + (x₀ + y) ^ 2))
        ((2 * (x₀ + z)) / (1 + (x₀ + z) ^ 2)) z := by
      have hsq : HasDerivAt (fun y : ℝ ↦ 1 + (x₀ + y) ^ 2) (2 * (x₀ + z)) z :=
        ((ha.pow 2).const_add 1).congr_deriv (by ring)
      exact (hsq.log hp1.ne').congr_deriv (by ring)
    have hl2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + (x₀ - y) ^ 2))
        ((-2 * (x₀ - z)) / (1 + (x₀ - z) ^ 2)) z := by
      have hsq : HasDerivAt (fun y : ℝ ↦ 1 + (x₀ - y) ^ 2) (-2 * (x₀ - z)) z :=
        ((hb.pow 2).const_add 1).congr_deriv (by ring)
      exact (hsq.log hp2.ne').congr_deriv (by ring)
    refine (((((ha1.sub ha2).const_mul x₀).add ((hl1.sub hl2).const_mul (1 / 2 : ℝ))).div_const
      (1 + x₀ ^ 2))).congr_deriv ?_
    simp only [F']; field_simp [hp1.ne', hp2.ne', h0.ne']; ring
  have hibp : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      ∫ z in ε..R, u z / z ^ 2 = u ε / ε - u R / R + F ε - F R := fun {ε R} hε hεR ↦ by
    have hv_deriv : ∀ z ∈ Set.Ioo (min ε R) (max ε R),
        HasDerivAt (fun y : ℝ ↦ -y⁻¹) (z ^ 2)⁻¹ z := fun z hz ↦ by
      have hz_pos : 0 < z := lt_of_lt_of_le (lt_min hε (hε.trans_le hεR)) hz.1.le
      exact (hasDerivAt_inv hz_pos.ne').neg.congr_deriv (by ring)
    have hcont_u : ContinuousOn u (Set.uIcc ε R) := by
      change ContinuousOn
        (fun z ↦ Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀) _
      fun_prop
    have hcont_v : ContinuousOn (fun y : ℝ ↦ -y⁻¹) (Set.uIcc ε R) := by
      refine ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id fun z hz ↦ ?_)
      rw [Set.uIcc_of_le hεR] at hz
      exact (lt_of_lt_of_le hε hz.1).ne'
    have hu'_int : IntervalIntegrable u' volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_
      change ContinuousOn (fun z ↦ 1 / (1 + (x₀ + z) ^ 2) - 1 / (1 + (x₀ - z) ^ 2)) _
      exact (continuousOn_const.div (by fun_prop) fun z _ ↦ by positivity).sub
        (continuousOn_const.div (by fun_prop) fun z _ ↦ by positivity)
    have hv'_int : IntervalIntegrable (fun z : ℝ ↦ (z ^ 2)⁻¹) volume ε R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεR]
      exact ContinuousOn.inv₀ (by fun_prop) fun z hz ↦
        (sq_pos_of_pos (lt_of_lt_of_le hε hz.1)).ne'
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hcont_u hcont_v (fun z _ ↦ hasDerivAt_arctan_second_diff x₀ z) hv_deriv hu'_int hv'_int
    have hleft : ∫ z in ε..R, u z / z ^ 2 = ∫ z in ε..R, u z * (z ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv]
    have hpos_F : ∫ z in ε..R, u' z * (-z⁻¹) = ∫ z in ε..R, F' z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hεR] at hz
      have hz_ne : z ≠ 0 := (lt_of_lt_of_le hε hz.1).ne'
      simp only [u', F']
      have hp1 : 1 + (x₀ + z) ^ 2 ≠ 0 := by positivity
      have hp2 : 1 + (x₀ - z) ^ 2 ≠ 0 := by positivity
      field_simp [hz_ne, hp1, hp2]; ring
    have hF_int : IntervalIntegrable F' volume ε R :=
      (Continuous.intervalIntegrable (by
        change Continuous (fun z ↦ 4 * x₀ / ((1 + (x₀ + z) ^ 2) * (1 + (x₀ - z) ^ 2)))
        exact continuous_const.div (by fun_prop) fun z ↦ by positivity) ε R)
    have hftc : ∫ z in ε..R, F' z = F R - F ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hF_deriv z) hF_int
    rw [hleft, hparts, hpos_F, hftc]; ring
  have hint_Ioi : IntegrableOn (fun z ↦ u z / z ^ 2) (Set.Ioi 0) volume :=
    integrableOn_arctan_second_diff_Ioi x₀
  have hzero_lim : ∀ R : ℝ, 0 < R →
      ∫ z in (0 : ℝ)..R, u z / z ^ 2 = -u R / R - F R := fun R hR ↦ by
    have hint_Icc : IntegrableOn (fun z ↦ u z / z ^ 2) (Set.uIcc 0 R) volume := by
      rw [Set.uIcc_of_le hR.le, IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
    have hcont : ContinuousOn (fun ε ↦ ∫ z in ε..R, u z / z ^ 2) (Set.uIcc 0 R) :=
      intervalIntegral.continuousOn_primitive_interval_left hint_Icc
    let eps : ℕ → ℝ := fun k ↦ R / ((k : ℝ) + 2)
    have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ div_pos hR (by positivity)
    have heps_le : ∀ k : ℕ, eps k ≤ R := fun k ↦ div_le_self hR.le (by linarith)
    have heps_tend : Tendsto eps atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend_lhs : Tendsto (fun k ↦ ∫ z in eps k..R, u z / z ^ 2) atTop
        (𝓝 (∫ z in (0 : ℝ)..R, u z / z ^ 2)) :=
      (hcont.continuousWithinAt Set.left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨heps_tend, Filter.Eventually.of_forall fun k ↦
          Set.uIcc_of_le hR.le ▸ ⟨(heps_pos k).le, heps_le k⟩⟩)
    have hu_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * u t) (𝓝[≠] 0) (𝓝 0) := by
      have hs := (hasDerivAt_arctan_second_diff x₀ 0).tendsto_slope_zero
      simp only [add_zero, sub_zero, zero_add, sub_self, smul_eq_mul] at hs
      have h0 : Real.arctan x₀ + Real.arctan x₀ - 2 * Real.arctan x₀ = 0 := by ring
      rw [h0] at hs
      simp_rw [sub_zero] at hs
      exact hs
    have hu_eps : Tendsto (fun k : ℕ ↦ u (eps k) / eps k) atTop (𝓝 0) := by
      simpa [Function.comp_def, div_eq_inv_mul] using
        hu_slope.comp (tendsto_nhdsWithin_iff.mpr
          ⟨heps_tend, Filter.Eventually.of_forall fun k ↦ (heps_pos k).ne'⟩)
    have hF0 : F 0 = 0 := by simp [F]
    have hF_eps : Tendsto (fun k ↦ F (eps k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, hF0] using (hF_deriv 0).continuousAt.tendsto.comp heps_tend
    have htend_rhs : Tendsto (fun k ↦ u (eps k) / eps k - u R / R + F (eps k) - F R) atTop
        (𝓝 (-u R / R - F R)) := by
      have heq : -u R / R - F R = 0 - u R / R + 0 - F R := by ring
      rw [heq]
      exact ((hu_eps.sub tendsto_const_nhds).add hF_eps).sub tendsto_const_nhds
    have heq_seq : (fun k ↦ ∫ z in eps k..R, u z / z ^ 2) =
        fun k ↦ u (eps k) / eps k - u R / R + F (eps k) - F R :=
      funext fun k ↦ hibp (heps_pos k) (heps_le k)
    rw [heq_seq] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..R, u z / z ^ 2) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), u z / z ^ 2)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
  have hu_div_tend : Tendsto (fun R : ℝ ↦ -u R / R) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ 2 * Real.pi / R) _ _))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_arctan_second_diff_le x₀ R) hR.le
  have harctan_plus : Tendsto (fun R : ℝ ↦ Real.arctan (x₀ + R)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_const_nhds.add_atTop tendsto_id)
  have harctan_minus : Tendsto (fun R : ℝ ↦ Real.arctan (x₀ - R)) atTop (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Filter.tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨x₀ - b, fun R hR ↦ by linarith⟩)
  have hratio_tend :
      Tendsto (fun R : ℝ ↦ (1 + (x₀ + R) ^ 2) / (1 + (x₀ - R) ^ 2)) atTop (𝓝 1) := by
    have hdivx : Tendsto (fun R : ℝ ↦ x₀ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hq : Tendsto (fun R : ℝ ↦ ((R⁻¹) ^ 2 + (x₀ / R + 1) ^ 2) /
        ((R⁻¹) ^ 2 + (x₀ / R - 1) ^ 2)) atTop (𝓝 1) := by
      have hnum := (tendsto_inv_atTop_zero.pow 2).add
        ((hdivx.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
      have hden := (tendsto_inv_atTop_zero.pow 2).add
        ((hdivx.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
      have hd := hnum.div hden (by norm_num)
      rwa [show (0 ^ 2 + (0 + 1) ^ 2 : ℝ) / (0 ^ 2 + (0 - 1) ^ 2) = 1 by norm_num] at hd
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hp2 : 1 + (x₀ - R) ^ 2 ≠ 0 := by positivity
    field_simp [hR.ne', hp2]
  have hlog_tend : Tendsto (fun R : ℝ ↦
      Real.log (1 + (x₀ + R) ^ 2) - Real.log (1 + (x₀ - R) ^ 2)) atTop (𝓝 0) := by
    have hl : Tendsto (fun R : ℝ ↦
        Real.log ((1 + (x₀ + R) ^ 2) / (1 + (x₀ - R) ^ 2))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_tend
    rw [Real.log_one] at hl
    exact hl.congr (fun R ↦ Real.log_div (by positivity) (by positivity))
  have hF_tend : Tendsto F atTop (𝓝 (Real.pi * x₀ / (1 + x₀ ^ 2))) := by
    have hnum := ((tendsto_const_nhds (x := x₀)).mul (harctan_plus.sub harctan_minus)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog_tend)
    rw [show x₀ * (Real.pi / 2 - -(Real.pi / 2)) + (1 / 2) * 0 = Real.pi * x₀ by ring] at hnum
    exact hnum.div_const (1 + x₀ ^ 2)
  have hrhs_tend : Tendsto (fun R : ℝ ↦ -u R / R - F R) atTop
      (𝓝 (-Real.pi * x₀ / (1 + x₀ ^ 2))) := by
    have hs := hu_div_tend.sub hF_tend
    rwa [show 0 - Real.pi * x₀ / (1 + x₀ ^ 2) = -Real.pi * x₀ / (1 + x₀ ^ 2) by ring] at hs
  refine tendsto_nhds_unique htend_int (hrhs_tend.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (hzero_lim R hR).symm

/-- Exact PDE identity
`(∂_t - Δ)^{1 / 2} gibbonsWitnessU(x, t) = (1 / π) sin(π gibbonsWitnessU(x, t))` for every
dimension `n ≥ 1` and every `(x, t) ∈ ℝ^n × ℝ`. -/
theorem masterOperator_gibbonsWitnessU {n : ℕ} [NeZero n]
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    FractionalHeat.masterOperator (1 / 2) (gibbonsWitnessU (n := n)) p =
      gibbonsWitnessF p.2 (gibbonsWitnessU p) := by
  rcases p with ⟨x, t⟩
  let g : ℝ → ℝ := fun y ↦ (2 / Real.pi) * Real.arctan y
  have hg_cont : Continuous g := by
    change Continuous (fun y ↦ (2 / Real.pi) * Real.arctan y)
    fun_prop
  have hg_bdd : ∀ y : ℝ, |g y| ≤ 1 := fun y ↦ by
    rw [show g y = (2 / Real.pi) * Real.arctan y by rfl, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have harc : |Real.arctan y| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    calc
      (2 / Real.pi) * |Real.arctan y| ≤ (2 / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ g q.1) :=
    (Real.contDiff_arctan.comp contDiff_fst).const_smul (2 / Real.pi)
  have hg_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ (fun q : ℝ × ℝ ↦ g q.1) :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hg_cd
  have hg_tail : TauCeti.RealFracSobolev.MemWeightedLs (1 / 2) g :=
    TauCeti.RealFracSobolev.MemWeightedLs.of_bounded (by norm_num)
      hg_cont.aestronglyMeasurable (C := 1) (Filter.Eventually.of_forall hg_bdd)
  have hred : FractionalHeat.masterOperator (1 / 2) (gibbonsWitnessU (n := n)) (x, t) =
      FractionalHeat.masterOperator (E := ℝ) (1 / 2) (fun q : ℝ × ℝ ↦ g q.1)
        (lastCoord x, t) := by
    have hE_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g (lastCoord p.1)) :=
      isLocalParabolicHolder_gibbonsWitnessU zero_lt_one
    revert x hE_loc
    rcases n with _ | m
    · exact absurd rfl (NeZero.ne 0)
    · intro x hE_loc
      exact masterOperator_lastCoord_eq_oneD_succ (m := m) (by norm_num) (by norm_num)
        (by norm_num) hg_loc hg_cont hg_bdd hE_loc x t
  rw [hred, FractionalHeat.masterOperator_timeIndependent_eq_fracLaplacianPointwise
      (by norm_num) (by norm_num) (by norm_num) hg_loc hg_tail (mem_univ (lastCoord x, t)),
    TauCeti.RealFracSobolev.fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one]
  set x₀ : ℝ := lastCoord x
  have hconst : MeasureTheory.fractionalKernelConst 1 (2 * (1 / 2 : ℝ)) = 1 / Real.pi := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact fractionalKernelConst_one_one
  have heq_int : (fun z : ℝ ↦
      (g (x₀ + z) + g (x₀ - z) - 2 * g x₀) / ‖z‖ ^ ((1 : ℝ) + 2 * (1 / 2 : ℝ))) =
      fun z : ℝ ↦ (2 / Real.pi) *
        ((Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀) / z ^ 2) := by
    ext z
    have hpow : ‖z‖ ^ ((1 : ℝ) + 2 * (1 / 2 : ℝ)) = z ^ 2 := by
      rw [show (1 : ℝ) + 2 * (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
        Real.norm_eq_abs, sq_abs]
    rw [hpow]
    simp only [g]
    ring
  rw [hconst, heq_int, integral_const_mul]
  let h : ℝ → ℝ := fun z ↦
    (Real.arctan (x₀ + z) + Real.arctan (x₀ - z) - 2 * Real.arctan x₀) / z ^ 2
  have hint_Ioi : IntegrableOn h (Set.Ioi 0) volume :=
    integrableOn_arctan_second_diff_Ioi x₀
  have heven : ∀ z : ℝ, h (-z) = h z := arctan_second_diff_even x₀
  have hmp_neg : MeasurePreserving (fun z : ℝ ↦ -z) (volume.restrict (Set.Iio 0))
      (volume.restrict (Set.Ioi 0)) := by
    have hpre : (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext z; simp
    exact hpre ▸ (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ioi
  have hIic : ∫ z in Set.Iic (0 : ℝ), h z = ∫ z in Set.Ioi (0 : ℝ), h z := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic,
      ← hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding h]
    exact setIntegral_congr_fun measurableSet_Iio fun z _ ↦ (heven z).symm
  have hint_Iic : IntegrableOn h (Set.Iic 0) volume := by
    have hIio : IntegrableOn h (Set.Iio 0) volume :=
      ((hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
        hint_Ioi).congr (.of_forall fun z ↦ heven z)
    rwa [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
  have hsplit : ∫ z : ℝ, h z = 2 * ∫ z in Set.Ioi (0 : ℝ), h z := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_Ioi,
      hIic, two_mul]
  change -(1 / Real.pi / 2) * ((2 / Real.pi) * ∫ z : ℝ, h z) =
    gibbonsWitnessF t (gibbonsWitnessU (x, t))
  rw [hsplit, integral_Ioi_arctan_second_diff x₀, gibbonsWitnessF_apply, gibbonsWitnessU_apply]
  have hsin : Real.sin (Real.pi * ((2 / Real.pi) * Real.arctan x₀)) =
      2 * x₀ / (1 + x₀ ^ 2) := by
    have hmul : Real.pi * ((2 / Real.pi) * Real.arctan x₀) = 2 * Real.arctan x₀ := by
      field_simp [Real.pi_ne_zero]
    have hsq : √(1 + x₀ ^ 2) * √(1 + x₀ ^ 2) = 1 + x₀ ^ 2 := Real.mul_self_sqrt (by positivity)
    rw [hmul, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc
      2 * (x₀ / √(1 + x₀ ^ 2)) * (1 / √(1 + x₀ ^ 2))
        = (2 * x₀) / (√(1 + x₀ ^ 2) * √(1 + x₀ ^ 2)) := by ring
      _ = 2 * x₀ / (1 + x₀ ^ 2) := by rw [hsq]
  rw [hsin]
  field_simp [Real.pi_ne_zero]

/-! ### 3. Section 4 Step 2 Non-Compactness Counterexamples -/

/-- De Giorgi-type time-amplified nonlinearity `f(t, u) = (1 + t^2) (u - u^3)`, continuous on
`ℝ × [-1, 1]` and tail-nonincreasing yet unbounded and not equicontinuous in `t`. -/
def unboundedTimeF (t u : ℝ) : ℝ :=
  (1 + t ^ 2) * (u - u ^ 3)

theorem unboundedTimeF_def :
    unboundedTimeF = fun t u : ℝ ↦ (1 + t ^ 2) * (u - u ^ 3) := by rfl

@[simp]
theorem unboundedTimeF_apply (t u : ℝ) :
    unboundedTimeF t u = (1 + t ^ 2) * (u - u ^ 3) := by rfl

/-- Joint continuity of `unboundedTimeF` on `ℝ × ℝ`. -/
theorem continuous_unboundedTimeF :
    Continuous (fun p : ℝ × ℝ ↦ unboundedTimeF p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2) * (p.2 - p.2 ^ 3))
  fun_prop

/-- `unboundedTimeF` satisfies `IsTailNonincreasing unboundedTimeF (1 / 4)`. -/
theorem isTailNonincreasing_unboundedTimeF :
    IsTailNonincreasing unboundedTimeF (1 / 4) := by
  rw [isTailNonincreasing_iff]
  refine ⟨by norm_num, fun t ↦ ⟨?_, ?_⟩⟩ <;> intro u hu v hv huv <;>
    simp only [unboundedTimeF_apply]
  · have hpoly : 0 ≤ (u - u ^ 3) - (v - v ^ 3) := by
      have hdiff : (u - u ^ 3) - (v - v ^ 3) = (v - u) * (u ^ 2 + u * v + v ^ 2 - 1) := by ring
      rw [hdiff]
      have hu' : u ≤ -3 / 4 := by linarith [hu.2]
      have hv' : v ≤ -3 / 4 := by linarith [hv.2]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith)
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hpoly) (by positivity)
  · have hpoly : 0 ≤ (u - u ^ 3) - (v - v ^ 3) := by
      have hdiff : (u - u ^ 3) - (v - v ^ 3) = (v - u) * (u ^ 2 + u * v + v ^ 2 - 1) := by ring
      rw [hdiff]
      have hu' : 3 / 4 ≤ u := by linarith [hu.1]
      have hv' : 3 / 4 ≤ v := by linarith [hv.1]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith)
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hpoly) (by positivity)

/-- Refutation of the `\eqref{Main10}` convergence step (`main.tex:1172-1174`) without
uniform-in-`t` equicontinuity of `f(t, ·)` on `[-1, 1]`. -/
theorem not_tendsto_f_sub_of_continuous_tailNonincreasing :
    Continuous (fun p : ℝ × ℝ ↦ unboundedTimeF p.1 p.2) ∧
      IsTailNonincreasing unboundedTimeF (1 / 4) ∧
      ∃ t a b : ℕ → ℝ,
        (∀ k, a k ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) ∧
        Tendsto (fun k ↦ a k - b k) atTop (𝓝 0) ∧
        ¬ Tendsto (fun k ↦ unboundedTimeF (t k) (a k) - unboundedTimeF (t k) (b k))
          atTop (𝓝 0) := by
  refine ⟨continuous_unboundedTimeF, isTailNonincreasing_unboundedTimeF,
    fun k ↦ (k : ℝ), fun _ ↦ (1 / 2 : ℝ), fun k ↦ (1 / 2 : ℝ) - 1 / ((k : ℝ) ^ 2 + 1),
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun k ↦ ?_, ?_, ?_⟩
  · have hinv_pos : 0 < 1 / ((k : ℝ) ^ 2 + 1) := by positivity
    have hinv_le : 1 / ((k : ℝ) ^ 2 + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg (k : ℝ)]) (by positivity)
    exact ⟨by linarith, by linarith⟩
  · have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) - ((1 / 2 : ℝ) - 1 / ((k : ℝ) ^ 2 + 1))) =
        fun k : ℕ ↦ 1 / ((k : ℝ) ^ 2 + 1) := by ext k; ring
    rw [heq]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun k : ℕ ↦ show (k : ℝ) ≤ (k : ℝ) ^ 2 + 1 by nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)])
      tendsto_natCast_atTop_atTop)
  · intro hlim
    have hlt : ∀ᶠ k : ℕ in atTop, unboundedTimeF (k : ℝ) (1 / 2) -
        unboundedTimeF (k : ℝ) ((1 / 2 : ℝ) - 1 / ((k : ℝ) ^ 2 + 1)) < 1 / 4 :=
      (Metric.tendsto_nhds.mp hlim (1 / 4) (by norm_num)).mono fun k hk ↦ by
        rw [Real.dist_eq, sub_zero] at hk
        exact (abs_lt.mp hk).2
    rcases eventually_atTop.mp hlt with ⟨N, hN⟩
    have hk := hN N le_rfl
    set r : ℝ := 1 / ((N : ℝ) ^ 2 + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg (N : ℝ)]) (by positivity)
    have hprod : (1 + (N : ℝ) ^ 2) * r = 1 := by
      dsimp only [r]
      rw [add_comm (1 : ℝ)]
      exact mul_one_div_cancel (by positivity)
    have hval : unboundedTimeF (N : ℝ) (1 / 2) -
        unboundedTimeF (N : ℝ) ((1 / 2 : ℝ) - r) = 1 / 4 + r * (3 / 2 - r) := by
      simp only [unboundedTimeF_apply]
      calc
        (1 + (N : ℝ) ^ 2) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3) -
            (1 + (N : ℝ) ^ 2) * (((1 / 2 : ℝ) - r) - ((1 / 2 : ℝ) - r) ^ 3)
          = ((1 + (N : ℝ) ^ 2) * r) * (1 / 4 + r * (3 / 2 - r)) := by ring
        _ = 1 / 4 + r * (3 / 2 - r) := by rw [hprod, one_mul]
    have hpos_rem : 0 < r * (3 / 2 - r) := mul_pos hr_pos (by linarith)
    linarith

/-- Time-accelerated arctangent witness `u(x, t) = (2 / π) arctan((1 + t^2) x_n)` on
`ℝ^n × ℝ` for `[NeZero n]`. -/
def fastTimeU {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan ((1 + p.2 ^ 2) * lastCoord p.1)

theorem fastTimeU_def {n : ℕ} [NeZero n] :
    (fastTimeU (n := n)) =
      fun p ↦ (2 / Real.pi) * Real.arctan ((1 + p.2 ^ 2) * lastCoord p.1) := by rfl

@[simp]
theorem fastTimeU_apply {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    fastTimeU p = (2 / Real.pi) * Real.arctan ((1 + p.2 ^ 2) * lastCoord p.1) := by rfl

/-- `fastTimeU` is globally `C^∞` on `ℝ^n × ℝ`. -/
theorem contDiff_fastTimeU {n : ℕ} [NeZero n] :
    ContDiff ℝ (⊤ : ℕ∞) (fastTimeU (n := n)) := by
  have heq : (fastTimeU (n := n)) =
      fun p ↦ (2 / Real.pi) • Real.arctan ((1 + p.2 ^ 2) * lastCoordCLM n p) := by
    ext p
    simp [fastTimeU_apply, lastCoordCLM_apply, smul_eq_mul]
  rw [heq]
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (1 + p.2 ^ 2) * lastCoordCLM n p) :=
    (contDiff_const.add (contDiff_snd.pow 2)).mul (lastCoordCLM n).contDiff
  exact (Real.contDiff_arctan.comp harg).const_smul (2 / Real.pi)

/-- Strict interior bound `|fastTimeU p| < 1` everywhere on `ℝ^n × ℝ`. -/
theorem abs_fastTimeU_lt_one {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |fastTimeU p| < 1 := by
  rw [fastTimeU_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have harc : |Real.arctan ((1 + p.2 ^ 2) * lastCoord p.1)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  calc
    (2 / Real.pi) * |Real.arctan ((1 + p.2 ^ 2) * lastCoord p.1)|
      < (2 / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left harc (by positivity)
    _ = 1 := by field_simp [Real.pi_ne_zero]

/-- Uniform bound `|fastTimeU p| ≤ 1` everywhere on `ℝ^n × ℝ`. -/
theorem abs_fastTimeU_le_one {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |fastTimeU p| ≤ 1 :=
  (abs_fastTimeU_lt_one p).le

/-- Uniform asymptotic convergence `fastTimeU(x', x_n, t) → ±1` as `x_n → ±∞`. -/
theorem tendstoUniformlyLastCoord_fastTimeU {n : ℕ} [NeZero n] :
    TendstoUniformlyLastCoord (fastTimeU (n := n)) := by
  refine tendstoUniformlyLastCoord_of_arctan_bounds ?_ ?_
  · intro M₁
    refine ⟨max M₁ 1, by positivity, fun x t hx ↦ ⟨(1 + t ^ 2) * lastCoord x, ?_, rfl⟩⟩
    have h1 : 1 ≤ lastCoord x := (le_max_right M₁ 1).trans hx
    have hM₁ : M₁ ≤ lastCoord x := (le_max_left M₁ 1).trans hx
    nlinarith [sq_nonneg t]
  · intro M₂
    refine ⟨max (-M₂) 1, by positivity, fun x t hx ↦ ⟨(1 + t ^ 2) * lastCoord x, ?_, rfl⟩⟩
    have hle1 : (1 : ℝ) ≤ max (-M₂) 1 := le_max_right _ _
    have hle2 : -M₂ ≤ max (-M₂) 1 := le_max_left _ _
    nlinarith [sq_nonneg t]

/-- Strict vertical sliding negativity `vertSlideDiff fastTimeU λ < 0` for all `λ > 0`. -/
theorem vertSlideDiff_fastTimeU_neg {n : ℕ} [NeZero n] {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    vertSlideDiff (fastTimeU (n := n)) lam p < 0 := by
  simp only [vertSlideDiff_apply, fastTimeU_apply, lastCoord_add, lastCoord_smul,
    lastCoord_basisLast, mul_one, sub_neg]
  have hpos : 0 < 1 + p.2 ^ 2 := by positivity
  exact mul_lt_mul_of_pos_left
    (Real.arctan_lt_arctan_iff.mpr (by nlinarith)) (by positivity)

/-- Refutation of the `\eqref{Main6}` strict slab supremum inequality (`main.tex:1109`) for
`fastTimeU`, which satisfies all standing regularity, bound, and uniform asymptotic conditions
together with `vertSlideDiff fastTimeU lam p < 0` everywhere. -/
theorem not_strict_sup_neg_of_tendstoUniformlyLastCoord {n : ℕ} [NeZero n]
    {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (fastTimeU (n := n)) ∧
      (∀ p, |fastTimeU (n := n) p| ≤ 1) ∧
      TendstoUniformlyLastCoord (fastTimeU (n := n)) ∧
      (∀ p, vertSlideDiff (fastTimeU (n := n)) lam p < 0) ∧
      sSup ((vertSlideDiff (fastTimeU (n := n)) lam) ''
        ({x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ a} ×ˢ Set.univ)) = 0 := by
  refine ⟨contDiff_fastTimeU, abs_fastTimeU_le_one, tendstoUniformlyLastCoord_fastTimeU,
    vertSlideDiff_fastTimeU_neg hlam, ?_⟩
  let S : Set ℝ := (vertSlideDiff (fastTimeU (n := n)) lam) ''
    ({x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ a} ×ˢ Set.univ)
  have hS_ne : S.Nonempty :=
    ⟨vertSlideDiff (fastTimeU (n := n)) lam (0, 0), (0, 0), ⟨by simp [ha.le], mem_univ _⟩, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨0, by rintro y ⟨p, _, rfl⟩; exact (vertSlideDiff_fastTimeU_neg hlam p).le⟩
  have hS_le : sSup S ≤ 0 := csSup_le hS_ne fun y ⟨p, _, hp⟩ ↦
    hp ▸ (vertSlideDiff_fastTimeU_neg hlam p).le
  have hmem_seq : ∀ k : ℕ,
      vertSlideDiff (fastTimeU (n := n)) lam (a • basisLast n, (k : ℝ)) ∈ S := fun k ↦
    ⟨(a • basisLast n, (k : ℝ)), ⟨by simp [abs_of_pos ha], mem_univ _⟩, rfl⟩
  have ht1 : Tendsto (fun k : ℕ ↦
      fastTimeU (a • basisLast n, (k : ℝ))) atTop (𝓝 1) := by
    have harg : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) * a) atTop atTop :=
      tendsto_atTop_mono
        (fun k : ℕ ↦ show (k : ℝ) * a ≤ (1 + (k : ℝ) ^ 2) * a by
          nlinarith [sq_nonneg ((k : ℝ) - 1 / 2), ha])
        (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
    simpa [fastTimeU_apply, Function.comp_def, lastCoord_smul, lastCoord_basisLast] using
      tendsto_two_div_pi_mul_arctan_atTop.comp harg
  have ht2 : Tendsto (fun k : ℕ ↦
      fastTimeU (a • basisLast n + lam • basisLast n, (k : ℝ))) atTop (𝓝 1) := by
    have hap : 0 < a + lam := add_pos ha hlam
    have harg : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ) ^ 2) * (a + lam)) atTop atTop :=
      tendsto_atTop_mono
        (fun k : ℕ ↦ show (k : ℝ) * (a + lam) ≤ (1 + (k : ℝ) ^ 2) * (a + lam) by
          nlinarith [sq_nonneg ((k : ℝ) - 1 / 2), hap])
        (tendsto_natCast_atTop_atTop.atTop_mul_const hap)
    simpa [fastTimeU_apply, Function.comp_def, lastCoord_add, lastCoord_smul,
      lastCoord_basisLast] using tendsto_two_div_pi_mul_arctan_atTop.comp harg
  have htdiff : Tendsto (fun k : ℕ ↦
      vertSlideDiff (fastTimeU (n := n)) lam (a • basisLast n, (k : ℝ))) atTop (𝓝 0) := by
    simpa [vertSlideDiff_apply, sub_self] using ht1.sub ht2
  have hS_ge : 0 ≤ sSup S :=
    le_of_tendsto htdiff (Filter.Eventually.of_forall fun k ↦ le_csSup hS_bdd (hmem_seq k))
  exact le_antisymm hS_le hS_ge

private theorem tendsto_fastTimeU_shift_subseq {n : ℕ} [NeZero n]
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j : ℕ ↦
      fastTimeU ((δ • basisLast n) + (0 : EuclideanSpace ℝ (Fin n)),
        (-2 : ℝ) + ((φ j : ℝ) + 5))) atTop (𝓝 1) := by
  have harg : Tendsto (fun j : ℕ ↦ (1 + ((φ j : ℝ) + 3) ^ 2) * δ) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ ↦ show (φ j : ℝ) * δ ≤ (1 + ((φ j : ℝ) + 3) ^ 2) * δ by
      nlinarith [sq_nonneg (φ j : ℝ), hδ])
      ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const hδ)
  have heq : (fun j : ℕ ↦ fastTimeU ((δ • basisLast n) + (0 : EuclideanSpace ℝ (Fin n)),
        (-2 : ℝ) + ((φ j : ℝ) + 5))) =
      fun j : ℕ ↦ (2 / Real.pi) * Real.arctan ((1 + ((φ j : ℝ) + 3) ^ 2) * δ) := by
    ext j
    simp only [fastTimeU_apply, add_zero, lastCoord_smul, lastCoord_basisLast, mul_one]
    congr 3
    ring
  rw [heq]
  exact tendsto_two_div_pi_mul_arctan_atTop.comp harg

/-- Refutation of the `\eqref{Main13}` Arzelà–Ascoli subsequence compactness step
(`main.tex:1209`) for `fastTimeU` along the sequence `x_k = 0`, `t_k = k + 5`. -/
theorem not_arzela_ascoli_subseq_of_tendstoUniformlyLastCoord {n : ℕ} [NeZero n]
    {a : ℝ} (ha : 0 < a) :
    let xk : ℕ → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    let tk : ℕ → ℝ := fun k ↦ (k : ℝ) + 5
    let Q : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 ×ˢ Set.Ioo (-4 : ℝ) (-1)
    (∀ k, (xk k, tk k) ∈ {x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ a} ×ˢ Set.univ) ∧
      (¬ ∃ (φ : ℕ → ℕ) (uinf : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        StrictMono φ ∧ ContinuousOn uinf Q ∧
          ∀ p ∈ Q, Tendsto (fun j ↦ fastTimeU (p.1 + xk (φ j), p.2 + tk (φ j)))
            atTop (𝓝 (uinf p))) ∧
      (¬ ∃ (φ : ℕ → ℕ) (uinf : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        StrictMono φ ∧
          TendstoUniformlyOn (fun j p ↦ fastTimeU (p.1 + xk (φ j), p.2 + tk (φ j)))
            uinf atTop Q) ∧
      (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        UniformCauchySeqOn (fun j p ↦ fastTimeU (p.1 + xk (φ j), p.2 + tk (φ j)))
          atTop Q) := by
  dsimp only
  let Q : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 ×ˢ Set.Ioo (-4 : ℝ) (-1)
  have hmem_slab : ∀ k : ℕ,
      ((0 : EuclideanSpace ℝ (Fin n)), (k : ℝ) + 5) ∈
        {x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ a} ×ˢ Set.univ := fun _ ↦
    ⟨by simp [ha.le], mem_univ _⟩
  have hno_cont : ¬ ∃ (φ : ℕ → ℕ) (uinf : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      StrictMono φ ∧ ContinuousOn uinf Q ∧
        ∀ p ∈ Q, Tendsto (fun j ↦ fastTimeU (p.1 + 0, p.2 + ((φ j : ℝ) + 5)))
          atTop (𝓝 (uinf p)) := by
    rintro ⟨φ, uinf, hφ, hcont, hlim⟩
    have hp₀ : ((0 : EuclideanSpace ℝ (Fin n)), (-2 : ℝ)) ∈ Q :=
      ⟨Metric.mem_ball.mpr (by simp), ⟨by norm_num, by norm_num⟩⟩
    have hu₀ : uinf (0, -2) = 0 := by
      have h0 : Tendsto (fun j : ℕ ↦
          fastTimeU ((0 : EuclideanSpace ℝ (Fin n)) + 0, (-2 : ℝ) + ((φ j : ℝ) + 5)))
          atTop (𝓝 0) := by
        simp [fastTimeU_apply]
      exact tendsto_nhds_unique (hlim (0, -2) hp₀) h0
    have hu_pos : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (δ • basisLast n, (-2 : ℝ)) ∈ Q ∧ uinf (δ • basisLast n, -2) = 1 := fun δ hδ ↦ by
      have hpδ : (δ • basisLast n, (-2 : ℝ)) ∈ Q := by
        refine ⟨Metric.mem_ball.mpr ?_, ⟨by norm_num, by norm_num⟩⟩
        rw [dist_zero_right, norm_smul, norm_basisLast, mul_one, Real.norm_eq_abs,
          abs_of_pos hδ.1]
        linarith [hδ.2]
      refine ⟨hpδ, tendsto_nhds_unique (hlim _ hpδ) (tendsto_fastTimeU_shift_subseq hφ hδ.1)⟩
    let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ :=
      fun m ↦ ((1 / ((m : ℝ) + 2)) • basisLast n, (-2 : ℝ))
    have hseq_Ioo : ∀ m : ℕ, (1 / ((m : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hseq_tend : Tendsto seq atTop (𝓝 ((0 : EuclideanSpace ℝ (Fin n)), (-2 : ℝ))) := by
      have hcoef : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hfst : Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 2)) • basisLast n)
          atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
        simpa using hcoef.smul (tendsto_const_nhds (x := basisLast n))
      rw [nhds_prod_eq]
      exact hfst.prodMk (tendsto_const_nhds (x := (-2 : ℝ)))
    have hlim0 : Tendsto (fun m : ℕ ↦ uinf (seq m)) atTop (𝓝 0) := by
      rw [← hu₀]
      exact (hcont.continuousWithinAt hp₀).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hseq_tend, Filter.Eventually.of_forall fun m ↦ (hu_pos _ (hseq_Ioo m)).1⟩)
    have hlim1 : Tendsto (fun m : ℕ ↦ uinf (seq m)) atTop (𝓝 1) := by
      have heq1 : (fun m : ℕ ↦ uinf (seq m)) = fun _ ↦ 1 :=
        funext fun m ↦ (hu_pos _ (hseq_Ioo m)).2
      rw [heq1]
      exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)
  have hno_cauchy : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      UniformCauchySeqOn (fun j p ↦ fastTimeU (p.1 + 0, p.2 + ((φ j : ℝ) + 5))) atTop Q := by
    rintro ⟨φ, hφ, hcauchy⟩
    rcases Metric.uniformCauchySeqOn_iff.mp hcauchy (1 / 4) (by norm_num) with ⟨N, hN⟩
    let δ : ℝ := 1 / (1 + ((φ N : ℝ) + 3) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 :=
      div_le_one_of_le₀ (by linarith [sq_nonneg ((φ N : ℝ) + 3)]) (by positivity)
    let p : EuclideanSpace ℝ (Fin n) × ℝ := (δ • basisLast n, -2)
    have hpQ : p ∈ Q := by
      refine ⟨Metric.mem_ball.mpr ?_, ⟨by norm_num, by norm_num⟩⟩
      rw [dist_zero_right, norm_smul, norm_basisLast, mul_one, Real.norm_eq_abs,
        abs_of_pos hδ_pos]
      linarith
    have hvalN : fastTimeU (p.1 + 0, p.2 + ((φ N : ℝ) + 5)) = 1 / 2 := by
      have hprod : (1 + (-2 + ((φ N : ℝ) + 5)) ^ 2) * δ = 1 := by
        dsimp only [δ]
        have hsq : (-2 + ((φ N : ℝ) + 5) : ℝ) ^ 2 = ((φ N : ℝ) + 3) ^ 2 := by ring
        rw [hsq]; field_simp [show 1 + ((φ N : ℝ) + 3) ^ 2 ≠ 0 by positivity]
      simp only [p, fastTimeU_apply, add_zero, lastCoord_smul, lastCoord_basisLast, mul_one,
        hprod, Real.arctan_one]
      field_simp [Real.pi_ne_zero]; norm_num
    have htail := Metric.tendsto_nhds.mp (tendsto_fastTimeU_shift_subseq (n := n) hφ hδ_pos)
      (1 / 8) (by norm_num)
    rcases eventually_atTop.mp htail with ⟨M, hM⟩
    let j : ℕ := max N M
    have hj_val : 7 / 8 < fastTimeU (p.1 + 0, p.2 + ((φ j : ℝ) + 5)) := by
      have hj := hM j (le_max_right N M)
      rw [Real.dist_eq] at hj
      linarith [(abs_lt.mp hj).1]
    have hdist := hN N le_rfl j (le_max_left N M) p hpQ
    rw [hvalN, Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hno_unif : ¬ ∃ (φ : ℕ → ℕ) (uinf : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      StrictMono φ ∧
        TendstoUniformlyOn (fun j p ↦ fastTimeU (p.1 + 0, p.2 + ((φ j : ℝ) + 5)))
          uinf atTop Q := by
    rintro ⟨φ, uinf, hφ, hunif⟩
    exact hno_cauchy ⟨φ, hφ, hunif.uniformCauchySeqOn⟩
  exact ⟨hmem_slab, hno_cont, hno_unif, hno_cauchy⟩

/-- Globally `C^∞` bounded profile with a `1`-periodic spike in `x_n` supported on `[-5, 5]`
satisfying `TendstoUniformlyLastCoord` and `sup_{|x_n| ≤ 2} w_1 < 0`, while violating
`w_λ ≤ 0` on `{|x_n| ≤ 2} × ℝ` for every `λ ∈ (0, 1)`. -/
def periodicSpikeU {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (lastCoord p.1 / 10) +
    (Real.smoothTransition (lastCoord p.1 + 5) * Real.smoothTransition (5 - lastCoord p.1)) *
      ((1 / 8) / (1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * lastCoord p.1) ^ 2))

theorem periodicSpikeU_def {n : ℕ} [NeZero n] :
    (periodicSpikeU (n := n)) = fun p ↦
      (2 / Real.pi) * Real.arctan (lastCoord p.1 / 10) +
        (Real.smoothTransition (lastCoord p.1 + 5) * Real.smoothTransition (5 - lastCoord p.1)) *
          ((1 / 8) / (1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * lastCoord p.1) ^ 2)) := by
  rfl

@[simp]
theorem periodicSpikeU_apply {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    periodicSpikeU p = (2 / Real.pi) * Real.arctan (lastCoord p.1 / 10) +
      (Real.smoothTransition (lastCoord p.1 + 5) * Real.smoothTransition (5 - lastCoord p.1)) *
        ((1 / 8) / (1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * lastCoord p.1) ^ 2)) := by
  rfl

/-- `periodicSpikeU` is globally `C^∞` on `ℝ^n × ℝ`. -/
theorem contDiff_periodicSpikeU {n : ℕ} [NeZero n] :
    ContDiff ℝ (⊤ : ℕ∞) (periodicSpikeU (n := n)) := by
  have heq : (periodicSpikeU (n := n)) = fun p ↦
      (2 / Real.pi) • Real.arctan (lastCoordCLM n p / 10) +
        (Real.smoothTransition (lastCoordCLM n p + 5) *
          Real.smoothTransition (5 - lastCoordCLM n p)) *
          ((1 / 8 : ℝ) / (1 + (1 + p.2 ^ 2) ^ 2 *
            Real.sin (Real.pi * lastCoordCLM n p) ^ 2)) := by
    ext p
    simp [periodicSpikeU_apply, lastCoordCLM_apply, smul_eq_mul]
  rw [heq]
  have hlast : ContDiff ℝ (⊤ : ℕ∞) (lastCoordCLM n) := (lastCoordCLM n).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (2 / Real.pi) • Real.arctan (lastCoordCLM n p / 10)) :=
    (Real.contDiff_arctan.comp (hlast.div_const 10)).const_smul (2 / Real.pi)
  have hζ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.smoothTransition (lastCoordCLM n p + 5) *
          Real.smoothTransition (5 - lastCoordCLM n p)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (hlast.add contDiff_const)).mul
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub hlast))
  have hden : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * lastCoordCLM n p) ^ 2) :=
    contDiff_const.add
      (((contDiff_const.add (contDiff_snd.pow 2)).pow 2).mul
        ((Real.contDiff_sin.comp (contDiff_const.mul hlast)).pow 2))
  exact h1.add (hζ.mul (contDiff_const.div hden fun p ↦ ne_of_gt (by positivity)))

/-- Uniform bound `|periodicSpikeU p| ≤ 1` everywhere on `ℝ^n × ℝ`. -/
theorem abs_periodicSpikeU_le_one {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    |periodicSpikeU p| ≤ 1 := by
  rw [periodicSpikeU_apply]
  set y : ℝ := lastCoord p.1
  by_cases hy : 5 ≤ |y|
  · have hζ : Real.smoothTransition (y + 5) * Real.smoothTransition (5 - y) = 0 := by
      rcases le_abs.mp hy with h5 | h5
      · rw [Real.smoothTransition.zero_of_nonpos (x := 5 - y) (by linarith), mul_zero]
      · rw [Real.smoothTransition.zero_of_nonpos (x := y + 5) (by linarith), zero_mul]
    rw [hζ, zero_mul, add_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have harc : |Real.arctan (y / 10)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    calc
      (2 / Real.pi) * |Real.arctan (y / 10)| ≤ (2 / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  · have hy5 : |y| < 5 := lt_of_not_ge hy
    have hy_bd : |y / 10| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith
    have harc : |Real.arctan (y / 10)| ≤ Real.pi / 4 := by
      rw [abs_le] at hy_bd ⊢
      exact ⟨by linarith [Real.arctan_mono hy_bd.1, Real.arctan_neg 1, Real.arctan_one],
        by linarith [Real.arctan_mono hy_bd.2, Real.arctan_one]⟩
    have hfirst : |(2 / Real.pi) * Real.arctan (y / 10)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
      calc
        (2 / Real.pi) * |Real.arctan (y / 10)| ≤ (2 / Real.pi) * (Real.pi / 4) :=
          mul_le_mul_of_nonneg_left harc (by positivity)
        _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; norm_num
    have hζ_nn : 0 ≤ Real.smoothTransition (y + 5) * Real.smoothTransition (5 - y) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hζ_le : Real.smoothTransition (y + 5) * Real.smoothTransition (5 - y) ≤ 1 := by
      nlinarith [Real.smoothTransition.nonneg (y + 5), Real.smoothTransition.le_one (y + 5),
        Real.smoothTransition.nonneg (5 - y), Real.smoothTransition.le_one (5 - y)]
    have hden_ge : 1 ≤ 1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * y) ^ 2 := by
      have hsq : 0 ≤ (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * y) ^ 2 := by positivity
      linarith
    have hsp_nn : 0 ≤ (1 / 8 : ℝ) / (1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * y) ^ 2) := by
      positivity
    have hsp_le : (1 / 8 : ℝ) / (1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * y) ^ 2) ≤ 1 / 8 :=
      div_le_self (by norm_num) hden_ge
    have hprod_bd : |Real.smoothTransition (y + 5) * Real.smoothTransition (5 - y) *
        ((1 / 8) / (1 + (1 + p.2 ^ 2) ^ 2 * Real.sin (Real.pi * y) ^ 2))| ≤ 1 / 8 := by
      rw [abs_of_nonneg (mul_nonneg hζ_nn hsp_nn)]
      exact (mul_le_mul hζ_le hsp_le hsp_nn zero_le_one).trans (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)

/-- Uniform asymptotic convergence `periodicSpikeU(x', x_n, t) → ±1` as `x_n → ±∞`. -/
theorem tendstoUniformlyLastCoord_periodicSpikeU {n : ℕ} [NeZero n] :
    TendstoUniformlyLastCoord (periodicSpikeU (n := n)) := by
  refine tendstoUniformlyLastCoord_of_arctan_bounds ?_ ?_
  · intro M₁
    refine ⟨max (10 * M₁) 5, by positivity, fun x _ hx ↦ ⟨lastCoord x / 10, ?_, ?_⟩⟩
    · have hle : 10 * M₁ ≤ lastCoord x := (le_max_left _ 5).trans hx
      linarith
    · have h5 : 5 ≤ lastCoord x := (le_max_right _ 5).trans hx
      have hζ : Real.smoothTransition (5 - lastCoord x) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [periodicSpikeU_apply, hζ]
  · intro M₂
    refine ⟨max (-10 * M₂) 5, by positivity, fun x _ hx ↦ ⟨lastCoord x / 10, ?_, ?_⟩⟩
    · have hle : -10 * M₂ ≤ max (-10 * M₂) 5 := le_max_left _ 5
      linarith
    · have h5 : 5 ≤ max (-10 * M₂) 5 := le_max_right _ 5
      have hζ : Real.smoothTransition (lastCoord x + 5) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [periodicSpikeU_apply, hζ]

private theorem arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.arctan u ≤ u := by
  have hmvt := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt) (C := 1)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity))
    (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
  rw [Real.arctan_zero, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, one_mul,
    abs_of_nonneg hu] at hmvt
  exact (le_abs_self _).trans hmvt

private theorem smoothTransition_slab_eq_one {y : ℝ} (hy : -4 ≤ y ∧ y ≤ 4) :
    Real.smoothTransition (y + 5) * Real.smoothTransition (5 - y) = 1 := by
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Refutation of the `\eqref{Main16}` parameter-continuity step (`main.tex:1274`) on the
unbounded slab `{x | |x_n| ≤ 2} × ℝ` without uniform-in-`t` compactness. -/
theorem not_uniform_lam_continuity_on_slab_times_univ {n : ℕ} [NeZero n] :
    ContDiff ℝ (⊤ : ℕ∞) (periodicSpikeU (n := n)) ∧
      (∀ p, |periodicSpikeU (n := n) p| ≤ 1) ∧
      TendstoUniformlyLastCoord (periodicSpikeU (n := n)) ∧
      sSup ((vertSlideDiff (periodicSpikeU (n := n)) 1) ''
        ({x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ 2} ×ˢ Set.univ)) < 0 ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ p ∈ {x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ 2} ×ˢ Set.univ,
          0 < vertSlideDiff (periodicSpikeU (n := n)) lam p := by
  refine ⟨contDiff_periodicSpikeU, abs_periodicSpikeU_le_one,
    tendstoUniformlyLastCoord_periodicSpikeU, ?_, ?_⟩
  · let S : Set ℝ := (vertSlideDiff (periodicSpikeU (n := n)) 1) ''
      ({x : EuclideanSpace ℝ (Fin n) | |lastCoord x| ≤ 2} ×ˢ Set.univ)
    have hS_ne : S.Nonempty :=
      ⟨vertSlideDiff (periodicSpikeU (n := n)) 1 (0, 0), (0, 0), ⟨by simp, mem_univ _⟩, rfl⟩
    have hS_ub : ∀ v ∈ S, v ≤ -(1 / (10 * Real.pi)) := by
      rintro v ⟨⟨x, t⟩, ⟨hx, _⟩, rfl⟩
      set y : ℝ := lastCoord x
      have hy : -2 ≤ y ∧ y ≤ 2 := abs_le.mp hx
      have hζ1 := smoothTransition_slab_eq_one ⟨by linarith, by linarith⟩
      have hζ2 := smoothTransition_slab_eq_one (y := y + 1) ⟨by linarith, by linarith⟩
      have hsin_sq : Real.sin (Real.pi * (y + 1)) ^ 2 = Real.sin (Real.pi * y) ^ 2 := by
        rw [mul_add, mul_one, Real.sin_add_pi, neg_sq]
      have hdiff_eq : vertSlideDiff (periodicSpikeU (n := n)) 1 (x, t) =
          (2 / Real.pi) * (Real.arctan (y / 10) - Real.arctan ((y + 1) / 10)) := by
        simp only [vertSlideDiff_apply, periodicSpikeU_apply, lastCoord_add, lastCoord_smul,
          lastCoord_basisLast, mul_one]
        change (2 / Real.pi) * Real.arctan (y / 10) +
            (Real.smoothTransition (y + 5) * Real.smoothTransition (5 - y)) *
              ((1 / 8) / (1 + (1 + t ^ 2) ^ 2 * Real.sin (Real.pi * y) ^ 2)) -
            ((2 / Real.pi) * Real.arctan ((y + 1) / 10) +
              (Real.smoothTransition ((y + 1) + 5) * Real.smoothTransition (5 - (y + 1))) *
                ((1 / 8) / (1 + (1 + t ^ 2) ^ 2 * Real.sin (Real.pi * (y + 1)) ^ 2))) =
          (2 / Real.pi) * (Real.arctan (y / 10) - Real.arctan ((y + 1) / 10))
        rw [hζ1, hζ2, hsin_sq]
        ring
      have hmvt := exists_hasDerivAt_eq_slope Real.arctan (fun z ↦ 1 / (1 + z ^ 2))
        (show y / 10 < (y + 1) / 10 by linarith) Real.continuous_arctan.continuousOn
        (fun z _ ↦ Real.hasDerivAt_arctan z)
      rcases hmvt with ⟨c, hc, hslope⟩
      have hcz : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1, hy.1], by linarith [hc.2, hy.2]⟩
      have hc2 : 1 + c ^ 2 ≤ 2 := by nlinarith [abs_le.mp hcz]
      have hinv_ge : (1 / 2 : ℝ) ≤ 1 / (1 + c ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hc2
      have harc_ge : (1 / 20 : ℝ) ≤ Real.arctan ((y + 1) / 10) - Real.arctan (y / 10) := by
        have hstep : (1 / 2 : ℝ) ≤
            (Real.arctan ((y + 1) / 10) - Real.arctan (y / 10)) / ((y + 1) / 10 - y / 10) :=
          hslope ▸ hinv_ge
        have hgap : (y + 1) / 10 - y / 10 = 1 / 10 := by ring
        rw [hgap] at hstep
        linarith
      rw [hdiff_eq]
      have hmul := mul_le_mul_of_nonneg_left harc_ge (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
      have hconst : (2 / Real.pi) * (1 / 20 : ℝ) = 1 / (10 * Real.pi) := by
        field_simp [Real.pi_ne_zero]
        ring
      linarith
    exact (csSup_le hS_ne hS_ub).trans_lt (neg_lt_zero.mpr (by positivity))
  · intro lam hlam
    have hsin_pos : 0 < Real.sin (Real.pi * lam) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hlam.1)
        (by nlinarith [Real.pi_pos, hlam.2])
    let t : ℝ := 2 / Real.sin (Real.pi * lam)
    refine ⟨(0, t), ⟨by simp, mem_univ _⟩, ?_⟩
    have hζ0 := smoothTransition_slab_eq_one (y := 0) ⟨by norm_num, by norm_num⟩
    have hζlam := smoothTransition_slab_eq_one (y := lam)
      ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    have hden_ge : 5 ≤ 1 + (1 + t ^ 2) ^ 2 * Real.sin (Real.pi * lam) ^ 2 := by
      have hsq_ge : t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
      have hprod_eq : t ^ 2 * Real.sin (Real.pi * lam) ^ 2 = 4 := by
        dsimp only [t]
        field_simp [hsin_pos.ne']
        ring
      have hmul_ge : t ^ 2 * Real.sin (Real.pi * lam) ^ 2 ≤
          (1 + t ^ 2) ^ 2 * Real.sin (Real.pi * lam) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
      linarith
    have hsp_le :
        (1 / 8 : ℝ) / (1 + (1 + t ^ 2) ^ 2 * Real.sin (Real.pi * lam) ^ 2) ≤ 1 / 40 := by
      calc
        (1 / 8 : ℝ) / (1 + (1 + t ^ 2) ^ 2 * Real.sin (Real.pi * lam) ^ 2)
          ≤ (1 / 8 : ℝ) / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        _ = 1 / 40 := by norm_num
    have harc_le : Real.arctan (lam / 10) ≤ 1 / 10 :=
      (arctan_le_self_of_nonneg (div_nonneg hlam.1.le (by norm_num))).trans
        (by linarith [hlam.2])
    have harc_term : (2 / Real.pi) * Real.arctan (lam / 10) ≤ 1 / 15 := by
      have hpi3 : (2 / Real.pi) ≤ 2 / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
      have harc_nn : 0 ≤ Real.arctan (lam / 10) := by
        rw [← Real.arctan_zero]
        exact Real.arctan_mono (div_nonneg hlam.1.le (by norm_num))
      calc
        (2 / Real.pi) * Real.arctan (lam / 10) ≤ (2 / 3) * (1 / 10) :=
          mul_le_mul hpi3 harc_le harc_nn (by norm_num)
        _ = 1 / 15 := by norm_num
    have hval0 : periodicSpikeU (n := n) (0, t) = 1 / 8 := by
      rw [periodicSpikeU_apply, lastCoord_zero, hζ0, one_mul]
      simp
    have hval1 :
        periodicSpikeU (n := n) ((0 : EuclideanSpace ℝ (Fin n)) + lam • basisLast n, t) =
          (2 / Real.pi) * Real.arctan (lam / 10) +
            (1 / 8) / (1 + (1 + t ^ 2) ^ 2 * Real.sin (Real.pi * lam) ^ 2) := by
      rw [periodicSpikeU_apply, lastCoord_add, lastCoord_zero, zero_add, lastCoord_smul,
        lastCoord_basisLast, mul_one, hζlam, one_mul]
    rw [vertSlideDiff_apply, hval0, hval1]
    linarith

end

end Papers.arxiv_2304_07888


