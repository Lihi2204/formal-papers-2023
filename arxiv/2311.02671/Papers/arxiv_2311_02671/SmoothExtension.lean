module

/- Source paper attribution (adapted work):
   Adapted from: John M. Ball and Christopher L. Horner, "Extension of convex functions
   from a hyperplane to a half-space", arXiv:2311.02671v1,
   https://arxiv.org/abs/2311.02671v1 (Calc. Var. PDE 2024,
   https://doi.org/10.1007/s00526-024-02719-3). Copyright (c) 2023-2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2311_02671.FiniteExtension

import PaperLib.Analysis.Convex.FiniteDimConvergence
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Smooth Convex Extensions from a Hyperplane to a Half-Space

This file formalizes the main half-space extension theorem and smooth convex approximation
corollary of Ball and Horner (`arXiv:2311.02671v1`), upgrading the finite quadratic infimal
convolution extension `infConvQuadExtension Φ (x, y) + x^2` from `FiniteExtension.lean` to a
globally convex, lower semicontinuous extension `φ : [0, ∞) × ℝ^n → (-∞, ∞]` that is finite and
`C^∞` on the open half-space `(0, ∞) × ℝ^n`.

Functions on `[0, ∞) × ℝ^n` are represented globally as `φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal`
taking the value `⊤` on `{p | p.1 < 0}`. For `x > 0`, `φ(x, y)` is defined via the `x`-dependent
mollification
`φ(x, y) = ∫ q, ρ(q) * ((Φ □ θ)(x * (1 - q.1), y - x • q.2) + (x * (1 - q.1))^2).toReal`,
where `ρ` is a smooth nonnegative compactly supported radial bump density supported in
`Metric.closedBall (1 / 2, 0) (1 / 4) ⊆ (0, 1) × ℝ^n`.

## Main declarations

* `Papers.arxiv_2311_02671.mollifierBump`, `Papers.arxiv_2311_02671.mollifierDensity`,
  `Papers.arxiv_2311_02671.preSmoothExtension`: the smooth compactly supported radial mollifier
  centered at `(1 / 2, 0)` and the quadratic-penalized infimal convolution
  `(Φ □ θ)(x, y) + x^2` used prior to mollification.
* `Papers.arxiv_2311_02671.smoothHalfSpaceExtension`: explicit `x`-dependent radial mollification
  of `(x, y) ↦ (Φ □ θ)(x, y) + x^2` on `(0, ∞) × ℝ^n`, extended by `Φ` at `x = 0` and `⊤` for
  `x < 0`.
* `Papers.arxiv_2311_02671.exists_smooth_convex_halfSpace_extension`: existence of a lower
  semicontinuous convex extension `φ` of a proper lower semicontinuous convex function
  `Φ : ℝ^n → (-∞, ∞]` to `[0, ∞) × ℝ^n` satisfying `φ(0, y) = Φ(y)`, `lim_{x → 0+} φ(x, y) = Φ(y)`,
  and `C^∞` smoothness on `(0, ∞) × ℝ^n`, preserving nonnegativity, continuity on `[0, ∞) × ℝ^n`,
  and strict convexity on `(0, ∞) × ℝ^n`.
* `Papers.arxiv_2311_02671.exists_smooth_convex_seq_tendsto`: approximation of any proper lower
  semicontinuous convex function `Φ : ℝ^n → (-∞, ∞]` by a sequence `Φ_seq j : ℝ^n → ℝ` of globally
  `C^∞` finite convex functions converging pointwise to `Φ`.

## Source correspondence

Read against `main.tex`:

* Theorem 1 and equations (18)–(24): `Papers.arxiv_2311_02671.smoothHalfSpaceExtension`,
  `Papers.arxiv_2311_02671.exists_smooth_convex_halfSpace_extension`.
* Corollary 1: `Papers.arxiv_2311_02671.exists_smooth_convex_seq_tendsto`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Convolution InnerProductSpace Topology

namespace Papers.arxiv_2311_02671

/-! ### Mollifier and pre-mollified extension definitions -/

/-- Smooth radial bump function on `ℝ × ℝ^n` centered at `(1 / 2, 0)` with inner radius `1 / 8`
and outer radius `1 / 4`, supported inside `(1 / 4, 3 / 4) × ℝ^n ⊆ (0, 1) × ℝ^n`. -/
noncomputable def mollifierBump (n : ℕ) :
    ContDiffBump ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized `C^∞` compactly supported probability density on `ℝ × ℝ^n` induced by
`mollifierBump n`. -/
noncomputable def mollifierDensity (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (mollifierBump n).normed volume q

/-- Quadratic-penalized infimal convolution `(x, y) ↦ (Φ □ θ)(x, y) + x^2` used prior to
`x`-dependent mollification. -/
noncomputable def preSmoothExtension {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : EReal :=
  infConvQuadExtension Φ p + ((p.1 ^ 2 : ℝ) : EReal)

/-! ### Private mollifier and pre-mollified extension helpers -/

private lemma mollifierDensity_nonneg (n : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ mollifierDensity n q :=
  (mollifierBump n).nonneg_normed q

private lemma mollifierDensity_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (mollifierDensity n) :=
  (mollifierBump n).contDiff_normed

private lemma mollifierDensity_continuous (n : ℕ) :
    Continuous (mollifierDensity n) :=
  (mollifierBump n).continuous_normed

private lemma mollifierDensity_integral (n : ℕ) :
    ∫ q, mollifierDensity n q = 1 :=
  (mollifierBump n).integral_normed

private lemma mollifierDensity_hasCompactSupport (n : ℕ) :
    HasCompactSupport (mollifierDensity n) :=
  (mollifierBump n).hasCompactSupport_normed

private lemma mollifierDensity_integrable (n : ℕ) :
    Integrable (mollifierDensity n) :=
  (mollifierBump n).integrable_normed

private lemma mollifierDensity_pos_center (n : ℕ) :
    0 < mollifierDensity n ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
  dsimp only [mollifierDensity, ContDiffBump.normed]
  exact div_pos ((mollifierBump n).pos_of_mem_ball
    (Metric.mem_ball_self (mollifierBump n).rOut_pos)) (mollifierBump n).integral_pos

private lemma mollifierDensity_eq_zero_of_not_mem_ball {n : ℕ}
    {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∉ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4)) :
    mollifierDensity n q = 0 := by
  dsimp only [mollifierDensity]
  rw [← Function.notMem_support, (mollifierBump n).support_normed_eq]
  exact hq

private lemma mem_ball_mollifier_bounds {n : ℕ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4)) :
    1 / 4 < q.1 ∧ q.1 < 3 / 4 ∧ ‖q.2‖ < 1 / 4 ∧ ‖q‖ < 3 / 4 := by
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right, max_lt_iff] at hq
  rcases hq with ⟨hq1, hq2⟩
  rw [abs_lt] at hq1
  refine ⟨by linarith, by linarith, hq2, ?_⟩
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, hq2.trans (by norm_num)⟩

private lemma combo_scale_shift {n : ℕ} {a b x₁ x₂ : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    ((a * x₁ + b * x₂) * (1 - q.1), (a • y₁ + b • y₂) - (a * x₁ + b * x₂) • q.2) =
      a • (x₁ * (1 - q.1), y₁ - x₁ • q.2) + b • (x₂ * (1 - q.1), y₂ - x₂ • q.2) := by
  refine Prod.ext ?_ ?_
  · change (a * x₁ + b * x₂) * (1 - q.1) = a * (x₁ * (1 - q.1)) + b * (x₂ * (1 - q.1))
    ring
  · change (a • y₁ + b • y₂) - (a * x₁ + b * x₂) • q.2 =
      a • (y₁ - x₁ • q.2) + b • (y₂ - x₂ • q.2)
    module

private lemma preSmoothExtension_of_neg {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_bot : ∀ z, Φ z ≠ ⊥) {x : ℝ} (hx : x < 0) (y : EuclideanSpace ℝ (Fin n)) :
    preSmoothExtension Φ (x, y) = ⊤ := by
  dsimp only [preSmoothExtension]
  rw [infConvQuadExtension_of_neg hΦ_bot hx, EReal.top_add_coe]

private lemma preSmoothExtension_zero {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_bot : ∀ z, Φ z ≠ ⊥) (y : EuclideanSpace ℝ (Fin n)) :
    preSmoothExtension Φ (0, y) = Φ y := by
  simp [preSmoothExtension, infConvQuadExtension_zero hΦ_bot]

private lemma preSmoothExtension_ne_bot {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    preSmoothExtension Φ p ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr
    ⟨infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot p, EReal.coe_ne_bot _⟩

private lemma preSmoothExtension_ne_top_of_pos {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    preSmoothExtension Φ (x, y) ≠ ⊤ :=
  EReal.add_ne_top (infConvQuadExtension_ne_top_of_pos hΦ_dom hx y) (EReal.coe_ne_top _)

private lemma preSmoothExtension_toReal_continuousOn {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ContinuousOn (fun p ↦ (preSmoothExtension Φ p).toReal)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isOpen_Ioi.prod isOpen_univ
  have hcont_inf : ContinuousOn (fun p ↦ (infConvQuadExtension Φ p).toReal)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h := (convexOn_toReal_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
      |>.continuousOn_interior
    rwa [hopen.interior_eq] at h
  refine (hcont_inf.add ((continuous_fst.pow 2).continuousOn)).congr fun p hp ↦ ?_
  dsimp only [preSmoothExtension]
  rw [EReal.toReal_add (infConvQuadExtension_ne_top_of_pos hΦ_dom hp.1 p.2)
    (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot p)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  rfl

private lemma exists_affine_le_preSmoothExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) :
    ∃ (α c : ℝ) (b : EuclideanSpace ℝ (Fin n)),
      ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
        ((α + c * p.1 + ⟪b, p.2⟫_ℝ : ℝ) : EReal) ≤ preSmoothExtension Φ p := by
  obtain ⟨α, c, b, hle⟩ := exists_affine_le_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot
  refine ⟨α, c, b, fun p ↦ ?_⟩
  dsimp only [preSmoothExtension]
  have hsq : (0 : EReal) ≤ ((p.1 ^ 2 : ℝ) : EReal) := EReal.coe_nonneg.mpr (sq_nonneg p.1)
  simpa only [add_zero] using add_le_add (hle p) hsq

private lemma integrable_mollifier_mul_preSmoothExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      mollifierDensity n q *
        (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {q | q.1 < 7 / 8}
  have hU_open : IsOpen U := isOpen_lt continuous_fst continuous_const
  have hcont_on_U : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        mollifierDensity n q *
          (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal) U := by
    refine (mollifierDensity_continuous n).continuousOn.mul ?_
    refine (preSmoothExtension_toReal_continuousOn hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).comp
      (by fun_prop) fun q hq ↦ ?_
    exact ⟨mul_pos hx (by linarith [show q.1 < 7 / 8 from hq]), mem_univ _⟩
  have hsub : tsupport (mollifierDensity n) ⊆ U := by
    rw [show mollifierDensity n = (mollifierBump n).normed volume from rfl,
      (mollifierBump n).tsupport_normed_eq]
    intro q hq
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff] at hq
    dsimp only [mollifierBump] at hq
    change q.1 < 7 / 8
    linarith [(abs_le.mp hq.1).2]
  have hcont : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      mollifierDensity n q *
        (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q ∈ tsupport (mollifierDensity n)
    · exact hcont_on_U.continuousAt (hU_open.mem_nhds (hsub hq))
    · have hzero : ∀ᶠ q' in 𝓝 q,
          mollifierDensity n q' *
            (preSmoothExtension Φ (x * (1 - q'.1), y - x • q'.2)).toReal = 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hq] with q' hq'
        have hρ0 : mollifierDensity n q' = 0 :=
          mem_of_mem_nhds (notMem_tsupport_iff_eventuallyEq.mp hq')
        simp [hρ0]
      exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm hzero)
  have hsupp : HasCompactSupport fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      mollifierDensity n q *
        (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal :=
    (mollifierDensity_hasCompactSupport n).mul_right
  exact hcont.integrable_of_hasCompactSupport hsupp

/-! ### Definition of `smoothHalfSpaceExtension` and basic properties -/

/-- Smooth mollified extension of a proper lower semicontinuous convex function
`Φ : ℝ^n → (-∞, ∞]` from `{0} × ℝ^n` to `[0, ∞) × ℝ^n` (extended by `⊤` on `x < 0`), defined for
`x > 0` by `x`-dependent radial mollification of `(x, y) ↦ (Φ □ θ)(x, y) + x^2`. -/
noncomputable def smoothHalfSpaceExtension {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : EReal :=
  if p.1 < 0 then ⊤
  else if p.1 = 0 then Φ p.2
  else ((∫ q : ℝ × EuclideanSpace ℝ (Fin n),
      mollifierDensity n q *
        (preSmoothExtension Φ (p.1 * (1 - q.1), p.2 - p.1 • q.2)).toReal : ℝ) : EReal)

@[simp, grind =]
theorem smoothHalfSpaceExtension_of_neg {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    {x : ℝ} (hx : x < 0) (y : EuclideanSpace ℝ (Fin n)) :
    smoothHalfSpaceExtension Φ (x, y) = ⊤ := by
  simp [smoothHalfSpaceExtension, hx]

@[simp, grind =]
theorem smoothHalfSpaceExtension_zero {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (y : EuclideanSpace ℝ (Fin n)) :
    smoothHalfSpaceExtension Φ (0, y) = Φ y := by
  simp [smoothHalfSpaceExtension]

private lemma smoothHalfSpaceExtension_of_pos {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    smoothHalfSpaceExtension Φ (x, y) =
      ((∫ q : ℝ × EuclideanSpace ℝ (Fin n),
        mollifierDensity n q *
          (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal : ℝ) : EReal) := by
  simp [smoothHalfSpaceExtension, not_lt.mpr hx.le, hx.ne']

private lemma smoothHalfSpaceExtension_ne_bot {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_bot : ∀ y, Φ y ≠ ⊥) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    smoothHalfSpaceExtension Φ p ≠ ⊥ := by
  dsimp only [smoothHalfSpaceExtension]
  split_ifs
  · exact top_ne_bot
  · exact hΦ_bot p.2
  · exact EReal.coe_ne_bot _

private lemma smoothHalfSpaceExtension_ne_top_of_pos {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EReal) {x : ℝ} (hx : 0 < x)
    (y : EuclideanSpace ℝ (Fin n)) :
    smoothHalfSpaceExtension Φ (x, y) ≠ ⊤ := by
  rw [smoothHalfSpaceExtension_of_pos Φ hx y]
  exact EReal.coe_ne_top _

private lemma smoothHalfSpaceExtension_nonneg {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_nonneg : ∀ y, 0 ≤ Φ y) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ smoothHalfSpaceExtension Φ p := by
  dsimp only [smoothHalfSpaceExtension]
  split_ifs
  · exact le_top
  · exact hΦ_nonneg p.2
  · refine EReal.coe_nonneg.mpr (integral_nonneg fun q ↦ ?_)
    have hpre_nn : 0 ≤ preSmoothExtension Φ (p.1 * (1 - q.1), p.2 - p.1 • q.2) :=
      add_nonneg (infConvQuadExtension_nonneg hΦ_nonneg _)
        (EReal.coe_nonneg.mpr (sq_nonneg _))
    exact mul_nonneg (mollifierDensity_nonneg n q) (EReal.toReal_nonneg hpre_nn)

/-! ### Epigraph convexity and strict convexity -/

private lemma convex_epigraph_smoothHalfSpaceExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ |
      smoothHalfSpaceExtension Φ p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hp₁
  rcases p₁ with ⟨⟨x₁, y₁⟩, r₁⟩
  rcases p₂ with ⟨⟨x₂, y₂⟩, r₂⟩
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hx₁_nonneg : 0 ≤ x₁ := not_lt.mp fun h ↦ by
    rw [smoothHalfSpaceExtension_of_neg Φ h] at hp₁; exact (EReal.coe_lt_top r₁).not_ge hp₁
  have hx₂_nonneg : 0 ≤ x₂ := not_lt.mp fun h ↦ by
    rw [smoothHalfSpaceExtension_of_neg Φ h] at hp₂; exact (EReal.coe_lt_top r₂).not_ge hp₂
  change smoothHalfSpaceExtension Φ (a * x₁ + b * x₂, a • y₁ + b • y₂) ≤
    ((a * r₁ + b * r₂ : ℝ) : EReal)
  by_cases hzero : x₁ = 0 ∧ x₂ = 0
  · rcases hzero with ⟨hx₁_0, hx₂_0⟩
    subst hx₁_0; subst hx₂_0
    simp only [mul_zero, add_zero, smoothHalfSpaceExtension_zero] at hp₁ hp₂ ⊢
    have hcomb := hΦ_conv (x := (y₁, r₁)) hp₁ (y := (y₂, r₂)) hp₂ ha hb hab
    simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hcomb
  · have hx_pos : 0 < a * x₁ + b * x₂ := by
      by_cases hx₁_0 : x₁ = 0
      · have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂_nonneg fun h ↦ hzero ⟨hx₁_0, h.symm⟩
        nlinarith
      · have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_nonneg (Ne.symm hx₁_0)
        nlinarith
    rw [smoothHalfSpaceExtension_of_pos Φ hx_pos, EReal.coe_le_coe_iff]
    have hpre_epigraph := convex_epigraph_infConvQuadExtension_add_sq hΦ_conv hΦ_bot
    have hslice : ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        0 ≤ x → smoothHalfSpaceExtension Φ (x, y) ≤ (r : EReal) →
          (Integrable fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
            mollifierDensity n q *
              (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal) ∧
          (∀ q ∈ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4),
            preSmoothExtension Φ (x * (1 - q.1), y - x • q.2) ≠ ⊤) ∧
          (∫ q : ℝ × EuclideanSpace ℝ (Fin n),
            mollifierDensity n q *
              (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal) ≤ r := by
      intro x y r hx0 hle
      rcases eq_or_lt_of_le hx0 with rfl | hxpos
      · rw [smoothHalfSpaceExtension_zero] at hle
        have hΦ_top : Φ y ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top r)).ne
        have hΦ_le : (Φ y).toReal ≤ r := by
          rwa [← EReal.coe_toReal hΦ_top (hΦ_bot y), EReal.coe_le_coe_iff] at hle
        refine ⟨?_, ?_, ?_⟩
        · simpa [preSmoothExtension_zero hΦ_bot] using
            (mollifierDensity_integrable n).mul_const ((Φ y).toReal)
        · intro q _
          simpa [preSmoothExtension_zero hΦ_bot] using hΦ_top
        · simp only [zero_mul, zero_smul, sub_zero, preSmoothExtension_zero hΦ_bot]
          rw [integral_mul_const, mollifierDensity_integral, one_mul]
          exact hΦ_le
      · rw [smoothHalfSpaceExtension_of_pos Φ hxpos, EReal.coe_le_coe_iff] at hle
        refine ⟨integrable_mollifier_mul_preSmoothExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hxpos y,
          fun q hq ↦ ?_, hle⟩
        have hq1 : 0 < 1 - q.1 := by linarith [(mem_ball_mollifier_bounds hq).2.1]
        exact preSmoothExtension_ne_top_of_pos hΦ_dom (mul_pos hxpos hq1) _
    obtain ⟨hint₁, hfin₁, hle₁⟩ := hslice x₁ y₁ r₁ hx₁_nonneg hp₁
    obtain ⟨hint₂, hfin₂, hle₂⟩ := hslice x₂ y₂ r₂ hx₂_nonneg hp₂
    have hint_comb := integrable_mollifier_mul_preSmoothExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
      hx_pos (a • y₁ + b • y₂)
    have hpt_le : ∀ q : ℝ × EuclideanSpace ℝ (Fin n),
        mollifierDensity n q *
          (preSmoothExtension Φ ((a * x₁ + b * x₂) * (1 - q.1),
            (a • y₁ + b • y₂) - (a * x₁ + b * x₂) • q.2)).toReal ≤
        a * (mollifierDensity n q *
          (preSmoothExtension Φ (x₁ * (1 - q.1), y₁ - x₁ • q.2)).toReal) +
        b * (mollifierDensity n q *
          (preSmoothExtension Φ (x₂ * (1 - q.1), y₂ - x₂ • q.2)).toReal) := by
      intro q
      by_cases hq : q ∈ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4)
      · have hq1 : 0 < 1 - q.1 := by linarith [(mem_ball_mollifier_bounds hq).2.1]
        set p₁' : ℝ × EuclideanSpace ℝ (Fin n) := (x₁ * (1 - q.1), y₁ - x₁ • q.2)
        set p₂' : ℝ × EuclideanSpace ℝ (Fin n) := (x₂ * (1 - q.1), y₂ - x₂ • q.2)
        have hcomb := hpre_epigraph
          (x := (p₁', (preSmoothExtension Φ p₁').toReal))
          (EReal.le_coe_toReal (hfin₁ q hq))
          (y := (p₂', (preSmoothExtension Φ p₂').toReal))
          (EReal.le_coe_toReal (hfin₂ q hq)) ha hb hab
        simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
        change preSmoothExtension Φ (a • p₁' + b • p₂') ≤
          ((a * (preSmoothExtension Φ p₁').toReal +
            b * (preSmoothExtension Φ p₂').toReal : ℝ) : EReal) at hcomb
        rw [← combo_scale_shift q] at hcomb
        have hfin_comb : preSmoothExtension Φ
            ((a * x₁ + b * x₂) * (1 - q.1),
              (a • y₁ + b • y₂) - (a * x₁ + b * x₂) • q.2) ≠ ⊤ :=
          preSmoothExtension_ne_top_of_pos hΦ_dom (mul_pos hx_pos hq1) _
        rw [← EReal.coe_toReal hfin_comb (preSmoothExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot _),
          EReal.coe_le_coe_iff] at hcomb
        have hρ := mollifierDensity_nonneg n q
        nlinarith
      · simp [mollifierDensity_eq_zero_of_not_mem_ball hq]
    calc ∫ q : ℝ × EuclideanSpace ℝ (Fin n),
          mollifierDensity n q *
            (preSmoothExtension Φ ((a * x₁ + b * x₂) * (1 - q.1),
              (a • y₁ + b • y₂) - (a * x₁ + b * x₂) • q.2)).toReal
        ≤ ∫ q : ℝ × EuclideanSpace ℝ (Fin n),
          (a * (mollifierDensity n q *
            (preSmoothExtension Φ (x₁ * (1 - q.1), y₁ - x₁ • q.2)).toReal) +
          b * (mollifierDensity n q *
            (preSmoothExtension Φ (x₂ * (1 - q.1), y₂ - x₂ • q.2)).toReal)) :=
          integral_mono hint_comb ((hint₁.const_mul a).add (hint₂.const_mul b)) hpt_le
      _ = a * (∫ q : ℝ × EuclideanSpace ℝ (Fin n),
            mollifierDensity n q *
              (preSmoothExtension Φ (x₁ * (1 - q.1), y₁ - x₁ • q.2)).toReal) +
          b * (∫ q : ℝ × EuclideanSpace ℝ (Fin n),
            mollifierDensity n q *
              (preSmoothExtension Φ (x₂ * (1 - q.1), y₂ - x₂ • q.2)).toReal) := by
          rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b),
            integral_const_mul, integral_const_mul]
      _ ≤ a * r₁ + b * r₂ := by nlinarith

private lemma strictConvexOn_smoothHalfSpaceExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (hΦ_strict : StrictConvexOn ℝ {y | Φ y ≠ ⊤} (fun y ↦ (Φ y).toReal)) :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun p ↦ (smoothHalfSpaceExtension Φ p).toReal) := by
  have hpre_strict :=
    strictConvexOn_infConvQuadExtension_add_sq hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hΦ_strict
  refine ⟨(convex_Ioi (0 : ℝ)).prod convex_univ,
    fun ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hne a b ha hb hab ↦ ?_⟩
  have hx₁ : 0 < x₁ := hp₁.1
  have hx₂ : 0 < x₂ := hp₂.1
  have hx_pos : 0 < a * x₁ + b * x₂ := by nlinarith
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [smoothHalfSpaceExtension_of_pos Φ hx₁ y₁, smoothHalfSpaceExtension_of_pos Φ hx₂ y₂,
    smoothHalfSpaceExtension_of_pos Φ hx_pos (a • y₁ + b • y₂),
    EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
  let f₁ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    mollifierDensity n q * (preSmoothExtension Φ (x₁ * (1 - q.1), y₁ - x₁ • q.2)).toReal
  let f₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    mollifierDensity n q * (preSmoothExtension Φ (x₂ * (1 - q.1), y₂ - x₂ • q.2)).toReal
  let f_comb : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    mollifierDensity n q *
      (preSmoothExtension Φ ((a * x₁ + b * x₂) * (1 - q.1),
        (a • y₁ + b • y₂) - (a * x₁ + b * x₂) • q.2)).toReal
  have hint₁ : Integrable f₁ :=
    integrable_mollifier_mul_preSmoothExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hx₁ y₁
  have hint₂ : Integrable f₂ :=
    integrable_mollifier_mul_preSmoothExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hx₂ y₂
  have hint_comb : Integrable f_comb :=
    integrable_mollifier_mul_preSmoothExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hx_pos _
  let diff : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ a * f₁ q + b * f₂ q - f_comb q
  have hdiff_nonneg : ∀ q, 0 ≤ diff q := by
    intro q
    by_cases hq : q ∈ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4)
    · have hq1 : 0 < 1 - q.1 := by linarith [(mem_ball_mollifier_bounds hq).2.1]
      set p₁' : ℝ × EuclideanSpace ℝ (Fin n) := (x₁ * (1 - q.1), y₁ - x₁ • q.2)
      set p₂' : ℝ × EuclideanSpace ℝ (Fin n) := (x₂ * (1 - q.1), y₂ - x₂ • q.2)
      have hp₁'_mem : p₁' ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨mul_pos hx₁ hq1, mem_univ _⟩
      have hp₂'_mem : p₂' ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨mul_pos hx₂ hq1, mem_univ _⟩
      have hconv := hpre_strict.convexOn.2 hp₁'_mem hp₂'_mem ha.le hb.le hab
      simp only [smul_eq_mul] at hconv
      change (preSmoothExtension Φ (a • p₁' + b • p₂')).toReal ≤
        a * (preSmoothExtension Φ p₁').toReal + b * (preSmoothExtension Φ p₂').toReal at hconv
      dsimp only [diff, f₁, f₂, f_comb]
      rw [combo_scale_shift q]
      have hρ := mollifierDensity_nonneg n q
      nlinarith
    · simp [diff, f₁, f₂, f_comb, mollifierDensity_eq_zero_of_not_mem_ball hq]
  have hint_sum : Integrable (fun q ↦ a * f₁ q + b * f₂ q) :=
    (hint₁.const_mul a).add (hint₂.const_mul b)
  have hdiff_int : Integrable diff := hint_sum.sub hint_comb
  let q₀ : ℝ × EuclideanSpace ℝ (Fin n) := ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
  have hdiff_pos_q₀ : 0 < diff q₀ := by
    have hq1 : 0 < 1 - q₀.1 := by dsimp only [q₀]; norm_num
    set p₁' : ℝ × EuclideanSpace ℝ (Fin n) := (x₁ * (1 - q₀.1), y₁ - x₁ • q₀.2)
    set p₂' : ℝ × EuclideanSpace ℝ (Fin n) := (x₂ * (1 - q₀.1), y₂ - x₂ • q₀.2)
    have hp'_ne : p₁' ≠ p₂' := by
      intro heq
      have hx_eq : x₁ = x₂ := mul_right_cancel₀ hq1.ne' (congrArg Prod.fst heq)
      have hy_eq : y₁ = y₂ := by
        have h2 := congrArg Prod.snd heq
        dsimp only [p₁', p₂', q₀] at h2
        simpa using h2
      exact hne (Prod.ext hx_eq hy_eq)
    have hp₁'_mem : p₁' ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
      ⟨mul_pos hx₁ hq1, mem_univ _⟩
    have hp₂'_mem : p₂' ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) :=
      ⟨mul_pos hx₂ hq1, mem_univ _⟩
    have hlt := hpre_strict.2 hp₁'_mem hp₂'_mem hp'_ne ha hb hab
    simp only [smul_eq_mul] at hlt
    change (preSmoothExtension Φ (a • p₁' + b • p₂')).toReal <
      a * (preSmoothExtension Φ p₁').toReal + b * (preSmoothExtension Φ p₂').toReal at hlt
    dsimp only [diff, f₁, f₂, f_comb]
    rw [combo_scale_shift q₀]
    have hρ_pos := mollifierDensity_pos_center n
    nlinarith
  have hcont_q₀ : ContinuousAt diff q₀ := by
    let U : Set (ℝ × EuclideanSpace ℝ (Fin n)) := {q | q.1 < 7 / 8}
    have hU_open : IsOpen U := isOpen_lt continuous_fst continuous_const
    have hq₀_U : q₀ ∈ U := by dsimp only [q₀, U]; norm_num
    have hcont_pre : ∀ {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)),
        ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          mollifierDensity n q *
            (preSmoothExtension Φ (x * (1 - q.1), y - x • q.2)).toReal) q₀ := by
      intro x hx y
      refine ((mollifierDensity_continuous n).continuousAt).mul ?_
      have hmaps : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (x * (1 - q.1), y - x • q.2)) U
          (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
        intro q hq
        exact ⟨mul_pos hx (by linarith [show q.1 < 7 / 8 from hq]), mem_univ _⟩
      exact ((preSmoothExtension_toReal_continuousOn hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).comp
        (by fun_prop) hmaps).continuousAt (hU_open.mem_nhds hq₀_U)
    exact ((hcont_pre hx₁ y₁).const_mul a |>.add ((hcont_pre hx₂ y₂).const_mul b)).sub
      (hcont_pre hx_pos _)
  have hint_pos : 0 < ∫ q, diff q := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int]
    have hnhds : Function.support diff ∈ 𝓝 q₀ := by
      filter_upwards [hcont_q₀.eventually (Ioi_mem_nhds hdiff_pos_q₀)] with q hq
      exact ne_of_gt hq
    obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume q₀ hr) (measure_mono hball_sub)
  dsimp only [diff] at hint_pos
  rw [integral_sub hint_sum hint_comb, integral_add (hint₁.const_mul a) (hint₂.const_mul b),
    integral_const_mul, integral_const_mul] at hint_pos
  dsimp only [f₁, f₂, f_comb] at hint_pos
  linarith

/-! ### Smoothness on the open half-space `(0, ∞) × ℝ^n` -/

private lemma smoothHalfSpaceExtension_eq_convolution_on_Ioo {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    {a M : ℝ} (ha : 0 < a) (hM : a < M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (smoothHalfSpaceExtension Φ p).toReal)
      (Ioo a M ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  let s : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Ioo a M ×ˢ univ
  let k : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n)) M
  let fCut : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    Set.indicator {z : ℝ × EuclideanSpace ℝ (Fin n) | a / 4 ≤ z.1}
      (fun z ↦ (preSmoothExtension Φ z).toReal)
  let g : (ℝ × EuclideanSpace ℝ (Fin n)) → (ℝ × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p u ↦ mollifierDensity n (p.1⁻¹ • u)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_univ
  have hk : IsCompact k := isCompact_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n)) M
  have hgs : ∀ p u, p ∈ s → u ∉ k → g p u = 0 := by
    intro p u hp hu
    by_contra hne
    have hsupp : p.1⁻¹ • u ∈ Function.support ((mollifierBump n).normed volume) := hne
    rw [(mollifierBump n).support_normed_eq] at hsupp
    have hnorm_lt : ‖p.1⁻¹ • u‖ < 3 / 4 := (mem_ball_mollifier_bounds hsupp).2.2.2
    have hp1_pos : 0 < p.1 := ha.trans hp.1.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp1_pos)] at hnorm_lt
    have hu_lt : ‖u‖ < M := by
      have h1 : ‖u‖ < p.1 * (3 / 4) := by
        rw [inv_mul_lt_iff₀ hp1_pos] at hnorm_lt
        linarith
      nlinarith [hp.1.2]
    exact hu (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hu_lt.le))
  have hfCut : LocallyIntegrable fCut volume := by
    have hclosed : IsClosed {z : ℝ × EuclideanSpace ℝ (Fin n) | a / 4 ≤ z.1} :=
      isClosed_le continuous_const continuous_fst
    have hcont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (preSmoothExtension Φ z).toReal)
        {z : ℝ × EuclideanSpace ℝ (Fin n) | a / 4 ≤ z.1} :=
      (preSmoothExtension_toReal_continuousOn hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).mono
        fun z hz ↦ ⟨lt_of_lt_of_le (by positivity) hz, mem_univ _⟩
    rw [locallyIntegrable_iff]
    intro K hK
    rw [integrableOn_indicator_iff hclosed.measurableSet.nullMeasurableSet]
    exact (ContinuousOn.locallyIntegrableOn hcont
      hclosed.measurableSet).integrableOn_compact_subset
      inter_subset_left (hK.inter_left hclosed)
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (s ×ˢ univ) := by
    have hinv : ContDiffOn ℝ ∞
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n)) ↦ q.1.1⁻¹)
        (s ×ˢ univ) :=
      (contDiff_fst.comp contDiff_fst).contDiffOn.inv fun q hq ↦
        (ha.trans hq.1.1.1).ne'
    have harg : ContDiffOn ℝ ∞
        (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n)) ↦
          q.1.1⁻¹ • q.2) (s ×ˢ univ) :=
      hinv.smul contDiff_snd.contDiffOn
    exact (mollifierDensity_contDiff n).comp_contDiffOn harg
  have hconv_smooth : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (fCut ⋆[L, volume] g p) p) s :=
    contDiffOn_convolution_right_with_param_comp L contDiffOn_id hs hk hgs hfCut hg
  have hpref_smooth : ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.1 ^ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)))⁻¹ *
          (fCut ⋆[L, volume] g p) p) s := by
    refine (((contDiff_fst.pow
      (Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)))).contDiffOn.inv fun p hp ↦ ?_).mul
      hconv_smooth)
    rcases hp with ⟨hp1, -⟩
    exact pow_ne_zero _ (ha.trans hp1.1).ne'
  have hcongr : ∀ p ∈ Ioo a M ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      (smoothHalfSpaceExtension Φ p).toReal =
        (p.1 ^ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)))⁻¹ *
          (fCut ⋆[L, volume] g p) p := by
    rintro p ⟨hp1, -⟩
    have hp1_pos : 0 < p.1 := ha.trans hp1.1
    rw [smoothHalfSpaceExtension_of_pos Φ hp1_pos p.2, EReal.toReal_coe]
    let h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
      mollifierDensity n (p.1⁻¹ • w) * (preSmoothExtension Φ (p - w)).toReal
    have hstep1 : (∫ q : ℝ × EuclideanSpace ℝ (Fin n),
        mollifierDensity n q * (preSmoothExtension Φ (p.1 * (1 - q.1), p.2 - p.1 • q.2)).toReal) =
        ∫ q : ℝ × EuclideanSpace ℝ (Fin n), h (p.1 • q) := by
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      dsimp only [h]
      rw [inv_smul_smul₀ hp1_pos.ne']
      have hp_eq : (p.1 * (1 - q.1), p.2 - p.1 • q.2) = p - p.1 • q := by
        refine Prod.ext ?_ ?_
        · change p.1 * (1 - q.1) = p.1 - p.1 * q.1; ring
        · rfl
      rw [hp_eq]
    have hstep2 : (∫ q : ℝ × EuclideanSpace ℝ (Fin n), h (p.1 • q)) =
        (p.1 ^ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)))⁻¹ *
          ∫ w : ℝ × EuclideanSpace ℝ (Fin n), h w := by
      rw [Measure.volume_eq_prod,
        Measure.integral_comp_smul_of_nonneg (volume.prod volume) h p.1 (hR := hp1_pos.le),
        smul_eq_mul]
    have hstep3 : (∫ w : ℝ × EuclideanSpace ℝ (Fin n), h w) =
        ∫ z : ℝ × EuclideanSpace ℝ (Fin n),
          mollifierDensity n (p.1⁻¹ • (p - z)) * (preSmoothExtension Φ z).toReal := by
      rw [Measure.volume_eq_prod]
      have hneg : (∫ w : ℝ × EuclideanSpace ℝ (Fin n), h w ∂(volume.prod volume)) =
          ∫ w : ℝ × EuclideanSpace ℝ (Fin n), h (-w) ∂(volume.prod volume) := by
        have h1 := Measure.integral_comp_smul (volume.prod volume) h (-1 : ℝ)
        rw [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at h1
        simpa only [neg_one_smul] using h1.symm
      have hshift : (∫ w : ℝ × EuclideanSpace ℝ (Fin n), h (-w) ∂(volume.prod volume)) =
          ∫ z : ℝ × EuclideanSpace ℝ (Fin n), h (p - z) ∂(volume.prod volume) := by
        have h1 := integral_add_left_eq_self (μ := volume.prod volume)
          (fun w : ℝ × EuclideanSpace ℝ (Fin n) ↦ h (-w)) (-p)
        have harg : (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ h (-((-p) + z))) =
            fun z ↦ h (p - z) := by
          ext z
          congr 1
          abel
        rw [harg] at h1
        exact h1.symm
      rw [hneg, hshift]
      dsimp only [h]
      simp only [sub_sub_cancel]
    have hstep4 : (∫ z : ℝ × EuclideanSpace ℝ (Fin n),
          mollifierDensity n (p.1⁻¹ • (p - z)) * (preSmoothExtension Φ z).toReal) =
        (fCut ⋆[L, volume] g p) p := by
      simp only [convolution, L, ContinuousLinearMap.mul_apply', g]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : a / 4 ≤ z.1
      · simp [fCut, hz, mul_comm]
      · have hnot : p.1⁻¹ • (p - z) ∉
            Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4) := by
          intro hmem
          have hlt := (mem_ball_mollifier_bounds hmem).2.1
          change p.1⁻¹ * (p.1 - z.1) < 3 / 4 at hlt
          rw [inv_mul_lt_iff₀ hp1_pos] at hlt
          have hp1_gt : a < p.1 := hp1.1
          linarith [not_le.mp hz]
        simp [fCut, hz, mollifierDensity_eq_zero_of_not_mem_ball hnot]
    rw [hstep1, hstep2, hstep3, hstep4]
  exact hpref_smooth.congr hcongr

private lemma contDiffOn_smoothHalfSpaceExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ContDiffOn ℝ ∞ (fun p ↦ (smoothHalfSpaceExtension Φ p).toReal)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro p₀ hp₀
  have hx₀ : 0 < p₀.1 := hp₀.1
  have hnhds : Ioo (p₀.1 / 2) (p₀.1 + 1) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨half_lt_self hx₀, lt_add_one p₀.1⟩, mem_univ _⟩
  exact ((smoothHalfSpaceExtension_eq_convolution_on_Ioo hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
    (half_pos hx₀) (by linarith)).contDiffAt hnhds).contDiffWithinAt

private lemma continuousOn_openHalfSpace_smoothHalfSpaceExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ContinuousOn (smoothHalfSpaceExtension Φ)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hcont_real :=
    (contDiffOn_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).continuousOn
  refine (continuous_coe_real_ereal.comp_continuousOn hcont_real).congr fun p hp ↦ ?_
  exact (EReal.coe_toReal (smoothHalfSpaceExtension_ne_top_of_pos Φ hp.1 p.2)
    (smoothHalfSpaceExtension_ne_bot hΦ_bot p)).symm

/-! ### Lower semicontinuity via Fatou's lemma -/

private lemma lowerSemicontinuous_smoothHalfSpaceExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    LowerSemicontinuous (smoothHalfSpaceExtension Φ) := by
  intro ⟨x₀, y₀⟩ c hc
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · rw [smoothHalfSpaceExtension_of_neg Φ hx₀] at hc
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx₀] with ⟨x', y'⟩ hx'
    rw [smoothHalfSpaceExtension_of_neg Φ hx']; exact hc
  · rw [smoothHalfSpaceExtension_zero] at hc
    rw [gt_iff_lt] at hc
    cases c with
    | bot =>
      exact Eventually.of_forall fun q ↦
        bot_lt_iff_ne_bot.mpr (smoothHalfSpaceExtension_ne_bot hΦ_bot q)
    | top => exact absurd hc (not_lt_of_ge le_top)
    | coe r =>
      by_contra hnot
      have hfreq : ∃ᶠ p in 𝓝 ((0 : ℝ), y₀), smoothHalfSpaceExtension Φ p ≤ (r : EReal) := by
        simpa only [not_eventually, not_lt] using hnot
      have hmem_cl : ((0 : ℝ), y₀) ∈
          closure {p | smoothHalfSpaceExtension Φ p ≤ (r : EReal)} :=
        mem_closure_iff_frequently.mpr hfreq
      rw [← seqClosure_eq_closure] at hmem_cl
      obtain ⟨p, hp_le, hp_tendsto⟩ := hmem_cl
      simp only [mem_ofPred_eq] at hp_le
      obtain ⟨α, c₀, b, haff⟩ := exists_affine_le_preSmoothExtension hΦ_conv hΦ_lsc hΦ_bot
      let L : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ α + c₀ * z.1 + ⟪b, z.2⟫_ℝ
      have hL_cont : Continuous L := by fun_prop
      have htoReal_meas : Measurable EReal.toReal := by
        have hcompl : ({(⊥ : EReal), ⊤}ᶜᶜ : Set EReal) = {(⊥ : EReal), ⊤} := compl_compl _
        refine EReal.continuousOn_toReal.measurable_of_countable_compl ?_
        rw [hcompl]
        exact (Set.toFinite _).countable
      let excess : ℝ × EuclideanSpace ℝ (Fin n) → ENNReal := fun z ↦
        if preSmoothExtension Φ z = ⊤ then ⊤
        else ENNReal.ofReal ((preSmoothExtension Φ z).toReal - L z)
      have hexcess_meas : Measurable excess := by
        have hpre_lsc := lowerSemicontinuous_infConvQuadExtension_add_sq
          hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
        have hpre_meas : Measurable (preSmoothExtension Φ) := hpre_lsc.measurable
        refine Measurable.ite (hpre_meas (measurableSet_singleton ⊤)) measurable_const ?_
        exact ENNReal.measurable_ofReal.comp
          ((htoReal_meas.comp hpre_meas).sub hL_cont.measurable)
      have hexcess_iff : ∀ (z : ℝ × EuclideanSpace ℝ (Fin n)) (M : ℝ),
          ENNReal.ofReal (M - L z) ≤ excess z ↔ ((M : ℝ) : EReal) ≤ preSmoothExtension Φ z := by
        intro z M
        dsimp only [excess]
        split_ifs with htop
        · simp [htop]
        · have hbot := preSmoothExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot z
          have hnonneg : 0 ≤ (preSmoothExtension Φ z).toReal - L z := by
            have h1 := haff z
            rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h1
            linarith
          rw [ENNReal.ofReal_le_ofReal_iff hnonneg]
          constructor
          · intro h
            rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
            linarith
          · intro h
            rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h
            linarith
      let w : ℕ → (ℝ × EuclideanSpace ℝ (Fin n)) → (ℝ × EuclideanSpace ℝ (Fin n)) :=
        fun k q ↦ ((p k).1 * (1 - q.1), (p k).2 - (p k).1 • q.2)
      let F : ℕ → (ℝ × EuclideanSpace ℝ (Fin n)) → ENNReal :=
        fun k q ↦ ENNReal.ofReal (mollifierDensity n q) * excess (w k q)
      have hF_meas : ∀ k, Measurable (F k) := fun k ↦
        (ENNReal.measurable_ofReal.comp (mollifierDensity_continuous n).measurable).mul
          (hexcess_meas.comp (by fun_prop))
      let Cρ : ℝ := ∫ q : ℝ × EuclideanSpace ℝ (Fin n),
        mollifierDensity n q * (c₀ * q.1 + ⟪b, q.2⟫_ℝ)
      have hL_int : ∀ k, (∫ q : ℝ × EuclideanSpace ℝ (Fin n),
          mollifierDensity n q * L (w k q)) = L (p k) - (p k).1 * Cρ := by
        intro k
        have h1 : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ mollifierDensity n q * L (w k q)) =
            fun q ↦ mollifierDensity n q * L (p k) -
              (p k).1 * (mollifierDensity n q * (c₀ * q.1 + ⟪b, q.2⟫_ℝ)) := by
          ext q
          dsimp only [L, w]
          rw [inner_sub_right, real_inner_smul_right]
          ring
        have hint_a : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
            mollifierDensity n q * L (p k)) :=
          (mollifierDensity_integrable n).mul_const _
        have hint_b : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
            mollifierDensity n q * (c₀ * q.1 + ⟪b, q.2⟫_ℝ)) :=
          ((mollifierDensity_continuous n).mul (by fun_prop)).integrable_of_hasCompactSupport
            (mollifierDensity_hasCompactSupport n).mul_right
        rw [h1, integral_sub hint_a (hint_b.const_mul _), integral_mul_const,
          mollifierDensity_integral, one_mul, integral_const_mul]
      have hL_le_r_seq : ∀ k, L (p k) - (p k).1 * Cρ ≤ r := by
        intro k
        have hpk0 : 0 ≤ (p k).1 := not_lt.mp fun h ↦ by
          have h1 := hp_le k
          rw [show p k = ((p k).1, (p k).2) from Prod.ext rfl rfl,
            smoothHalfSpaceExtension_of_neg Φ h] at h1
          exact (EReal.coe_lt_top r).not_ge h1
        rcases eq_or_lt_of_le hpk0 with hpk_eq | hpk_pos
        · have hpk_zero : (p k).1 = 0 := hpk_eq.symm
          have hΦ_le : Φ (p k).2 ≤ (r : EReal) := by
            have h1 := hp_le k
            rw [show p k = (0, (p k).2) from Prod.ext hpk_zero rfl,
              smoothHalfSpaceExtension_zero] at h1
            exact h1
          have hΦ_top : Φ (p k).2 ≠ ⊤ := (hΦ_le.trans_lt (EReal.coe_lt_top r)).ne
          have hΦ_real : (Φ (p k).2).toReal ≤ r := by
            rwa [← EReal.coe_toReal hΦ_top (hΦ_bot _), EReal.coe_le_coe_iff] at hΦ_le
          have h1 := haff (0, (p k).2)
          rw [preSmoothExtension_zero hΦ_bot, ← EReal.coe_toReal hΦ_top (hΦ_bot _),
            EReal.coe_le_coe_iff] at h1
          have hL_eq : L (p k) = L (0, (p k).2) := by
            rw [show p k = (0, (p k).2) from Prod.ext hpk_zero rfl]
          rw [hL_eq, hpk_zero, zero_mul, sub_zero]
          linarith
        · have hint_pre := integrable_mollifier_mul_preSmoothExtension
            hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hpk_pos (p k).2
          have hint_L : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
              mollifierDensity n q * L (w k q)) :=
            ((mollifierDensity_continuous n).mul
              (hL_cont.comp (by fun_prop))).integrable_of_hasCompactSupport
              (mollifierDensity_hasCompactSupport n).mul_right
          have hpt : ∀ q : ℝ × EuclideanSpace ℝ (Fin n),
              mollifierDensity n q * L (w k q) ≤
                mollifierDensity n q * (preSmoothExtension Φ (w k q)).toReal := by
            intro q
            by_cases hq : q ∈ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4)
            · have hq1 : 0 < 1 - q.1 := by linarith [(mem_ball_mollifier_bounds hq).2.1]
              have htop : preSmoothExtension Φ (w k q) ≠ ⊤ :=
                preSmoothExtension_ne_top_of_pos hΦ_dom (mul_pos hpk_pos hq1) _
              have hbot := preSmoothExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot (w k q)
              have h1 := haff (w k q)
              rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h1
              exact mul_le_mul_of_nonneg_left h1 (mollifierDensity_nonneg n q)
            · simp [mollifierDensity_eq_zero_of_not_mem_ball hq]
          have hφ_le : (∫ q, mollifierDensity n q * (preSmoothExtension Φ (w k q)).toReal) ≤ r := by
            have h1 := hp_le k
            rw [show p k = ((p k).1, (p k).2) from Prod.ext rfl rfl,
              smoothHalfSpaceExtension_of_pos Φ hpk_pos (p k).2, EReal.coe_le_coe_iff] at h1
            exact h1
          rw [← hL_int k]
          exact (integral_mono hint_L hint_pre hpt).trans hφ_le
      have hrL : 0 ≤ r - L (0, y₀) := by
        have hp1 : Tendsto (fun k ↦ (p k).1) atTop (𝓝 0) :=
          (continuous_fst.tendsto (0, y₀)).comp hp_tendsto
        have hL_lim : Tendsto (fun k ↦ L (p k) - (p k).1 * Cρ) atTop (𝓝 (L (0, y₀))) := by
          simpa using (hL_cont.continuousAt.tendsto.comp hp_tendsto).sub (hp1.mul_const Cρ)
        have hle := le_of_tendsto' hL_lim hL_le_r_seq
        linarith
      have hF_lintegral : ∀ k, ∫⁻ q, F k q ≤ ENNReal.ofReal (r - L (p k) + (p k).1 * Cρ) := by
        intro k
        have hpk0 : 0 ≤ (p k).1 := not_lt.mp fun h ↦ by
          have h1 := hp_le k
          rw [show p k = ((p k).1, (p k).2) from Prod.ext rfl rfl,
            smoothHalfSpaceExtension_of_neg Φ h] at h1
          exact (EReal.coe_lt_top r).not_ge h1
        rcases eq_or_lt_of_le hpk0 with hpk_eq | hpk_pos
        · have hpk_zero : (p k).1 = 0 := hpk_eq.symm
          have hΦ_le : Φ (p k).2 ≤ (r : EReal) := by
            have h1 := hp_le k
            rw [show p k = (0, (p k).2) from Prod.ext hpk_zero rfl,
              smoothHalfSpaceExtension_zero] at h1
            exact h1
          have hΦ_top : Φ (p k).2 ≠ ⊤ := (hΦ_le.trans_lt (EReal.coe_lt_top r)).ne
          have hΦ_real : (Φ (p k).2).toReal ≤ r := by
            rwa [← EReal.coe_toReal hΦ_top (hΦ_bot _), EReal.coe_le_coe_iff] at hΦ_le
          have hnonneg : 0 ≤ (Φ (p k).2).toReal - L (0, (p k).2) := by
            have h1 := haff (0, (p k).2)
            rw [preSmoothExtension_zero hΦ_bot, ← EReal.coe_toReal hΦ_top (hΦ_bot _),
              EReal.coe_le_coe_iff] at h1
            linarith
          have hF_eq : F k = fun q ↦
              ENNReal.ofReal (mollifierDensity n q * ((Φ (p k).2).toReal - L (0, (p k).2))) := by
            ext q
            have hwq : w k q = (0, (p k).2) := by simp [w, hpk_zero]
            dsimp only [F, excess]
            rw [hwq, preSmoothExtension_zero hΦ_bot, ite_eq_right_iff.mpr (fun h ↦ absurd h hΦ_top),
              ENNReal.ofReal_mul (mollifierDensity_nonneg n q)]
          rw [hF_eq, ← ofReal_integral_eq_lintegral_ofReal
            ((mollifierDensity_integrable n).mul_const _)
            (Eventually.of_forall fun q ↦ mul_nonneg (mollifierDensity_nonneg n q) hnonneg),
            integral_mul_const, mollifierDensity_integral, one_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have hL_eq : L (p k) = L (0, (p k).2) := by
            rw [show p k = (0, (p k).2) from Prod.ext hpk_zero rfl]
          rw [hL_eq, hpk_zero, zero_mul, add_zero]
          linarith
        · have hint_pre := integrable_mollifier_mul_preSmoothExtension
            hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hpk_pos (p k).2
          have hint_L : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
              mollifierDensity n q * L (w k q)) :=
            ((mollifierDensity_continuous n).mul
              (hL_cont.comp (by fun_prop))).integrable_of_hasCompactSupport
              (mollifierDensity_hasCompactSupport n).mul_right
          have hint_sub : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
              mollifierDensity n q * ((preSmoothExtension Φ (w k q)).toReal - L (w k q))) := by
            simp_rw [mul_sub]
            exact hint_pre.sub hint_L
          have hF_eq : F k = fun q ↦
              ENNReal.ofReal (mollifierDensity n q *
                ((preSmoothExtension Φ (w k q)).toReal - L (w k q))) := by
            ext q
            dsimp only [F, excess]
            by_cases hq : q ∈ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4)
            · have hq1 : 0 < 1 - q.1 := by linarith [(mem_ball_mollifier_bounds hq).2.1]
              have htop : preSmoothExtension Φ (w k q) ≠ ⊤ :=
                preSmoothExtension_ne_top_of_pos hΦ_dom (mul_pos hpk_pos hq1) _
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htop),
                ENNReal.ofReal_mul (mollifierDensity_nonneg n q)]
            · simp [mollifierDensity_eq_zero_of_not_mem_ball hq]
          have hnonneg_ae : ∀ q, 0 ≤ mollifierDensity n q *
              ((preSmoothExtension Φ (w k q)).toReal - L (w k q)) := by
            intro q
            by_cases hq : q ∈ Metric.ball ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) (1 / 4)
            · have hq1 : 0 < 1 - q.1 := by linarith [(mem_ball_mollifier_bounds hq).2.1]
              have htop : preSmoothExtension Φ (w k q) ≠ ⊤ :=
                preSmoothExtension_ne_top_of_pos hΦ_dom (mul_pos hpk_pos hq1) _
              have hbot := preSmoothExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot (w k q)
              have h1 := haff (w k q)
              rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h1
              exact mul_nonneg (mollifierDensity_nonneg n q) (by linarith)
            · simp [mollifierDensity_eq_zero_of_not_mem_ball hq]
          rw [hF_eq, ← ofReal_integral_eq_lintegral_ofReal hint_sub
            (Eventually.of_forall hnonneg_ae)]
          have hsub_int : (∫ q, mollifierDensity n q *
              ((preSmoothExtension Φ (w k q)).toReal - L (w k q))) =
              (∫ q, mollifierDensity n q * (preSmoothExtension Φ (w k q)).toReal) -
                (L (p k) - (p k).1 * Cρ) := by
            simp_rw [mul_sub]
            rw [integral_sub hint_pre hint_L, hL_int k]
          rw [hsub_int]
          have hφ_le : (∫ q, mollifierDensity n q * (preSmoothExtension Φ (w k q)).toReal) ≤ r := by
            have h1 := hp_le k
            rw [show p k = ((p k).1, (p k).2) from Prod.ext rfl rfl,
              smoothHalfSpaceExtension_of_pos Φ hpk_pos (p k).2, EReal.coe_le_coe_iff] at h1
            exact h1
          exact ENNReal.ofReal_le_ofReal (by linarith)
      obtain ⟨M, hrM_ereal, hMΦ⟩ := EReal.exists_between_coe_real hc
      have hrM : r < M := EReal.coe_lt_coe_iff.mp hrM_ereal
      have hpre_lsc := lowerSemicontinuous_infConvQuadExtension_add_sq
        hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
      have hliminf_pt : ∀ q : ℝ × EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (mollifierDensity n q * (M - L (0, y₀))) ≤
            Filter.liminf (fun k ↦ F k q) atTop := by
        intro q
        have hw_tendsto : Tendsto (fun k ↦ w k q) atTop (𝓝 ((0 : ℝ), y₀)) := by
          have hp1 : Tendsto (fun k ↦ (p k).1) atTop (𝓝 0) :=
            (continuous_fst.tendsto (0, y₀)).comp hp_tendsto
          have hp2 : Tendsto (fun k ↦ (p k).2) atTop (𝓝 y₀) :=
            (continuous_snd.tendsto (0, y₀)).comp hp_tendsto
          have h1 : Tendsto (fun k ↦ (p k).1 * (1 - q.1)) atTop (𝓝 0) := by
            simpa using hp1.mul_const (1 - q.1)
          have h2 : Tendsto (fun k ↦ (p k).2 - (p k).1 • q.2) atTop (𝓝 y₀) := by
            simpa using hp2.sub (hp1.smul_const q.2)
          exact h1.prodMk_nhds h2
        have hev_pre : ∀ᶠ k in atTop, ((M : ℝ) : EReal) < preSmoothExtension Φ (w k q) := by
          have h0 : ((M : ℝ) : EReal) < preSmoothExtension Φ (0, y₀) := by
            rwa [preSmoothExtension_zero hΦ_bot]
          exact hw_tendsto.eventually (hpre_lsc (0, y₀) M h0)
        have hlow_tendsto : Tendsto
            (fun k ↦ ENNReal.ofReal (mollifierDensity n q * (M - L (w k q))))
            atTop (𝓝 (ENNReal.ofReal (mollifierDensity n q * (M - L (0, y₀))))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          exact tendsto_const_nhds.mul
            (tendsto_const_nhds.sub (hL_cont.continuousAt.tendsto.comp hw_tendsto))
        have hle_ev : ∀ᶠ k in atTop,
            ENNReal.ofReal (mollifierDensity n q * (M - L (w k q))) ≤ F k q := by
          filter_upwards [hev_pre] with k hk
          dsimp only [F]
          rw [ENNReal.ofReal_mul (mollifierDensity_nonneg n q)]
          exact mul_le_mul_of_nonneg_left ((hexcess_iff (w k q) M).mpr hk.le) (by positivity)
        calc ENNReal.ofReal (mollifierDensity n q * (M - L (0, y₀)))
            = Filter.liminf (fun k ↦ ENNReal.ofReal (mollifierDensity n q * (M - L (w k q))))
                atTop := hlow_tendsto.liminf_eq.symm
          _ ≤ Filter.liminf (fun k ↦ F k q) atTop :=
              liminf_le_liminf hle_ev
      have hfatou : ENNReal.ofReal (M - L (0, y₀)) ≤ ENNReal.ofReal (r - L (0, y₀)) := by
        have hML : 0 ≤ M - L (0, y₀) := by linarith
        have hlhs_eq : (∫⁻ q, ENNReal.ofReal (mollifierDensity n q * (M - L (0, y₀)))) =
            ENNReal.ofReal (M - L (0, y₀)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((mollifierDensity_integrable n).mul_const _)
            (Eventually.of_forall fun q ↦ mul_nonneg (mollifierDensity_nonneg n q) hML),
            integral_mul_const, mollifierDensity_integral, one_mul]
        have hrhs_tendsto : Tendsto (fun k ↦ ENNReal.ofReal (r - L (p k) + (p k).1 * Cρ))
            atTop (𝓝 (ENNReal.ofReal (r - L (0, y₀)))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hp1 : Tendsto (fun k ↦ (p k).1) atTop (𝓝 0) :=
            (continuous_fst.tendsto (0, y₀)).comp hp_tendsto
          have hL_lim : Tendsto (fun k ↦ L (p k)) atTop (𝓝 (L (0, y₀))) :=
            hL_cont.continuousAt.tendsto.comp hp_tendsto
          simpa using (tendsto_const_nhds.sub hL_lim).add (hp1.mul_const Cρ)
        calc ENNReal.ofReal (M - L (0, y₀))
            = ∫⁻ q, ENNReal.ofReal (mollifierDensity n q * (M - L (0, y₀))) := hlhs_eq.symm
          _ ≤ ∫⁻ q, Filter.liminf (fun k ↦ F k q) atTop := lintegral_mono hliminf_pt
          _ ≤ Filter.liminf (fun k ↦ ∫⁻ q, F k q) atTop := lintegral_liminf_le hF_meas
          _ ≤ Filter.liminf (fun k ↦ ENNReal.ofReal (r - L (p k) + (p k).1 * Cρ)) atTop :=
              liminf_le_liminf (Eventually.of_forall hF_lintegral)
          _ = ENNReal.ofReal (r - L (0, y₀)) := hrhs_tendsto.liminf_eq
      rw [ENNReal.ofReal_le_ofReal_iff hrL] at hfatou
      linarith
  · have hcont := (continuousOn_openHalfSpace_smoothHalfSpaceExtension
      hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (x := (x₀, y₀)) ⟨hx₀, mem_univ y₀⟩)
    exact hcont.lowerSemicontinuousAt c hc

/-! ### Boundary limits as `x → 0+` and joint continuity on `[0, ∞) × ℝ^n` -/

private lemma tendsto_smoothHalfSpaceExtension_nhdsGT_zero {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x ↦ smoothHalfSpaceExtension Φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlsc0 : LowerSemicontinuousAt (fun x : ℝ ↦ smoothHalfSpaceExtension Φ (x, y)) 0 :=
      (lowerSemicontinuous_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom (0, y)).comp
        (g := fun x : ℝ ↦ (x, y)) (by fun_prop)
    rw [← smoothHalfSpaceExtension_zero Φ y] at ha
    exact (hlsc0 a ha).filter_mono nhdsWithin_le_nhds
  · by_cases hΦ_top : Φ y = ⊤
    · simp [hΦ_top] at hb
    · have hΦ_real : Φ y = (((Φ y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hΦ_top (hΦ_bot y)).symm
      set r₀ : ℝ := (Φ y).toReal
      set r₁ : ℝ := (smoothHalfSpaceExtension Φ (1, y)).toReal
      have h1_fin : smoothHalfSpaceExtension Φ (1, y) = (r₁ : EReal) :=
        (EReal.coe_toReal (smoothHalfSpaceExtension_ne_top_of_pos Φ zero_lt_one y)
          (smoothHalfSpaceExtension_ne_bot hΦ_bot (1, y))).symm
      have hepi := convex_epigraph_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
      have hconv_seg : ∀ x : ℝ, 0 < x → x < 1 →
          smoothHalfSpaceExtension Φ (x, y) ≤ (((1 - x) * r₀ + x * r₁ : ℝ) : EReal) := by
        intro x hx0 hx1
        have hcomb := hepi (x := ((0, y), r₀))
          (by simp [smoothHalfSpaceExtension_zero, hΦ_real])
          (y := ((1, y), r₁)) (by simp [h1_fin])
          (by linarith : 0 ≤ 1 - x) hx0.le (by ring)
        simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
        have hpt : ((1 - x) * 0 + x * 1, (1 - x) • y + x • y) = (x, y) := by
          ext
          · ring
          · rw [← add_smul, sub_add_cancel, one_smul]
        rwa [hpt] at hcomb
      have hlim_seg : Tendsto (fun x : ℝ ↦ (((1 - x) * r₀ + x * r₁ : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 (Φ y)) := by
        rw [hΦ_real]
        refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
        have hlin : Tendsto (fun x : ℝ ↦ (1 - x) * r₀ + x * r₁)
            (𝓝 (0 : ℝ)) (𝓝 ((1 - 0) * r₀ + 0 * r₁)) :=
          ((tendsto_const_nhds.sub tendsto_id).mul_const r₀).add (tendsto_id.mul_const r₁)
        have hlin0 : Tendsto (fun x : ℝ ↦ (1 - x) * r₀ + x * r₁) (𝓝 (0 : ℝ)) (𝓝 r₀) := by
          simpa using hlin
        exact hlin0.mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hlim_seg (Iio_mem_nhds hb)] with x hx0 hx1 hx_lt
      exact (hconv_seg x hx0 hx1).trans_lt hx_lt

private lemma continuousOn_closedHalfSpace_smoothHalfSpaceExtension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (hΦ_cont : Continuous Φ) :
    ContinuousOn (smoothHalfSpaceExtension Φ)
      (Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, -⟩
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro q hq
  rw [tendsto_nhdsWithin_iff] at hq
  rcases hq with ⟨hq_val, hq_mem⟩
  dsimp only [Function.comp_def]
  rcases eq_or_lt_of_le (mem_Ici.mp hx₀) with rfl | hx₀_pos
  · by_cases hΦ_top : Φ y₀ = ⊤
    · have hlsc := lowerSemicontinuous_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
        ((0 : ℝ), y₀)
      rw [smoothHalfSpaceExtension_zero, hΦ_top]
      have hcont : ContinuousAt (smoothHalfSpaceExtension Φ) ((0 : ℝ), y₀) := by
        rw [ContinuousAt, smoothHalfSpaceExtension_zero, hΦ_top]
        refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ absurd hb not_top_lt⟩
        exact hlsc a (by simpa [smoothHalfSpaceExtension_zero, hΦ_top] using ha)
      have hlim := hcont.tendsto.comp hq_val
      rwa [smoothHalfSpaceExtension_zero, hΦ_top] at hlim
    · let U : Set (EuclideanSpace ℝ (Fin n)) := {z | Φ z < ⊤}
      have hU_open : IsOpen U := hΦ_cont.isOpen_preimage (Iio ⊤) isOpen_Iio
      have hy₀_U : y₀ ∈ U := lt_top_iff_ne_top.mpr hΦ_top
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hU_open y₀ hy₀_U
      let s : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball y₀ δ
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (Φ z).toReal
      let f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
        fun k z ↦ (smoothHalfSpaceExtension Φ ((q k).1, z)).toReal
      have hfin_slice : ∀ᶠ k in atTop, ∀ z ∈ s,
          smoothHalfSpaceExtension Φ ((q k).1, z) = ((f k z : ℝ) : EReal) := by
        filter_upwards [hq_mem] with k hk z hz
        have hqk0 : 0 ≤ (q k).1 := hk.1
        rcases eq_or_lt_of_le hqk0 with hqk_eq | hqk_pos
        · have hqk_zero : (q k).1 = 0 := hqk_eq.symm
          have hz_top : Φ z ≠ ⊤ := (hδ_sub hz).ne
          dsimp only [f]
          rw [hqk_zero, smoothHalfSpaceExtension_zero, EReal.coe_toReal hz_top (hΦ_bot z)]
        · exact (EReal.coe_toReal (smoothHalfSpaceExtension_ne_top_of_pos Φ hqk_pos z)
            (smoothHalfSpaceExtension_ne_bot hΦ_bot ((q k).1, z))).symm
      have hf_conv : ∀ᶠ k in atTop, ConvexOn ℝ s (f k) := by
        filter_upwards [hfin_slice] with k hk
        refine ⟨convex_ball y₀ δ, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
        have hepi := convex_epigraph_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
        have hcomb := hepi (x := (((q k).1, z₁), f k z₁))
          (le_of_eq (hk z₁ hz₁))
          (y := (((q k).1, z₂), f k z₂))
          (le_of_eq (hk z₂ hz₂)) ha hb hab
        simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
        have hz_mem : a • z₁ + b • z₂ ∈ s := convex_ball y₀ δ hz₁ hz₂ ha hb hab
        have hpt : (a * (q k).1 + b * (q k).1, a • z₁ + b • z₂) =
            ((q k).1, a • z₁ + b • z₂) := by
          ext
          · rw [← add_mul, hab, one_mul]
          · rfl
        rw [hpt, hk _ hz_mem, EReal.coe_le_coe_iff] at hcomb
        simpa only [smul_eq_mul] using hcomb
      have hf_pt : ∀ z ∈ s, Tendsto (fun k ↦ f k z) atTop (𝓝 (g z)) := by
        intro z hz
        have hz_top : Φ z ≠ ⊤ := (hδ_sub hz).ne
        have hq1 : Tendsto (fun k ↦ (q k).1) atTop (𝓝[≥] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨(continuous_fst.tendsto ((0 : ℝ), y₀)).comp hq_val,
              by filter_upwards [hq_mem] with k hk; exact hk.1⟩
        have hlim_ereal : Tendsto (fun k ↦ smoothHalfSpaceExtension Φ ((q k).1, z))
            atTop (𝓝 (Φ z)) := by
          refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
          · have hgt := (tendsto_order.1
              (tendsto_smoothHalfSpaceExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hΦ_dom z)).1 a ha
            obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hgt
            filter_upwards [hq_mem,
              hq1 (nhdsWithin_le_nhds (Iio_mem_nhds hε_pos))] with k hk_mem hk_lt
            rcases eq_or_lt_of_le hk_mem.1 with h0 | hpos
            · rw [← h0, smoothHalfSpaceExtension_zero]; exact ha
            · exact hε ⟨by simpa [Real.dist_eq, abs_of_pos hpos] using hk_lt, hpos⟩
          · have hlt := (tendsto_order.1
              (tendsto_smoothHalfSpaceExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hΦ_dom z)).2 b hb
            obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hlt
            filter_upwards [hq_mem,
              hq1 (nhdsWithin_le_nhds (Iio_mem_nhds hε_pos))] with k hk_mem hk_lt
            rcases eq_or_lt_of_le hk_mem.1 with h0 | hpos
            · rw [← h0, smoothHalfSpaceExtension_zero]; exact hb
            · exact hε ⟨by simpa [Real.dist_eq, abs_of_pos hpos] using hk_lt, hpos⟩
        exact (EReal.tendsto_toReal hz_top (hΦ_bot z)).comp hlim_ereal
      have hunif : TendstoLocallyUniformlyOn f g atTop s :=
        ConvexOn.tendstoLocallyUniformlyOn_of_tendsto Metric.isOpen_ball hf_conv hf_pt
      have hg_cont : ContinuousWithinAt g s y₀ :=
        ContinuousAt.continuousWithinAt ((EReal.tendsto_toReal hΦ_top (hΦ_bot y₀)).comp
          (hΦ_cont.continuousAt (x := y₀)))
      have hq2_lim : Tendsto (fun k ↦ (q k).2) atTop (𝓝 y₀) :=
        (continuous_snd.tendsto ((0 : ℝ), y₀)).comp hq_val
      have hq2 : Tendsto (fun k ↦ (q k).2) atTop (𝓝[s] y₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq2_lim
          (hq2_lim.eventually (Metric.ball_mem_nhds y₀ hδ_pos))
      have hreal_lim : Tendsto (fun k ↦ f k (q k).2) atTop (𝓝 (g y₀)) :=
        hunif.tendsto_comp hg_cont (Metric.mem_ball_self hδ_pos) hq2
      have hereal_lim : Tendsto (fun k ↦ ((f k (q k).2 : ℝ) : EReal))
          atTop (𝓝 (smoothHalfSpaceExtension Φ ((0 : ℝ), y₀))) := by
        rw [smoothHalfSpaceExtension_zero]
        have hΦ_eq : Φ y₀ = ((g y₀ : ℝ) : EReal) :=
          (EReal.coe_toReal hΦ_top (hΦ_bot y₀)).symm
        rw [hΦ_eq]
        exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_lim
      refine hereal_lim.congr' ?_
      filter_upwards [hfin_slice,
        hq2_lim.eventually (Metric.ball_mem_nhds y₀ hδ_pos)] with k hk_fin hk_ball
      have hqk_eq : q k = ((q k).1, (q k).2) := Prod.ext rfl rfl
      rw [hqk_eq]
      exact (hk_fin (q k).2 hk_ball).symm
  · have hcont := (continuousOn_openHalfSpace_smoothHalfSpaceExtension
      hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (x := (x₀, y₀)) ⟨hx₀_pos, mem_univ y₀⟩)
    exact hcont.tendsto.comp hq_val

/-! ### Main theorem (Theorem 1) and smooth approximation corollary (Corollary 1) -/

/-- Existence of a lower semicontinuous convex extension `φ` of a proper lower semicontinuous
convex function `Φ : ℝ^n → (-∞, ∞]` to `[0, ∞) × ℝ^n` (represented globally on `ℝ × ℝ^n`
with value `⊤` on `x < 0`) that agrees with `Φ` on `{0} × ℝ^n`, converges to `Φ(y)` as
`x → 0+`, and is finite and `C^∞` on `(0, ∞) × ℝ^n`, preserving nonnegativity, continuity on
`[0, ∞) × ℝ^n`, and strict convexity on `(0, ∞) × ℝ^n`. -/
theorem exists_smooth_convex_halfSpace_extension {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥)
    (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ∃ φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal,
      Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ p, p.1 < 0 → φ p = ⊤) ∧
      (∀ p, φ p ≠ ⊥) ∧
      (∀ y, φ (0, y) = Φ y) ∧
      (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y))) ∧
      (∀ x > 0, ∀ y, φ (x, y) ≠ ⊤) ∧
      ContDiffOn ℝ ∞ (fun p ↦ (φ p).toReal)
        (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ((∀ y, 0 ≤ Φ y) → ∀ p, 0 ≤ φ p) ∧
      (Continuous Φ →
        ContinuousOn φ (Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))) ∧
      (StrictConvexOn ℝ {y | Φ y ≠ ⊤} (fun y ↦ (Φ y).toReal) →
        StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
          (fun p ↦ (φ p).toReal)) :=
  ⟨smoothHalfSpaceExtension Φ,
    convex_epigraph_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom,
    lowerSemicontinuous_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom,
    fun p hp ↦ smoothHalfSpaceExtension_of_neg Φ hp p.2,
    smoothHalfSpaceExtension_ne_bot hΦ_bot,
    smoothHalfSpaceExtension_zero Φ,
    tendsto_smoothHalfSpaceExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hΦ_dom,
    fun _ hx y ↦ smoothHalfSpaceExtension_ne_top_of_pos Φ hx y,
    contDiffOn_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom,
    smoothHalfSpaceExtension_nonneg,
    continuousOn_closedHalfSpace_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom,
    strictConvexOn_smoothHalfSpaceExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom⟩

/-- Every proper lower semicontinuous convex function `Φ : ℝ^n → (-∞, ∞]` is the pointwise
limit of a sequence of globally smooth (`C^∞`) finite convex functions `Φ_seq j : ℝ^n → ℝ`. -/
theorem exists_smooth_convex_seq_tendsto {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥)
    (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ∃ Φ_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ j, ContDiff ℝ ∞ (Φ_seq j)) ∧
      (∀ j, ConvexOn ℝ univ (Φ_seq j)) ∧
      (∀ y, Tendsto (fun j ↦ ((Φ_seq j y : ℝ) : EReal)) atTop (𝓝 (Φ y))) := by
  obtain ⟨φ, hφ_conv, _, _, hφ_bot, _, hφ_tendsto, hφ_top, hφ_smooth, _, _, _⟩ :=
    exists_smooth_convex_halfSpace_extension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom
  let x_seq : ℕ → ℝ := fun j ↦ (1 : ℝ) / ((j : ℝ) + 1)
  have hx_pos : ∀ j : ℕ, 0 < x_seq j := fun j ↦ by
    dsimp only [x_seq]; positivity
  refine ⟨fun j y ↦ (φ (x_seq j, y)).toReal, fun j ↦ ?_, fun j ↦ ?_, fun y ↦ ?_⟩
  · rw [← contDiffOn_univ]
    exact hφ_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y _ ↦ ⟨hx_pos j, mem_univ y⟩
  · refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have hfin₁ : φ (x_seq j, y₁) = (((φ (x_seq j, y₁)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (hφ_top (x_seq j) (hx_pos j) y₁) (hφ_bot (x_seq j, y₁))).symm
    have hfin₂ : φ (x_seq j, y₂) = (((φ (x_seq j, y₂)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (hφ_top (x_seq j) (hx_pos j) y₂) (hφ_bot (x_seq j, y₂))).symm
    have hfin_comb : φ (x_seq j, a • y₁ + b • y₂) =
        (((φ (x_seq j, a • y₁ + b • y₂)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (hφ_top (x_seq j) (hx_pos j) _) (hφ_bot _)).symm
    have hcomb := hφ_conv (x := ((x_seq j, y₁), (φ (x_seq j, y₁)).toReal)) (le_of_eq hfin₁)
      (y := ((x_seq j, y₂), (φ (x_seq j, y₂)).toReal)) (le_of_eq hfin₂) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have hpt : (a * x_seq j + b * x_seq j, a • y₁ + b • y₂) =
        (x_seq j, a • y₁ + b • y₂) := by
      ext
      · rw [← add_mul, hab, one_mul]
      · rfl
    rw [hpt, hfin_comb, EReal.coe_le_coe_iff] at hcomb
    simpa only [smul_eq_mul] using hcomb
  · have hx_tendsto : Tendsto x_seq atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hx_pos⟩
    have hlim := (hφ_tendsto y).comp hx_tendsto
    refine hlim.congr fun j ↦ ?_
    exact (EReal.coe_toReal (hφ_top (x_seq j) (hx_pos j) y) (hφ_bot (x_seq j, y))).symm

end Papers.arxiv_2311_02671
