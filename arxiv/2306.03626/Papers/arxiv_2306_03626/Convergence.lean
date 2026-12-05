/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Szlendak, Elnur Gasanov, Peter
   Richtárik, "Understanding Progressive Training Through the Framework of Randomized Coordinate
   Descent", arXiv:2306.03626 (v1), https://arxiv.org/abs/2306.03626. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03626.SkGD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence of Sketched Gradient Descent (SkGD)

Formalizes Section 2.3 and Appendix B (Theorems 1–3) of Szlendak, Gasanov, and Richtárik (2023),
`arXiv:2306.03626v1`, establishing global iteration complexity bounds for Sketched Gradient
Descent (`skgdIterate`) with stepsize governed by the key smoothness quantity `L_P` across the
strongly convex, general convex, and nonconvex regimes.

## Main declarations

* `Papers.arxiv_2306_03626.existsUnique_globalMin_of_isStronglyConvexDiff` and
  `Papers.arxiv_2306_03626.thm_rcdStronglyConvex`: unique global minimizer existence and
  linear convergence `𝔼[‖x^k - x*‖^2] ≤ (1 - γ μ)^k ‖x^0 - x*‖^2` for `μ`-strongly convex,
  `L`-matrix-smooth `f` with stepsize `0 < γ ≤ 1 / L_P`.
* `Papers.arxiv_2306_03626.skgdErgodicAvg`, `Papers.arxiv_2306_03626.thm_rcdConvex`, and
  `Papers.arxiv_2306_03626.thm_rcdConvex_complexity`: `𝒪(1 / (γ (T + 1)))` suboptimality rate
  `𝔼[f(x̄^T) - f(x*)] ≤ ‖x^0 - x*‖^2 / (γ (T + 1))` for convex, `L`-matrix-smooth `f` with
  stepsize `0 < γ ≤ 1 / (2 L_P)`.
* `Papers.arxiv_2306_03626.expectedSmoothnessConst`,
  `Papers.arxiv_2306_03626.skgdMinGradIterate`,
  `Papers.arxiv_2306_03626.thm_rcdNonconvex_of_L_M`,
  `Papers.arxiv_2306_03626.thm_rcdNonconvex`, and
  `Papers.arxiv_2306_03626.thm_rcdNonconvex_complexity`: `𝒪(1 / (γ (T + 1)))` stationarity rate
  `𝔼[‖∇f(x̂^T)‖^2] ≤ 2 (f(x^0) - f*) / (γ (T + 1))` for lower-bounded, `L`-matrix-smooth `f` with
  stepsize `0 < γ ≤ 1 / L_M` (and hence `0 < γ ≤ 1 / L_P`).
* `Papers.arxiv_2306_03626.skgd_convergence_witness`: joint non-vacuity witness on `Fin 2` and
  `Bool` instantiating all three convergence theorems simultaneously.

## Source correspondence

From `example_paper.tex` (`arXiv:2306.03626v1`):

* Theorem `\label{thm:rcdStronglyConvex}` (L288–294):
  `Papers.arxiv_2306_03626.thm_rcdStronglyConvex`.
* Theorem `\label{thm:rcdConvex}` (L298–308, proof L765–785):
  `Papers.arxiv_2306_03626.skgdErgodicAvg`, `Papers.arxiv_2306_03626.thm_rcdConvex`,
  `Papers.arxiv_2306_03626.thm_rcdConvex_complexity`.
* Theorem `\label{thm:rcdNonconvex}` and Appendix B.5 remark (L309–319, L787–823):
  `Papers.arxiv_2306_03626.expectedSmoothnessConst`,
  `Papers.arxiv_2306_03626.skgdMinGradIterate`,
  `Papers.arxiv_2306_03626.thm_rcdNonconvex_of_L_M`,
  `Papers.arxiv_2306_03626.thm_rcdNonconvex`,
  `Papers.arxiv_2306_03626.thm_rcdNonconvex_complexity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2306_03626

section StepExpectationHelpers

variable {ι Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]

private lemma norm_sub_step_sq_expand (x y xStar : EuclideanSpace ℝ ι) (γ : ℝ) :
    ‖(x - γ • y) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * γ * ⟪y, x - xStar⟫ + γ ^ 2 * ‖y‖ ^ 2 := by
  rw [sub_right_comm, norm_sub_sq_real, inner_smul_right, real_inner_comm (x - xStar) y,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma grad_eq_zero_of_isMatrixSmooth_of_isGlobalMin
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar) :
    g xStar = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • g xStar)
  have hloc : IsLocalMin φ 0 :=
    Eventually.of_forall fun t ↦ by simpa [φ] using hmin.le (xStar + t • g xStar)
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • g xStar) (g xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g xStar)).const_add xStar
  have hd : HasDerivAt φ (‖g xStar‖ ^ 2) 0 := by
    have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • g xStar) := by
      simpa only [zero_smul, add_zero] using hf.hasFDerivAt xStar
    have hcomp := (hf0.comp (0 : ℝ) hpath.hasFDerivAt).hasDerivAt
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
  have hsq : ‖g xStar‖ ^ 2 = 0 := hloc.hasDerivAt_eq_zero hd
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)

variable [DecidableEq ι]

private lemma skgdIterate_eq_of_grad_eq_zero {μ₀ : Measure Ω₀}
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) {xStar : EuclideanSpace ℝ ι} (hg : g xStar = 0) (ω : ℕ → Ω₀) (t : ℕ) :
    skgdIterate S g γ xStar ω t = xStar := by
  induction t with
  | zero => exact skgdIterate_zero S g γ xStar ω
  | succ t ih =>
      rw [skgdIterate_succ, ih, hg]
      simp

private lemma integrable_skgd_step_sketchMatrix {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ)
    (F : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ) :
    Integrable
      (fun ω : ℕ → Ω₀ ↦ F (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)))
      (skgdTrajectoryMeasure μ₀) := by
  let ψ : (Fin (t + 1) → Finset ι) → ℝ := fun h ↦
    F (skgdDiscreteIterate S g γ x₀ t (Fin.init h)) (S.sketchMatrixOfSet (h (Fin.last t)))
  have h_eq : (fun ω : ℕ → Ω₀ ↦ F (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))) =
      ψ ∘ fun ω : ℕ → Ω₀ ↦ fun k : Fin (t + 1) ↦ S.activeSet (ω k.1) := by
    ext ω
    simp only [Function.comp_apply, ψ, skgdIterate_eq_skgdDiscreteIterate,
      S.sketchMatrix_eq_sketchMatrixOfSet]
    rfl
  have h_meas : Measurable
      (fun ω : ℕ → Ω₀ ↦ F (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))) := by
    rw [h_eq]
    exact (measurable_of_countable ψ).comp
      (Measurable.of_eval fun k : Fin (t + 1) ↦
        (measurable_activeSet S).comp (measurable_pi_apply k.1))
  have hfin : (Set.range ψ).Finite := Set.finite_range _
  obtain ⟨C, hC⟩ := hfin.bddAbove
  obtain ⟨c, hc⟩ := hfin.bddBelow
  refine Integrable.of_bound h_meas.aestronglyMeasurable (max |C| |c|)
    (Eventually.of_forall fun ω ↦ ?_)
  have hval : F (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) =
      ψ (fun k : Fin (t + 1) ↦ S.activeSet (ω k.1)) := congrFun h_eq ω
  rw [hval, Real.norm_eq_abs, abs_le]
  have hmem : ψ (fun k : Fin (t + 1) ↦ S.activeSet (ω k.1)) ∈ Set.range ψ := ⟨_, rfl⟩
  exact ⟨by linarith [hc hmem, neg_abs_le c, le_max_right |C| |c|],
    by linarith [hC hmem, le_abs_self C, le_max_left |C| |c|]⟩

private lemma integral_skgd_step_sketchMatrix {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ)
    (F : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ) :
    ∫ ω, F (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) ∂skgdTrajectoryMeasure μ₀ =
      ∫ ω, (∫ ω₀, F (skgdIterate S g γ x₀ ω t) (S.sketchMatrix ω₀) ∂μ₀)
        ∂skgdTrajectoryMeasure μ₀ := by
  refine integral_skgd_step S g γ x₀ t
    (Φ := fun x ω₀ ↦ F x (S.sketchMatrix ω₀)) (fun x ↦ ?_) (fun x ↦ ?_)
  · have h_eq : (fun ω₀ : Ω₀ ↦ F x (S.sketchMatrix ω₀)) =
        (fun A : Finset ι ↦ F x (S.sketchMatrixOfSet A)) ∘ S.activeSet := by
      ext ω₀
      simp [S.sketchMatrix_eq_sketchMatrixOfSet]
    rw [h_eq]
    exact (measurable_of_countable _).comp (measurable_activeSet S)
  · let ψ : Finset ι → ℝ := fun A ↦ F x (S.sketchMatrixOfSet A)
    have h_eq : (fun ω₀ : Ω₀ ↦ F x (S.sketchMatrix ω₀)) = ψ ∘ S.activeSet := by
      ext ω₀
      simp [ψ, S.sketchMatrix_eq_sketchMatrixOfSet]
    have h_meas : Measurable (fun ω₀ : Ω₀ ↦ F x (S.sketchMatrix ω₀)) := by
      rw [h_eq]
      exact (measurable_of_countable ψ).comp (measurable_activeSet S)
    have hfin : (Set.range ψ).Finite := Set.finite_range _
    obtain ⟨C, hC⟩ := hfin.bddAbove
    obtain ⟨c, hc⟩ := hfin.bddBelow
    refine Integrable.of_bound h_meas.aestronglyMeasurable (max |C| |c|)
      (Eventually.of_forall fun ω₀ ↦ ?_)
    have hval : F x (S.sketchMatrix ω₀) = ψ (S.activeSet ω₀) := congrFun h_eq ω₀
    rw [hval, Real.norm_eq_abs, abs_le]
    have hmem : ψ (S.activeSet ω₀) ∈ Set.range ψ := ⟨_, rfl⟩
    exact ⟨by linarith [hc hmem, neg_abs_le c, le_max_right |C| |c|],
      by linarith [hC hmem, le_abs_self C, le_max_left |C| |c|]⟩

private lemma integral_skgd_step_sub_add {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ)
    (G : EuclideanSpace ℝ ι → ℝ) (F₁ F₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ) :
    ∫ ω, (G (skgdIterate S g γ x₀ ω t) -
        F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) +
        F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)))
        ∂skgdTrajectoryMeasure μ₀ =
      (∫ ω, G (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
        (∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
          ∂skgdTrajectoryMeasure μ₀) +
        (∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
          ∂skgdTrajectoryMeasure μ₀) := by
  have hint0 := integrable_comp_skgdIterate S g γ x₀ t G
  have hint1 := integrable_skgd_step_sketchMatrix S g γ x₀ t F₁
  have hint2 := integrable_skgd_step_sketchMatrix S g γ x₀ t F₂
  have h_add :
      ∫ ω, (G (skgdIterate S g γ x₀ ω t) -
          F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) +
          F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)))
          ∂skgdTrajectoryMeasure μ₀ =
        (∫ ω, (G (skgdIterate S g γ x₀ ω t) -
            F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)))
            ∂skgdTrajectoryMeasure μ₀) +
          (∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) :=
    integral_add (hint0.sub hint1) hint2
  have h_sub :
      ∫ ω, (G (skgdIterate S g γ x₀ ω t) -
          F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)))
          ∂skgdTrajectoryMeasure μ₀ =
        (∫ ω, G (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
          (∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) :=
    integral_sub hint0 hint1
  rw [h_add, h_sub]

private lemma integral_skgd_comp_sub_add {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ)
    (G₀ G₁ G₂ : EuclideanSpace ℝ ι → ℝ) :
    (∫ ω, G₀ (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
        (∫ ω, G₁ (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) +
        (∫ ω, G₂ (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) =
      ∫ ω, (G₀ (skgdIterate S g γ x₀ ω t) -
          G₁ (skgdIterate S g γ x₀ ω t) +
          G₂ (skgdIterate S g γ x₀ ω t)) ∂skgdTrajectoryMeasure μ₀ := by
  have hint0 := integrable_comp_skgdIterate S g γ x₀ t G₀
  have hint1 := integrable_comp_skgdIterate S g γ x₀ t G₁
  have hint2 := integrable_comp_skgdIterate S g γ x₀ t G₂
  have h_add :
      ∫ ω, (G₀ (skgdIterate S g γ x₀ ω t) -
          G₁ (skgdIterate S g γ x₀ ω t) +
          G₂ (skgdIterate S g γ x₀ ω t)) ∂skgdTrajectoryMeasure μ₀ =
        (∫ ω, (G₀ (skgdIterate S g γ x₀ ω t) -
            G₁ (skgdIterate S g γ x₀ ω t)) ∂skgdTrajectoryMeasure μ₀) +
          (∫ ω, G₂ (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) :=
    integral_add (hint0.sub hint1) hint2
  have h_sub :
      ∫ ω, (G₀ (skgdIterate S g γ x₀ ω t) -
          G₁ (skgdIterate S g γ x₀ ω t)) ∂skgdTrajectoryMeasure μ₀ =
        (∫ ω, G₀ (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
          (∫ ω, G₁ (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) :=
    integral_sub hint0 hint1
  rw [h_add, h_sub]

private lemma exists_unit_eigenvector_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ u : n → ℝ, dotProduct u u = 1 ∧ dotProduct u (A *ᵥ u) = hA.maxEigenvalue := by
  obtain ⟨r, hr⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
  set u : n → ℝ := ⇑(hA.eigenvectorBasis r)
  have hu_norm : dotProduct u u = 1 := by
    have h1 := hA.eigenvectorBasis.norm_eq_one r
    have h2 : dotProduct u u = ‖hA.eigenvectorBasis r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, dotProduct, Real.norm_eq_abs, sq]
    rw [h2, h1, one_pow]
  exact ⟨u, hu_norm, by
    rw [← hr, hA.mulVec_eigenvectorBasis r, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]⟩

end StepExpectationHelpers

/-! ### Strongly convex convergence -/

section StronglyConvex

/-- Every differentiable `μ`-strongly convex function (`μ > 0`) on `EuclideanSpace ℝ ι` admits a
unique global minimizer. -/
theorem existsUnique_globalMin_of_isStronglyConvexDiff
    {ι : Type*} [Fintype ι] {μ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hsc : IsStronglyConvexDiff μ f g) :
    ∃! xStar : EuclideanSpace ℝ ι, IsGlobalMin f xStar := by
  obtain ⟨hμ, hfderiv, hsc_ineq⟩ := isStronglyConvexDiff_iff.1 hsc
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hfderiv x).continuousAt
  set R : ℝ := max 1 ((2 * ‖g 0‖ + 2) / μ)
  have hR_ge_one : 1 ≤ R := le_max_left 1 _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hmem0 : (0 : EuclideanSpace ℝ ι) ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R :=
    Metric.mem_closedBall_self hR_pos.le
  obtain ⟨xStar, -, hxStar_ball⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_isMinOn ⟨0, hmem0⟩
      hcont.continuousOn
  have hxStar_min : IsGlobalMin f xStar := by
    rw [isGlobalMin_iff]
    intro x _
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
    · exact hxStar_ball hx
    · have hnorm_gt : R < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hnorm_gt_one : 1 < ‖x‖ := hR_ge_one.trans_lt hnorm_gt
      have hnorm_gt_bound : (2 * ‖g 0‖ + 2) / μ < ‖x‖ := (le_max_right 1 _).trans_lt hnorm_gt
      have hlin_gt : 1 < (μ / 2) * ‖x‖ - ‖g 0‖ := by
        have h1 := (div_lt_iff₀ hμ).1 hnorm_gt_bound
        linarith
      have hquad_pos : 0 < (μ / 2) * ‖x‖ ^ 2 - ‖g 0‖ * ‖x‖ := by
        have hfac : (μ / 2) * ‖x‖ ^ 2 - ‖g 0‖ * ‖x‖ = ‖x‖ * ((μ / 2) * ‖x‖ - ‖g 0‖) := by ring
        rw [hfac]
        nlinarith
      have hsc_x := hsc_ineq x 0
      simp only [sub_zero] at hsc_x
      have hcs : -⟪g 0, x⟫ ≤ ‖g 0‖ * ‖x‖ := (neg_le_abs _).trans (abs_real_inner_le_norm (g 0) x)
      have hf0_lt : f 0 < f x := by linarith
      exact (hxStar_ball hmem0).trans hf0_lt.le
  refine ⟨xStar, hxStar_min, fun y hy ↦ ?_⟩
  have hfy_le : f y ≤ f xStar := hy.le xStar
  have hfx_le : f xStar ≤ f y := hxStar_min.le y
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMin (isGlobalMin_iff.1 hxStar_min) y
  have hnorm_sq_nonpos : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_eq : ‖y - xStar‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm hnorm_sq_nonpos (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_eq)

variable {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω₀]
variable {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]

private lemma skgd_stronglyConvex_step
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) {μ : ℝ} (hsc : IsStronglyConvexDiff μ f g)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / keySmoothnessConst L hf.posSemidef S)
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
      (1 - γ * μ) * ∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ := by
  have hμ : 0 < μ := (isStronglyConvexDiff_iff.1 hsc).1
  set L_P : ℝ := keySmoothnessConst L hf.posSemidef S
  have hLP_nonneg : 0 ≤ L_P := keySmoothnessConst_nonneg L hf.posSemidef S
  have hγLP : γ * L_P ≤ 1 := by
    rcases hLP_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact zero_le_one
    · exact (le_div_iff₀ hpos).1 hγ
  let G : EuclideanSpace ℝ ι → ℝ := fun x ↦ ‖x - xStar‖ ^ 2
  let F₁ : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ := fun x M ↦
    2 * γ * ⟪WithLp.toLp 2 (M *ᵥ (g x).ofLp), x - xStar⟫
  let F₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ := fun x M ↦
    γ ^ 2 * ‖WithLp.toLp 2 (M *ᵥ (g x).ofLp)‖ ^ 2
  have h_expand :
      (fun ω : ℕ → Ω₀ ↦ ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2) =
        fun ω : ℕ → Ω₀ ↦
          G (skgdIterate S g γ x₀ ω t) -
            F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) +
            F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) := by
    ext ω
    rw [skgdIterate_succ]
    exact norm_sub_step_sq_expand _ _ xStar γ
  have h_int_split :
      ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ =
        (∫ ω, G (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
          (∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) +
          (∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) := by
    rw [h_expand]
    exact integral_skgd_step_sub_add S g γ x₀ t G F₁ F₂
  have h_step1 :
      ∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) ∂skgdTrajectoryMeasure μ₀ =
        ∫ ω, 2 * γ * ⟪g (skgdIterate S g γ x₀ ω t), skgdIterate S g γ x₀ ω t - xStar⟫
          ∂skgdTrajectoryMeasure μ₀ := by
    rw [integral_skgd_step_sketchMatrix]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp [F₁]
    rw [integral_const_mul, S.integral_inner_sketchMatrix]
  have h_step2 :
      ∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) ∂skgdTrajectoryMeasure μ₀ ≤
        ∫ ω, γ ^ 2 * (2 * L_P * (f (skgdIterate S g γ x₀ ω t) - f xStar))
          ∂skgdTrajectoryMeasure μ₀ := by
    rw [integral_skgd_step_sketchMatrix]
    refine integral_mono
      (integrable_comp_skgdIterate S g γ x₀ t fun x ↦ ∫ ω₀, F₂ x (S.sketchMatrix ω₀) ∂μ₀)
      (integrable_comp_skgdIterate S g γ x₀ t fun x ↦ γ ^ 2 * (2 * L_P * (f x - f xStar)))
      fun ω ↦ ?_
    dsimp [F₂]
    rw [integral_const_mul]
    have hmom := lem_secondMoment_of_isGlobalMin hf hmin S (skgdIterate S g γ x₀ ω t)
    exact mul_le_mul_of_nonneg_left (hmom.1.trans_le hmom.2) (sq_nonneg γ)
  have h_ptwise : ∀ x : EuclideanSpace ℝ ι,
      ‖x - xStar‖ ^ 2 - 2 * γ * ⟪g x, x - xStar⟫ + γ ^ 2 * (2 * L_P * (f x - f xStar)) ≤
        (1 - γ * μ) * ‖x - xStar‖ ^ 2 := by
    intro x
    have hf_nn : 0 ≤ f x - f xStar := sub_nonneg.2 (hmin.le x)
    have hγf_nn : 0 ≤ 2 * γ * (f x - f xStar) := mul_nonneg (by positivity) hf_nn
    have hsc_x := (isStronglyConvexDiff_iff.1 hsc).2.2 xStar x
    have hinner_rev : ⟪g x, xStar - x⟫ = -⟪g x, x - xStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    have hnorm_rev : ‖xStar - x‖ ^ 2 = ‖x - xStar‖ ^ 2 := by rw [norm_sub_rev]
    rw [hinner_rev, hnorm_rev] at hsc_x
    have hquad_bound :
        γ ^ 2 * (2 * L_P * (f x - f xStar)) ≤ 2 * γ * (f x - f xStar) := by
      have hfac : γ ^ 2 * (2 * L_P * (f x - f xStar)) =
          (γ * L_P) * (2 * γ * (f x - f xStar)) := by ring
      rw [hfac]
      nlinarith [hγLP, hγf_nn]
    have h_inner_bound :
        γ * μ * ‖x - xStar‖ ^ 2 ≤
          2 * γ * (⟪g x, x - xStar⟫ - (f x - f xStar)) := by
      have hdiv : ‖x - xStar‖ ^ 2 ≤ (⟪g x, x - xStar⟫ - (f x - f xStar)) / (μ / 2) :=
        (le_div_iff₀' (half_pos hμ)).2 (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hγ0.le hμ.le)
      have hrhs : (γ * μ) * ((⟪g x, x - xStar⟫ - (f x - f xStar)) / (μ / 2)) =
          2 * γ * (⟪g x, x - xStar⟫ - (f x - f xStar)) := by
        field_simp [hμ.ne']
      rwa [hrhs] at hmul
    linarith
  have hint0 := integrable_comp_skgdIterate S g γ x₀ t fun x ↦ ‖x - xStar‖ ^ 2
  have hint_inner := integrable_comp_skgdIterate S g γ x₀ t fun x ↦ 2 * γ * ⟪g x, x - xStar⟫
  have hint_quad :=
    integrable_comp_skgdIterate S g γ x₀ t fun x ↦ γ ^ 2 * (2 * L_P * (f x - f xStar))
  calc ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀
      ≤ (∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) -
          (∫ ω, 2 * γ * ⟪g (skgdIterate S g γ x₀ ω t), skgdIterate S g γ x₀ ω t - xStar⟫
            ∂skgdTrajectoryMeasure μ₀) +
          (∫ ω, γ ^ 2 * (2 * L_P * (f (skgdIterate S g γ x₀ ω t) - f xStar))
            ∂skgdTrajectoryMeasure μ₀) := by
        linarith [h_int_split, h_step1, h_step2]
    _ = ∫ ω, (‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 -
          2 * γ * ⟪g (skgdIterate S g γ x₀ ω t), skgdIterate S g γ x₀ ω t - xStar⟫ +
          γ ^ 2 * (2 * L_P * (f (skgdIterate S g γ x₀ ω t) - f xStar)))
          ∂skgdTrajectoryMeasure μ₀ :=
        integral_skgd_comp_sub_add S g γ x₀ t (fun x ↦ ‖x - xStar‖ ^ 2)
          (fun x ↦ 2 * γ * ⟪g x, x - xStar⟫) (fun x ↦ γ ^ 2 * (2 * L_P * (f x - f xStar)))
    _ ≤ ∫ ω, (1 - γ * μ) * ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2
          ∂skgdTrajectoryMeasure μ₀ :=
        integral_mono ((hint0.sub hint_inner).add hint_quad) (hint0.const_mul (1 - γ * μ))
          fun ω ↦ h_ptwise (skgdIterate S g γ x₀ ω t)
    _ = (1 - γ * μ) * ∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ :=
        integral_const_mul _ _

/-- Linear convergence of SkGD for `μ`-strongly convex, `L`-matrix-smooth objectives with stepsize
`0 < γ ≤ 1 / L_P`: `𝔼[‖x^k - x*‖^2] ≤ (1 - γ μ)^k ‖x^0 - x*‖^2`. -/
theorem thm_rcdStronglyConvex
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) {μ : ℝ} (hsc : IsStronglyConvexDiff μ f g)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / keySmoothnessConst L hf.posSemidef S)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    ∫ ω, ‖skgdIterate S g γ x₀ ω k - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
      (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  rcases eq_or_ne x₀ xStar with rfl | hx₀
  · have hg : g x₀ = 0 := grad_eq_zero_of_isMatrixSmooth_of_isGlobalMin hf hmin
    have h_zero : (fun ω : ℕ → Ω₀ ↦ ‖skgdIterate S g γ x₀ ω k - x₀‖ ^ 2) = fun _ ↦ 0 := by
      ext ω
      rw [skgdIterate_eq_of_grad_eq_zero S g γ hg ω k]
      simp
    rw [h_zero, integral_zero]
    simp
  · have hnorm_pos : 0 < ‖x₀ - xStar‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx₀))
    have hstep0 := skgd_stronglyConvex_step hf hsc hmin S hγ0 hγ x₀ 0
    have hinit : ∫ ω, ‖skgdIterate S g γ x₀ ω 0 - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ =
        ‖x₀ - xStar‖ ^ 2 := by
      simp [skgdIterate_zero]
    have hnonneg_step1 :
        0 ≤ ∫ ω, ‖skgdIterate S g γ x₀ ω 1 - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hinit] at hstep0
    have h1m_nonneg : 0 ≤ 1 - γ * μ :=
      nonneg_of_mul_nonneg_left (hnonneg_step1.trans hstep0) hnorm_pos
    induction k with
    | zero =>
        rw [hinit, pow_zero, one_mul]
    | succ t ih =>
        calc ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀
            ≤ (1 - γ * μ) *
                ∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ :=
              skgd_stronglyConvex_step hf hsc hmin S hγ0 hγ x₀ t
          _ ≤ (1 - γ * μ) * ((1 - γ * μ) ^ t * ‖x₀ - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih h1m_nonneg
          _ = (1 - γ * μ) ^ (t + 1) * ‖x₀ - xStar‖ ^ 2 := by
              rw [pow_succ]
              ring

end StronglyConvex

/-! ### General convex convergence -/

section Convex

variable {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}

/-- Ergodic average iterate `x̄^T = (1 / (T + 1)) ∑_{t = 0}^T x^t` of SkGD. -/
def skgdErgodicAvg (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) : EuclideanSpace ℝ ι :=
  ((1 : ℝ) / ((T : ℝ) + 1)) • ∑ t ∈ Finset.range (T + 1), skgdIterate S g γ x₀ ω t

/-- Defining formula for `skgdErgodicAvg`. -/
theorem skgdErgodicAvg_def (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    skgdErgodicAvg S g γ x₀ ω T =
      ((1 : ℝ) / ((T : ℝ) + 1)) • ∑ t ∈ Finset.range (T + 1), skgdIterate S g γ x₀ ω t := by
  unfold skgdErgodicAvg; rfl

/-- Evaluation lemma for `skgdErgodicAvg`. -/
@[simp, grind =]
theorem skgdErgodicAvg_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    skgdErgodicAvg S g γ x₀ ω T =
      ((1 : ℝ) / ((T : ℝ) + 1)) • ∑ t ∈ Finset.range (T + 1), skgdIterate S g γ x₀ ω t := by
  unfold skgdErgodicAvg; rfl

private def skgdBoundedHistoryIterate
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (N : ℕ) (h : Fin N → Finset ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | t + 1 =>
      let xt := skgdBoundedHistoryIterate S g γ x₀ N h t
      if ht : t < N then
        xt - γ • WithLp.toLp 2 (S.sketchMatrixOfSet (h ⟨t, ht⟩) *ᵥ (g xt).ofLp)
      else xt

private lemma skgdIterate_eq_skgdBoundedHistoryIterate
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (N t : ℕ) (ht : t ≤ N) :
    skgdIterate S g γ x₀ ω t =
      skgdBoundedHistoryIterate S g γ x₀ N (fun k : Fin N ↦ S.activeSet (ω k.1)) t := by
  induction t with
  | zero =>
      rw [skgdIterate_zero]
      unfold skgdBoundedHistoryIterate
      rfl
  | succ t ih =>
      have ht_lt : t < N := Nat.lt_of_succ_le ht
      rw [skgdIterate_succ, ih ht_lt.le]
      conv_rhs => unfold skgdBoundedHistoryIterate
      rw [dite_eq_left ht_lt, S.sketchMatrix_eq_sketchMatrixOfSet (ω t)]

variable [Nonempty ι] [IsProbabilityMeasure μ₀]

private lemma skgd_convex_step
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) (hconv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / (2 * keySmoothnessConst L hf.posSemidef S))
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    γ * ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀ ≤
      ∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ -
        ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ := by
  set L_P : ℝ := keySmoothnessConst L hf.posSemidef S
  have hLP_nonneg : 0 ≤ L_P := keySmoothnessConst_nonneg L hf.posSemidef S
  have h2γLP : γ * (2 * L_P) ≤ 1 := by
    rcases hLP_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, mul_zero]
      exact zero_le_one
    · exact (le_div_iff₀ (by positivity)).1 hγ
  let G : EuclideanSpace ℝ ι → ℝ := fun x ↦ ‖x - xStar‖ ^ 2
  let F₁ : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ := fun x M ↦
    2 * γ * ⟪WithLp.toLp 2 (M *ᵥ (g x).ofLp), x - xStar⟫
  let F₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ := fun x M ↦
    γ ^ 2 * ‖WithLp.toLp 2 (M *ᵥ (g x).ofLp)‖ ^ 2
  have h_expand :
      (fun ω : ℕ → Ω₀ ↦ ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2) =
        fun ω : ℕ → Ω₀ ↦
          G (skgdIterate S g γ x₀ ω t) -
            F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) +
            F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) := by
    ext ω
    rw [skgdIterate_succ]
    exact norm_sub_step_sq_expand _ _ xStar γ
  have h_int_split :
      ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ =
        (∫ ω, G (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
          (∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) +
          (∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) := by
    rw [h_expand]
    exact integral_skgd_step_sub_add S g γ x₀ t G F₁ F₂
  have h_step1 :
      ∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) ∂skgdTrajectoryMeasure μ₀ =
        ∫ ω, 2 * γ * ⟪g (skgdIterate S g γ x₀ ω t), skgdIterate S g γ x₀ ω t - xStar⟫
          ∂skgdTrajectoryMeasure μ₀ := by
    rw [integral_skgd_step_sketchMatrix]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp [F₁]
    rw [integral_const_mul, S.integral_inner_sketchMatrix]
  have h_step2 :
      ∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) ∂skgdTrajectoryMeasure μ₀ ≤
        ∫ ω, γ ^ 2 * (2 * L_P * (f (skgdIterate S g γ x₀ ω t) - f xStar))
          ∂skgdTrajectoryMeasure μ₀ := by
    rw [integral_skgd_step_sketchMatrix]
    refine integral_mono
      (integrable_comp_skgdIterate S g γ x₀ t fun x ↦ ∫ ω₀, F₂ x (S.sketchMatrix ω₀) ∂μ₀)
      (integrable_comp_skgdIterate S g γ x₀ t fun x ↦ γ ^ 2 * (2 * L_P * (f x - f xStar)))
      fun ω ↦ ?_
    dsimp [F₂]
    rw [integral_const_mul]
    have hmom := lem_secondMoment_of_isGlobalMin hf hmin S (skgdIterate S g γ x₀ ω t)
    exact mul_le_mul_of_nonneg_left (hmom.1.trans_le hmom.2) (sq_nonneg γ)
  have h_ptwise : ∀ x : EuclideanSpace ℝ ι,
      ‖x - xStar‖ ^ 2 - 2 * γ * ⟪g x, x - xStar⟫ + γ ^ 2 * (2 * L_P * (f x - f xStar)) ≤
        ‖x - xStar‖ ^ 2 - γ * (f x - f xStar) := by
    intro x
    have hf_nn : 0 ≤ f x - f xStar := sub_nonneg.2 (hmin.le x)
    have hγf_nn : 0 ≤ γ * (f x - f xStar) := mul_nonneg hγ0.le hf_nn
    have hconv_x := hconv.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt x) xStar
    have hinner_rev : ⟪g x, xStar - x⟫ = -⟪g x, x - xStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hinner_rev] at hconv_x
    have h1 : 2 * γ * (f x - f xStar) ≤ 2 * γ * ⟪g x, x - xStar⟫ :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : γ ^ 2 * (2 * L_P * (f x - f xStar)) ≤ γ * (f x - f xStar) := by
      have hfac : γ ^ 2 * (2 * L_P * (f x - f xStar)) =
          (γ * (2 * L_P)) * (γ * (f x - f xStar)) := by ring
      rw [hfac]
      nlinarith [h2γLP, hγf_nn]
    linarith
  have hint0 := integrable_comp_skgdIterate S g γ x₀ t fun x ↦ ‖x - xStar‖ ^ 2
  have hint_inner := integrable_comp_skgdIterate S g γ x₀ t fun x ↦ 2 * γ * ⟪g x, x - xStar⟫
  have hint_quad :=
    integrable_comp_skgdIterate S g γ x₀ t fun x ↦ γ ^ 2 * (2 * L_P * (f x - f xStar))
  have hint_subobj := integrable_comp_skgdIterate S g γ x₀ t fun x ↦ f x - f xStar
  have h_chain :
      ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
        (∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) -
          γ * ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀ := by
    calc ∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀
        ≤ (∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) -
            (∫ ω, 2 * γ * ⟪g (skgdIterate S g γ x₀ ω t), skgdIterate S g γ x₀ ω t - xStar⟫
              ∂skgdTrajectoryMeasure μ₀) +
            (∫ ω, γ ^ 2 * (2 * L_P * (f (skgdIterate S g γ x₀ ω t) - f xStar))
              ∂skgdTrajectoryMeasure μ₀) := by
          linarith [h_int_split, h_step1, h_step2]
      _ = ∫ ω, (‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 -
            2 * γ * ⟪g (skgdIterate S g γ x₀ ω t), skgdIterate S g γ x₀ ω t - xStar⟫ +
            γ ^ 2 * (2 * L_P * (f (skgdIterate S g γ x₀ ω t) - f xStar)))
            ∂skgdTrajectoryMeasure μ₀ :=
          integral_skgd_comp_sub_add S g γ x₀ t (fun x ↦ ‖x - xStar‖ ^ 2)
            (fun x ↦ 2 * γ * ⟪g x, x - xStar⟫) (fun x ↦ γ ^ 2 * (2 * L_P * (f x - f xStar)))
      _ ≤ ∫ ω, (‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 -
            γ * (f (skgdIterate S g γ x₀ ω t) - f xStar)) ∂skgdTrajectoryMeasure μ₀ :=
          integral_mono ((hint0.sub hint_inner).add hint_quad)
            (hint0.sub (hint_subobj.const_mul γ))
            fun ω ↦ h_ptwise (skgdIterate S g γ x₀ ω t)
      _ = (∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) -
            γ * ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀ := by
          rw [integral_sub hint0 (hint_subobj.const_mul γ), integral_const_mul]
  linarith

omit [Nonempty ι] in
private lemma integrable_sub_ergodicAvg
    (f : EuclideanSpace ℝ ι → ℝ) {xStar : EuclideanSpace ℝ ι}
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (T : ℕ) :
    Integrable (fun ω : ℕ → Ω₀ ↦ f (skgdErgodicAvg S g γ x₀ ω T) - f xStar)
      (skgdTrajectoryMeasure μ₀) := by
  let ψ : (Fin (T + 1) → Finset ι) → ℝ := fun h ↦
    f (((1 : ℝ) / ((T : ℝ) + 1)) •
      ∑ t ∈ Finset.range (T + 1),
        (skgdBoundedHistoryIterate S g γ x₀ (T + 1) h t : EuclideanSpace ℝ ι)) - f xStar
  have h_eq : (fun ω : ℕ → Ω₀ ↦ f (skgdErgodicAvg S g γ x₀ ω T) - f xStar) =
      ψ ∘ fun ω : ℕ → Ω₀ ↦ fun k : Fin (T + 1) ↦ S.activeSet (ω k.1) := by
    ext ω
    simp only [Function.comp_apply, ψ, skgdErgodicAvg_apply]
    refine congrArg (fun v : EuclideanSpace ℝ ι ↦ f (((1 : ℝ) / ((T : ℝ) + 1)) • v) - f xStar) ?_
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact skgdIterate_eq_skgdBoundedHistoryIterate S g γ x₀ ω (T + 1) t
      (Nat.le_of_lt (Finset.mem_range.1 ht))
  have h_meas : Measurable
      (fun ω : ℕ → Ω₀ ↦ f (skgdErgodicAvg S g γ x₀ ω T) - f xStar) := by
    rw [h_eq]
    exact (measurable_of_countable ψ).comp
      (Measurable.of_eval fun k : Fin (T + 1) ↦
        (measurable_activeSet S).comp (measurable_pi_apply k.1))
  have hfin : (Set.range ψ).Finite := Set.finite_range _
  obtain ⟨C, hC⟩ := hfin.bddAbove
  obtain ⟨c, hc⟩ := hfin.bddBelow
  refine Integrable.of_bound h_meas.aestronglyMeasurable (max |C| |c|)
    (Eventually.of_forall fun ω ↦ ?_)
  have hval : f (skgdErgodicAvg S g γ x₀ ω T) - f xStar =
      ψ (fun k : Fin (T + 1) ↦ S.activeSet (ω k.1)) := congrFun h_eq ω
  rw [hval, Real.norm_eq_abs, abs_le]
  have hmem : ψ (fun k : Fin (T + 1) ↦ S.activeSet (ω k.1)) ∈ Set.range ψ := ⟨_, rfl⟩
  exact ⟨by linarith [hc hmem, neg_abs_le c, le_max_right |C| |c|],
    by linarith [hC hmem, le_abs_self C, le_max_left |C| |c|]⟩

/-- Sublinear `𝒪(1 / (γ (T + 1)))` ergodic convergence of SkGD for convex, `L`-matrix-smooth
objectives with stepsize `0 < γ ≤ 1 / (2 L_P)`:
`𝔼[f(x̄^T) - f(x*)] ≤ ‖x^0 - x*‖^2 / (γ (T + 1))`. -/
theorem thm_rcdConvex
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) (hconv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / (2 * keySmoothnessConst L hf.posSemidef S))
    (x₀ : EuclideanSpace ℝ ι) (T : ℕ) :
    ∫ ω, (f (skgdErgodicAvg S g γ x₀ ω T) - f xStar) ∂skgdTrajectoryMeasure μ₀ ≤
      ‖x₀ - xStar‖ ^ 2 / (γ * ((T : ℝ) + 1)) := by
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have h_sum_step :
      γ * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀ ≤
        ‖x₀ - xStar‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range (T + 1),
          γ * ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀
        ≤ ∑ t ∈ Finset.range (T + 1),
            ((∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) -
              (∫ ω, ‖skgdIterate S g γ x₀ ω (t + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀)) :=
          Finset.sum_le_sum fun t _ ↦ skgd_convex_step hf hconv hmin S hγ0 hγ x₀ t
      _ = (∫ ω, ‖skgdIterate S g γ x₀ ω 0 - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) -
            (∫ ω, ‖skgdIterate S g γ x₀ ω (T + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) :=
          Finset.sum_range_sub'
            (fun t : ℕ ↦ ∫ ω, ‖skgdIterate S g γ x₀ ω t - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀)
            (T + 1)
      _ ≤ ‖x₀ - xStar‖ ^ 2 := by
          have h0 : ∫ ω, ‖skgdIterate S g γ x₀ ω 0 - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ =
              ‖x₀ - xStar‖ ^ 2 := by simp [skgdIterate_zero]
          have hnonneg :
              0 ≤ ∫ ω, ‖skgdIterate S g γ x₀ ω (T + 1) - xStar‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ :=
            integral_nonneg fun _ ↦ sq_nonneg _
          linarith
  have h_jensen : ∀ ω : ℕ → Ω₀,
      f (skgdErgodicAvg S g γ x₀ ω T) - f xStar ≤
        ((1 : ℝ) / ((T : ℝ) + 1)) *
          ∑ t ∈ Finset.range (T + 1), (f (skgdIterate S g γ x₀ ω t) - f xStar) := by
    intro ω
    have hw_nn : ∀ t ∈ Finset.range (T + 1), (0 : ℝ) ≤ (1 : ℝ) / ((T : ℝ) + 1) :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _t ∈ Finset.range (T + 1), ((1 : ℝ) / ((T : ℝ) + 1)) = 1 := by
      simp [Finset.sum_const, Finset.card_range, Nat.cast_add, Nat.cast_one, hT1_pos.ne']
    have hx_mem : ∀ t ∈ Finset.range (T + 1), skgdIterate S g γ x₀ ω t ∈ (Set.univ : Set _) :=
      fun _ _ ↦ Set.mem_univ _
    have hj := hconv.map_sum_le hw_nn hw_sum hx_mem
    have havg_eq :
        ∑ t ∈ Finset.range (T + 1), ((1 : ℝ) / ((T : ℝ) + 1)) • skgdIterate S g γ x₀ ω t =
          skgdErgodicAvg S g γ x₀ ω T := by
      rw [skgdErgodicAvg_apply, Finset.smul_sum]
    rw [havg_eq] at hj
    simp only [smul_eq_mul] at hj
    have hconst_sum :
        ∑ _t ∈ Finset.range (T + 1), ((1 : ℝ) / ((T : ℝ) + 1)) * f xStar = f xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have h_diff_sum :
        ∑ t ∈ Finset.range (T + 1), ((1 : ℝ) / ((T : ℝ) + 1)) * f (skgdIterate S g γ x₀ ω t) -
          f xStar =
          ((1 : ℝ) / ((T : ℝ) + 1)) *
            ∑ t ∈ Finset.range (T + 1), (f (skgdIterate S g γ x₀ ω t) - f xStar) := by
      conv_lhs => rw [← hconst_sum]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    linarith
  have hint_iter : ∀ t ∈ Finset.range (T + 1),
      Integrable (fun ω : ℕ → Ω₀ ↦ f (skgdIterate S g γ x₀ ω t) - f xStar)
        (skgdTrajectoryMeasure μ₀) :=
    fun t _ ↦ integrable_comp_skgdIterate S g γ x₀ t fun x ↦ f x - f xStar
  have hint_rhs : Integrable
      (fun ω : ℕ → Ω₀ ↦
        ((1 : ℝ) / ((T : ℝ) + 1)) *
          ∑ t ∈ Finset.range (T + 1), (f (skgdIterate S g γ x₀ ω t) - f xStar))
      (skgdTrajectoryMeasure μ₀) :=
    (integrable_finsetSum _ hint_iter).const_mul _
  have h_int_jensen :
      ∫ ω, (f (skgdErgodicAvg S g γ x₀ ω T) - f xStar) ∂skgdTrajectoryMeasure μ₀ ≤
        ((1 : ℝ) / ((T : ℝ) + 1)) *
          ∑ t ∈ Finset.range (T + 1),
            ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀ := by
    calc ∫ ω, (f (skgdErgodicAvg S g γ x₀ ω T) - f xStar) ∂skgdTrajectoryMeasure μ₀
        ≤ ∫ ω, ((1 : ℝ) / ((T : ℝ) + 1)) *
            ∑ t ∈ Finset.range (T + 1), (f (skgdIterate S g γ x₀ ω t) - f xStar)
            ∂skgdTrajectoryMeasure μ₀ :=
          integral_mono (integrable_sub_ergodicAvg f S g γ x₀ T) hint_rhs h_jensen
      _ = ((1 : ℝ) / ((T : ℝ) + 1)) *
            ∑ t ∈ Finset.range (T + 1),
              ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀ := by
          rw [integral_const_mul, integral_finsetSum _ hint_iter]
  have h_prod :
      (γ * ((T : ℝ) + 1)) *
        ∫ ω, (f (skgdErgodicAvg S g γ x₀ ω T) - f xStar) ∂skgdTrajectoryMeasure μ₀ ≤
        ‖x₀ - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h_int_jensen (by positivity : 0 ≤ γ * ((T : ℝ) + 1))
    have hcancel :
        (γ * ((T : ℝ) + 1)) *
          (((1 : ℝ) / ((T : ℝ) + 1)) *
            ∑ t ∈ Finset.range (T + 1),
              ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀) =
          γ * ∑ t ∈ Finset.range (T + 1),
            ∫ ω, (f (skgdIterate S g γ x₀ ω t) - f xStar) ∂skgdTrajectoryMeasure μ₀ := by
      field_simp [hT1_pos.ne']
    rw [hcancel] at hmul
    exact hmul.trans h_sum_step
  exact (le_div_iff₀ (by positivity : 0 < γ * ((T : ℝ) + 1))).2 (by linarith)

/-- Iteration complexity of SkGD for convex, `L`-matrix-smooth objectives at stepsize
`γ = 1 / (2 L_P)`: if `T + 1 ≥ 2 L_P ‖x^0 - x*‖^2 / ε`, then `𝔼[f(x̄^T) - f(x*)] ≤ ε`. -/
theorem thm_rcdConvex_complexity
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) (hconv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (hLP : 0 < keySmoothnessConst L hf.posSemidef S)
    {γ : ℝ} (hγ : γ = 1 / (2 * keySmoothnessConst L hf.posSemidef S))
    (x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 2 * keySmoothnessConst L hf.posSemidef S * ‖x₀ - xStar‖ ^ 2 / ε ≤ (T : ℝ) + 1) :
    ∫ ω, (f (skgdErgodicAvg S g γ x₀ ω T) - f xStar) ∂skgdTrajectoryMeasure μ₀ ≤ ε := by
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hconv_bound := thm_rcdConvex hf hconv hmin S hγ0 hγ.le x₀ T
  refine hconv_bound.trans ?_
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [div_le_iff₀ (by positivity : 0 < γ * ((T : ℝ) + 1)), hγ]
  have hT' := (div_le_iff₀ hε).1 hT
  have hdiv :
      1 / (2 * keySmoothnessConst L hf.posSemidef S) * ((T : ℝ) + 1) =
        ((T : ℝ) + 1) / (2 * keySmoothnessConst L hf.posSemidef S) := by ring
  rw [hdiv, mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith

end Convex

/-! ### Nonconvex convergence -/

section Nonconvex

variable {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}

/-- Index `t ∈ {0, ..., T}` minimizing `‖g(x^t)‖^2` along a trajectory `ω`. -/
def skgdMinGradIndex (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) : ℕ :=
  Classical.choose
    (Finset.exists_min_image (Finset.range (T + 1))
      (fun t : ℕ ↦ ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2)
      Finset.nonempty_range_add_one)

/-- Best iterate `x̂^T = argmin_{t = 0, ..., T} ‖g(x^t)‖^2` of SkGD. -/
def skgdMinGradIterate (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) : EuclideanSpace ℝ ι :=
  skgdIterate S g γ x₀ ω (skgdMinGradIndex S g γ x₀ ω T)

/-- Defining formula for `skgdMinGradIterate`. -/
theorem skgdMinGradIterate_def (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    skgdMinGradIterate S g γ x₀ ω T =
      skgdIterate S g γ x₀ ω (skgdMinGradIndex S g γ x₀ ω T) := by
  unfold skgdMinGradIterate; rfl

/-- Evaluation lemma for `skgdMinGradIterate`. -/
@[simp, grind =]
theorem skgdMinGradIterate_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    skgdMinGradIterate S g γ x₀ ω T =
      skgdIterate S g γ x₀ ω (skgdMinGradIndex S g γ x₀ ω T) := by
  unfold skgdMinGradIterate; rfl

/-- `skgdMinGradIndex` lies in `Finset.range (T + 1)`. -/
theorem skgdMinGradIndex_mem (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    skgdMinGradIndex S g γ x₀ ω T ∈ Finset.range (T + 1) :=
  (Classical.choose_spec
    (Finset.exists_min_image (Finset.range (T + 1))
      (fun t : ℕ ↦ ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2)
      Finset.nonempty_range_add_one)).1

/-- Optimality of `skgdMinGradIterate`: `‖g(x̂^T)‖^2 ≤ ‖g(x^t)‖^2` for all `t ∈ range (T + 1)`. -/
theorem norm_grad_skgdMinGradIterate_sq_le (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ)
    {t : ℕ} (ht : t ∈ Finset.range (T + 1)) :
    ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ≤ ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 :=
  (Classical.choose_spec
    (Finset.exists_min_image (Finset.range (T + 1))
      (fun s : ℕ ↦ ‖g (skgdIterate S g γ x₀ ω s)‖ ^ 2)
      Finset.nonempty_range_add_one)).2 t ht

/-- Characterization of `‖g(x̂^T)‖^2` as the finite minimum `Finset.inf'` over `range (T + 1)`. -/
theorem norm_grad_skgdMinGradIterate_sq_eq_inf' (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 =
      (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one
        (fun t : ℕ ↦ ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2) :=
  le_antisymm
    (Finset.le_inf' _ _ fun _ ht ↦ norm_grad_skgdMinGradIterate_sq_le S g γ x₀ ω T ht)
    (Finset.inf'_le _ (skgdMinGradIndex_mem S g γ x₀ ω T))

variable [Nonempty ι] [IsProbabilityMeasure μ₀]

/-- Expected smoothness constant `L_M := λ_max(𝔼[C L C])` (`example_paper.tex:790–792`). -/
def expectedSmoothnessConst (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) : ℝ :=
  (S.expectedSketchSandwich_posSemidef hL).isHermitian.maxEigenvalue

/-- Defining formula for `expectedSmoothnessConst`. -/
theorem expectedSmoothnessConst_def (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    expectedSmoothnessConst L hL S =
      (S.expectedSketchSandwich_posSemidef hL).isHermitian.maxEigenvalue := by
  unfold expectedSmoothnessConst; rfl

/-- Evaluation lemma for `expectedSmoothnessConst`. -/
@[simp, grind =]
theorem expectedSmoothnessConst_apply (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    expectedSmoothnessConst L hL S =
      (S.expectedSketchSandwich_posSemidef hL).isHermitian.maxEigenvalue := by
  unfold expectedSmoothnessConst; rfl

/-- Nonnegativity of `expectedSmoothnessConst` for positive semidefinite `L`. -/
theorem expectedSmoothnessConst_nonneg (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    0 ≤ expectedSmoothnessConst L hL S := by
  have hpsd := S.expectedSketchSandwich_posSemidef hL
  exact (hpsd.eigenvalues_nonneg _).trans
    (hpsd.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι))

private lemma skgd_nonconvex_step
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) (S : UnbiasedCoordSketch ι Ω₀ μ₀) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / expectedSmoothnessConst L hf.posSemidef S)
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    (γ / 2) * ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
      ∫ ω, f (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀ -
        ∫ ω, f (skgdIterate S g γ x₀ ω (t + 1)) ∂skgdTrajectoryMeasure μ₀ := by
  set L_M : ℝ := expectedSmoothnessConst L hf.posSemidef S
  have hLM_nonneg : 0 ≤ L_M := expectedSmoothnessConst_nonneg L hf.posSemidef S
  have hγLM : γ * L_M ≤ 1 := by
    rcases hLM_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact zero_le_one
    · exact (le_div_iff₀ hpos).1 hγ
  let F₁ : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ := fun x M ↦
    γ * ⟪g x, WithLp.toLp 2 (M *ᵥ (g x).ofLp)⟫
  let F₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ := fun x M ↦
    (γ ^ 2 / 2) * dotProduct (M *ᵥ (g x).ofLp) (L *ᵥ (M *ᵥ (g x).ofLp))
  have h_ptwise_step : ∀ (x : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ),
      f (x - γ • WithLp.toLp 2 (M *ᵥ (g x).ofLp)) ≤ f x - F₁ x M + F₂ x M := by
    intro x M
    set y : EuclideanSpace ℝ ι := WithLp.toLp 2 (M *ᵥ (g x).ofLp)
    have hsm := hf.apply_sub_sub_inner_le (x - γ • y) x
    have hyx : (x - γ • y) - x = -(γ • y) := by simp
    have hinner : ⟪g x, (x - γ • y) - x⟫ = -γ * ⟪g x, y⟫ := by
      rw [hyx, inner_neg_right, inner_smul_right]
      ring
    have hvec : ((x - γ • y) - x).ofLp = -(γ • y.ofLp) := by
      rw [hyx]
      rfl
    have hquad : dotProduct ((x - γ • y) - x).ofLp (L *ᵥ ((x - γ • y) - x).ofLp) =
        γ ^ 2 * dotProduct y.ofLp (L *ᵥ y.ofLp) := by
      rw [hvec, mulVec_neg, mulVec_smul, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hinner, hquad] at hsm
    dsimp [F₁, F₂]
    linarith
  have hint_f_succ := integrable_comp_skgdIterate S g γ x₀ (t + 1) f
  have hint_f := integrable_comp_skgdIterate S g γ x₀ t f
  have hint1 := integrable_skgd_step_sketchMatrix S g γ x₀ t F₁
  have hint2 := integrable_skgd_step_sketchMatrix S g γ x₀ t F₂
  have h_int_ineq :
      ∫ ω, f (skgdIterate S g γ x₀ ω (t + 1)) ∂skgdTrajectoryMeasure μ₀ ≤
        (∫ ω, f (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
          (∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) +
          (∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
            ∂skgdTrajectoryMeasure μ₀) := by
    calc ∫ ω, f (skgdIterate S g γ x₀ ω (t + 1)) ∂skgdTrajectoryMeasure μ₀
        ≤ ∫ ω, (f (skgdIterate S g γ x₀ ω t) -
            F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) +
            F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)))
            ∂skgdTrajectoryMeasure μ₀ := by
          refine integral_mono hint_f_succ ((hint_f.sub hint1).add hint2) fun ω ↦ ?_
          rw [skgdIterate_succ]
          exact h_ptwise_step (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
      _ = (∫ ω, f (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
            (∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
              ∂skgdTrajectoryMeasure μ₀) +
            (∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t))
              ∂skgdTrajectoryMeasure μ₀) :=
          integral_skgd_step_sub_add S g γ x₀ t f F₁ F₂
  have h_step1 :
      ∫ ω, F₁ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) ∂skgdTrajectoryMeasure μ₀ =
        γ * ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ := by
    rw [integral_skgd_step_sketchMatrix, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp [F₁]
    rw [integral_const_mul]
    have hcomm :
        (fun ω₀ : Ω₀ ↦ ⟪g (skgdIterate S g γ x₀ ω t),
          WithLp.toLp 2 (S.sketchMatrix ω₀ *ᵥ (g (skgdIterate S g γ x₀ ω t)).ofLp)⟫) =
        fun ω₀ : Ω₀ ↦ ⟪WithLp.toLp 2 (S.sketchMatrix ω₀ *ᵥ (g (skgdIterate S g γ x₀ ω t)).ofLp),
          g (skgdIterate S g γ x₀ ω t)⟫ := by
      ext ω₀
      exact real_inner_comm _ _
    rw [hcomm, S.integral_inner_sketchMatrix, real_inner_self_eq_norm_sq]
  have h_step2 :
      ∫ ω, F₂ (skgdIterate S g γ x₀ ω t) (S.sketchMatrix (ω t)) ∂skgdTrajectoryMeasure μ₀ ≤
        (γ ^ 2 * L_M / 2) *
          ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ := by
    rw [integral_skgd_step_sketchMatrix, ← integral_const_mul]
    refine integral_mono
      (integrable_comp_skgdIterate S g γ x₀ t fun x ↦ ∫ ω₀, F₂ x (S.sketchMatrix ω₀) ∂μ₀)
      (integrable_comp_skgdIterate S g γ x₀ t fun x ↦ (γ ^ 2 * L_M / 2) * ‖g x‖ ^ 2)
      fun ω ↦ ?_
    set x := skgdIterate S g γ x₀ ω t
    dsimp [F₂]
    rw [integral_const_mul]
    have h_inner_bound :
        ∫ ω₀, dotProduct (S.sketchMatrix ω₀ *ᵥ (g x).ofLp)
          (L *ᵥ (S.sketchMatrix ω₀ *ᵥ (g x).ofLp)) ∂μ₀ ≤ L_M * ‖g x‖ ^ 2 := by
      rw [← S.dotProduct_expectedSketchSandwich_mulVec L (g x).ofLp]
      have hherm := (S.expectedSketchSandwich_posSemidef hf.posSemidef).isHermitian
      have h1 := hherm.dotProduct_le_maxEigenvalue_mul (g x).ofLp
      have hdot : dotProduct (g x).ofLp (g x).ofLp = ‖g x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hdot, ← expectedSmoothnessConst_def L hf.posSemidef S] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_left h_inner_bound (by positivity : 0 ≤ γ ^ 2 / 2)
    have hrhs_eq : (γ ^ 2 / 2) * (L_M * ‖g x‖ ^ 2) = (γ ^ 2 * L_M / 2) * ‖g x‖ ^ 2 := by ring
    rwa [hrhs_eq] at hmul
  have h_coeff : γ / 2 ≤ γ - γ ^ 2 * L_M / 2 := by
    have hdiff : γ - γ ^ 2 * L_M / 2 - γ / 2 = (γ / 2) * (1 - γ * L_M) := by ring
    have hprod_nn : 0 ≤ (γ / 2) * (1 - γ * L_M) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hγLM)
    linarith
  have hgnorm_nn :
      0 ≤ ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h1 :
      (γ - γ ^ 2 * L_M / 2) *
        ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
        ∫ ω, f (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀ -
          ∫ ω, f (skgdIterate S g γ x₀ ω (t + 1)) ∂skgdTrajectoryMeasure μ₀ := by
    linarith [h_int_ineq, h_step1, h_step2]
  exact (mul_le_mul_of_nonneg_right h_coeff hgnorm_nn).trans h1

omit [Nonempty ι] in
private lemma integrable_norm_grad_skgdMinGradIterate_sq
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (T : ℕ) :
    Integrable (fun ω : ℕ → Ω₀ ↦ ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2)
      (skgdTrajectoryMeasure μ₀) := by
  let ψ : (Fin (T + 1) → Finset ι) → ℝ := fun h ↦
    (Finset.range (T + 1)).inf' Finset.nonempty_range_add_one
      (fun t : ℕ ↦ ‖g (skgdBoundedHistoryIterate S g γ x₀ (T + 1) h t)‖ ^ 2)
  have h_eq : (fun ω : ℕ → Ω₀ ↦ ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2) =
      ψ ∘ fun ω : ℕ → Ω₀ ↦ fun k : Fin (T + 1) ↦ S.activeSet (ω k.1) := by
    ext ω
    simp only [Function.comp_apply, ψ, norm_grad_skgdMinGradIterate_sq_eq_inf']
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun t ht ↦ ?_
      rw [← skgdIterate_eq_skgdBoundedHistoryIterate S g γ x₀ ω (T + 1) t
        (Nat.le_of_lt (Finset.mem_range.1 ht))]
      exact Finset.inf'_le _ ht
    · refine Finset.le_inf' _ _ fun t ht ↦ ?_
      rw [skgdIterate_eq_skgdBoundedHistoryIterate S g γ x₀ ω (T + 1) t
        (Nat.le_of_lt (Finset.mem_range.1 ht))]
      exact Finset.inf'_le _ ht
  have h_meas : Measurable
      (fun ω : ℕ → Ω₀ ↦ ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2) := by
    rw [h_eq]
    exact (measurable_of_countable ψ).comp
      (Measurable.of_eval fun k : Fin (T + 1) ↦
        (measurable_activeSet S).comp (measurable_pi_apply k.1))
  refine Integrable.of_bound h_meas.aestronglyMeasurable (‖g x₀‖ ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := norm_grad_skgdMinGradIterate_sq_le S g γ x₀ ω T
    (Finset.mem_range.2 (Nat.zero_lt_succ T))
  rwa [skgdIterate_zero] at hle

/-- Sharper sublinear `𝒪(1 / (γ (T + 1)))` stationarity convergence of SkGD for lower-bounded,
`L`-matrix-smooth nonconvex objectives using `L_M = λ_max(𝔼[C L C]) ≤ L_P`
(`example_paper.tex:789–793`), with stepsize `0 < γ ≤ 1 / L_M`:
`𝔼[‖∇f(x̂^T)‖^2] ≤ 2 (f(x^0) - f*) / (γ (T + 1))`. -/
theorem thm_rcdNonconvex_of_L_M
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) {fStar : ℝ} (hlb : IsLowerBounded f fStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / expectedSmoothnessConst L hf.posSemidef S)
    (x₀ : EuclideanSpace ℝ ι) (T : ℕ) :
    ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
      2 * (f x₀ - fStar) / (γ * ((T : ℝ) + 1)) := by
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have h_sum_step :
      (γ / 2) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
        f x₀ - fStar := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range (T + 1),
          (γ / 2) * ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀
        ≤ ∑ t ∈ Finset.range (T + 1),
            ((∫ ω, f (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀) -
              (∫ ω, f (skgdIterate S g γ x₀ ω (t + 1)) ∂skgdTrajectoryMeasure μ₀)) :=
          Finset.sum_le_sum fun t _ ↦ skgd_nonconvex_step hf S hγ0 hγ x₀ t
      _ = (∫ ω, f (skgdIterate S g γ x₀ ω 0) ∂skgdTrajectoryMeasure μ₀) -
            (∫ ω, f (skgdIterate S g γ x₀ ω (T + 1)) ∂skgdTrajectoryMeasure μ₀) :=
          Finset.sum_range_sub'
            (fun t : ℕ ↦ ∫ ω, f (skgdIterate S g γ x₀ ω t) ∂skgdTrajectoryMeasure μ₀)
            (T + 1)
      _ ≤ f x₀ - fStar := by
          have h0 : ∫ ω, f (skgdIterate S g γ x₀ ω 0) ∂skgdTrajectoryMeasure μ₀ = f x₀ := by
            simp [skgdIterate_zero]
          have hlb_int :
              fStar ≤ ∫ ω, f (skgdIterate S g γ x₀ ω (T + 1)) ∂skgdTrajectoryMeasure μ₀ := by
            calc fStar = ∫ _ : ℕ → Ω₀, fStar ∂skgdTrajectoryMeasure μ₀ := by simp
              _ ≤ ∫ ω, f (skgdIterate S g γ x₀ ω (T + 1)) ∂skgdTrajectoryMeasure μ₀ :=
                  integral_mono (integrable_const fStar)
                    (integrable_comp_skgdIterate S g γ x₀ (T + 1) f)
                    fun ω ↦ (isLowerBounded_iff.1 hlb) (skgdIterate S g γ x₀ ω (T + 1))
          linarith
  have h_min_sum :
      ((T : ℝ) + 1) *
        ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
        ∑ t ∈ Finset.range (T + 1),
          ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ := by
    have h_term : ∀ t ∈ Finset.range (T + 1),
        ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
          ∫ ω, ‖g (skgdIterate S g γ x₀ ω t)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ := by
      intro t ht
      exact integral_mono
        (integrable_norm_grad_skgdMinGradIterate_sq S g γ x₀ T)
        (integrable_comp_skgdIterate S g γ x₀ t fun x ↦ ‖g x‖ ^ 2)
        fun ω ↦ norm_grad_skgdMinGradIterate_sq_le S g γ x₀ ω T ht
    have hsum := Finset.sum_le_sum h_term
    simp only [Finset.sum_const, Finset.card_range, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
      at hsum
    exact hsum
  have h_prod :
      (γ * ((T : ℝ) + 1)) *
        ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
        2 * (f x₀ - fStar) := by
    have hmul := mul_le_mul_of_nonneg_left h_min_sum (by positivity : 0 ≤ γ / 2)
    have h1 :
        (γ / 2) * (((T : ℝ) + 1) *
          ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀) ≤
          f x₀ - fStar :=
      hmul.trans h_sum_step
    linarith
  exact (le_div_iff₀ (by positivity : 0 < γ * ((T : ℝ) + 1))).2 (by linarith)

private lemma keySmoothnessConst_eq_zero_of_expectedSmoothnessConst_eq_zero
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (hLM0 : expectedSmoothnessConst L hL S = 0) :
    keySmoothnessConst L hL S = 0 := by
  have hCLC_psd := S.expectedSketchSandwich_posSemidef hL
  have hCLC_diag : ∀ j : ι, S.expectedSketchSandwich L j j = 0 := by
    intro j
    let e : ι → ℝ := Pi.single j 1
    have hnn := hCLC_psd.dotProduct_mulVec_nonneg e
    have hle := hCLC_psd.isHermitian.dotProduct_le_maxEigenvalue_mul e
    have hmax0 : hCLC_psd.isHermitian.maxEigenvalue = 0 := by
      simpa [expectedSmoothnessConst_def] using hLM0
    rw [hmax0, zero_mul] at hle
    simpa [e, dotProduct, mulVec, Pi.single_apply] using le_antisymm hle hnn
  have hL_diag : ∀ j : ι, L j j = 0 := by
    intro j
    have h1 : S.expectedSketchSandwich L j j = (S.prob j)⁻¹ * L j j := by
      rw [S.expectedSketchSandwich_apply L j j]
      have h_entry : ∀ ω : Ω₀,
          (S.sketchMatrix ω * L * S.sketchMatrix ω) j j = (S.coeff ω j) ^ 2 * L j j := fun ω ↦ by
        rw [S.sketchMatrix_def, Matrix.mul_assoc, diagonal_mul, mul_diagonal]; ring
      simp_rw [h_entry]
      rw [integral_mul_const, S.integral_coeff_sq j]
    rw [hCLC_diag j] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero (S.prob_pos j).ne')
  have hL_zero : L = 0 := by
    ext i j
    change L i j = 0
    have hquad_nonneg : ∀ t : ℝ, 0 ≤ 2 * t * L i j := by
      intro t
      let v : ι → ℝ := Pi.single i 1 + t • Pi.single j 1
      have hv := hL.dotProduct_mulVec_nonneg v
      rw [star_trivial] at hv
      have hexp : dotProduct v (L *ᵥ v) =
          L i i + t * L j i + t * L i j + t * (t * L j j) := by
        simp only [v, dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib]
        simp
        ring
      have hsymm : L j i = L i j := by simpa using hL.isHermitian.apply i j
      rw [hexp, hL_diag i, hL_diag j, hsymm] at hv
      linarith
    have hneg := hquad_nonneg (-L i j)
    nlinarith [sq_nonneg (L i j)]
  rw [keySmoothnessConst_def]
  obtain ⟨u, _, hu_eval⟩ :=
    exists_unit_eigenvector_maxEigenvalue (S.invSqrtProbMatrix_mul_posSemidef hL).isHermitian
  rw [← hu_eval, hL_zero, Matrix.mul_zero, Matrix.zero_mul, zero_mulVec, dotProduct_zero]

/-- Sublinear `𝒪(1 / (γ (T + 1)))` stationarity convergence of SkGD for lower-bounded,
`L`-matrix-smooth nonconvex objectives with stepsize `0 < γ ≤ 1 / L_P`:
`𝔼[‖∇f(x̂^T)‖^2] ≤ 2 (f(x^0) - f*) / (γ (T + 1))`. -/
theorem thm_rcdNonconvex
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) {fStar : ℝ} (hlb : IsLowerBounded f fStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / keySmoothnessConst L hf.posSemidef S)
    (x₀ : EuclideanSpace ℝ ι) (T : ℕ) :
    ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
      2 * (f x₀ - fStar) / (γ * ((T : ℝ) + 1)) := by
  have hLM_nn : 0 ≤ expectedSmoothnessConst L hf.posSemidef S :=
    expectedSmoothnessConst_nonneg L hf.posSemidef S
  rcases hLM_nn.eq_or_lt with hLM0 | hLM_pos
  · have hLP0 : keySmoothnessConst L hf.posSemidef S = 0 :=
      keySmoothnessConst_eq_zero_of_expectedSmoothnessConst_eq_zero hf.posSemidef S hLM0.symm
    rw [hLP0, div_zero] at hγ
    linarith
  · have hLM_le_LP :
        expectedSmoothnessConst L hf.posSemidef S ≤ keySmoothnessConst L hf.posSemidef S := by
      rw [expectedSmoothnessConst_def]
      exact (lem_key_quantity L hf.posSemidef S).1
    exact thm_rcdNonconvex_of_L_M hf hlb S hγ0
      (hγ.trans (one_div_le_one_div_of_le hLM_pos hLM_le_LP)) x₀ T

/-- Iteration complexity of SkGD for lower-bounded, `L`-matrix-smooth nonconvex objectives at
stepsize `γ = 1 / L_P`: if `T + 1 ≥ 2 L_P (f(x^0) - f*) / ε`, then `𝔼[‖∇f(x̂^T)‖^2] ≤ ε`. -/
theorem thm_rcdNonconvex_complexity
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) {fStar : ℝ} (hlb : IsLowerBounded f fStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (hLP : 0 < keySmoothnessConst L hf.posSemidef S)
    {γ : ℝ} (hγ : γ = 1 / keySmoothnessConst L hf.posSemidef S)
    (x₀ : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 2 * keySmoothnessConst L hf.posSemidef S * (f x₀ - fStar) / ε ≤ (T : ℝ) + 1) :
    ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤ ε := by
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hnc_bound := thm_rcdNonconvex hf hlb S hγ0 hγ.le x₀ T
  refine hnc_bound.trans ?_
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [div_le_iff₀ (by positivity : 0 < γ * ((T : ℝ) + 1)), hγ]
  have hT' := (div_le_iff₀ hε).1 hT
  have hdiv :
      1 / keySmoothnessConst L hf.posSemidef S * ((T : ℝ) + 1) =
        ((T : ℝ) + 1) / keySmoothnessConst L hf.posSemidef S := by ring
  rw [hdiv, mul_div_assoc', le_div_iff₀ hLP]
  nlinarith

end Nonconvex

/-! ### Non-vacuity joint witness -/

section Witnesses

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with uniform 1-coordinate sketch
over `Bool` (`p₀ = p₁ = 1/2`), quadratic objective `f(x) = ‖x‖^2` (`L = 2 I₂`, `μ = 2`,
`x* = 0`, `f* = 0`), and stepsize `γ = 1/8 ≤ 1/(2 L_P) = 1/8`, simultaneously satisfying all
hypotheses and conclusions of `thm_rcdStronglyConvex`, `thm_rcdConvex`, and
`thm_rcdNonconvex`. -/
theorem skgd_convergence_witness :
    let μ₀ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    let L : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let γ : ℝ := 1 / 8
    ∃ (_ : IsProbabilityMeasure μ₀) (S : UnbiasedCoordSketch (Fin 2) Bool μ₀),
      S.activeSet = (fun b : Bool ↦ if b then ({0} : Finset (Fin 2)) else {1}) ∧
      S.prob = (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      IsMatrixSmooth L f g ∧
      IsStronglyConvexDiff 2 f g ∧
      ConvexOn ℝ Set.univ f ∧
      IsGlobalMin f 0 ∧
      IsLowerBounded f 0 ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        ∫ ω, ‖skgdIterate S g γ x₀ ω k - 0‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
          (1 - γ * 2) ^ k * ‖x₀ - 0‖ ^ 2) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℕ),
        ∫ ω, (f (skgdErgodicAvg S g γ x₀ ω T) - f 0) ∂skgdTrajectoryMeasure μ₀ ≤
          ‖x₀ - 0‖ ^ 2 / (γ * ((T : ℝ) + 1))) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℕ),
        ∫ ω, ‖g (skgdMinGradIterate S g γ x₀ ω T)‖ ^ 2 ∂skgdTrajectoryMeasure μ₀ ≤
          2 * (f x₀ - 0) / (γ * ((T : ℝ) + 1))) := by
  intro μ₀ f g L γ
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hmu_true : μ₀.real {true} = 1 / 2 := by rw [Measure.real]; simp [μ₀]
  have hmu_false : μ₀.real {false} = 1 / 2 := by rw [Measure.real]; simp [μ₀]
  have hint_bool : ∀ φ : Bool → ℝ,
      ∫ ω : Bool, φ ω ∂μ₀ = (1 / 2 : ℝ) * φ true + (1 / 2 : ℝ) * φ false := by
    intro φ
    have hint : Integrable φ μ₀ :=
      Integrable.of_bound (measurable_of_countable φ).aestronglyMeasurable
        (max |φ true| |φ false|) (Eventually.of_forall fun b ↦ by
          rw [Real.norm_eq_abs]; cases b <;> [exact le_max_right _ _; exact le_max_left _ _])
    rw [integral_fintype hint, Fintype.sum_bool, smul_eq_mul, smul_eq_mul, hmu_true, hmu_false]
  let S : UnbiasedCoordSketch (Fin 2) Bool μ₀ :=
    { activeSet := fun b : Bool ↦ if b then {0} else {1}
      prob := fun _ : Fin 2 ↦ (1 / 2 : ℝ)
      prob_pos := fun _ ↦ by norm_num
      measurableSet_mem := fun _ ↦ MeasurableSet.of_discrete
      prob_eq_measureReal := fun j ↦ by
        fin_cases j
        · have hset : {b : Bool | (⟨0, by decide⟩ : Fin 2) ∈
              if b then ({0} : Finset (Fin 2)) else {1}} = {true} := by
            ext b; cases b <;> simp
          rw [hset, hmu_true]
        · have hset : {b : Bool | (⟨1, by decide⟩ : Fin 2) ∈
              if b then ({0} : Finset (Fin 2)) else {1}} = {false} := by
            ext b; cases b <;> simp
          rw [hset, hmu_false] }
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ (g x)) x := by
    intro x
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext v; simp [g, two_smul]
  have hquad_id : ∀ x y : EuclideanSpace ℝ (Fin 2), f x - f y - ⟪g y, x - y⟫ = ‖x - y‖ ^ 2 := by
    intro x y
    have h1 : ‖x‖ ^ 2 = ‖y + (x - y)‖ ^ 2 := by simp
    rw [norm_add_sq_real] at h1
    simp only [f, g, real_inner_smul_left]
    linarith
  have hf : IsMatrixSmooth L f g := by
    refine ⟨PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2), hfderiv, fun x y ↦ ?_⟩
    rw [hquad_id x y]
    have hdot : (1 / 2 : ℝ) * dotProduct (x - y).ofLp (L *ᵥ (x - y).ofLp) = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [L, smul_mulVec, dotProduct, Real.norm_eq_abs, sq]; ring
    linarith
  have hsc : IsStronglyConvexDiff 2 f g := by
    rw [isStronglyConvexDiff_iff]
    refine ⟨by norm_num, hfderiv, fun x y ↦ ?_⟩
    rw [hquad_id x y]; norm_num
  have hconv : ConvexOn ℝ Set.univ f :=
    (convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)).pow
      (fun _ _ ↦ norm_nonneg _) 2
  have hmin : IsGlobalMin f 0 := by rw [isGlobalMin_iff]; intro x _; simp [f]
  have hlb : IsLowerBounded f 0 := by simp [f]
  have hLP_eq : keySmoothnessConst L hf.posSemidef S = 4 := by
    have hkey := lem_key_quantity L hf.posSemidef S
    have hL_max : hf.posSemidef.isHermitian.maxEigenvalue ≤ 2 := by
      obtain ⟨u, hu_norm, hu_eval⟩ :=
        exists_unit_eigenvector_maxEigenvalue hf.posSemidef.isHermitian
      rw [← hu_eval]
      simp [L, smul_mulVec, dotProduct_smul, hu_norm]
    have hPinv_max : S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue ≤ 2 := by
      obtain ⟨u, hu_norm, hu_eval⟩ :=
        exists_unit_eigenvector_maxEigenvalue S.invProbMatrix_posSemidef.isHermitian
      have heval : S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue =
          quadNormSq S.invProbMatrix (WithLp.toLp 2 u) := by
        rw [← hu_eval, quadNormSq_apply]
      rw [heval, ← S.integral_norm_sq_sketchMatrix (WithLp.toLp 2 u), hint_bool]
      have htrue : ‖WithLp.toLp 2 (S.sketchMatrix true *ᵥ u)‖ ^ 2 = 4 * (u 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, S.sketchMatrix_def]; simp [mulVec_diagonal, S]; ring
      have hfalse : ‖WithLp.toLp 2 (S.sketchMatrix false *ᵥ u)‖ ^ 2 = 4 * (u 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, S.sketchMatrix_def]; simp [mulVec_diagonal, S]; ring
      have hu_sum : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_two, sq] using hu_norm
      rw [htrue, hfalse]; linarith
    have hPinv_nn := (S.invProbMatrix_posSemidef.eigenvalues_nonneg (0 : Fin 2)).trans
      (S.invProbMatrix_posSemidef.isHermitian.eigenvalues_le_maxEigenvalue (0 : Fin 2))
    have hupper : keySmoothnessConst L hf.posSemidef S ≤ 4 := by
      nlinarith [hkey.2, hL_max, hPinv_max, hPinv_nn]
    have hlower : 4 ≤ keySmoothnessConst L hf.posSemidef S := by
      let v : Fin 2 → ℝ := ![1, 0]
      have hv_norm : dotProduct v v = 1 := by simp [v, dotProduct, Fin.sum_univ_two]
      have hCLC_herm := (S.expectedSketchSandwich_posSemidef hf.posSemidef).isHermitian
      have hray := hCLC_herm.dotProduct_le_maxEigenvalue_mul v
      rw [hv_norm, mul_one, S.dotProduct_expectedSketchSandwich_mulVec L v, hint_bool,
        S.sketchMatrix_def, S.sketchMatrix_def] at hray
      simp [v, L, mulVec_diagonal, smul_mulVec, dotProduct, S] at hray
      linarith [hkey.1]
    exact le_antisymm hupper hlower
  have hγ0 : (0 : ℝ) < γ := by norm_num
  have hγ_sc : γ ≤ 1 / keySmoothnessConst L hf.posSemidef S := by rw [hLP_eq]; norm_num
  have hγ_conv : γ ≤ 1 / (2 * keySmoothnessConst L hf.posSemidef S) := by rw [hLP_eq]; norm_num
  refine ⟨hprob, S, rfl, rfl, hf, hsc, hconv, hmin, hlb, ?_, ?_, ?_⟩
  · exact fun x₀ k ↦ thm_rcdStronglyConvex hf hsc hmin S hγ0 hγ_sc x₀ k
  · exact fun x₀ T ↦ thm_rcdConvex hf hconv hmin S hγ0 hγ_conv x₀ T
  · exact fun x₀ T ↦ by simpa [f] using thm_rcdNonconvex hf hlb S hγ0 hγ_sc x₀ T

end Witnesses

end Papers.arxiv_2306_03626

end
