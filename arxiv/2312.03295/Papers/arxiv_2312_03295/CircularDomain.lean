module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2312_03295.Compatibility
public import Papers.arxiv_2312_03295.Defs
public import Papers.arxiv_2312_03295.PolarCoordinates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2312_03295.EnergyMethod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2312_03295.CorrectorEstimates
import Papers.arxiv_2312_03295.CorrectorGluing
import Papers.arxiv_2312_03295.CorrectorResidual
import Papers.arxiv_2312_03295.LimitSolRegularity

/-!
# Boundary Layer Convergence and SL-PINN Ansatz on the Circular Domain

Formalizes Section 3 (`Circular_Domain.tex`) of Gie, Hong, Jung, and Lee (`arXiv:2312.03295`)
for the singularly perturbed convection-diffusion problem `-ε Δu^ε - u^ε_y = f` on the unit disk
`Ω = {(x, y) | x² + y² < 1}` with homogeneous Dirichlet boundary conditions, proved under
standard Lean axioms.

## Main declarations

* `circleCutoffCorrector`, `circleCutoffCorrector_eq_zero_of_norm_lt`,
  `circleCutoffCorrector_polarMap`, `contDiff_circleCutoffCorrector`,
  `limitSol_add_circleCutoffCorrector_frontier`: branch-cut-free globally `C²` Cartesian cut-off
  corrector `φ̄⁰`, agreement with `cutoffCorrectorPhi0` in polar coordinates, and exact boundary
  cancellation `u⁰ + φ̄⁰ = 0` on `∂Ω`.
* `circleApprox_residual_bound`, `conver_thm_circle`: uniform `O(√ε)` `L²(Ω)` residual bound and
  Theorem `\ref{conver_thm_circle}` (`Circular_Domain.tex:82-88`) giving
  `‖u^ε - (u⁰ + φ̄⁰)‖_{L²(Ω)} + √ε ‖u^ε - (u⁰ + φ̄⁰)‖_{H¹(Ω)} ≤ κ √ε`.
* `circleRegularizer`, `circleSLPINN`, `circleSLPINN_bdry`: the circular SL-PINN regularizing
  factor `C(η, τ)` (`\eqref{e:circle_C_term}`) and semi-analytic ansatz `ṽ(η, τ)`
  (`\eqref{e:EPINN_scheme_circle01}`) with exact boundary vanishing at `η = 0`.
* `circleTestForcing`, `contDiff_circleTestForcing`, `satisfiesCompatibility_circleTestForcing`,
  `circleTestForcingLp`, `circleTestForcing_converges`: benchmark forcing `f(x, y) = (1 - x²)²`
  from Figure `\ref{fig2}` (`Circular_Domain.tex:221`), certifying intended-domain non-vacuity of
  `conver_thm_circle`.

## Source correspondence

Corresponds to `\eqref{e:circle_eq}`, `\eqref{e:circle_limit}`, `\eqref{e:cor:circle}`,
`\eqref{compat:circle}`, Theorem `\ref{conver_thm_circle}`, `\eqref{e:EPINN_scheme_circle01}`,
`\eqref{e:circle_C_term}`, and Figure `\ref{fig2}` in
`Circular_Domain.tex`.

-/

public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology Gradient

/-! ### Branch-Cut-Free Cartesian Cut-Off Corrector `φ̄⁰` -/

/-- Branch-cut-free Cartesian cut-off boundary-layer corrector `φ̄⁰` on the circular domain
(`Circular_Domain.tex:59-61`): equals `v⁰(cos τ, sin τ) exp((sin τ / ε) η) δ(η)` on `{y < 0}` and
`0` elsewhere, expressed smoothly on `ℝ² \ {0}` via `(polarEta, polarCos, polarSin)`. -/
@[expose] noncomputable def circleCutoffCorrector (f : E2 → ℝ) (δ : ℝ → ℝ) (ε : ℝ) (q : E2) : ℝ :=
  if q 1 < 0 ∧ q ≠ 0 then
    boundaryTraceCS 1 1 f (polarCos q) (polarSin q) *
      Real.exp (polarSin q / ε * polarEta q) * δ (polarEta q)
  else 0

lemma circleCutoffCorrector_apply (f : E2 → ℝ) (δ : ℝ → ℝ) (ε : ℝ) (q : E2) :
    circleCutoffCorrector f δ ε q =
      if q 1 < 0 ∧ q ≠ 0 then
        boundaryTraceCS 1 1 f (polarCos q) (polarSin q) *
          Real.exp (polarSin q / ε * polarEta q) * δ (polarEta q)
      else 0 := rfl

/-- `circleCutoffCorrector` vanishes everywhere on the upper half-plane `{y ≥ 0}`. -/
lemma circleCutoffCorrector_eq_zero_of_nonneg_y (f : E2 → ℝ) (δ : ℝ → ℝ) (ε : ℝ) {q : E2}
    (hy : 0 ≤ q 1) :
    circleCutoffCorrector f δ ε q = 0 := by
  have hnot : ¬(q 1 < 0 ∧ q ≠ 0) := fun h ↦ by linarith [h.1]
  simp only [circleCutoffCorrector_apply, hnot, ite_false]

/-- Near the origin (`‖q‖ < 1 / 4`), the cut-off `δ(1 - ‖q‖)` vanishes, so
`circleCutoffCorrector f δ ε q = 0`. -/
theorem circleCutoffCorrector_eq_zero_of_norm_lt {f : E2 → ℝ} {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ)
    (ε : ℝ) {q : E2} (hq : ‖q‖ < 1 / 4) :
    circleCutoffCorrector f δ ε q = 0 := by
  rw [circleCutoffCorrector_apply]
  split_ifs with h
  · have hη_gt : 3 / 4 < polarEta q := polarEta_gt_three_fourths_near_zero hq
    have hη_le : polarEta q ≤ 1 := by
      rw [polarEta_apply]
      linarith [norm_nonneg q]
    have hδ0 : δ (polarEta q) = 0 :=
      hδ.2.2 (polarEta q) ⟨by linarith, hη_le⟩
    rw [hδ0, mul_zero]
  · rfl

/-- On `coordDomain 1 = (0, 1) × (0, 2π)`, the Cartesian cut-off corrector pulls back under
`polarMap` to `cutoffCorrectorPhi0 1 (boundaryTrace 1 1 f) δ ε`. -/
theorem circleCutoffCorrector_polarMap (f : E2 → ℝ) (δ : ℝ → ℝ) (ε : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ coordDomain 1) :
    circleCutoffCorrector f δ ε (polarMap p) =
      cutoffCorrectorPhi0 1 (boundaryTrace 1 1 f) δ ε p := by
  rw [coordDomain_def] at hp
  have hp1_lt : p.1 < 1 := hp.1.2
  have h1m_pos : 0 < 1 - p.1 := by linarith
  have hne : polarMap p ≠ 0 := by
    rw [← norm_pos_iff, norm_polarMap hp1_lt]
    exact h1m_pos
  have hy_eq : (polarMap p) 1 = (1 - p.1) * Real.sin p.2 := by
    rw [polarMap_apply, mkE2_apply_one]
  rw [circleCutoffCorrector_apply, cutoffCorrectorPhi0_apply, correctorPhi0_apply]
  rcases lt_trichotomy p.2 Real.pi with hlt | heq | hgt
  · have hsin_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hlt
    have hnot_neg : ¬((polarMap p) 1 < 0 ∧ polarMap p ≠ 0) := by
      rintro ⟨h1, -⟩
      rw [hy_eq] at h1
      nlinarith
    have hnot_mem : p.2 ∉ Icc Real.pi (2 * Real.pi) := fun h ↦ by linarith [h.1]
    simp only [hnot_neg, hnot_mem, ite_false, zero_mul]
  · have hsin0 : Real.sin p.2 = 0 := by rw [heq, Real.sin_pi]
    have hnot_neg : ¬((polarMap p) 1 < 0 ∧ polarMap p ≠ 0) := by
      rintro ⟨h1, -⟩
      rw [hy_eq, hsin0, mul_zero] at h1
      exact lt_irrefl 0 h1
    have hmem : p.2 ∈ Icc Real.pi (2 * Real.pi) := ⟨heq.ge, by linarith [Real.pi_pos]⟩
    have hv0 : boundaryTrace 1 1 f p.2 = 0 := by
      rw [boundaryTrace_eq_integral zero_lt_one f hmem, hsin0]
      simp
    simp only [hnot_neg, hmem, ite_false, ite_true, hv0, zero_mul]
  · have hsin_neg : Real.sin p.2 < 0 := by
      have hpos : 0 < Real.sin (p.2 - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hp.2.2])
      rw [Real.sin_sub_pi] at hpos
      linarith
    have hcond : (polarMap p) 1 < 0 ∧ polarMap p ≠ 0 :=
      ⟨by rw [hy_eq]; exact mul_neg_of_pos_of_neg h1m_pos hsin_neg, hne⟩
    have hmem : p.2 ∈ Icc Real.pi (2 * Real.pi) := ⟨hgt.le, hp.2.2.le⟩
    simp only [hmem, ite_true]
    split_ifs
    · simp only [polarCos_polarMap hp1_lt, polarSin_polarMap hp1_lt, polarEta_polarMap hp1_lt,
        boundaryTrace_eq_boundaryTraceCS zero_lt_one f hmem, one_mul]
    · contradiction

/-- Under `ContDiff ℝ 3 f`, `SatisfiesCompatibility 1 2 f`, `IsCutoff 1 δ`, and `0 < ε`, the
Cartesian cut-off corrector `circleCutoffCorrector f δ ε` is globally `C²` on `ℝ²`. -/
theorem contDiff_circleCutoffCorrector {f : E2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ) {ε : ℝ} (_ : 0 < ε) :
    ContDiff ℝ 2 (circleCutoffCorrector f δ ε) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq0 : q = 0
  · subst hq0
    have hev : circleCutoffCorrector f δ ε =ᶠ[𝓝 (0 : E2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact circleCutoffCorrector_eq_zero_of_norm_lt hδ ε hp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · let U : Set E2 := {p : E2 | p ≠ 0}
    let g : ℝ × ℝ → ℝ := fun cs ↦ boundaryTraceCS 1 1 f cs.1 cs.2
    let φ : E2 → ℝ × ℝ := fun p ↦ (polarCos p, polarSin p)
    let h : E2 → ℝ := fun p ↦ Real.exp (polarSin p / ε * polarEta p) * δ (polarEta p)
    let F : E2 → ℝ := fun p ↦ g (φ p) * h p
    have hU : IsOpen U := isOpen_ne
    have hg_cd : ContDiff ℝ 2 g := (contDiff_boundaryTraceCS hf).of_le (by norm_num)
    have hφ_cd : ∀ p ∈ U, ContDiffAt ℝ 2 φ p := fun p hp ↦
      ((contDiffAt_polarCos hp).of_le (by simp)).prodMk ((contDiffAt_polarSin hp).of_le (by simp))
    have hh_cd : ∀ p ∈ U, ContDiffAt ℝ 2 h p := fun p hp ↦ by
      have hsin : ContDiffAt ℝ 2 polarSin p := (contDiffAt_polarSin hp).of_le (by simp)
      have heta : ContDiffAt ℝ 2 polarEta p := (contDiffAt_polarEta hp).of_le (by simp)
      have hexp : ContDiffAt ℝ 2 (fun x ↦ Real.exp (polarSin x / ε * polarEta x)) p :=
        Real.contDiff_exp.contDiffAt.comp p ((hsin.div_const ε).mul heta)
      have hdel : ContDiffAt ℝ 2 (fun x ↦ δ (polarEta x)) p := hδ.1.contDiffAt.comp p heta
      exact hexp.mul hdel
    have hF_cd : ContDiffOn ℝ 2 F U := fun p hp ↦
      ((hg_cd.contDiffAt.comp p (hφ_cd p hp)).mul (hh_cd p hp)).contDiffWithinAt
    have hvan : ∀ p ∈ U, p 1 = 0 →
        F p = 0 ∧ fderiv ℝ F p = 0 ∧ iteratedFDeriv ℝ 2 F p = 0 := by
      intro p hp hp1
      have hsin0 : polarSin p = 0 := by
        rw [polarSin_apply, hp1, zero_div]
      have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have hnorm_sq : ‖p‖ ^ 2 = (p 0) ^ 2 := by
        have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two]
        rw [hsq, hp1]
        ring
      have hcos_pm : polarCos p = 1 ∨ polarCos p = -1 := by
        rw [polarCos_apply]
        have habs : ‖p‖ = |p 0| := by
          rw [← Real.sqrt_sq hnorm_pos.le, hnorm_sq, Real.sqrt_sq_eq_abs]
        rcases lt_trichotomy (p 0) 0 with hneg | hz | hpos
        · right
          rw [habs, abs_of_neg hneg, div_neg, div_self hneg.ne]
        · exfalso
          rw [hz, abs_zero] at habs
          linarith
        · left
          rw [habs, abs_of_pos hpos, div_self hpos.ne']
      obtain ⟨hg0, hg1, hg2⟩ := boundaryTraceCS_vanish_order2 (A := 1) (B := 1) hf hcomp hcos_pm
      have hφp : φ p = (polarCos p, 0) := Prod.ext rfl hsin0
      exact vanish_order2_comp_mul (g := g) (φ := φ) (h := h) hg_cd.contDiffAt (hφ_cd p hp)
        (hh_cd p hp) (by simpa [g, hφp] using hg0) (by simpa [g, hφp] using hg1)
        (by simpa [g, hφp] using hg2)
    have hglued : ContDiffOn ℝ 2 (fun p : E2 ↦ if p 1 < 0 then F p else 0) U :=
      contDiffOn_two_ite_neg_y hU hF_cd hvan
    have hev : circleCutoffCorrector f δ ε =ᶠ[𝓝 q] fun p : E2 ↦ if p 1 < 0 then F p else 0 := by
      filter_upwards [hU.mem_nhds hq0] with p hp
      rw [circleCutoffCorrector_apply]
      split_ifs with h1 h2 h2
      · simp only [F, g, φ, h, mul_assoc]
      · exact absurd h1.1 h2
      · exact absurd ⟨h2, hp⟩ h1
      · rfl
    exact (hglued.contDiffAt (hU.mem_nhds hq0)).congr_of_eventuallyEq hev

/-- Exact homogeneous boundary matching on the unit circle `∂Ω`: `u⁰ + φ̄⁰ = 0` everywhere on
`frontier circleOmega`. -/
theorem limitSol_add_circleCutoffCorrector_frontier {f : E2 → ℝ} {δ : ℝ → ℝ}
    (hδ : IsCutoff 1 δ) (ε : ℝ) {q : E2} (hq : q ∈ frontier (circleOmega : Set E2)) :
    limitSol 1 1 f q + circleCutoffCorrector f δ ε q = 0 := by
  by_cases hy : 0 ≤ q 1
  · have hu0 : limitSol 1 1 f q = 0 := limitSol_eq_zero_upper zero_lt_one f hq hy
    rw [hu0, circleCutoffCorrector_eq_zero_of_nonneg_y f δ ε hy, add_zero]
  · push Not at hy
    have hη0 : polarEta q = 0 := polarEta_eq_zero_of_mem_frontier_circleOmega hq
    have hnorm1 : ‖q‖ = 1 := by
      rw [polarEta_apply] at hη0
      linarith
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hcos : polarCos q = q 0 := by
      rw [polarCos_apply, hnorm1, div_one]
    have hsin : polarSin q = q 1 := by
      rw [polarSin_apply, hnorm1, div_one]
    have hδ0 : δ 0 = 1 := hδ.2.1 0 ⟨le_rfl, by norm_num⟩
    have hsq : (q 0) ^ 2 + (q 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq q
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hnorm1, one_pow] at h
      exact h.symm
    have hCu : upperBoundary 1 1 (q 0) = -q 1 := by
      rw [upperBoundary_apply, one_pow, div_one, one_mul,
        show 1 - (q 0) ^ 2 = (q 1) ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg hy]
    rw [limitSol_apply, hCu, circleCutoffCorrector_apply]
    split_ifs with hcond
    · simp only [hη0, hcos, hsin, hδ0, mul_zero, Real.exp_zero, mul_one,
        boundaryTraceCS_apply, one_mul, neg_mul]
      rw [intervalIntegral.integral_symm]
      ring
    · exact absurd ⟨hy, hq_ne⟩ hcond

/-! ### Residual Estimate & Main Convergence Theorem `\ref{conver_thm_circle}` -/

private lemma continuous_convectionDiffOp_of_contDiff {ε : ℝ} {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (convectionDiffOp ε u) := by
  have hpy : Continuous (partialY u) := by
    rw [show partialY u = fun p ↦ fderiv ℝ u p (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) from
      funext fun p ↦ partialY_eq_fderiv_single (hu.differentiable (by norm_num) p)]
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).continuous.comp
        (hu.fderiv_right (m := 0) (by norm_num)).continuous
  rw [show convectionDiffOp ε u = fun p ↦ -ε * Δ u p - partialY u p from
    funext (convectionDiffOp_apply ε u)]
  exact (continuous_const.mul (continuous_laplacian_of_contDiff hu)).sub hpy

private lemma convectionDiffOp_eq_zero_of_eventuallyEq_zero {ε : ℝ} {u : E2 → ℝ} {q : E2}
    (hev : u =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ)) :
    convectionDiffOp ε u q = 0 := by
  have hu_diff : DifferentiableAt ℝ u q :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
  have hfd_ev : fderiv ℝ u =ᶠ[𝓝 q] fun _ ↦ (0 : E2 →L[ℝ] ℝ) :=
    hev.eventuallyEq_nhds.mono fun _ hp ↦ by rw [hp.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  have hfd2_q : fderiv ℝ (fderiv ℝ u) q = 0 := by
    rw [hfd_ev.fderiv_eq]; exact fderiv_const_apply (0 : E2 →L[ℝ] ℝ)
  rw [convectionDiffOp_apply, laplacian_eq_fderiv_single, partialY_eq_fderiv_single hu_diff,
    hfd_ev.eq_of_nhds, hfd2_q]
  simp

private lemma convectionDiffOp_circleCutoffCorrector_eq_zero_of_norm_le {f : E2 → ℝ}
    (hf : ContDiff ℝ 3 f) (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ)
    {ε : ℝ} (hε : 0 < ε) {q : E2} (hq : ‖q‖ ≤ 1 / 4) :
    convectionDiffOp ε (circleCutoffCorrector f δ ε) q = 0 := by
  have hball : EqOn (convectionDiffOp ε (circleCutoffCorrector f δ ε)) (fun _ ↦ (0 : ℝ))
      (Metric.ball (0 : E2) (1 / 4)) := fun p hp ↦
    convectionDiffOp_eq_zero_of_eventuallyEq_zero
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hp) fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact circleCutoffCorrector_eq_zero_of_norm_lt hδ ε hx)
  exact hball.closure
    (continuous_convectionDiffOp_of_contDiff (contDiff_circleCutoffCorrector hf hcomp hδ hε))
    continuous_const (by
      rw [closure_ball (0 : E2) (by norm_num : (1 / 4 : ℝ) ≠ 0), Metric.mem_closedBall,
        dist_zero_right]
      exact hq)

private lemma polarTransformedOp_congr_of_eventuallyEq {ε : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hev : u =ᶠ[𝓝 p] v) :
    polarTransformedOp ε u p = polarTransformedOp ε v p := by
  have hη : (fun η ↦ u (η, p.2)) =ᶠ[𝓝 p.1] fun η ↦ v (η, p.2) :=
    hev.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)
  have hτ : (fun τ ↦ u (p.1, τ)) =ᶠ[𝓝 p.2] fun τ ↦ v (p.1, τ) :=
    hev.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt)
  rw [polarTransformedOp_apply, polarTransformedOp_apply, partialEta_apply, partialEta_apply,
    hη.deriv_eq, partialTau_apply, partialTau_apply, hτ.deriv_eq, iteratedPartialEtaTau_apply,
    iteratedPartialEtaTau_apply, iteratedPartialEtaTau_apply, iteratedPartialEtaTau_apply]
  simp only [iteratedDeriv_zero, hη.iteratedDeriv_eq 2, hτ.iteratedDeriv_eq 2]

private lemma laplacian_add_at {u v : E2 → ℝ} {p : E2}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    Δ (fun x ↦ u x + v x) p = Δ u p + Δ v p := by
  have h0 := convectionDiffOp_add 0 hu hv
  have h1 := convectionDiffOp_add (-1) hu hv
  simp only [convectionDiffOp_apply, neg_zero, zero_mul, zero_sub, neg_neg, one_mul] at h0 h1
  linarith

private lemma gradient_add_at {u v : E2 → ℝ} {p : E2}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    ∇ (fun x ↦ u x + v x) p = ∇ u p + ∇ v p := by
  simp only [gradient]
  rw [show (fun x ↦ u x + v x) = u + v from rfl, fderiv_add hu hv, map_add]

/-- Uniform `O(√ε)` `L²(Ω)` residual bound for the circular boundary-layer approximation
`U₀ = u⁰ + φ̄⁰`: `‖f - L_ε(u⁰ + φ̄⁰)‖_{L²(Ω)} ≤ C √ε` for all `ε ∈ (0, 1]`. -/
theorem circleApprox_residual_bound {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ)
    (f_Lp : Lp ℝ 2 (volume.restrict (circleOmega : Set E2)))
    (hf_ae : (f_Lp : E2 → ℝ) =ᵐ[volume.restrict (circleOmega : Set E2)] f) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 1,
      (eLpNorm (fun x ↦ f_Lp x -
          convectionDiffOp ε (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p) x)
        2 (volume.restrict (circleOmega : Set E2))).toReal ≤ C * Real.sqrt ε := by
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by simp)
  have hlap_mem : MemLp (Δ (limitSol 1 1 f)) 2 (volume.restrict (circleOmega : Set E2)) :=
    memLp_laplacian_limitSol zero_lt_one zero_lt_one hf3 hcomp
  obtain ⟨κ₂, hκ₂, hcor_res⟩ := cutoffCorrector_polarOp_L2 hf hcomp hδ
  set M₁ : ℝ := (eLpNorm (Δ (limitSol 1 1 f)) 2 (volume.restrict (circleOmega : Set E2))).toReal
  have hM₁_nn : 0 ≤ M₁ := ENNReal.toReal_nonneg
  refine ⟨M₁ + κ₂, by linarith, fun ε hε ↦ ?_⟩
  let μ : Measure E2 := volume.restrict (circleOmega : Set E2)
  let φ : E2 → ℝ := circleCutoffCorrector f δ ε
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_circleCutoffCorrector hf3 hcomp hδ hε.1
  have hu0_c2 : ContDiffOn ℝ 2 (limitSol 1 1 f) (circleOmega : Set E2) :=
    limitSol_contDiffOn_two zero_lt_one (hf.of_le (by simp))
  have hae_res : (fun x ↦ f_Lp x - convectionDiffOp ε (fun p ↦ limitSol 1 1 f p + φ p) x) =ᵐ[μ]
      fun x ↦ ε * Δ (limitSol 1 1 f) x - convectionDiffOp ε φ x := by
    filter_upwards [hf_ae, ae_restrict_mem circleOmega.isOpen.measurableSet] with x hfx hxΩ
    rw [hfx, convectionDiffOp_add ε (hu0_c2.contDiffAt (circleOmega.isOpen.mem_nhds hxΩ))
      hφ_c2.contDiffAt, convectionDiffOp_apply, partialY_limitSol hf.continuous x]
    ring
  have hterm1 : eLpNorm (fun x ↦ ε * Δ (limitSol 1 1 f) x) 2 μ ≤
      ENNReal.ofReal (M₁ * Real.sqrt ε) := by
    rw [show (fun x ↦ ε * Δ (limitSol 1 1 f) x) = ε • Δ (limitSol 1 1 f) from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal hε.1.le,
      ← ENNReal.ofReal_toReal hlap_mem.eLpNorm_lt_top.ne, ← ENNReal.ofReal_mul hε.1.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hε_le_sqrt : ε ≤ Real.sqrt ε := by
      nlinarith [Real.sqrt_le_one.mpr hε.2, Real.mul_self_sqrt hε.1.le, Real.sqrt_nonneg ε]
    nlinarith [mul_le_mul_of_nonneg_right hε_le_sqrt hM₁_nn]
  have hterm2 : eLpNorm (convectionDiffOp ε φ) 2 μ ≤ ENNReal.ofReal (κ₂ * Real.sqrt ε) := by
    have hsupp : ∀ p ∈ coordDomain 1, 3 / 4 ≤ p.1 → convectionDiffOp ε φ (polarMap p) = 0 := by
      intro p hp hp34; rw [coordDomain_def] at hp
      exact convectionDiffOp_circleCutoffCorrector_eq_zero_of_norm_le hf3 hcomp hδ hε.1
        (by rw [norm_polarMap hp.1.2]; linarith)
    have hstrip_meas : MeasurableSet (coordDomainStrip 1) := by
      rw [coordDomainStrip_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
    have hdom_open : IsOpen (coordDomain 1) := by
      rw [coordDomain_def]; exact isOpen_Ioo.prod isOpen_Ioo
    have hcongr : (fun p ↦ convectionDiffOp ε φ (polarMap p)) =ᵐ[
        volume.restrict (coordDomainStrip 1)]
        polarTransformedOp ε (cutoffCorrectorPhi0 1 (boundaryTrace 1 1 f) δ ε) := by
      refine ae_restrict_of_forall_mem hstrip_meas fun p hp ↦ ?_
      dsimp only
      have hp_dom : p ∈ coordDomain 1 := by
        rw [coordDomainStrip_def] at hp; rw [coordDomain_def]
        exact ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
      rw [convectionDiffOp_polarMap (by rw [coordDomain_def] at hp_dom; exact hp_dom.1.2)
        hφ_c2.contDiffAt]
      exact polarTransformedOp_congr_of_eventuallyEq
        (eventually_of_mem (hdom_open.mem_nhds hp_dom)
          fun _ hq ↦ circleCutoffCorrector_polarMap f δ ε hq)
    exact (eLpNorm_circleOmega_le_coordDomainStrip hsupp).trans
      ((eLpNorm_congr_ae hcongr).le.trans (hcor_res ε hε))
  have htotal : eLpNorm (fun x ↦ f_Lp x -
        convectionDiffOp ε (fun p ↦ limitSol 1 1 f p + φ p) x) 2 μ ≤
      ENNReal.ofReal ((M₁ + κ₂) * Real.sqrt ε) := by
    rw [eLpNorm_congr_ae hae_res]
    refine (eLpNorm_sub_le (f := fun x ↦ ε * Δ (limitSol 1 1 f) x) (g := convectionDiffOp ε φ)
      (by norm_num)).trans ((add_le_add hterm1 hterm2).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hM₁_nn (Real.sqrt_nonneg ε))
      (mul_nonneg hκ₂.le (Real.sqrt_nonneg ε)), ← add_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by linarith) (Real.sqrt_nonneg ε)))

private noncomputable local instance instAddCommGroupCircleW1p0 :
    AddCommGroup (TauCeti.W1p0 volume circleOmega 2) :=
  Submodule.addCommGroup _

private lemma circleApprox_memLp_grad {f : E2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ) {ε : ℝ} (hε : 0 < ε) :
    MemLp (∇ (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p)) 2
      (volume.restrict (circleOmega : Set E2)) := by
  have hφ_c2 := contDiff_circleCutoffCorrector hf hcomp hδ hε
  have hu0_c2 : ContDiffOn ℝ 2 (limitSol 1 1 f) (circleOmega : Set E2) :=
    limitSol_contDiffOn_two zero_lt_one (hf.of_le (by norm_num))
  refine ((memLp_grad_limitSol zero_lt_one zero_lt_one hf hcomp).add
    (memLp_grad_of_contDiff isBounded_circleOmega hφ_c2)).ae_eq ?_
  filter_upwards [ae_restrict_mem circleOmega.isOpen.measurableSet] with p hp
  exact (gradient_add_at
    ((hu0_c2.contDiffAt (circleOmega.isOpen.mem_nhds hp)).differentiableAt (by norm_num))
    (hφ_c2.differentiable (by norm_num) p)).symm

private lemma circleApprox_memLp_laplacian {f : E2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ) {ε : ℝ} (hε : 0 < ε) :
    MemLp (Δ (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p)) 2
      (volume.restrict (circleOmega : Set E2)) := by
  have hφ_c2 := contDiff_circleCutoffCorrector hf hcomp hδ hε
  have hu0_c2 : ContDiffOn ℝ 2 (limitSol 1 1 f) (circleOmega : Set E2) :=
    limitSol_contDiffOn_two zero_lt_one (hf.of_le (by norm_num))
  refine ((memLp_laplacian_limitSol zero_lt_one zero_lt_one hf hcomp).add
    (memLp_laplacian_of_contDiff isBounded_circleOmega hφ_c2)).ae_eq ?_
  filter_upwards [ae_restrict_mem circleOmega.isOpen.measurableSet] with p hp
  exact (laplacian_add_at (hu0_c2.contDiffAt (circleOmega.isOpen.mem_nhds hp))
    hφ_c2.contDiffAt).symm

private lemma conver_thm_circle_step {f : E2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ)
    {C ε : ℝ} (hC0 : 0 < C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {f_Lp : Lp ℝ 2 (volume.restrict (circleOmega : Set E2))}
    {u_eps : TauCeti.W1p0 volume circleOmega 2}
    (hu_eps : IsWeakConvectionDiffSolution circleOmega ε f_Lp u_eps)
    (hres : (eLpNorm (fun x ↦ f_Lp x -
        convectionDiffOp ε (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p) x)
      2 (volume.restrict (circleOmega : Set E2))).toReal ≤ C * Real.sqrt ε) :
    ∃ U0_w : TauCeti.W1p0 volume circleOmega 2,
      TauCeti.W1p.value (U0_w : TauCeti.W1p volume circleOmega 2)
        =ᵐ[volume.restrict (circleOmega : Set E2)]
          (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p) ∧
      TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume circleOmega 2)
        =ᵐ[volume.restrict (circleOmega : Set E2)]
          ∇ (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p) ∧
      ‖TauCeti.W1p.value ((u_eps - U0_w : TauCeti.W1p0 volume circleOmega 2) :
          TauCeti.W1p volume circleOmega 2)‖ +
        Real.sqrt ε * ‖((u_eps - U0_w : TauCeti.W1p0 volume circleOmega 2) :
          TauCeti.W1p volume circleOmega 2)‖ ≤ 15 * C * Real.sqrt ε := by
  have hφ_c2 := contDiff_circleCutoffCorrector hf hcomp hδ hε
  obtain ⟨U0_w, hval, hgrad, hbound⟩ := convectionDiff_energy_estimate isBounded_circleOmega
    zero_lt_one hε hε1 (fun _ hx ↦ ellipseOmega_y_mem_Icc zero_lt_one hx) hu_eps
    ((limitSol_contDiffOn_two zero_lt_one (hf.of_le (by norm_num))).add hφ_c2.contDiffOn)
    ((limitSol_continuousOn_closure hf.continuous).add hφ_c2.continuous.continuousOn)
    (fun _ hx ↦ limitSol_add_circleCutoffCorrector_frontier hδ ε hx)
    (circleApprox_memLp_grad hf hcomp hδ hε) (circleApprox_memLp_laplacian hf hcomp hδ hε)
    (mul_nonneg hC0.le (Real.sqrt_nonneg ε)) hres
  exact ⟨U0_w, hval, hgrad, hbound.trans_eq (by ring)⟩

/-- **Theorem `\ref{conver_thm_circle}` (`Circular_Domain.tex:82-88`)**: boundary-layer
convergence estimate on the unit disk `Ω = {(x, y) | x² + y² < 1}`. Under the compatibility
condition `\eqref{compat:circle}` (`SatisfiesCompatibility 1 2 f`), there exists `κ > 0`
independent of `ε ∈ (0, 1]` such that the weak solution `u^ε ∈ H¹₀(Ω)` of `\eqref{e:circle_eq}`
satisfies `‖u^ε - (u⁰ + φ̄⁰)‖_{L²(Ω)} + √ε ‖u^ε - (u⁰ + φ̄⁰)‖_{H¹(Ω)} ≤ κ √ε`. -/
theorem conver_thm_circle {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility 1 2 f) {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ)
    (f_Lp : Lp ℝ 2 (volume.restrict (circleOmega : Set E2)))
    (hf_ae : (f_Lp : E2 → ℝ) =ᵐ[volume.restrict (circleOmega : Set E2)] f) :
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ u_eps : TauCeti.W1p0 volume circleOmega 2,
        IsWeakConvectionDiffSolution circleOmega ε f_Lp u_eps →
          ∃ U0_w : TauCeti.W1p0 volume circleOmega 2,
            TauCeti.W1p.value (U0_w : TauCeti.W1p volume circleOmega 2)
              =ᵐ[volume.restrict (circleOmega : Set E2)]
                (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p) ∧
            TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume circleOmega 2)
              =ᵐ[volume.restrict (circleOmega : Set E2)]
                ∇ (fun p ↦ limitSol 1 1 f p + circleCutoffCorrector f δ ε p) ∧
            ‖TauCeti.W1p.value ((u_eps - U0_w : TauCeti.W1p0 volume circleOmega 2) :
                TauCeti.W1p volume circleOmega 2)‖ +
              Real.sqrt ε * ‖((u_eps - U0_w : TauCeti.W1p0 volume circleOmega 2) :
                TauCeti.W1p volume circleOmega 2)‖ ≤ κ * Real.sqrt ε := by
  obtain ⟨C, hC0, hres⟩ := circleApprox_residual_bound hf hcomp hδ f_Lp hf_ae
  refine ⟨15 * C, mul_pos (by norm_num) hC0, fun ε hε hε1 u_eps hu_eps ↦
    conver_thm_circle_step (hf.of_le (by simp)) hcomp hδ hC0 hε hε1 hu_eps (hres ε ⟨hε, hε1⟩)⟩

/-! ### Circular SL-PINN Ansatz (`\eqref{e:EPINN_scheme_circle01}`, `\eqref{e:circle_C_term}`) -/

/-- Regularizing factor `C(η, τ)` in the circular SL-PINN ansatz (`\eqref{e:circle_C_term}`,
`Circular_Domain.tex:106-113`): `1 - (1 - η)³` for `τ ∉ [π, 2π]` (in particular `0 < τ < π`)
and `1 - (1 - η)³ - ((1 - η) sin τ)³` for `π ≤ τ ≤ 2π`. -/
@[expose] noncomputable def circleRegularizer (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Icc Real.pi (2 * Real.pi) then
    1 - (1 - p.1) ^ 3 - ((1 - p.1) * Real.sin p.2) ^ 3
  else
    1 - (1 - p.1) ^ 3

lemma circleRegularizer_apply (p : ℝ × ℝ) :
    circleRegularizer p =
      if p.2 ∈ Icc Real.pi (2 * Real.pi) then
        1 - (1 - p.1) ^ 3 - ((1 - p.1) * Real.sin p.2) ^ 3
      else
        1 - (1 - p.1) ^ 3 := rfl

lemma circleRegularizer_upper {η τ : ℝ} (hτ : τ ∈ Ioo 0 Real.pi) :
    circleRegularizer (η, τ) = 1 - (1 - η) ^ 3 := by
  have hnot : τ ∉ Icc Real.pi (2 * Real.pi) := fun h ↦ by linarith [h.1, hτ.2]
  simp only [circleRegularizer_apply, hnot, ite_false]

lemma circleRegularizer_lower {η τ : ℝ} (hτ : τ ∈ Icc Real.pi (2 * Real.pi)) :
    circleRegularizer (η, τ) = 1 - (1 - η) ^ 3 - ((1 - η) * Real.sin τ) ^ 3 := by
  simp only [circleRegularizer_apply, hτ, ite_true]

/-- On the open coordinate rectangle `coordDomain 1 = (0, 1) × (0, 2π)`, the circular SL-PINN
regularizer `C(η, τ)` is strictly positive. -/
theorem circleRegularizer_pos_of_mem_coordDomain {p : ℝ × ℝ} (hp : p ∈ coordDomain 1) :
    0 < circleRegularizer p := by
  rw [coordDomain_def] at hp
  have h1m_pos : 0 < 1 - p.1 := by linarith [hp.1.2]
  have h1m_lt1 : 1 - p.1 < 1 := by linarith [hp.1.1]
  have hcub : 0 < 1 - (1 - p.1) ^ 3 := by nlinarith [sq_nonneg (1 - p.1)]
  rw [circleRegularizer_apply]
  split_ifs with hmem
  · have hsin_le : Real.sin p.2 ≤ 0 := by
      have hnn := Real.sin_nonneg_of_mem_Icc (x := p.2 - Real.pi)
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [Real.sin_sub_pi] at hnn
      linarith
    have hprod_le : (1 - p.1) * Real.sin p.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1m_pos.le hsin_le
    have hprod_cub : ((1 - p.1) * Real.sin p.2) ^ 3 ≤ 0 := by
      nlinarith [sq_nonneg ((1 - p.1) * Real.sin p.2)]
    linarith
  · exact hcub

/-- Semi-analytic circular SL-PINN ansatz `\eqref{e:EPINN_scheme_circle01}`
(`Circular_Domain.tex:97-113`):
`ṽ(η, τ) = (v̂(η, τ) - v̂(0, τ) exp((sin τ / ε) η) χ_{[π, 2π]}(τ) δ(η)) C(η, τ)`. -/
@[expose] noncomputable def circleSLPINN (δ : ℝ → ℝ) (ε : ℝ) (v_hat : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (v_hat p - v_hat (0, p.2) *
    (if p.2 ∈ Icc Real.pi (2 * Real.pi) then
      Real.exp (Real.sin p.2 / ε * p.1) * δ p.1
    else 0)) * circleRegularizer p

lemma circleSLPINN_apply (δ : ℝ → ℝ) (ε : ℝ) (v_hat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    circleSLPINN δ ε v_hat p =
      (v_hat p - v_hat (0, p.2) *
        (if p.2 ∈ Icc Real.pi (2 * Real.pi) then
          Real.exp (Real.sin p.2 / ε * p.1) * δ p.1
        else 0)) * circleRegularizer p := rfl

lemma circleSLPINN_upper (δ : ℝ → ℝ) (ε : ℝ) (v_hat : ℝ × ℝ → ℝ) {η τ : ℝ}
    (hτ : τ ∈ Ioo 0 Real.pi) :
    circleSLPINN δ ε v_hat (η, τ) = v_hat (η, τ) * (1 - (1 - η) ^ 3) := by
  have hnot : τ ∉ Icc Real.pi (2 * Real.pi) := fun h ↦ by linarith [h.1, hτ.2]
  simp only [circleSLPINN_apply, hnot, ite_false, mul_zero, sub_zero, circleRegularizer_upper hτ]

lemma circleSLPINN_lower (δ : ℝ → ℝ) (ε : ℝ) (v_hat : ℝ × ℝ → ℝ) {η τ : ℝ}
    (hτ : τ ∈ Icc Real.pi (2 * Real.pi)) :
    circleSLPINN δ ε v_hat (η, τ) =
      (v_hat (η, τ) - v_hat (0, τ) * (Real.exp (Real.sin τ / ε * η) * δ η)) *
        (1 - (1 - η) ^ 3 - ((1 - η) * Real.sin τ) ^ 3) := by
  simp only [circleSLPINN_apply, hτ, ite_true, circleRegularizer_lower hτ]

/-- Exact Dirichlet boundary vanishing of the circular SL-PINN ansatz
`\eqref{e:EPINN_scheme_circle01}` at `η = 0` for all `τ` (in particular `τ ∈ (0, 2π)`): on `(0, π)`,
`C(0, τ) = 0`, while on `[π, 2π]`, `δ(0) = 1` gives `v̂(0, τ) - v̂(0, τ) exp(0) δ(0) = 0`. -/
theorem circleSLPINN_bdry {δ : ℝ → ℝ} (hδ : IsCutoff 1 δ) (ε : ℝ) (v_hat : ℝ × ℝ → ℝ) (τ : ℝ) :
    circleSLPINN δ ε v_hat (0, τ) = 0 := by
  rw [circleSLPINN_apply, circleRegularizer_apply]
  by_cases hτ : τ ∈ Icc Real.pi (2 * Real.pi)
  · have hδ0 : δ 0 = 1 := hδ.2.1 0 ⟨le_rfl, by norm_num⟩
    simp only [hτ, ite_true, hδ0, mul_zero, Real.exp_zero, mul_one, sub_self, zero_mul]
  · simp only [hτ, ite_false]
    ring

/-! ### Benchmark Forcing `f(x, y) = (1 - x²)²` & Intended-Domain Non-Vacuity -/

/-- Compatible benchmark forcing `f(x, y) = (1 - x²)²` from Figure `\ref{fig2}`
(`Circular_Domain.tex:221`). -/
@[expose] noncomputable def circleTestForcing (p : E2) : ℝ := (1 - (p 0) ^ 2) ^ 2

lemma circleTestForcing_apply (p : E2) : circleTestForcing p = (1 - (p 0) ^ 2) ^ 2 := rfl

/-- `circleTestForcing` is `C^∞` on `ℝ²`. -/
theorem contDiff_circleTestForcing : ContDiff ℝ (⊤ : ℕ∞) circleTestForcing :=
  (contDiff_const.sub ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.pow 2)).pow 2

/-- `circleTestForcing` satisfies the compatibility condition `\eqref{compat:circle}`
(`SatisfiesCompatibility 1 2`) at `(±1, 0)`. -/
theorem satisfiesCompatibility_circleTestForcing :
    SatisfiesCompatibility 1 2 circleTestForcing := by
  intro α β hαβ
  cases β with
  | zero =>
    have hα : α ≤ 1 := by omega
    interval_cases α
    · simp [iteratedPartialXY_zero_zero, circleTestForcing_apply]
    · have hdx : ∀ c : ℝ, iteratedPartialXY circleTestForcing 1 0 (mkE2 c 0) =
          -(4 * c * (1 - c ^ 2)) := fun c ↦ by
        rw [iteratedPartialXY_one_zero, partialX_apply]
        have hfn : (fun x ↦ circleTestForcing (mkE2 x (mkE2 c 0 1))) =
            fun x ↦ (1 - x ^ 2) ^ 2 := by
          ext x
          simp [circleTestForcing_apply]
        rw [hfn, mkE2_apply_zero]
        have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * c)) c := by
          simpa using (hasDerivAt_pow 2 c).const_sub (1 : ℝ)
        have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 2)
            (2 * (1 - c ^ 2) ^ 1 * -(2 * c)) c := hd1.pow 2
        rw [hd2.deriv]
        ring
      simp [hdx]
  | succ β =>
    have hzero : ∀ c : ℝ, iteratedPartialXY circleTestForcing α (β + 1) (mkE2 c 0) = 0 := by
      intro c
      rw [iteratedPartialXY_apply]
      have hinner : (fun x ↦ iteratedDeriv (β + 1)
            (fun y ↦ circleTestForcing (mkE2 x y)) (mkE2 c 0 1)) = fun _ ↦ (0 : ℝ) := by
        ext x
        have hconst : (fun y : ℝ ↦ circleTestForcing (mkE2 x y)) =
            fun _ ↦ (1 - x ^ 2) ^ 2 := by
          ext y
          simp [circleTestForcing_apply]
        rw [hconst, iteratedDeriv_const]
        simp
      rw [hinner, iteratedDeriv_const]
      simp
    exact ⟨hzero 1, hzero (-1)⟩

/-- Explicit outer limit solution `u⁰(x, y) = (√(1 - x²) - y) (1 - x²)²` for the Figure `\ref{fig2}`
benchmark forcing `f(x, y) = (1 - x²)²`. -/
theorem limitSol_circleTestForcing (p : E2) :
    limitSol 1 1 circleTestForcing p =
      (Real.sqrt (1 - (p 0) ^ 2) - p 1) * (1 - (p 0) ^ 2) ^ 2 := by
  simp [limitSol_apply, upperBoundary_apply, circleTestForcing_apply,
    intervalIntegral.integral_const]

private lemma memLp_circleOmega_of_continuous {g : E2 → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (circleOmega : Set E2)) := by
  have hfin : IsFiniteMeasure (volume.restrict (circleOmega : Set E2)) :=
    ⟨by simpa using isBounded_circleOmega.measure_lt_top⟩
  obtain ⟨C, hC⟩ :=
    isBounded_circleOmega.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem circleOmega.isOpen.measurableSet] with p hp
  exact hC p (subset_closure hp)

/-- `L²(Ω)` representative of the benchmark forcing `f(x, y) = (1 - x²)²` on the unit disk. -/
noncomputable def circleTestForcingLp : Lp ℝ 2 (volume.restrict (circleOmega : Set E2)) :=
  (memLp_circleOmega_of_continuous contDiff_circleTestForcing.continuous).toLp circleTestForcing

lemma circleTestForcingLp_ae :
    (circleTestForcingLp : E2 → ℝ) =ᵐ[volume.restrict (circleOmega : Set E2)] circleTestForcing :=
  (memLp_circleOmega_of_continuous contDiff_circleTestForcing.continuous).coeFn_toLp

private lemma combine_exists_pred {α β : Type} {Cut : α → Prop} {Sol : ℝ → β → Prop}
    {Rel : α → ℝ → ℝ → β → β → Prop}
    (hcut : ∃ δ : α, Cut δ)
    (hsol : ∀ ε : ℝ, 0 < ε → ∃ u : β, Sol ε u)
    (hconv : ∀ δ : α, Cut δ → ∃ κ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ u : β, Sol ε u → ∃ v : β, Rel δ κ ε u v) :
    ∃ δ : α, Cut δ ∧ ∃ κ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ u v : β, Sol ε u ∧ Rel δ κ ε u v := by
  obtain ⟨δ, hδ⟩ := hcut
  obtain ⟨κ, hκ, hc⟩ := hconv δ hδ
  refine ⟨δ, hδ, κ, hκ, fun ε hε hε1 ↦ ?_⟩
  obtain ⟨u, hu⟩ := hsol ε hε
  obtain ⟨v, hv⟩ := hc ε hε hε1 u hu
  exact ⟨u, v, hu, hv⟩

private lemma exists_weakSol_circle {ε : ℝ} (hε : 0 < ε) :
    ∃ u_eps : TauCeti.W1p0 volume circleOmega 2,
      IsWeakConvectionDiffSolution circleOmega ε circleTestForcingLp u_eps :=
  (existsUnique_weakConvectionDiffSolution isBounded_circleOmega hε circleTestForcingLp).exists

/-- Intended-domain non-vacuity of `conver_thm_circle`: for the Figure `\ref{fig2}` benchmark
forcing `f(x, y) = (1 - x²)²` (`Circular_Domain.tex:221`), a smooth cut-off `δ` and weak
solutions `u^ε ∈ H¹₀(Ω)` exist for every `ε ∈ (0, 1]` and satisfy the `O(√ε)` boundary-layer
convergence bound. -/
theorem circleTestForcing_converges :
    ∃ δ : ℝ → ℝ, IsCutoff 1 δ ∧
      ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ u_eps U0_w : TauCeti.W1p0 volume circleOmega 2,
          IsWeakConvectionDiffSolution circleOmega ε circleTestForcingLp u_eps ∧
          TauCeti.W1p.value (U0_w : TauCeti.W1p volume circleOmega 2)
            =ᵐ[volume.restrict (circleOmega : Set E2)]
              (fun p ↦ limitSol 1 1 circleTestForcing p +
                circleCutoffCorrector circleTestForcing δ ε p) ∧
          TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume circleOmega 2)
            =ᵐ[volume.restrict (circleOmega : Set E2)]
              ∇ (fun p ↦ limitSol 1 1 circleTestForcing p +
                circleCutoffCorrector circleTestForcing δ ε p) ∧
          ‖TauCeti.W1p.value ((u_eps - U0_w : TauCeti.W1p0 volume circleOmega 2) :
              TauCeti.W1p volume circleOmega 2)‖ +
            Real.sqrt ε * ‖((u_eps - U0_w : TauCeti.W1p0 volume circleOmega 2) :
              TauCeti.W1p volume circleOmega 2)‖ ≤ κ * Real.sqrt ε :=
  combine_exists_pred (exists_isCutoff zero_lt_one) (fun _ hε ↦ exists_weakSol_circle hε)
    (fun _ hδ ↦ conver_thm_circle contDiff_circleTestForcing
      satisfiesCompatibility_circleTestForcing hδ circleTestForcingLp circleTestForcingLp_ae)

end Papers.arxiv_2312_03295
