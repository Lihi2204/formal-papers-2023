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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2312_03295.Compatibility
public import Papers.arxiv_2312_03295.Defs
public import Papers.arxiv_2312_03295.EllipticCoordinates

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Papers.arxiv_2312_03295.CorrectorEstimates
import Papers.arxiv_2312_03295.CorrectorGluing
import Papers.arxiv_2312_03295.CorrectorResidual
import Papers.arxiv_2312_03295.EnergyMethod
import Papers.arxiv_2312_03295.LimitSolRegularity

/-!
# Boundary Layer Convergence and SL-PINN Ansatz on the Elliptical Domain

Formalizes Section 4 (`Elliptical_Domain.tex`) and the Appendix convergence theorem
(`Appendix.tex:327-380`) of Gie, Hong, Jung, and Lee (`arXiv:2312.03295`) for the singularly
perturbed convection-diffusion equation `-ε Δu^ε - u^ε_y = f` on the elliptical domain
`Ω = {(x, y) | x²/A² + y²/B² < 1}` with `A = a cosh R` and `B = a sinh R`, under standard Lean
axioms.

## Main declarations

* `ellipseCutoffCorrector`, `ellipseCutoffCorrector_eq_zero_on_core`,
  `ellipseCutoffCorrector_ellipticMap`, `contDiff_ellipseCutoffCorrector`,
  `limitSol_add_ellipseCutoffCorrector_frontier`: branch-cut-free globally `C²` Cartesian cut-off
  corrector `φ̄⁰`, core vanishing, coordinate pullback, and exact boundary cancellation with `u⁰`.
* `ellipseApprox_residual_bound`, `conver_thm_ellipse`: uniform `O(√ε)` `L²(Ω)` residual bound
  and Theorem `\ref{conver_thm_ellipse}` / Appendix convergence theorem (`Appendix.tex:327-380`).
* `ellipseRegularizer`, `ellipseRegularizer_pos_of_mem_coordDomain`, `ellipseSLPINN`,
  `ellipseSLPINN_bdry`: elliptical SL-PINN ansatz `\eqref{e:EPINN_scheme_ellipse01}`, boundary
  regularizer `\eqref{e:ellipse_reg01}`, interior positivity, and exact boundary vanishing at
  `η = 0`.
* `ellipseTestForcing`, `limitSol_ellipseTestForcing`, `contDiff_ellipseTestForcing`,
  `satisfiesCompatibility_ellipseTestForcing`, `ellipseTestForcingLp`,
  `ellipseTestForcing_converges`, `ellipseFig6_semiAxes`, `ellipseFig6_params_converges`: Figure
  `\ref{fig6}` benchmark `f(x, y) = (1 - (x/A)²)² / B` and intended-domain non-vacuity at
  `(A, B) = (4, 1)`.

## Source correspondence

Corresponds to Section 4 (`Elliptical_Domain.tex:8-147, 257`, including Theorem
`\ref{conver_thm_ellipse}`, `\eqref{e:EPINN_scheme_ellipse01}`, `\eqref{e:ellipse_reg01}`, and
Figure `\ref{fig6}`) and the Appendix convergence theorem (`Appendix.tex:327-380`) in
`arXiv:2312.03295`.

-/

public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology Gradient

/-! ### Cartesian Cut-Off Boundary-Layer Corrector `φ̄⁰` -/

/-- Classical decidability of membership in the focal segment `[-a, a] × {0}`. -/
noncomputable local instance instDecidableMemFocalSegment (a : ℝ) (q : E2) :
    Decidable (q ∈ focalSegment a) :=
  Classical.propDecidable _

/-- Branch-cut-free Cartesian cut-off boundary-layer corrector `φ̄⁰` on the elliptical domain
`Ω = {(x, y) | x²/(a cosh R)² + y²/(a sinh R)² < 1}` (`Elliptical_Domain.tex:81-83`,
`Appendix.tex:83`). -/
@[expose] noncomputable def ellipseCutoffCorrector (a R : ℝ) (f : E2 → ℝ) (δ : ℝ → ℝ) (ε : ℝ)
    (q : E2) : ℝ :=
  if q 1 < 0 ∧ q ∉ focalSegment a then
    boundaryTraceCS (a * Real.cosh R) (a * Real.sinh R) f
      (ellipticCos a q) (ellipticSin a q) *
      Real.exp (a * Real.cosh R * ellipticSin a q / ε * ellipticEta a R q) *
      δ (ellipticEta a R q)
  else 0

lemma ellipseCutoffCorrector_apply (a R : ℝ) (f : E2 → ℝ) (δ : ℝ → ℝ) (ε : ℝ) (q : E2) :
    ellipseCutoffCorrector a R f δ ε q =
      if q 1 < 0 ∧ q ∉ focalSegment a then
        boundaryTraceCS (a * Real.cosh R) (a * Real.sinh R) f
          (ellipticCos a q) (ellipticSin a q) *
          Real.exp (a * Real.cosh R * ellipticSin a q / ε * ellipticEta a R q) *
          δ (ellipticEta a R q)
      else 0 := rfl

/-- The Cartesian cut-off corrector vanishes identically on the open elliptic core
`{q | ellipticCoshXi a q < cosh (R / 4)}` surrounding the focal segment. -/
theorem ellipseCutoffCorrector_eq_zero_on_core {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (f : E2 → ℝ) {δ : ℝ → ℝ} (hδ : IsCutoff R δ) (ε : ℝ) {q : E2}
    (hcore : ellipticCoshXi a q < Real.cosh (R / 4)) :
    ellipseCutoffCorrector a R f δ ε q = 0 := by
  rw [ellipseCutoffCorrector_apply]
  split_ifs with h
  · have hgt : 3 * R / 4 < ellipticEta a R q := ellipticEta_gt_of_mem_core ha hR h.2 hcore
    have hxi_pos : 0 < ellipticXi a q := ellipticXi_pos_of_notMem_focalSegment ha h.2
    have hle : ellipticEta a R q ≤ R := by rw [ellipticEta_apply]; linarith
    have hδ0 : δ (ellipticEta a R q) = 0 := hδ.2.2 _ ⟨hgt.le, hle⟩
    simp [hδ0]
  · rfl

/-- Pullback of `ellipseCutoffCorrector` under `ellipticMap a R` agrees with `cutoffCorrectorPhi0`
throughout the coordinate domain `coordDomain R = (0, R) × (0, 2π)`. -/
theorem ellipseCutoffCorrector_ellipticMap {a R : ℝ} (ha : 0 < a)
    (f : E2 → ℝ) (δ : ℝ → ℝ) (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ coordDomain R) :
    ellipseCutoffCorrector a R f δ ε (ellipticMap a R p) =
      cutoffCorrectorPhi0 (a * Real.cosh R)
        (boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f) δ ε p := by
  rw [coordDomain_def] at hp
  have hsh : 0 < a * Real.sinh (R - p.1) :=
    mul_pos ha (Real.sinh_pos_iff.mpr (by linarith [hp.1.2]))
  have hA : 0 < a * Real.cosh R := mul_pos ha (Real.cosh_pos R)
  have hq1 : ellipticMap a R p 1 = a * Real.sinh (R - p.1) * Real.sin p.2 := by
    rw [ellipticMap_apply, mkE2_apply_one]
  rw [ellipseCutoffCorrector_apply, cutoffCorrectorPhi0_apply, correctorPhi0_apply]
  rcases lt_trichotomy p.2 Real.pi with hlt | heq | hgt
  · have hsin : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hlt
    have hnot1 : ¬ (ellipticMap a R p 1 < 0 ∧ ellipticMap a R p ∉ focalSegment a) := by
      rintro ⟨hneg, _⟩; rw [hq1] at hneg; linarith [mul_pos hsh hsin]
    have hnot2 : p.2 ∉ Icc Real.pi (2 * Real.pi) := fun h ↦ hlt.not_ge h.1
    simp [hnot1, hnot2]
  · have hsin : Real.sin p.2 = 0 := by rw [heq, Real.sin_pi]
    have hnot1 : ¬ (ellipticMap a R p 1 < 0 ∧ ellipticMap a R p ∉ focalSegment a) := by
      rintro ⟨hneg, _⟩; rw [hq1, hsin, mul_zero] at hneg; exact lt_irrefl 0 hneg
    have hmem2 : p.2 ∈ Icc Real.pi (2 * Real.pi) := ⟨heq.ge, by linarith [Real.pi_pos]⟩
    have hv0 : boundaryTrace (a * Real.cosh R) (a * Real.sinh R) f p.2 = 0 := by
      rw [boundaryTrace_eq_boundaryTraceCS hA f hmem2, hsin, boundaryTraceCS_apply]
      simp
    simp [hnot1, hmem2, hv0]
  · have hsin : Real.sin p.2 < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := p.2 - Real.pi)
        (by linarith) (by linarith [hp.2.2])
      rw [Real.sin_sub_pi] at h; linarith
    have hneg : ellipticMap a R p 1 < 0 := by
      rw [hq1]; exact mul_neg_of_pos_of_neg hsh hsin
    have hcond : ellipticMap a R p 1 < 0 ∧ ellipticMap a R p ∉ focalSegment a :=
      ⟨hneg, fun hf ↦ hneg.ne hf.2⟩
    have hmem2 : p.2 ∈ Icc Real.pi (2 * Real.pi) := ⟨hgt.le, hp.2.2.le⟩
    split_ifs
    rw [ellipticEta_ellipticMap ha hp.1.2, ellipticCos_ellipticMap ha hp.1.2,
      ellipticSin_ellipticMap ha hp.1.2, boundaryTrace_eq_boundaryTraceCS hA f hmem2]

private lemma isClosed_focalSegment (a : ℝ) : IsClosed (focalSegment a) := by
  have heq : focalSegment a = {q : E2 | |q 0| ≤ a} ∩ {q : E2 | q 1 = 0} := rfl
  rw [heq]
  exact (isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous.abs) continuous_const).inter
    (isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)

private lemma ellipticCos_eq_pm_one_of_y_zero {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) (hy : q 1 = 0) :
    ellipticCos a q = 1 ∨ ellipticCos a q = -1 := by
  have hx_gt : a < |q 0| := not_le.mp fun h ↦ hq ⟨h, hy⟩
  have hch : Real.cosh (ellipticXi a q) = ellipticCoshXi a q :=
    cosh_ellipticXi_of_notMem_focalSegment ha hq
  rw [ellipticCos_apply, hch, ellipticCoshXi_apply, hy]
  by_cases h0 : 0 ≤ q 0
  · have hxa : a < q 0 := by rwa [abs_of_nonneg h0] at hx_gt
    have h1 : Real.sqrt ((q 0 - a) ^ 2 + 0 ^ 2) = q 0 - a := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt ((q 0 + a) ^ 2 + 0 ^ 2) = q 0 + a := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
    left
    rw [h1, h2]
    have hden : a * ((q 0 - a + (q 0 + a)) / (2 * a)) = q 0 := by field_simp [ha.ne']; ring
    rw [hden, div_self (by linarith)]
  · push Not at h0
    have hxa : a < -q 0 := by rwa [abs_of_neg h0] at hx_gt
    have h1 : Real.sqrt ((q 0 - a) ^ 2 + 0 ^ 2) = a - q 0 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
      ring
    have h2 : Real.sqrt ((q 0 + a) ^ 2 + 0 ^ 2) = -q 0 - a := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]
      ring
    right
    rw [h1, h2]
    have hden : a * ((a - q 0 + (-q 0 - a)) / (2 * a)) = -q 0 := by field_simp [ha.ne']; ring
    rw [hden, div_neg, div_self h0.ne]

/-- Global `C²` regularity of the Cartesian cut-off corrector `ellipseCutoffCorrector` under
`f ∈ C³` and the order-2 compatibility condition `\eqref{compat:ellpise}` at `(±a cosh R, 0)`. -/
theorem contDiff_ellipseCutoffCorrector {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f)
    {δ : ℝ → ℝ} (hδ : IsCutoff R δ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (ellipseCutoffCorrector a R f δ ε) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hcore : ellipticCoshXi a q < Real.cosh (R / 4)
  · have hev : ellipseCutoffCorrector a R f δ ε =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_ellipticCore a R).mem_nhds hcore)
        fun p hp ↦ ellipseCutoffCorrector_eq_zero_on_core ha hR f hδ ε hp
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hq_not : q ∉ focalSegment a := fun hfoc ↦
      hcore (focalSegment_subset_ellipticCore ha hR hfoc)
    let U : Set E2 := (focalSegment a)ᶜ
    have hU : IsOpen U := (isClosed_focalSegment a).isOpen_compl
    let g : ℝ × ℝ → ℝ := fun x ↦
      boundaryTraceCS (a * Real.cosh R) (a * Real.sinh R) f x.1 x.2
    let φ : E2 → ℝ × ℝ := fun p ↦ (ellipticCos a p, ellipticSin a p)
    let h : E2 → ℝ := fun p ↦
      Real.exp (a * Real.cosh R * ellipticSin a p / ε * ellipticEta a R p) *
        δ (ellipticEta a R p)
    let F : E2 → ℝ := fun p ↦ g (φ p) * h p
    have hg_cd : ContDiff ℝ 2 g := (contDiff_boundaryTraceCS hf).of_le (by norm_num)
    have hφ_cd : ∀ p ∈ U, ContDiffAt ℝ 2 φ p := fun p hp ↦
      ((contDiffAt_ellipticCos ha hp).prodMk (contDiffAt_ellipticSin ha hp)).of_le (by simp)
    have hh_cd : ∀ p ∈ U, ContDiffAt ℝ 2 h p := fun p hp ↦ by
      have hη : ContDiffAt ℝ 2 (ellipticEta a R) p := (contDiffAt_ellipticEta ha hp).of_le (by simp)
      have hsin : ContDiffAt ℝ 2 (ellipticSin a) p := (contDiffAt_ellipticSin ha hp).of_le (by simp)
      have hexp : ContDiffAt ℝ 2
          (fun x ↦ Real.exp (a * Real.cosh R * ellipticSin a x / ε * ellipticEta a R x)) p :=
        Real.contDiff_exp.contDiffAt.comp p
          (((contDiffAt_const.mul hsin).div contDiffAt_const hε.ne').mul hη)
      have hδc : ContDiffAt ℝ 2 (fun x ↦ δ (ellipticEta a R x)) p := hδ.1.contDiffAt.comp p hη
      exact hexp.mul hδc
    have hF_cd : ContDiffOn ℝ 2 F U := fun p hp ↦
      ((hg_cd.contDiffAt.comp p (hφ_cd p hp)).mul (hh_cd p hp)).contDiffWithinAt
    have hvan : ∀ p ∈ U, p 1 = 0 →
        F p = 0 ∧ fderiv ℝ F p = 0 ∧ iteratedFDeriv ℝ 2 F p = 0 := fun p hp hy ↦ by
      have hc₀ : ellipticCos a p = 1 ∨ ellipticCos a p = -1 :=
        ellipticCos_eq_pm_one_of_y_zero ha hp hy
      have hs₀ : ellipticSin a p = 0 := by rw [ellipticSin_apply, hy, zero_div]
      obtain ⟨hg0, hg1, hg2⟩ := boundaryTraceCS_vanish_order2 (B := a * Real.sinh R) hf hcomp hc₀
      have hg0' : g (φ p) = 0 := by simpa [g, φ, hs₀] using hg0
      have hg1' : fderiv ℝ g (φ p) = 0 := by simpa [g, φ, hs₀] using hg1
      have hg2' : iteratedFDeriv ℝ 2 g (φ p) = 0 := by simpa [g, φ, hs₀] using hg2
      exact vanish_order2_comp_mul hg_cd.contDiffAt (hφ_cd p hp) (hh_cd p hp) hg0' hg1' hg2'
    have hite := contDiffOn_two_ite_neg_y hU hF_cd hvan
    have hev : ellipseCutoffCorrector a R f δ ε =ᶠ[𝓝 q]
        fun p : E2 ↦ if p 1 < 0 then F p else 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hq_not) fun p hp ↦ by
        rw [ellipseCutoffCorrector_apply]
        by_cases hneg : p 1 < 0
        · have hcond : p 1 < 0 ∧ p ∉ focalSegment a := ⟨hneg, hp⟩
          split_ifs
          dsimp only [F, g, φ, h]
          ring
        · simp [hneg]
    exact (hite.contDiffAt (hU.mem_nhds hq_not)).congr_of_eventuallyEq hev

/-- Exact cancellation `u⁰ + φ̄⁰ = 0` on the entire ellipse boundary
`∂Ω = frontier (ellipseOmega (a cosh R) (a sinh R))`. -/
theorem limitSol_add_ellipseCutoffCorrector_frontier {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (f : E2 → ℝ) {δ : ℝ → ℝ} (hδ : IsCutoff R δ) (ε : ℝ) {q : E2}
    (hq : q ∈ frontier (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)) :
    limitSol (a * Real.cosh R) (a * Real.sinh R) f q +
      ellipseCutoffCorrector a R f δ ε q = 0 := by
  let A := a * Real.cosh R
  let B := a * Real.sinh R
  have hA : 0 < A := mul_pos ha (Real.cosh_pos R)
  have hB : 0 < B := mul_pos ha (Real.sinh_pos_iff.mpr hR)
  by_cases hy : 0 ≤ q 1
  · have hnot : ¬ (q 1 < 0 ∧ q ∉ focalSegment a) := fun h ↦ (not_lt.mpr hy) h.1
    rw [limitSol_eq_zero_upper hB f hq hy, ellipseCutoffCorrector_apply]
    simp [hnot]
  · push Not at hy
    have hnotf : q ∉ focalSegment a := fun hf ↦ hy.ne hf.2
    have hη0 : ellipticEta a R q = 0 :=
      ellipticEta_eq_zero_of_mem_frontier_ellipseOmega ha hR hq
    have hξR : ellipticXi a q = R := by
      have := hη0; rw [ellipticEta_apply] at this; linarith
    have hcos : ellipticCos a q = q 0 / A := by rw [ellipticCos_apply, hξR]
    have hsin : ellipticSin a q = q 1 / B := by rw [ellipticSin_apply, hξR]
    have hδ0 : δ 0 = 1 := hδ.2.1 0 ⟨le_rfl, by linarith⟩
    have hclosed : IsClosed {p : E2 | (p 0) ^ 2 / A ^ 2 + (p 1) ^ 2 / B ^ 2 ≤ 1} := by
      have h0 : Continuous (fun p : E2 ↦ p 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1 : Continuous (fun p : E2 ↦ p 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact isClosed_le (((h0.pow 2).div_const _).add ((h1.pow 2).div_const _)) continuous_const
    have hle : (q 0) ^ 2 / A ^ 2 + (q 1) ^ 2 / B ^ 2 ≤ 1 :=
      closure_minimal (fun p hp ↦ ((mem_ellipseOmega_iff A B p).mp hp).le) hclosed hq.1
    have hge : 1 ≤ (q 0) ^ 2 / A ^ 2 + (q 1) ^ 2 / B ^ 2 := by
      refine not_lt.mp fun hlt ↦ hq.2 ?_
      rw [(ellipseOmega A B).isOpen.interior_eq]
      exact hlt
    have heq1 : (q 0) ^ 2 / A ^ 2 + (q 1) ^ 2 / B ^ 2 = 1 := le_antisymm hle hge
    have hCu : upperBoundary A B (q 0) = -q 1 := by
      rw [upperBoundary_apply]
      have hrad : 1 - (q 0) ^ 2 / A ^ 2 = (-q 1 / B) ^ 2 := by
        rw [div_pow, neg_sq]; linarith
      rw [hrad, Real.sqrt_sq (div_nonneg (by linarith) hB.le), mul_div_cancel₀ _ hB.ne']
    have hcond : q 1 < 0 ∧ q ∉ focalSegment a := ⟨hy, hnotf⟩
    rw [ellipseCutoffCorrector_apply]
    split_ifs
    rw [hη0, mul_zero, Real.exp_zero, mul_one, hδ0, mul_one,
      hcos, hsin, boundaryTraceCS_apply, limitSol_apply, hCu]
    have hAx : A * (q 0 / A) = q 0 := mul_div_cancel₀ _ hA.ne'
    have hBy : B * (q 1 / B) = q 1 := mul_div_cancel₀ _ hB.ne'
    have hBy' : -B * (q 1 / B) = -q 1 := by rw [neg_mul, hBy]
    rw [hAx, hBy, hBy', intervalIntegral.integral_symm (a := q 1) (b := -q 1), add_neg_cancel]

/-! ### Residual Estimate & Main Convergence Theorem `\ref{conver_thm_ellipse}` -/

private lemma continuous_partialY_of_contDiff {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (partialY φ) := by
  have heq : partialY φ = fun q ↦ fderiv ℝ φ q (prodToE2CLE (0, 1)) := by
    ext q
    rw [partialY_apply]
    have h1 : HasDerivAt (fun y : ℝ ↦ (q 0, y)) (0, (1 : ℝ)) (q 1) :=
      (hasDerivAt_const (q 1) (q 0)).prodMk (hasDerivAt_id (q 1))
    have hcurve : HasDerivAt (fun y : ℝ ↦ mkE2 (q 0) y) (prodToE2CLE (0, 1)) (q 1) :=
      prodToE2CLE.hasFDerivAt.comp_hasDerivAt (q 1) h1
    have hφq : HasFDerivAt φ (fderiv ℝ φ q) (mkE2 (q 0) (q 1)) := by
      rw [mkE2_eta]; exact (hφ.differentiable (by norm_num) q).hasFDerivAt
    exact (hφq.comp_hasDerivAt (q 1) hcurve).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (prodToE2CLE (0, 1))).continuous.comp
    (hφ.fderiv_right (m := 0) (by norm_num)).continuous

private lemma continuous_convectionDiffOp_of_contDiff (ε : ℝ) {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (convectionDiffOp ε φ) := by
  have heq : convectionDiffOp ε φ = fun q ↦ -ε * Δ φ q - partialY φ q :=
    funext (convectionDiffOp_apply ε φ)
  rw [heq]
  exact (continuous_const.mul (continuous_laplacian_of_contDiff hφ)).sub
    (continuous_partialY_of_contDiff hφ)

private lemma convectionDiffOp_eq_zero_of_eventuallyEq_zero (ε : ℝ) {φ : E2 → ℝ} {q : E2}
    (hev : φ =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ)) :
    convectionDiffOp ε φ q = 0 := by
  have hlap : Δ φ q = 0 := by
    have hit : iteratedFDeriv ℝ 2 φ q = iteratedFDeriv ℝ 2 (fun _ : E2 ↦ (0 : ℝ)) q :=
      (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev 2).eq_of_nhds
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 2) ℝ)) q, hit, iteratedFDeriv_const_of_ne two_ne_zero]
    simp
  have hpy : partialY φ q = 0 := by
    rw [partialY_apply]
    have hcont : ContinuousAt (fun y : ℝ ↦ mkE2 (q 0) y) (q 1) :=
      (continuous_mkE2.comp (continuous_const.prodMk continuous_id)).continuousAt
    have hev_y : (fun y : ℝ ↦ φ (mkE2 (q 0) y)) =ᶠ[𝓝 (q 1)] fun _ ↦ (0 : ℝ) :=
      hev.comp_tendsto (by simpa [mkE2_eta] using hcont.tendsto)
    rw [hev_y.deriv_eq, deriv_const]
  rw [convectionDiffOp_apply, hlap, hpy]
  ring

private lemma ellipticTransformedOp_congr_nhds {a R ε : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hev : u =ᶠ[𝓝 p] v) :
    ellipticTransformedOp a R ε u p = ellipticTransformedOp a R ε v p := by
  have hcont1 : ContinuousAt (fun η : ℝ ↦ (η, p.2)) p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hcont2 : ContinuousAt (fun τ : ℝ ↦ (p.1, τ)) p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hev1 : (fun η : ℝ ↦ u (η, p.2)) =ᶠ[𝓝 p.1] fun η : ℝ ↦ v (η, p.2) :=
    hev.comp_tendsto hcont1.tendsto
  have hev2 : (fun τ : ℝ ↦ u (p.1, τ)) =ᶠ[𝓝 p.2] fun τ : ℝ ↦ v (p.1, τ) :=
    hev.comp_tendsto hcont2.tendsto
  rw [ellipticTransformedOp_apply, ellipticTransformedOp_apply,
    partialEta_apply, partialEta_apply, partialTau_apply, partialTau_apply,
    iteratedPartialEtaTau_apply, iteratedPartialEtaTau_apply,
    iteratedPartialEtaTau_apply, iteratedPartialEtaTau_apply]
  simp only [iteratedDeriv_zero]
  rw [hev1.deriv_eq, hev2.deriv_eq, hev1.iteratedDeriv_eq 2, hev2.iteratedDeriv_eq 2]

private lemma convectionDiffOp_ellipseCutoffCorrector_supp {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f)
    {δ : ℝ → ℝ} (hδ : IsCutoff R δ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ coordDomain R) (hp1 : 3 * R / 4 ≤ p.1) :
    convectionDiffOp ε (ellipseCutoffCorrector a R f δ ε) (ellipticMap a R p) = 0 := by
  rw [coordDomain_def] at hp
  have hφ_cd := contDiff_ellipseCutoffCorrector ha hR hf hcomp hδ hε
  let g : ℝ → ℝ := fun t ↦
    convectionDiffOp ε (ellipseCutoffCorrector a R f δ ε) (ellipticMap a R (t, p.2))
  have hg_cont : Continuous g :=
    (continuous_convectionDiffOp_of_contDiff ε hφ_cd).comp
      ((contDiff_ellipticMap a R).continuous.comp (continuous_id.prodMk continuous_const))
  have hev_zero : g =ᶠ[𝓝[>] p.1] fun _ ↦ (0 : ℝ) := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hp.1.2) fun t ht ↦ ?_
    have hcore : ellipticCoshXi a (ellipticMap a R (t, p.2)) < Real.cosh (R / 4) := by
      rw [ellipticCoshXi_ellipticMap ha ht.2, Real.cosh_lt_cosh,
        abs_of_pos (by linarith [ht.2]), abs_of_pos (by linarith)]
      linarith [ht.1]
    exact convectionDiffOp_eq_zero_of_eventuallyEq_zero ε
      (Filter.eventuallyEq_of_mem ((isOpen_ellipticCore a R).mem_nhds hcore)
        fun q hq ↦ ellipseCutoffCorrector_eq_zero_on_core ha hR f hδ ε hq)
  have ht1 : Tendsto g (𝓝[>] p.1) (𝓝 (g p.1)) :=
    hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto g (𝓝[>] p.1) (𝓝 0) := tendsto_const_nhds.congr' hev_zero.symm
  exact tendsto_nhds_unique ht1 ht0

/-- Uniform `O(√ε)` `L²(Ω)` residual bound for the boundary-layer approximation `u⁰ + φ̄⁰` on the
elliptical domain (`Appendix.tex:352-379`). -/
theorem ellipseApprox_residual_bound {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f)
    {δ : ℝ → ℝ} (hδ : IsCutoff R δ)
    (f_Lp : Lp ℝ 2 (volume.restrict
      (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)))
    (hf_ae : (f_Lp : E2 → ℝ)
      =ᵐ[volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)] f) :
    ∃ C > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      (eLpNorm (fun x ↦ f_Lp x - convectionDiffOp ε
          (fun p ↦ limitSol (a * Real.cosh R) (a * Real.sinh R) f p +
            ellipseCutoffCorrector a R f δ ε p) x)
        2 (volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2))).toReal ≤
        C * Real.sqrt ε := by
  let A := a * Real.cosh R
  let B := a * Real.sinh R
  let Ω := ellipseOmega A B
  have hA : 0 < A := mul_pos ha (Real.cosh_pos R)
  have hB : 0 < B := mul_pos ha (Real.sinh_pos_iff.mpr hR)
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by simp)
  have hlap_mem : MemLp (Δ (limitSol A B f)) 2 (volume.restrict (Ω : Set E2)) :=
    memLp_laplacian_limitSol hA hB hf3 hcomp
  obtain ⟨κ₁, hκ₁, hcorr⟩ := cutoffCorrector_ellipticOp_L2 ha hR hf hcomp hδ
  let M₀ := (eLpNorm (Δ (limitSol A B f)) 2 (volume.restrict (Ω : Set E2))).toReal
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have hM₀_eq : ENNReal.ofReal M₀ =
      eLpNorm (Δ (limitSol A B f)) 2 (volume.restrict (Ω : Set E2)) :=
    ENNReal.ofReal_toReal hlap_mem.eLpNorm_ne_top
  refine ⟨M₀ + A * κ₁, by positivity, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := hε.2
  let φ := ellipseCutoffCorrector a R f δ ε
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_ellipseCutoffCorrector ha hR hf3 hcomp hδ hε_pos
  have hres_ae :
      (fun x ↦ f_Lp x - convectionDiffOp ε (fun p ↦ limitSol A B f p + φ p) x)
        =ᵐ[volume.restrict (Ω : Set E2)]
      fun x ↦ ε * Δ (limitSol A B f) x - convectionDiffOp ε φ x := by
    filter_upwards [hf_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hfx hx
    have hu0_at : ContDiffAt ℝ 2 (limitSol A B f) x :=
      (limitSol_contDiffOn_two hA (hf.of_le (by simp))).contDiffAt (Ω.isOpen.mem_nhds hx)
    rw [hfx, convectionDiffOp_add ε hu0_at hφ_cd.contDiffAt,
      convectionDiffOp_apply ε (limitSol A B f) x, partialY_limitSol hf.continuous x]
    ring
  have hstrip_eq :
      eLpNorm (fun p ↦ convectionDiffOp ε φ (ellipticMap a R p)) 2
          (volume.restrict (coordDomainStrip R)) =
        eLpNorm (ellipticTransformedOp a R ε
            (cutoffCorrectorPhi0 A (boundaryTrace A B f) δ ε)) 2
          (volume.restrict (coordDomainStrip R)) := by
    refine eLpNorm_congr_ae ?_
    have hmeas_strip : MeasurableSet (coordDomainStrip R) := by
      rw [coordDomainStrip_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
    have hopen_dom : IsOpen (coordDomain R) := by
      rw [coordDomain_def]; exact isOpen_Ioo.prod isOpen_Ioo
    filter_upwards [ae_restrict_mem hmeas_strip] with p hp
    have hp_dom : p ∈ coordDomain R := by
      rw [coordDomainStrip_def] at hp; rw [coordDomain_def]
      exact ⟨⟨hp.1.1, by linarith [hp.1.2, hR]⟩, hp.2⟩
    rw [convectionDiffOp_ellipticMap ha hp_dom.1.2 hφ_cd.contDiffAt]
    refine ellipticTransformedOp_congr_nhds
      (Filter.eventuallyEq_of_mem (hopen_dom.mem_nhds hp_dom) fun q hq ↦ ?_)
    exact ellipseCutoffCorrector_ellipticMap ha f δ ε hq
  have hφ_bd :
      eLpNorm (convectionDiffOp ε φ) 2 (volume.restrict (Ω : Set E2)) ≤
        ENNReal.ofReal (A * κ₁ * Real.sqrt ε) := by
    have h1 := eLpNorm_ellipseOmega_le_coordDomainStrip ha hR
      (fun p hp hp1 ↦ convectionDiffOp_ellipseCutoffCorrector_supp ha hR hf3 hcomp hδ hε_pos hp hp1)
    rw [hstrip_eq] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hcorr ε hε) zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul hA.le]
    refine ENNReal.ofReal_le_ofReal ?_
    ring_nf; rfl
  have hu0_bd :
      eLpNorm (fun x ↦ ε * Δ (limitSol A B f) x) 2 (volume.restrict (Ω : Set E2)) ≤
        ENNReal.ofReal (M₀ * Real.sqrt ε) := by
    change eLpNorm (ε • Δ (limitSol A B f)) 2 (volume.restrict (Ω : Set E2)) ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε_pos.le, ← hM₀_eq,
      ← ENNReal.ofReal_mul hε_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ε ≤ Real.sqrt ε := by
      have hle1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le1
      nlinarith [Real.mul_self_sqrt hε_pos.le, Real.sqrt_nonneg ε]
    nlinarith
  have htot :
      eLpNorm (fun x ↦ f_Lp x - convectionDiffOp ε (fun p ↦ limitSol A B f p + φ p) x) 2
          (volume.restrict (Ω : Set E2)) ≤
        ENNReal.ofReal ((M₀ + A * κ₁) * Real.sqrt ε) := by
    rw [eLpNorm_congr_ae hres_ae]
    have htri : eLpNorm (fun x ↦ ε * Δ (limitSol A B f) x - convectionDiffOp ε φ x) 2
          (volume.restrict (Ω : Set E2)) ≤
        eLpNorm (fun x ↦ ε * Δ (limitSol A B f) x) 2 (volume.restrict (Ω : Set E2)) +
          eLpNorm (convectionDiffOp ε φ) 2 (volume.restrict (Ω : Set E2)) :=
      eLpNorm_sub_le (by norm_num)
    refine htri.trans ((add_le_add hu0_bd hφ_bd).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    ring_nf; rfl
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

private lemma gradient_add_at {u v : E2 → ℝ} {p : E2}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    ∇ (fun x ↦ u x + v x) p = ∇ u p + ∇ v p := by
  have hfd : fderiv ℝ (fun x ↦ u x + v x) p = fderiv ℝ u p + fderiv ℝ v p :=
    (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv
  rw [gradient, gradient, gradient, hfd, map_add]

private lemma laplacian_add_at {u v : E2 → ℝ} {p : E2}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    Δ (fun x ↦ u x + v x) p = Δ u p + Δ v p := by
  have h1 := convectionDiffOp_add (-1) hu hv
  have h0 := convectionDiffOp_add 0 hu hv
  simp only [convectionDiffOp_apply, neg_neg, one_mul, neg_zero, zero_mul, zero_sub] at h1 h0
  linarith

/-- **Theorem `\ref{conver_thm_ellipse}` (`Elliptical_Domain.tex:102-108`) and Appendix convergence
theorem (`Appendix.tex:327-380`)**: boundary-layer convergence on the elliptical domain
`Ω = {(x, y) | x²/(a cosh R)² + y²/(a sinh R)² < 1}`. Under `f ∈ C^∞(ℝ²)` satisfying the order-2
compatibility condition `\eqref{compat:ellpise}` at `(±a cosh R, 0)` and a smooth cut-off `δ`,
there exists `κ > 0` independent of `ε ∈ (0, 1]` such that every weak solution `u^ε ∈ H¹₀(Ω)` of
`\eqref{e:ellipse}` satisfies
`‖u^ε - (u⁰ + φ̄⁰)‖_{L²(Ω)} + √ε ‖u^ε - (u⁰ + φ̄⁰)‖_{H¹(Ω)} ≤ κ √ε`. -/
theorem conver_thm_ellipse {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : E2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcomp : SatisfiesCompatibility (a * Real.cosh R) 2 f)
    {δ : ℝ → ℝ} (hδ : IsCutoff R δ)
    (f_Lp : Lp ℝ 2 (volume.restrict
      (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)))
    (hf_ae : (f_Lp : E2 → ℝ)
      =ᵐ[volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)] f) :
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ u_eps : TauCeti.W1p0 volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2,
        IsWeakConvectionDiffSolution (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) ε
          f_Lp u_eps →
        ∃ U0_w : TauCeti.W1p0 volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2,
          TauCeti.W1p.value (U0_w : TauCeti.W1p volume
              (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)
            =ᵐ[volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)]
              (fun p ↦ limitSol (a * Real.cosh R) (a * Real.sinh R) f p +
                ellipseCutoffCorrector a R f δ ε p) ∧
          TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume
              (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)
            =ᵐ[volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)]
              ∇ (fun p ↦ limitSol (a * Real.cosh R) (a * Real.sinh R) f p +
                ellipseCutoffCorrector a R f δ ε p) ∧
          ‖TauCeti.W1p.value ((u_eps - U0_w :
              TauCeti.W1p0 volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2) :
              TauCeti.W1p volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)‖ +
            Real.sqrt ε * ‖((u_eps - U0_w :
              TauCeti.W1p0 volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2) :
              TauCeti.W1p volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)‖ ≤
              κ * Real.sqrt ε := by
  let A := a * Real.cosh R
  let B := a * Real.sinh R
  let Ω := ellipseOmega A B
  have hA : 0 < A := mul_pos ha (Real.cosh_pos R)
  have hB : 0 < B := mul_pos ha (Real.sinh_pos_iff.mpr hR)
  have hb : Bornology.IsBounded (Ω : Set E2) := isBounded_ellipseOmega hA hB
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by simp)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  refine (ellipseApprox_residual_bound ha hR hf hcomp hδ f_Lp hf_ae).elim fun C hC_pair ↦ ?_
  have hC_pos : 0 < C := hC_pair.1
  have hres := hC_pair.2
  refine ⟨5 * (2 * B + 1) * C, by positivity, fun ε hε hε1 u_eps hu_eps ↦ ?_⟩
  let φ := ellipseCutoffCorrector a R f δ ε
  let U0 := fun p ↦ limitSol A B f p + φ p
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_ellipseCutoffCorrector ha hR hf3 hcomp hδ hε
  have hu0_c2 : ContDiffOn ℝ 2 (limitSol A B f) (Ω : Set E2) := limitSol_contDiffOn_two hA hf2
  have hU0_c2 : ContDiffOn ℝ 2 U0 (Ω : Set E2) := hu0_c2.add hφ_cd.contDiffOn
  have hU0_cont : ContinuousOn U0 (closure (Ω : Set E2)) :=
    (limitSol_continuousOn_closure hf.continuous).add hφ_cd.continuous.continuousOn
  have hU0_bdry : ∀ x ∈ frontier (Ω : Set E2), U0 x = 0 := fun _ hx ↦
    limitSol_add_ellipseCutoffCorrector_frontier ha hR f hδ ε hx
  have hU0_grad : MemLp (∇ U0) 2 (volume.restrict (Ω : Set E2)) := by
    have hsum := (memLp_grad_limitSol hA hB hf3 hcomp).add (memLp_grad_of_contDiff hb hφ_cd)
    refine hsum.ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with p hp
    have hu_d : DifferentiableAt ℝ (limitSol A B f) p :=
      (hu0_c2.contDiffAt (Ω.isOpen.mem_nhds hp)).differentiableAt (by norm_num)
    exact (gradient_add_at hu_d (hφ_cd.differentiable (by norm_num) p)).symm
  have hU0_lap : MemLp (Δ U0) 2 (volume.restrict (Ω : Set E2)) := by
    have hsum := (memLp_laplacian_limitSol hA hB hf3 hcomp).add
      (memLp_laplacian_of_contDiff hb hφ_cd)
    refine hsum.ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with p hp
    exact (laplacian_add_at (hu0_c2.contDiffAt (Ω.isOpen.mem_nhds hp)) hφ_cd.contDiffAt).symm
  refine (convectionDiff_energy_estimate hb hB hε hε1
    (fun _ hx ↦ ellipseOmega_y_mem_Icc hB hx) hu_eps hU0_c2 hU0_cont hU0_bdry hU0_grad hU0_lap
    (mul_nonneg hC_pos.le (Real.sqrt_nonneg ε)) (hres ε ⟨hε, hε1⟩)).elim fun U0_w hU0_prop ↦ ?_
  exact ⟨U0_w, hU0_prop.1, hU0_prop.2.1,
    hU0_prop.2.2.trans_eq (mul_assoc (5 * (2 * B + 1)) C (Real.sqrt ε)).symm⟩

/-! ### Elliptical SL-PINN Ansatz (`\eqref{e:EPINN_scheme_ellipse01}`, `\eqref{e:ellipse_reg01}`) -/

/-- Elliptical SL-PINN boundary regularizing term `C(η, τ)` (`\eqref{e:ellipse_reg01}`). -/
@[expose] noncomputable def ellipseRegularizer (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Ioo 0 Real.pi then
    1 - ((R - p.1) / R) ^ 3
  else
    1 - ((R - p.1) / R) ^ 3 - ((R - p.1) / R * Real.sin p.2) ^ 3

lemma ellipseRegularizer_apply (R : ℝ) (p : ℝ × ℝ) :
    ellipseRegularizer R p =
      if p.2 ∈ Ioo 0 Real.pi then
        1 - ((R - p.1) / R) ^ 3
      else
        1 - ((R - p.1) / R) ^ 3 - ((R - p.1) / R * Real.sin p.2) ^ 3 := rfl

lemma ellipseRegularizer_upper (R : ℝ) {η τ : ℝ} (hτ : τ ∈ Ioo 0 Real.pi) :
    ellipseRegularizer R (η, τ) = 1 - ((R - η) / R) ^ 3 := by
  simp only [ellipseRegularizer_apply, hτ, ite_true]

lemma ellipseRegularizer_lower (R : ℝ) {η τ : ℝ} (hτ : τ ∈ Icc Real.pi (2 * Real.pi)) :
    ellipseRegularizer R (η, τ) =
      1 - ((R - η) / R) ^ 3 - ((R - η) / R * Real.sin τ) ^ 3 := by
  have hnot : τ ∉ Ioo 0 Real.pi := fun h ↦ by linarith [h.2, hτ.1]
  simp only [ellipseRegularizer_apply, hnot, ite_false]

/-- On the open coordinate rectangle `coordDomain R = (0, R) × (0, 2π)`, the elliptical SL-PINN
regularizer `C(η, τ)` is strictly positive. -/
theorem ellipseRegularizer_pos_of_mem_coordDomain {R : ℝ} {p : ℝ × ℝ} (hp : p ∈ coordDomain R) :
    0 < ellipseRegularizer R p := by
  rw [coordDomain_def] at hp
  have hR : 0 < R := hp.1.1.trans hp.1.2
  have hq_pos : 0 < (R - p.1) / R := div_pos (by linarith [hp.1.2]) hR
  have hq_lt1 : (R - p.1) / R < 1 := (div_lt_one hR).mpr (by linarith [hp.1.1])
  have hcub : 0 < 1 - ((R - p.1) / R) ^ 3 := by nlinarith [sq_nonneg ((R - p.1) / R)]
  rw [ellipseRegularizer_apply]
  split_ifs with hmem
  · exact hcub
  · have hsin_le : Real.sin p.2 ≤ 0 := by
      have hge : Real.pi ≤ p.2 := not_lt.mp fun hlt ↦ hmem ⟨hp.2.1, hlt⟩
      have hnn := Real.sin_nonneg_of_mem_Icc (x := p.2 - Real.pi)
        ⟨by linarith, by linarith [hp.2.2]⟩
      rw [Real.sin_sub_pi] at hnn
      linarith
    have hprod_le : (R - p.1) / R * Real.sin p.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq_pos.le hsin_le
    have hprod_cub : ((R - p.1) / R * Real.sin p.2) ^ 3 ≤ 0 := by
      nlinarith [sq_nonneg ((R - p.1) / R * Real.sin p.2)]
    linarith

/-- Elliptical SL-PINN ansatz
`ṽ(η, τ) = (v̂(η, τ) - v̂(0, τ) φ̂⁰(η, τ)) C(η, τ)` (`\eqref{e:EPINN_scheme_ellipse01}`),
where `φ̂⁰(η, τ) = exp((a cosh R · sin τ / ε) η) χ_{[π, 2π]}(τ) δ(η)`. -/
@[expose] noncomputable def ellipseSLPINN (a R : ℝ) (δ : ℝ → ℝ) (ε : ℝ)
    (v_hat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (v_hat p - v_hat (0, p.2) *
      (if p.2 ∈ Icc Real.pi (2 * Real.pi) then
        Real.exp (a * Real.cosh R * Real.sin p.2 / ε * p.1) * δ p.1
      else 0)) *
    ellipseRegularizer R p

lemma ellipseSLPINN_apply (a R : ℝ) (δ : ℝ → ℝ) (ε : ℝ) (v_hat : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ellipseSLPINN a R δ ε v_hat p =
      (v_hat p - v_hat (0, p.2) *
          (if p.2 ∈ Icc Real.pi (2 * Real.pi) then
            Real.exp (a * Real.cosh R * Real.sin p.2 / ε * p.1) * δ p.1
          else 0)) *
        ellipseRegularizer R p := rfl

/-- Exact Dirichlet boundary vanishing `ṽ(0, τ) = 0` of the elliptical SL-PINN ansatz for all
`τ ∈ (0, 2π)` (`\eqref{e:EPINN_scheme_ellipse01}`, `\eqref{e:ellipse_reg01}`). -/
theorem ellipseSLPINN_bdry {a R : ℝ} (hR : 0 < R) {δ : ℝ → ℝ} (hδ : IsCutoff R δ)
    (ε : ℝ) (v_hat : ℝ × ℝ → ℝ) {τ : ℝ} (hτ : τ ∈ Ioo 0 (2 * Real.pi)) :
    ellipseSLPINN a R δ ε v_hat (0, τ) = 0 := by
  rw [ellipseSLPINN_apply, ellipseRegularizer_apply]
  by_cases hlt : τ < Real.pi
  · have hmem : τ ∈ Ioo 0 Real.pi := ⟨hτ.1, hlt⟩
    simp [hmem, div_self hR.ne']
  · have hmem : τ ∈ Icc Real.pi (2 * Real.pi) := ⟨not_lt.mp hlt, hτ.2.le⟩
    have hδ0 : δ 0 = 1 := hδ.2.1 0 ⟨le_rfl, by linarith⟩
    simp [hmem, hδ0]

/-! ### Figure `\ref{fig6}` Benchmark Forcing & Intended-Domain Non-Vacuity -/

/-- Benchmark forcing `f(x, y) = (1 - (x / A)²)² / B` from Figure `\ref{fig6}`
(`Elliptical_Domain.tex:257`). -/
@[expose] noncomputable def ellipseTestForcing (A B : ℝ) (p : E2) : ℝ :=
  (1 - (p 0 / A) ^ 2) ^ 2 / B

lemma ellipseTestForcing_apply (A B : ℝ) (p : E2) :
    ellipseTestForcing A B p = (1 - (p 0 / A) ^ 2) ^ 2 / B := rfl

/-- Explicit outer limit solution `u⁰(x, y) = (B √(1 - x²/A²) - y) (1 - (x/A)²)² / B` for the
Figure `\ref{fig6}` benchmark forcing `f(x, y) = (1 - (x / A)²)² / B`. -/
theorem limitSol_ellipseTestForcing (A B : ℝ) (p : E2) :
    limitSol A B (ellipseTestForcing A B) p =
      (upperBoundary A B (p 0) - p 1) * ((1 - (p 0 / A) ^ 2) ^ 2 / B) := by
  simp only [limitSol_apply, ellipseTestForcing_apply, mkE2_apply_zero,
    intervalIntegral.integral_const, smul_eq_mul]

/-- `ellipseTestForcing A B` is `C^∞` on `ℝ²`. -/
theorem contDiff_ellipseTestForcing (A B : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ellipseTestForcing A B) :=
  ((contDiff_const.sub
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const A).pow 2)).pow 2).div_const B

/-- `ellipseTestForcing A B` satisfies the order-2 compatibility condition `\eqref{compat:ellpise}`
at `(±A, 0)` for every `A ≠ 0`. -/
theorem satisfiesCompatibility_ellipseTestForcing {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    SatisfiesCompatibility A 2 (ellipseTestForcing A B) := by
  have hd_x : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - (t / A) ^ 2) ^ 2 / B)
      (2 * (1 - (x / A) ^ 2) * (-(2 * (x / A) * (1 / A))) / B) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / A) (1 / A) x := (hasDerivAt_id' x).div_const A
    have h2 : HasDerivAt (fun t : ℝ ↦ (t / A) ^ 2) (2 * (x / A) ^ (2 - 1) * (1 / A)) x :=
      h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 - (t / A) ^ 2) (-(2 * (x / A) * (1 / A))) x := by
      simpa using h2.const_sub 1
    have h4 : HasDerivAt (fun t : ℝ ↦ (1 - (t / A) ^ 2) ^ 2)
        (2 * (1 - (x / A) ^ 2) ^ (2 - 1) * (-(2 * (x / A) * (1 / A)))) x := h3.pow 2
    simpa using h4.div_const B
  intro α β h
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≤ 1 := by omega
    interval_cases α
    · simp only [iteratedPartialXY_zero_zero, ellipseTestForcing_apply, mkE2_apply_zero,
        div_self hA, neg_div]
      norm_num
    · simp only [iteratedPartialXY_one_zero, partialX_apply, mkE2_apply_zero, mkE2_apply_one,
        ellipseTestForcing_apply]
      rw [(hd_x A).deriv, (hd_x (-A)).deriv, div_self hA, neg_div, div_self hA]
      norm_num
  · have hzero : ∀ x y : ℝ, iteratedPartialXY (ellipseTestForcing A B) α β (mkE2 x y) = 0 := by
      intro x y
      rw [iteratedPartialXY_apply, mkE2_apply_zero, mkE2_apply_one]
      have hinner : (fun t : ℝ ↦ iteratedDeriv β (fun s ↦ ellipseTestForcing A B (mkE2 t s)) y) =
          fun _ ↦ (0 : ℝ) := by
        ext t
        have hc : (fun s : ℝ ↦ ellipseTestForcing A B (mkE2 t s)) =
            fun _ ↦ (1 - (t / A) ^ 2) ^ 2 / B := funext fun _ ↦ rfl
        simp [hc, iteratedDeriv_const, hβ]
      rw [hinner, iteratedDeriv_fun_const_zero]
    exact ⟨hzero A 0, hzero (-A) 0⟩

private lemma memLp_ellipseOmega_of_continuous {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {f : E2 → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (ellipseOmega A B : Set E2)) := by
  have hfin : IsFiniteMeasure (volume.restrict (ellipseOmega A B : Set E2)) :=
    ⟨by simpa using (isBounded_ellipseOmega hA hB).measure_lt_top⟩
  obtain ⟨C, hC⟩ := (isBounded_ellipseOmega hA hB).isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (ellipseOmega A B).isOpen.measurableSet] with p hp
  exact hC p (subset_closure hp)

/-- `L²(Ω)` representative of the benchmark forcing `ellipseTestForcing A B`. -/
noncomputable def ellipseTestForcingLp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Lp ℝ 2 (volume.restrict (ellipseOmega A B : Set E2)) :=
  (memLp_ellipseOmega_of_continuous hA hB (contDiff_ellipseTestForcing A B).continuous).toLp
    (ellipseTestForcing A B)

lemma ellipseTestForcingLp_ae {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (ellipseTestForcingLp hA hB : E2 → ℝ) =ᵐ[volume.restrict (ellipseOmega A B : Set E2)]
      ellipseTestForcing A B :=
  (memLp_ellipseOmega_of_continuous hA hB
    (contDiff_ellipseTestForcing A B).continuous).coeFn_toLp

/-- Intended-domain non-vacuity of `conver_thm_ellipse` for arbitrary `a > 0`, `R > 0` with the
Figure `\ref{fig6}` forcing `f(x, y) = (1 - (x / A)²)² / B`: there exist a smooth cut-off `δ` and
`κ > 0` such that for every `ε ∈ (0, 1]`, the weak solution `u^ε ∈ H¹₀(Ω)` exists and satisfies
the `O(√ε)` error estimate against `u⁰ + φ̄⁰`. -/
theorem ellipseTestForcing_converges {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∃ δ : ℝ → ℝ, IsCutoff R δ ∧
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ u_eps U0_w : TauCeti.W1p0 volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2,
        IsWeakConvectionDiffSolution (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) ε
          (ellipseTestForcingLp (mul_pos ha (Real.cosh_pos R))
            (mul_pos ha (Real.sinh_pos_iff.mpr hR))) u_eps ∧
        TauCeti.W1p.value (U0_w : TauCeti.W1p volume
            (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)
          =ᵐ[volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)]
            (fun p ↦ limitSol (a * Real.cosh R) (a * Real.sinh R)
                (ellipseTestForcing (a * Real.cosh R) (a * Real.sinh R)) p +
              ellipseCutoffCorrector a R
                (ellipseTestForcing (a * Real.cosh R) (a * Real.sinh R)) δ ε p) ∧
        TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume
            (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)
          =ᵐ[volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)]
            ∇ (fun p ↦ limitSol (a * Real.cosh R) (a * Real.sinh R)
                (ellipseTestForcing (a * Real.cosh R) (a * Real.sinh R)) p +
              ellipseCutoffCorrector a R
                (ellipseTestForcing (a * Real.cosh R) (a * Real.sinh R)) δ ε p) ∧
        ‖TauCeti.W1p.value ((u_eps - U0_w :
            TauCeti.W1p0 volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2) :
            TauCeti.W1p volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)‖ +
          Real.sqrt ε * ‖((u_eps - U0_w :
            TauCeti.W1p0 volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2) :
            TauCeti.W1p volume (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)) 2)‖ ≤
            κ * Real.sqrt ε := by
  have hA : 0 < a * Real.cosh R := mul_pos ha (Real.cosh_pos R)
  have hB : 0 < a * Real.sinh R := mul_pos ha (Real.sinh_pos_iff.mpr hR)
  refine (exists_isCutoff hR).elim fun δ hδ ↦ ?_
  refine (conver_thm_ellipse ha hR
    (contDiff_ellipseTestForcing (a * Real.cosh R) (a * Real.sinh R))
    (satisfiesCompatibility_ellipseTestForcing hA.ne' (a * Real.sinh R))
    hδ (ellipseTestForcingLp hA hB)
    (memLp_ellipseOmega_of_continuous hA hB
      (contDiff_ellipseTestForcing (a * Real.cosh R) (a * Real.sinh R)).continuous).coeFn_toLp).elim
    fun κ hκ_pair ↦ ?_
  refine ⟨δ, hδ, κ, hκ_pair.1, fun ε hε hε1 ↦ ?_⟩
  refine (existsUnique_weakConvectionDiffSolution
    (isBounded_ellipseOmega hA hB) hε (ellipseTestForcingLp hA hB)).exists.elim
    fun u_eps hu_eps ↦ ?_
  refine (hκ_pair.2 ε hε hε1 u_eps hu_eps).elim fun U0_w hU0 ↦ ?_
  exact ⟨u_eps, U0_w, hu_eps, hU0.1, hU0.2.1, hU0.2.2⟩

/-- Exact elliptic coordinate parameters for Figure `\ref{fig6}` (`Elliptical_Domain.tex:257`):
`a = √15` and `R = (1/2) log(5/3)` satisfy `a > 0`, `R > 0`, `a cosh R = 4`, and `a sinh R = 1`. -/
theorem ellipseFig6_semiAxes :
    0 < Real.sqrt 15 ∧ 0 < Real.log (5 / 3) / 2 ∧
      Real.sqrt 15 * Real.cosh (Real.log (5 / 3) / 2) = 4 ∧
      Real.sqrt 15 * Real.sinh (Real.log (5 / 3) / 2) = 1 := by
  have ha : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hR : 0 < Real.log (5 / 3) / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hexp_pos : 0 < Real.exp (Real.log (5 / 3) / 2) := Real.exp_pos _
  have hexp_sq : Real.exp (Real.log (5 / 3) / 2) ^ 2 = 5 / 3 := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
  have hexp_eq : Real.exp (Real.log (5 / 3) / 2) = Real.sqrt (5 / 3) := by
    rw [← Real.sqrt_sq hexp_pos.le, hexp_sq]
  have hinv_eq : Real.exp (-(Real.log (5 / 3) / 2)) = Real.sqrt (3 / 5) := by
    rw [Real.exp_neg, hexp_eq, ← Real.sqrt_inv]
    norm_num
  have hmul1 : Real.sqrt 15 * Real.sqrt (5 / 3) = 5 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15),
      show (15 : ℝ) * (5 / 3) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmul2 : Real.sqrt 15 * Real.sqrt (3 / 5) = 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15),
      show (15 : ℝ) * (3 / 5) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨ha, hR, ?_, ?_⟩
  · rw [Real.cosh_eq, hexp_eq, hinv_eq, mul_div_assoc', mul_add, hmul1, hmul2]
    norm_num
  · rw [Real.sinh_eq, hexp_eq, hinv_eq, mul_div_assoc', mul_sub, hmul1, hmul2]
    norm_num

private lemma ellipseTestForcing_converges_of_eq {a R A B : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hAeq : a * Real.cosh R = A) (hBeq : a * Real.sinh R = B) (hA : 0 < A) (hB : 0 < B) :
    ∃ δ : ℝ → ℝ, IsCutoff R δ ∧
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ u_eps U0_w : TauCeti.W1p0 volume (ellipseOmega A B) 2,
        IsWeakConvectionDiffSolution (ellipseOmega A B) ε (ellipseTestForcingLp hA hB) u_eps ∧
        TauCeti.W1p.value (U0_w : TauCeti.W1p volume (ellipseOmega A B) 2)
          =ᵐ[volume.restrict (ellipseOmega A B : Set E2)]
            (fun p ↦ limitSol A B (ellipseTestForcing A B) p +
              ellipseCutoffCorrector a R (ellipseTestForcing A B) δ ε p) ∧
        TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume (ellipseOmega A B) 2)
          =ᵐ[volume.restrict (ellipseOmega A B : Set E2)]
            ∇ (fun p ↦ limitSol A B (ellipseTestForcing A B) p +
              ellipseCutoffCorrector a R (ellipseTestForcing A B) δ ε p) ∧
        ‖TauCeti.W1p.value ((u_eps - U0_w : TauCeti.W1p0 volume (ellipseOmega A B) 2) :
            TauCeti.W1p volume (ellipseOmega A B) 2)‖ +
          Real.sqrt ε * ‖((u_eps - U0_w : TauCeti.W1p0 volume (ellipseOmega A B) 2) :
            TauCeti.W1p volume (ellipseOmega A B) 2)‖ ≤ κ * Real.sqrt ε := by
  subst hAeq
  subst hBeq
  exact ellipseTestForcing_converges ha hR

/-- Intended-domain non-vacuity on the Figure `\ref{fig6}` benchmark (`Elliptical_Domain.tex:257`):
on `ellipseOmega 4 1` with `f(x, y) = (1 - (x / 4)²)² / 1` and elliptic parameters
`(a, R) = (√15, (1/2) log(5/3))`, weak solutions `u^ε ∈ H¹₀(Ω)` exist for every `ε ∈ (0, 1]` and
converge to `u⁰ + φ̄⁰` in `L²(Ω) ∩ ε^{1/2} H¹(Ω)` at rate `O(√ε)`. -/
theorem ellipseFig6_params_converges :
    ∃ δ : ℝ → ℝ, IsCutoff (Real.log (5 / 3) / 2) δ ∧
    ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ u_eps U0_w : TauCeti.W1p0 volume (ellipseOmega 4 1) 2,
        IsWeakConvectionDiffSolution (ellipseOmega 4 1) ε
          (ellipseTestForcingLp (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1)) u_eps ∧
        TauCeti.W1p.value (U0_w : TauCeti.W1p volume (ellipseOmega 4 1) 2)
          =ᵐ[volume.restrict (ellipseOmega 4 1 : Set E2)]
            (fun p ↦ limitSol 4 1 (ellipseTestForcing 4 1) p +
              ellipseCutoffCorrector (Real.sqrt 15) (Real.log (5 / 3) / 2)
                (ellipseTestForcing 4 1) δ ε p) ∧
        TauCeti.W1p.gradient (U0_w : TauCeti.W1p volume (ellipseOmega 4 1) 2)
          =ᵐ[volume.restrict (ellipseOmega 4 1 : Set E2)]
            ∇ (fun p ↦ limitSol 4 1 (ellipseTestForcing 4 1) p +
              ellipseCutoffCorrector (Real.sqrt 15) (Real.log (5 / 3) / 2)
                (ellipseTestForcing 4 1) δ ε p) ∧
        ‖TauCeti.W1p.value ((u_eps - U0_w : TauCeti.W1p0 volume (ellipseOmega 4 1) 2) :
            TauCeti.W1p volume (ellipseOmega 4 1) 2)‖ +
          Real.sqrt ε * ‖((u_eps - U0_w : TauCeti.W1p0 volume (ellipseOmega 4 1) 2) :
            TauCeti.W1p volume (ellipseOmega 4 1) 2)‖ ≤ κ * Real.sqrt ε := by
  have hp := ellipseFig6_semiAxes
  exact ellipseTestForcing_converges_of_eq hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    (by norm_num) (by norm_num)

end Papers.arxiv_2312_03295
