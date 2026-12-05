module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15459.VariationalOpenZero

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Boundary Fundamental Lemma of Calculus of Variations on Gauss–Green Domains

Boundary bump-test vanishing lemma for `arXiv:2303.15459` (Section 2.1), re-exporting
`Papers.arxiv_2303_15459.VariationalOpenZero`:

1. `eq_zero_on_open_of_nonneg_integral_eq_zero` and
   `eq_zero_on_interior_of_forall_bump_integral_eq_zero` (`VariationalOpenZero`): interior
   fundamental lemma of the calculus of variations.
2. `eq_zero_on_boundary_of_forall_bump_integral_eq_zero`: boundary fundamental lemma on
   `GaussGreenBundle` domains whose boundary measure is positive on open boundary balls.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric Filter
open scoped Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma integrableOn_boundary_of_continuousOn {Ω : Set E2} {D : GaussGreenBundle 2}
    (hbdd : Bornology.IsBounded Ω) (hgg : IsGaussGreenBoundaryDomain Ω D)
    {g : E2 → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    IntegrableOn g (frontier Ω) D.boundaryMeasure := by
  obtain ⟨-, -, -, hfin, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  have hfr_cpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hbdd.closure.subset frontier_subset_closure)
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hg
  refine Integrable.mono' (integrable_const C)
    (hg.aestronglyMeasurable isClosed_frontier.measurableSet) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  exact hC x hx

/-- **Fundamental lemma of calculus of variations (boundary)**: if `B` is continuous on
`D.boundarySet`, `D.boundaryMeasure` assigns positive measure to every open neighborhood in
`D.boundarySet`, and `B` integrates to `0` against every `C²` test function on `D.boundarySet`,
then `B = 0` everywhere on `D.boundarySet`. -/
theorem eq_zero_on_boundary_of_forall_bump_integral_eq_zero
    {D : GaussGreenBundle 2} (hbdd : Bornology.IsBounded D.interiorSet)
    (hgg : IsGaussGreenBoundaryDomain D.interiorSet D)
    (hμ_pos : ∀ x ∈ D.boundarySet, ∀ r : ℝ, 0 < r →
      0 < D.boundaryMeasure (D.boundarySet ∩ ball x r))
    {B : E2 → ℝ} (hB_cont : ContinuousOn B D.boundarySet)
    (hzero : ∀ φ : E2 → ℝ, ContDiff ℝ 2 φ →
      (∫ x in D.boundarySet, φ x * B x ∂D.boundaryMeasure) = 0) :
    ∀ x ∈ D.boundarySet, B x = 0 := by
  obtain ⟨-, hbd_eq, -, -, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hgg
  intro x₀ hx₀
  by_contra hB_ne
  let σ : ℝ := if 0 < B x₀ then 1 else -1
  have hσB₀ : 0 < σ * B x₀ := by
    by_cases h : 0 < B x₀
    · rw [show σ = 1 from ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, one_mul]
      exact h
    · rw [show σ = -1 from ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) hB_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    (((continuousOn_const.mul hB_cont).continuousWithinAt hx₀).preimage_mem_nhdsWithin
      (isOpen_Ioi.mem_nhds hσB₀))
  let bfn : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let φ : E2 → ℝ := fun x ↦ σ * bfn x
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_const.mul (bfn.contDiff (n := (2 : ℕ∞)))
  have hb_int : (∫ x in D.boundarySet, bfn x * (σ * B x) ∂D.boundaryMeasure) = 0 := by
    have h1 := hzero φ hφ_cd
    have heq : (fun x ↦ φ x * B x) = fun x ↦ bfn x * (σ * B x) := funext fun x ↦ by
      dsimp only [φ]; rw [mul_comm σ (bfn x), mul_assoc]
    rwa [heq] at h1
  have h_integrable : IntegrableOn (fun x ↦ bfn x * (σ * B x)) D.boundarySet D.boundaryMeasure :=
    hbd_eq ▸ integrableOn_boundary_of_continuousOn hbdd hgg
      (bfn.continuous.continuousOn.mul (continuousOn_const.mul (hbd_eq ▸ hB_cont)))
  have hnn : ∀ x ∈ D.boundarySet, 0 ≤ bfn x * (σ * B x) := fun x hx ↦ by
    by_cases hxb : x ∈ ball x₀ r
    · exact mul_nonneg bfn.nonneg (le_of_lt (hr_sub ⟨hxb, hx⟩))
    · have h0 : bfn x = 0 := by rwa [← Function.notMem_support, bfn.support_eq]
      rw [h0, zero_mul]
  have hae0 : (fun x ↦ bfn x * (σ * B x)) =ᵐ[D.boundaryMeasure.restrict D.boundarySet] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' (hbd_eq ▸ isClosed_frontier.measurableSet)).mpr
        (Eventually.of_forall hnn)) h_integrable.integrable).mp hb_int
  have hsub_null : D.boundarySet ∩ ball x₀ (r / 2) ⊆
      D.boundarySet ∩ {x | bfn x * (σ * B x) ≠ 0} := fun x ⟨hxB, hxr⟩ ↦ ⟨hxB, by
    change bfn x * (σ * B x) ≠ 0
    rw [bfn.one_of_mem_closedBall (ball_subset_closedBall hxr), one_mul]
    exact (hr_sub ⟨ball_subset_ball (half_le_self hr_pos.le) hxr, hxB⟩).ne'⟩
  have hzero_meas : D.boundaryMeasure (D.boundarySet ∩ {x | bfn x * (σ * B x) ≠ 0}) = 0 := by
    have h1 : (D.boundaryMeasure.restrict D.boundarySet) {x | bfn x * (σ * B x) ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae0
    rwa [Measure.restrict_apply' (hbd_eq ▸ isClosed_frontier.measurableSet), inter_comm] at h1
  exact (hμ_pos x₀ hx₀ (r / 2) (half_pos hr_pos)).ne' (measure_mono_null hsub_null hzero_meas)

end Papers.arxiv_2303_15459

end
