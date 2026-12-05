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

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Interior Fundamental Lemma of Calculus of Variations on Open Domains

Interior bump-test vanishing lemmas for `arXiv:2303.15459` (Section 2.1):

1. `eq_zero_on_open_of_nonneg_integral_eq_zero`: continuous nonnegative functions on an open set
   with zero Lebesgue integral vanish identically.
2. `eq_zero_on_interior_of_forall_bump_integral_eq_zero`: interior fundamental lemma of the
   calculus of variations using compactly supported `C²` bump functions.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open MeasureTheory Set Metric Filter
open scoped Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma integrableOn_interior_of_continuousOn {Ω : Set E2} (hbdd : Bornology.IsBounded Ω)
    {g : E2 → ℝ} (hg : ContinuousOn g (closure Ω)) : IntegrableOn g Ω volume :=
  (hg.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure)).mono_set
    subset_closure

/-- A continuous nonnegative function on an open set `Ω ⊆ ℝ²` with zero Lebesgue integral
vanishes identically on `Ω`. -/
theorem eq_zero_on_open_of_nonneg_integral_eq_zero {Ω : Set E2} (hopen : IsOpen Ω)
    {g : E2 → ℝ} (hg_cont : Continuous g) (hg_int : IntegrableOn g Ω volume)
    (hg_nn : ∀ x ∈ Ω, 0 ≤ g x) (hg_eq0 : ∫ x in Ω, g x = 0) : ∀ x ∈ Ω, g x = 0 := by
  have hae0 : g =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' hopen.measurableSet).mpr (Eventually.of_forall hg_nn))
      hg_int.integrable).mp hg_eq0
  intro x hx
  by_contra hne
  have hmem : Ω ∩ {y | g y ≠ 0} ∈ 𝓝 x :=
    inter_mem (hopen.mem_nhds hx)
      (hg_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hmem
  have hzero : volume (Ω ∩ {y | g y ≠ 0}) = 0 := by
    have h1 : (volume.restrict Ω) {y | g y ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using hae0
    rwa [Measure.restrict_apply' hopen.measurableSet, inter_comm] at h1
  exact (hU_open.measure_pos volume ⟨x, hxU⟩).ne' (measure_mono_null hU_sub hzero)

private lemma exists_bump_test_vanish_boundary {Ω : Set E2} (hopen : IsOpen Ω) {R : E2 → ℝ}
    (hR_cont : Continuous R) {x₀ : E2} (hx₀ : x₀ ∈ Ω) (hR₀ : R x₀ ≠ 0) :
    ∃ (χ : E2 → ℝ) (σ : ℝ), ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x ∈ Ω, 0 ≤ χ x * (σ * R x)) ∧ 0 < χ x₀ * (σ * R x₀) := by
  let σ : ℝ := if 0 < R x₀ then 1 else -1
  have hσR₀ : 0 < σ * R x₀ := by
    by_cases h : 0 < R x₀
    · rw [show σ = 1 from ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, one_mul]
      exact h
    · rw [show σ = -1 from ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) hR₀
  have hU_open : IsOpen (Ω ∩ {x | 0 < σ * R x}) :=
    hopen.inter ((continuous_const.mul hR_cont).isOpen_preimage _ isOpen_Ioi)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds ⟨hx₀, hσR₀⟩)
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  have hb_cd : ContDiff ℝ 2 (b : E2 → ℝ) := b.contDiff (n := (2 : ℕ∞))
  refine ⟨b, σ, hb_cd, b.hasCompactSupport,
    (by rw [b.tsupport_eq] : tsupport (b : E2 → ℝ) ⊆ closedBall x₀ r).trans
      (hr_sub.trans Set.inter_subset_left), fun x _ ↦ ?_, ?_⟩
  · by_cases hxb : x ∈ ball x₀ r
    · exact mul_nonneg b.nonneg (hr_sub (ball_subset_closedBall hxb)).2.le
    · have h0 : b x = 0 := by rwa [← Function.notMem_support, b.support_eq]
      rw [h0, zero_mul]
  · rw [b.one_of_mem_closedBall (mem_closedBall_self (half_pos hr_pos).le), one_mul]
    exact hσR₀

/-- **Fundamental lemma of calculus of variations (interior)**: if a continuous function `R`
integrates to `0` against every compactly supported `C²` test function with `tsupport φ ⊆ Ω`,
then `R = 0` everywhere on `Ω`. -/
theorem eq_zero_on_interior_of_forall_bump_integral_eq_zero
    {D : GaussGreenBundle 2} (hopen : IsOpen D.interiorSet)
    (hbdd : Bornology.IsBounded D.interiorSet)
    {R : E2 → ℝ} (hR_cont : Continuous R)
    (hzero : ∀ φ : E2 → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ D.interiorSet →
      (∫ x in D.interiorSet, φ x * R x) = 0) :
    ∀ x ∈ D.interiorSet, R x = 0 := by
  intro x₀ hx₀
  by_contra hR_ne
  obtain ⟨χ, σ, hχ_cd, hχ_cpt, hχ_supp, hχ_nn, hχ_pos⟩ :=
    exists_bump_test_vanish_boundary hopen hR_cont hx₀ hR_ne
  let φ : E2 → ℝ := fun x ↦ σ * χ x
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_const.mul hχ_cd
  have hφ_cpt : HasCompactSupport φ := hχ_cpt.comp_left (mul_zero σ)
  have hφ_supp : tsupport φ ⊆ D.interiorSet := by
    intro x hx
    by_contra hx_not
    have hχ0 : χ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx_not (hχ_supp hmem)
    have hφ0 : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hχ0] with y hy
      simp [φ, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hφ0) hx
  have hsum_eq : (∫ x in D.interiorSet, χ x * (σ * R x)) = 0 := by
    have h1 := hzero φ hφ_cd hφ_cpt hφ_supp
    have heq : (fun x ↦ φ x * R x) = fun x ↦ χ x * (σ * R x) := funext fun x ↦ by
      dsimp only [φ]; rw [mul_comm σ (χ x), mul_assoc]
    rwa [heq] at h1
  have hg_int : IntegrableOn (fun x ↦ χ x * (σ * R x)) D.interiorSet volume :=
    integrableOn_interior_of_continuousOn hbdd
      (hχ_cd.continuous.mul (continuous_const.mul hR_cont)).continuousOn
  exact hχ_pos.ne' (eq_zero_on_open_of_nonneg_integral_eq_zero hopen
    (hχ_cd.continuous.mul (continuous_const.mul hR_cont)) hg_int hχ_nn hsum_eq x₀ hx₀)

end Papers.arxiv_2303_15459

end
