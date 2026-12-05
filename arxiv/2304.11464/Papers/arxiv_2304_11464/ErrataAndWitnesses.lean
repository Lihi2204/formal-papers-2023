module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v1), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.Defs
public import Papers.arxiv_2304_11464.PreliminaryResults
public import Papers.arxiv_2304_11464.SumrateCaseStudy
public import Papers.arxiv_2304_11464.WeakConcavityConditions
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Explicit finite-dimensional counterexamples witnessing the three errata identified in
Hashmi–Pougkakiotis–Kalogerias (`arXiv:2304.11464` v1), together with joint non-vacuity
witnesses for all repaired standing hypotheses and Appendix B Case 1 SSOSC:

1. **Erratum 1 (`erratum1_boundary_nondiff_counterexample`)**: under literal `AssumptionA` on a
   closed constraint `Θ` (`[0, 1]`), the first-stage objective can fail to be differentiable at a
   boundary point `0 ∈ Θ`, while multiple second-stage maximizers at `0` yield distinct
   compositional Wirtinger gradients.
2. **Erratum 2 (`erratum2_local_A3_zo_bias_counterexample`)**: local `(A3)` (`L_H0 = L_H1 = 0`
   on `Θ' = ball 0 2` via `Real.smoothTransition`) together with `AssumptionAExtended` and
   exact second-stage oracle leaves both the Lemma 5 Gaussian zeroth-order bias and the Lemma 4
   second moment `E[‖D_μ‖²]` strictly positive for every `μ > 0`, violating Lemma 4 and Lemma 5
   despite `zosgaC1 = 0` and `zosgaC2 = 0`.
3. **Erratum 3 (`erratum3_lagrangian_wrong_sign_counterexample`,
   `erratum3_sumrate_wrong_sign_counterexample`)**: the source-printed Appendix B Lagrangian with
   `+ lam * (‖W‖² - P)` has no nonnegative KKT multiplier at boundary maximizers (both on a
   radial norm-squared toy and on the actual Section IV `(2SSRM)` `sumrateUtility`), whereas the
   repaired `- lam * (‖W‖² - P)` admits the strictly positive KKT multiplier.
4. **Joint Non-Vacuity Witnesses (`joint_standing_hypotheses_nonvacuous`,
   `case1_ssosc_witness`)**:
   explicit non-degenerate `(2SSRM)` instance simultaneously satisfying `AssumptionAExtended`,
   `AssumptionAZO`, `AssumptionB`, active power budget, and strict complementarity; plus a
   strictly concave quadratic-linear second-stage problem satisfying `SecondStageSSOSC` and
   Case 1 `C²` / weak concavity.

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Common 1D Norm Helpers -/

section Helpers

private lemma norm_sq_eucl_real_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_eucl_real_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eucl_real_fin1, Real.sqrt_sq_eq_abs]

private lemma norm_sq_eucl_complex_fin1 (x : EuclideanSpace ℂ (Fin 1)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma norm_eucl_complex_fin1 (x : EuclideanSpace ℂ (Fin 1)) : ‖x‖ = ‖x 0‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eucl_complex_fin1,
    Real.sqrt_sq (norm_nonneg (x 0))]

private lemma norm_sq_eucl_complex_fin1_prod (x : EuclideanSpace ℂ (Fin (1 * 1))) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma norm_eucl_complex_fin1_prod (x : EuclideanSpace ℂ (Fin (1 * 1))) :
    ‖x‖ = ‖x 0‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eucl_complex_fin1_prod,
    Real.sqrt_sq (norm_nonneg (x 0))]

end Helpers

/-! ### Erratum 1: Boundary Non-Differentiability Under Literal Assumption A -/

section Erratum1

/-- **Erratum 1 Counterexample**: under literal `AssumptionA` on the closed interval `Θ = [0, 1]`
(`𝒰 = ℝ`, `Wset = closedBall 0 1`, `F W z = (W 0).re * (z 0).re`, `H θ _ = -θ 0`), the
boundary point `0 ∈ Θ` has `firstStageObj θ = |θ 0|`, which is not differentiable at `0`, and
both `W₁ = 1` and `W₂ = -1` are second-stage maximizers at `0` with distinct compositional
Wirtinger gradients. -/
theorem erratum1_boundary_nondiff_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ω : Unit → Unit := fun _ ↦ ()
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Set.Icc 0 1}
    let 𝒰 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let Wset : Set (EuclideanSpace ℂ (Fin 1)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) → ℝ :=
      fun W z ↦ (W 0).re * (z 0).re
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin 1) :=
      fun θ _ ↦ WithLp.toLp 2 fun _ ↦ (-θ 0 : ℂ)
    let W₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let W₂ : EuclideanSpace ℂ (Fin 1) := -W₁
    AssumptionA P ω F Wset Θ H 𝒰 1 1 0 (fun _ ↦ 1) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Θ ∧
      ¬ DifferentiableAt ℝ (firstStageObj P ω F Wset H) 0 ∧
      W₁ ∈ secondStageArgmax F Wset H 0 () ∧
      W₂ ∈ secondStageArgmax F Wset H 0 () ∧
      compWirtingerGrad F H 0 () W₁ ≠ compWirtingerGrad F H 0 () W₂ := by
  intro P ω Θ 𝒰 Wset F H W₁ W₂
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Θ := ⟨le_rfl, zero_le_one⟩
  have hW₁_mem : W₁ ∈ Wset := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_eucl_complex_fin1]
    simp [W₁]
  have hW₂_mem : W₂ ∈ Wset := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, ← dist_zero_right]
    exact hW₁_mem
  have hval_eq : ∀ θ : EuclideanSpace ℝ (Fin 1),
      secondStageVal F Wset H θ () = |θ 0| := fun θ ↦ by
    rw [secondStageVal_apply]
    have hle : ∀ W ∈ Wset, F W (H θ ()) ≤ |θ 0| := fun W hW ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_eucl_complex_fin1] at hW
      have hre : |(W 0).re| ≤ 1 := (Complex.abs_re_le_norm (W 0)).trans hW
      have hcalc : F W (H θ ()) = (W 0).re * (-θ 0) := by simp [F, H]
      rw [hcalc]
      calc (W 0).re * (-θ 0) ≤ |(W 0).re * (-θ 0)| := le_abs_self _
        _ = |(W 0).re| * |θ 0| := by rw [abs_mul, abs_neg]
        _ ≤ 1 * |θ 0| := mul_le_mul_of_nonneg_right hre (abs_nonneg _)
        _ = |θ 0| := one_mul _
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨F W₁ (H θ ()), W₁, hW₁_mem, rfl⟩ ?_
      rintro _ ⟨W, hW, rfl⟩
      exact hle W hW
    · have hbdd : BddAbove ((fun W ↦ F W (H θ ())) '' Wset) := by
        refine ⟨|θ 0|, ?_⟩
        rintro _ ⟨W, hW, rfl⟩
        exact hle W hW
      rcases le_total 0 (θ 0) with hθ | hθ
      · have hF2 : F W₂ (H θ ()) = |θ 0| := by
          simp [F, H, W₂, W₁, abs_of_nonneg hθ]
        exact hF2 ▸ le_csSup hbdd ⟨W₂, hW₂_mem, rfl⟩
      · have hF1 : F W₁ (H θ ()) = |θ 0| := by
          simp [F, H, W₁, abs_of_nonpos hθ]
        exact hF1 ▸ le_csSup hbdd ⟨W₁, hW₁_mem, rfl⟩
  have hobj_eq : ∀ θ : EuclideanSpace ℝ (Fin 1),
      firstStageObj P ω F Wset H θ = |θ 0| := fun θ ↦ by
    rw [firstStageObj_apply]
    simp only [P, ω, integral_dirac]
    exact hval_eq θ
  have hA1 : ContDiff ℝ 2 (Function.uncurry F) := by
    let pW : (EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1)) →L[ℝ] ℝ :=
      Complex.reCLM.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℂ) 0).comp
          (ContinuousLinearMap.fst ℝ _ _))
    let pZ : (EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1)) →L[ℝ] ℝ :=
      Complex.reCLM.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℂ) 0).comp
          (ContinuousLinearMap.snd ℝ _ _))
    have hfn : Function.uncurry F = fun p ↦ pW p * pZ p := by
      ext p; rfl
    rw [hfn]
    exact pW.contDiff.mul pZ.contDiff
  have hΘ_conv : Convex ℝ Θ := by
    intro x hx y hy a b ha hb hab
    have hcomb : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    change (a • x + b • y) 0 ∈ Set.Icc 0 1
    rw [hcomb]
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      by nlinarith [hx.2, hy.2, hab]⟩
  have hΘ_comp : IsCompact Θ := by
    have hcl : IsClosed Θ := isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
    have hsub : Θ ⊆ Metric.closedBall 0 1 := fun θ hθ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_eucl_real_fin1, abs_of_nonneg hθ.1]
      exact hθ.2
    exact (isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
  have hA2 : IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ IsCompact Wset ∧ Wset.Nonempty :=
    ⟨hΘ_comp, hΘ_conv, ⟨0, h0_mem⟩, isCompact_closedBall 0 1, ⟨0, by simp [Wset]⟩⟩
  let e1C : EuclideanSpace ℂ (Fin 1) := W₁
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℂ (Fin 1) :=
    (-(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0)).smulRight e1C
  have hHL : ∀ θ : EuclideanSpace ℝ (Fin 1), H θ () = L θ := fun θ ↦ by
    ext i
    fin_cases i
    simp [L, e1C, H, W₁, Complex.real_smul]
  have hH_fd : ∀ θ : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun θ' ↦ H θ' ()) θ = L := fun θ ↦ by
    have hfn : (fun θ' ↦ H θ' ()) = L := funext hHL
    rw [hfn]
    exact L.hasFDerivAt.fderiv
  have hA3 : IsOpen 𝒰 ∧ Θ ⊆ 𝒰 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧
      (∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) ∧
      ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
        (∀ θ ∈ Θ, ‖H θ (ω ξ)‖ ≤ 1) ∧
        (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ 1 * ‖θ₁ - θ₂‖) ∧
        (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
          ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ -
            fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤ 0 * ‖θ₁ - θ₂‖) := by
    refine ⟨isOpen_univ, subset_univ Θ, zero_le_one, zero_le_one, le_rfl,
      fun θ _ ↦ aestronglyMeasurable_const, ae_of_all P fun _ ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfn : (fun θ ↦ H θ ()) = L := funext hHL
      rw [hfn]
      exact L.contDiff.contDiffOn
    · intro θ hθ
      rw [norm_eucl_complex_fin1]
      simp only [H, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact hθ.2
    · intro θ₁ _ θ₂ _
      rw [norm_eucl_complex_fin1, one_mul, norm_eucl_real_fin1]
      have hdiff : (H θ₁ () - H θ₂ ()) 0 = ((-(θ₁ 0 - θ₂ 0) : ℝ) : ℂ) := by
        simp [H]; ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_neg, PiLp.sub_apply]
    · intro θ₁ _ θ₂ _
      simp only [ω, hH_fd θ₁, hH_fd θ₂, sub_self, norm_zero, zero_mul, le_rfl]
  have hA4 : (∀ᵐ ξ ∂P, 0 < (1 : ℝ) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn 1 Θ
        (fun θ ↦ secondStageVal F Wset H θ (ω ξ))) ∧
      Integrable (fun _ : Unit ↦ (1 : ℝ)) P := by
    refine ⟨ae_of_all P fun _ ↦ ⟨zero_lt_one, ?_⟩, integrable_const 1⟩
    rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
    refine ⟨hΘ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, ω, hval_eq]
    have hx0 : 0 ≤ x 0 := hx.1
    have hy0 : 0 ≤ y 0 := hy.1
    have hxy0 : 0 ≤ a * x 0 + b * y 0 := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    have hcomb : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    rw [hcomb, abs_of_nonneg hx0, abs_of_nonneg hy0, abs_of_nonneg hxy0,
      norm_sq_eucl_real_fin1, norm_sq_eucl_real_fin1, norm_sq_eucl_real_fin1, hcomb]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  have hA5 : (∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P) ∧
      (∃ c_low : ℝ, ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, c_low ≤ secondStageVal F Wset H θ (ω ξ)) := by
    have hmemLp : ∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P := by
      intro θ _
      have hfn : (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) = fun _ ↦ |θ 0| := by
        ext ξ; exact hval_eq θ
      rw [hfn]
      exact memLp_const _
    refine ⟨hmemLp, 0, fun θ _ ↦ ae_of_all P fun _ ↦ ?_⟩
    dsimp only [ω]
    rw [hval_eq]
    exact abs_nonneg _
  have hAssumpA : AssumptionA P ω F Wset Θ H 𝒰 1 1 0 (fun _ ↦ 1) := by
    rw [assumptionA_iff]
    exact ⟨hA1, hA2, hA3, hA4, hA5⟩
  have hnotdiff : ¬ DifferentiableAt ℝ (firstStageObj P ω F Wset H) 0 := by
    intro hdiff
    let e1R : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • e1R
    have hγ0 : γ 0 = 0 := zero_smul ℝ e1R
    have hcomp : DifferentiableAt ℝ (firstStageObj P ω F Wset H ∘ γ) 0 :=
      (hγ0.symm ▸ hdiff).comp 0 (differentiableAt_id.smul_const e1R)
    have hfn : firstStageObj P ω F Wset H ∘ γ = fun t : ℝ ↦ |t| := by
      ext t
      rw [Function.comp_apply, hobj_eq (γ t)]
      simp [γ, e1R]
    rw [hfn] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  have hW₁_argmax : W₁ ∈ secondStageArgmax F Wset H 0 () := by
    rw [mem_secondStageArgmax_iff]
    refine ⟨hW₁_mem, fun W _ ↦ ?_⟩
    simp [F, H]
  have hW₂_argmax : W₂ ∈ secondStageArgmax F Wset H 0 () := by
    rw [mem_secondStageArgmax_iff]
    refine ⟨hW₂_mem, fun W _ ↦ ?_⟩
    simp [F, H]
  have hgrad_ne : compWirtingerGrad F H 0 () W₁ ≠ compWirtingerGrad F H 0 () W₂ := by
    have hH_diff : DifferentiableAt ℝ (fun θ' ↦ H θ' ()) 0 :=
      ((funext hHL : (fun θ' ↦ H θ' ()) = L) ▸ L.differentiableAt)
    have hg1 : HasGradientAt (fun θ' ↦ secondStageObj F H θ' () W₁)
        (compWirtingerGrad F H 0 () W₁) 0 :=
      hasGradientAt_secondStageObj (hA1.differentiable (by norm_num) (W₁, H 0 ())) hH_diff
    have hg2 : HasGradientAt (fun θ' ↦ secondStageObj F H θ' () W₂)
        (compWirtingerGrad F H 0 () W₂) 0 :=
      hasGradientAt_secondStageObj (hA1.differentiable (by norm_num) (W₂, H 0 ())) hH_diff
    let e1R : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hp0 : ∀ θ' : EuclideanSpace ℝ (Fin 1), ⟪-e1R, θ'⟫_ℝ = -(θ' 0) := fun θ' ↦ by
      rw [PiLp.inner_apply]; simp [e1R]
    have hq0 : ∀ θ' : EuclideanSpace ℝ (Fin 1), ⟪e1R, θ'⟫_ℝ = θ' 0 := fun θ' ↦ by
      rw [PiLp.inner_apply]; simp [e1R]
    have hg1' : HasGradientAt (fun θ' ↦ secondStageObj F H θ' () W₁) (-e1R) 0 := by
      have hlin : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ -(θ' 0))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (-e1R)) 0 := by
        have hfn : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ -(θ' 0)) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (-e1R)) := by
          ext θ'; rw [InnerProductSpace.toDual_apply_apply, hp0]
        rw [hfn]
        exact ContinuousLinearMap.hasFDerivAt _
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by
        simp [secondStageObj_apply, F, H, W₁])
    have hg2' : HasGradientAt (fun θ' ↦ secondStageObj F H θ' () W₂) e1R 0 := by
      have hlin : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ θ' 0)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e1R) 0 := by
        have hfn : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ θ' 0) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e1R) := by
          ext θ'; rw [InnerProductSpace.toDual_apply_apply, hq0]
        rw [hfn]
        exact ContinuousLinearMap.hasFDerivAt _
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by
        simp [secondStageObj_apply, F, H, W₂, W₁])
    have heq1 : compWirtingerGrad F H 0 () W₁ = -e1R := hg1.unique hg1'
    have heq2 : compWirtingerGrad F H 0 () W₂ = e1R := hg2.unique hg2'
    intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (heq1.symm.trans (heq.trans heq2))
    simp [e1R] at hcoord
    linarith
  exact ⟨hAssumpA, h0_mem, hnotdiff, hW₁_argmax, hW₂_argmax, hgrad_ne⟩

end Erratum1

/-! ### Erratum 2: Local `(A3)` Does Not Control Global Zeroth-Order Smoothing Bias -/

section Erratum2

/-- **Erratum 2 Counterexample**: with `H θ _ = θ 0 * Real.smoothTransition (‖θ‖ ^ 2 - 4)`,
`H` is globally `C²` and vanishes identically on `Θ' = 𝒰 = ball 0 2`, so `AssumptionAExtended`
holds with `L_H0 = L_H1 = 0` (making `zosgaC1 Δ_Θ 1 0 1 1 = 0` and `zosgaC2 1 0 1 = 0`),
`firstStageObj` vanishes on `ball 0 2` with `∇ firstStageObj 0 = 0`, yet for every `μ > 0`, both
the Lemma 5 Gaussian zeroth-order bias and the Lemma 4 second moment `E[‖D_μ‖²]` are strictly
positive, violating Lemmas 4 and 5 under local `(A3)`. -/
theorem erratum2_local_A3_zo_bias_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ω : Unit → Unit := fun _ ↦ ()
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Θ' : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let 𝒰 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let Wset : Set (EuclideanSpace ℂ (Fin 1)) := {0}
    let F : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) → ℝ :=
      fun _ z ↦ (z 0).re
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin 1) :=
      fun θ _ ↦ WithLp.toLp 2 fun _ ↦
        ((θ 0 * Real.smoothTransition (‖θ‖ ^ 2 - 4) : ℝ) : ℂ)
    let WOracle : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin 1) :=
      fun _ _ ↦ 0
    AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 0 0 0 (fun _ ↦ 1) ∧
      (∀ Δ_Θ : ℝ, zosgaC1 Δ_Θ 1 0 1 1 = 0) ∧
      zosgaC2 1 0 1 = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Θ ∧
      ContDiff ℝ 2 (fun θ ↦ H θ ()) ∧
      (∀ θ ∈ Θ, ∀ᵐ ξ ∂P, WOracle θ (ω ξ) ∈ secondStageArgmax F Wset H θ (ω ξ)) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Unit ↦ WOracle p.1 (ω p.2)) ∧
      (∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2,
        firstStageObj P ω F Wset H θ = 0) ∧
      ∇ (firstStageObj P ω F Wset H) 0 = 0 ∧
      ∀ μ : ℝ, 0 < μ →
        0 < ‖zoCompGradApprox F μ H 0 () 0 - ∇ (firstStageObj P ω F Wset H) 0‖ ∧
        0 < ∫ q : Unit × EuclideanSpace ℝ (Fin 1),
          ‖zoSampleGradEst F μ H 0 (ω q.1) q.2 (WOracle 0 (ω q.1))‖ ^ 2
            ∂P.prod (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  intro P ω Θ Θ' 𝒰 Wset F H WOracle
  let e1C : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hH_eq_smul : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ H θ ()) =
      fun θ ↦ (θ 0 * Real.smoothTransition (‖θ‖ ^ 2 - 4)) • e1C := by
    ext θ i
    fin_cases i
    simp [H, e1C, Complex.real_smul]
  have hH_cd : ContDiff ℝ 2 (fun θ ↦ H θ ()) := by
    rw [hH_eq_smul]
    have hcoord : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0).contDiff
    have hnorm : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2 - 4) :=
      (contDiff_norm_sq ℝ).sub contDiff_const
    have hst : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
    exact (hcoord.mul (hst.comp hnorm)).smul contDiff_const
  have hH_zero : ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2, H θ () = 0 := by
    intro θ hθ
    rw [Metric.mem_ball, dist_zero_right] at hθ
    have hle : ‖θ‖ ^ 2 - 4 ≤ 0 := by nlinarith [norm_nonneg θ]
    have hst : Real.smoothTransition (‖θ‖ ^ 2 - 4) = 0 :=
      Real.smoothTransition.zero_of_nonpos hle
    ext i
    simp [H, hst]
  have hH_fd_zero : ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2,
      fderiv ℝ (fun θ' ↦ H θ' ()) θ = 0 := by
    intro θ hθ
    have hev : (fun θ' ↦ H θ' ()) =ᶠ[𝓝 θ] fun _ ↦ (0 : EuclideanSpace ℂ (Fin 1)) :=
      eventually_of_mem (isOpen_ball.mem_nhds hθ) fun θ' hθ' ↦ hH_zero θ' hθ'
    exact ((hasFDerivAt_const (0 : EuclideanSpace ℂ (Fin 1)) θ).congr_of_eventuallyEq hev).fderiv
  have hval_eq : ∀ θ : EuclideanSpace ℝ (Fin 1),
      secondStageVal F Wset H θ () = (H θ () 0).re := fun θ ↦ by
    rw [secondStageVal_apply]
    simp [Wset, F]
  have hval_zero : ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2,
      secondStageVal F Wset H θ () = 0 := fun θ hθ ↦ by
    rw [hval_eq, hH_zero θ hθ]
    simp
  have hobj_zero : ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2,
      firstStageObj P ω F Wset H θ = 0 := fun θ hθ ↦ by
    rw [firstStageObj_apply]
    simp only [P, ω, integral_dirac]
    exact hval_zero θ hθ
  have hgrad_zero : ∇ (firstStageObj P ω F Wset H) 0 = 0 := by
    have hev : firstStageObj P ω F Wset H =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 1))] fun _ ↦ 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self two_pos)) hobj_zero
    have hfd : fderiv ℝ (firstStageObj P ω F Wset H) 0 = 0 :=
      ((hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 1))).congr_of_eventuallyEq
        hev).fderiv
    rw [gradient, hfd, map_zero]
  have hF_cd : ContDiff ℝ 2 (Function.uncurry F) := by
    let pZ : (EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1)) →L[ℝ] ℝ :=
      Complex.reCLM.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℂ) 0).comp
          (ContinuousLinearMap.snd ℝ _ _))
    have hfn : Function.uncurry F = pZ := by ext p; rfl
    rw [hfn]
    exact pZ.contDiff
  have hAssumpAExt : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 0 0 0 (fun _ ↦ 1) := by
    have hmemLp : ∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P := by
      intro θ hθ
      have hfn : (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) = fun _ ↦ (0 : ℝ) := by
        ext ξ; exact hval_zero θ (Metric.closedBall_subset_ball (by norm_num) hθ)
      rw [hfn]
      exact memLp_const _
    rw [assumptionAExtended_iff]
    refine ⟨hF_cd,
      ⟨isCompact_closedBall 0 1, convex_closedBall 0 1, ⟨0, by simp [Θ]⟩,
        isCompact_singleton, singleton_nonempty 0⟩,
      ⟨isOpen_ball, convex_ball 0 2, isOpen_ball, Metric.closedBall_subset_ball (by norm_num),
        Subset.rfl, le_rfl, le_rfl, le_rfl, fun _ _ ↦ aestronglyMeasurable_const,
        ae_of_all P fun _ ↦ ?_⟩,
      ⟨ae_of_all P fun _ ↦ ⟨zero_lt_one, ?_⟩, integrable_const 1⟩,
      ⟨hmemLp, 0, fun θ hθ ↦ ae_of_all P fun _ ↦ ?_⟩⟩
    · refine ⟨hH_cd.contDiffOn, fun θ hθ ↦ ?_, fun θ₁ h₁ θ₂ h₂ ↦ ?_, fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
      · rw [hH_zero θ hθ, norm_zero]
      · rw [hH_zero θ₁ h₁, hH_zero θ₂ h₂, sub_self, norm_zero, zero_mul]
      · simp only [ω, hH_fd_zero θ₁ h₁, hH_fd_zero θ₂ h₂, sub_self, norm_zero, zero_mul, le_rfl]
    · rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
      refine ⟨convex_ball 0 2, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hconv : ConvexOn ℝ Θ' (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
        refine ⟨convex_ball 0 2, fun u _ v _ c d hc hd hcd ↦ ?_⟩
        simp only [smul_eq_mul]
        have htri : ‖c • u + d • v‖ ≤ c * ‖u‖ + d * ‖v‖ :=
          (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd])
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        obtain rfl : d = 1 - c := by linarith
        nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg hc hd]
      have hmid : a • x + b • y ∈ Θ' :=
        (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 2) hx hy ha hb hab
      simp only [ω, hval_zero x hx, hval_zero y hy, hval_zero _ hmid, neg_zero, zero_add]
      exact hconv.2 hx hy ha hb hab
    · dsimp only [ω]
      rw [hval_zero θ (Metric.closedBall_subset_ball (by norm_num) hθ)]
  have hbias_pos : ∀ μ : ℝ, 0 < μ →
      0 < ‖zoCompGradApprox F μ H 0 () 0 - ∇ (firstStageObj P ω F Wset H) 0‖ ∧
      0 < ∫ q : Unit × EuclideanSpace ℝ (Fin 1),
        ‖zoSampleGradEst F μ H 0 (ω q.1) q.2 (WOracle 0 (ω q.1))‖ ^ 2
          ∂P.prod (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
    intro μ hμ
    have hwc_eq : wirtingerCograd F 0 (H 0 ()) 0 = (1 / 2 : ℂ) := by
      let L_z : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp
          (Complex.reCLM.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℂ) 0))
      have hfn : (fun z' ↦ (F 0 z' : ℂ)) = L_z := by ext z'; rfl
      rw [wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply, hfn, L_z.hasFDerivAt.fderiv]
      have h1 : L_z (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) = 1 := by
        simp [L_z, EuclideanSpace.single]
      have hI : L_z (Complex.I • EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) = 0 := by
        simp [L_z, EuclideanSpace.single]
      rw [h1, hI, smul_zero, sub_zero, smul_eq_mul, mul_one, one_div]
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let T : (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℂ (Fin 1)) →L[ℝ] ℝ :=
      Complex.reCLM.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℂ) 0).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin 1)) e0))
    let Φ : EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℂ (Fin 1)) :=
      fun u ↦ (2 * μ)⁻¹ • (innerSL ℝ u).smulRight (zoChannelDelta H 0 () μ u)
    have hzo_eq : zoCompGradApprox F μ H 0 () 0 0 =
        T (∫ u, Φ u ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
      rw [zoCompGradApprox_apply, cogradPairing_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hwc_eq, zoChannelGradApprox_apply]
      have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have him : (1 / 2 : ℂ).im = 0 := by norm_num
      rw [hre, him, mul_zero, sub_zero]
      change 2 * (T (∫ u, Φ u ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) * (1 / 2)) =
        T (∫ u, Φ u ∂stdGaussian (EuclideanSpace ℝ (Fin 1)))
      ring
    have hdelta_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
        zoChannelDelta H 0 () μ u =
          (2 * μ * u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)) • e1C := by
      intro u
      have hnorm1 : ‖μ • u‖ ^ 2 = μ ^ 2 * (u 0) ^ 2 := by
        rw [norm_sq_eucl_real_fin1]; simp [mul_pow]
      have hnorm2 : ‖-(μ • u)‖ ^ 2 = μ ^ 2 * (u 0) ^ 2 := by
        rw [norm_neg, hnorm1]
      ext i
      fin_cases i
      simp only [zoChannelDelta_apply, PiLp.sub_apply, H, zero_add, zero_sub, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, e1C, Complex.real_smul, mul_one, hnorm1, hnorm2]
      push_cast
      ring
    have hdelta_bd : ∀ u : EuclideanSpace ℝ (Fin 1),
        ‖zoChannelDelta H 0 () μ u‖ ≤ 2 * μ * ‖u‖ := fun u ↦ by
      rw [hdelta_eq u, norm_smul, Real.norm_eq_abs, norm_eucl_complex_fin1]
      have he1 : ‖e1C 0‖ = 1 := by simp [e1C]
      rw [he1, mul_one, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * μ),
        abs_of_nonneg (Real.smoothTransition.nonneg _), norm_eucl_real_fin1]
      calc 2 * μ * |u 0| * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)
          ≤ 2 * μ * |u 0| * 1 :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by positivity)
        _ = 2 * μ * |u 0| := mul_one _
    have hΦ_cont : Continuous Φ := by
      have hdelta_cont : Continuous (fun u ↦ zoChannelDelta H 0 () μ u) := by
        have hH_cont := hH_cd.continuous
        have hfn : (fun u ↦ zoChannelDelta H 0 () μ u) =
            fun u ↦ H (0 + μ • u) () - H (0 - μ • u) () := by
          funext u; exact zoChannelDelta_apply _ _ _ _ _
        rw [hfn]
        exact (hH_cont.comp (by fun_prop)).sub (hH_cont.comp (by fun_prop))
      have hfn : Φ = fun u ↦ (2 * μ)⁻¹ • ContinuousLinearMap.smulRightL ℝ _ _
          (innerSL ℝ u) (zoChannelDelta H 0 () μ u) := rfl
      rw [hfn]
      exact ((ContinuousLinearMap.smulRightL ℝ _ _).continuous₂.comp
        ((innerSL ℝ).continuous.prodMk hdelta_cont)).const_smul (2 * μ)⁻¹
    have hΦ_int : Integrable Φ (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
      refine ((NonsmoothOptimization.integrable_pow_norm_stdGaussian
        (E := EuclideanSpace ℝ (Fin 1)) 2).const_mul 1).mono'
        hΦ_cont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      have hin_norm : ‖innerSL ℝ u‖ ≤ ‖u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
          rw [innerSL_apply_apply]
          exact norm_inner_le_norm u v
      rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity)),
        ContinuousLinearMap.norm_smulRight_apply]
      calc (2 * μ)⁻¹ * (‖innerSL ℝ u‖ * ‖zoChannelDelta H 0 () μ u‖)
          ≤ (2 * μ)⁻¹ * (‖u‖ * (2 * μ * ‖u‖)) := by gcongr; exact hdelta_bd u
        _ = ‖u‖ ^ 2 := by field_simp [hμ.ne']
    have hT_comm : T (∫ u, Φ u ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) =
        ∫ u, T (Φ u) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
      (T.integral_comp_comm hΦ_int).symm
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦
      (u 0) ^ 2 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)
    have hTΦ_eq : ∀ u : EuclideanSpace ℝ (Fin 1), T (Φ u) = g u := fun u ↦ by
      have hin : innerSL ℝ u e0 = u 0 := by
        rw [innerSL_apply_apply, PiLp.inner_apply]; simp [e0, EuclideanSpace.single]
      simp only [T, Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, hin, PiLp.proj_apply,
        Complex.reCLM_apply, hdelta_eq u, PiLp.smul_apply, e1C, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.ofReal_re, mul_one]
      dsimp only [g]
      field_simp [hμ.ne']
    have hg_nonneg : ∀ u : EuclideanSpace ℝ (Fin 1), 0 ≤ g u := fun u ↦
      mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)
    have hg_int : Integrable g (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
      have hfn : g = fun u ↦ T (Φ u) := funext fun u ↦ (hTΦ_eq u).symm
      rw [hfn]
      exact T.integrable_comp hΦ_int
    have hg_cont : Continuous g := by
      have hcoord : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
        PiLp.continuous_apply 2 _ 0
      exact (hcoord.pow 2).mul (Real.smoothTransition.continuous.comp
        (((continuous_const.mul (hcoord.pow 2)).sub continuous_const)))
    have hsupp_open : IsOpen (Function.support g) :=
      isOpen_ne_fun hg_cont continuous_const
    let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 3 / μ
    have hu₀_mem : u₀ ∈ Function.support g := by
      rw [Function.mem_support]
      have hu0 : u₀ 0 = 3 / μ := rfl
      have hsq : (0 : ℝ) < (u₀ 0) ^ 2 := by
        rw [hu0]
        exact sq_pos_of_pos (div_pos (by norm_num) hμ)
      have harg : (0 : ℝ) < μ ^ 2 * (u₀ 0) ^ 2 - 4 := by
        rw [hu0, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hμ).ne']
        norm_num
      exact (mul_pos hsq (Real.smoothTransition.pos_of_pos harg)).ne'
    have hsupp_pos : 0 < stdGaussian (EuclideanSpace ℝ (Fin 1)) (Function.support g) := by
      have hu₀_supp : u₀ ∈ (stdGaussian (EuclideanSpace ℝ (Fin 1))).support := by
        rw [TauCeti.Probability.support_stdGaussian]; trivial
      rw [Measure.support_eq_forall_isOpen] at hu₀_supp
      exact hu₀_supp (Function.support g) hu₀_mem hsupp_open
    have hint_pos : 0 < ∫ u, g u ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_int).2
        hsupp_pos
    have hcoord_pos : 0 < zoCompGradApprox F μ H 0 () 0 0 := by
      rw [hzo_eq, hT_comm]
      simpa only [hTΦ_eq] using hint_pos
    have hne : zoCompGradApprox F μ H 0 () 0 ≠ 0 := by
      intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp only [PiLp.zero_apply] at hc
      linarith
    have hbias : 0 < ‖zoCompGradApprox F μ H 0 () 0 - ∇ (firstStageObj P ω F Wset H) 0‖ := by
      rw [hgrad_zero, sub_zero]
      exact norm_pos_iff.2 hne
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦
      ‖zoSampleGradEst F μ H 0 () u (WOracle 0 ())‖ ^ 2
    have hψ_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
        ψ u = (u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)) ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
      have hpair : cogradPairing (wirtingerCograd F (WOracle 0 ()) (H 0 ()))
          (zoChannelDelta H 0 () μ u) =
          μ * u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4) := by
        rw [cogradPairing_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hW0 : WOracle 0 () = 0 := rfl
        rw [hW0, hwc_eq, hdelta_eq u]
        simp [e1C, Complex.real_smul]
        ring
      dsimp only [ψ]
      rw [zoSampleGradEst_apply, hpair, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hcoef : μ⁻¹ * (μ * u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)) =
          u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4) := by
        field_simp [hμ.ne']
      rw [hcoef]
    have hψ_cont : Continuous ψ := by
      have hfn : ψ = fun u ↦
          (u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)) ^ 2 * ‖u‖ ^ 2 := funext hψ_eq
      rw [hfn]
      have hcoord : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
        PiLp.continuous_apply 2 _ 0
      exact ((hcoord.mul (Real.smoothTransition.continuous.comp
        ((continuous_const.mul (hcoord.pow 2)).sub continuous_const))).pow 2).mul
        (continuous_norm.pow 2)
    have hψ_int : Integrable ψ (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
      refine ((NonsmoothOptimization.integrable_pow_norm_stdGaussian
        (E := EuclideanSpace ℝ (Fin 1)) 4).const_mul 1).mono'
        hψ_cont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (sq_nonneg _)]
      change ψ u ≤ ‖u‖ ^ 4
      rw [hψ_eq]
      have hst_bd : |u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)| ≤ ‖u‖ := by
        rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), ← norm_eucl_real_fin1]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
      have hsq : (u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hst_bd 2
      calc (u 0 * Real.smoothTransition (μ ^ 2 * (u 0) ^ 2 - 4)) ^ 2 * ‖u‖ ^ 2
          ≤ ‖u‖ ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = ‖u‖ ^ 4 := by ring
    have hψ_supp_open : IsOpen (Function.support ψ) :=
      isOpen_ne_fun hψ_cont continuous_const
    have hψ_u₀ : u₀ ∈ Function.support ψ := by
      rw [Function.mem_support, hψ_eq]
      have hu0 : u₀ 0 = 3 / μ := rfl
      have harg : (0 : ℝ) < μ ^ 2 * (u₀ 0) ^ 2 - 4 := by
        rw [hu0, div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hμ).ne']
        norm_num
      have hst : 0 < Real.smoothTransition (μ ^ 2 * (u₀ 0) ^ 2 - 4) :=
        Real.smoothTransition.pos_of_pos harg
      have hu0_ne : u₀ 0 ≠ 0 := by rw [hu0]; positivity
      have hnorm_pos : 0 < ‖u₀‖ ^ 2 := by
        rw [norm_sq_eucl_real_fin1, hu0]
        positivity
      exact (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hu0_ne hst.ne')) hnorm_pos).ne'
    have hψ_supp_pos : 0 < stdGaussian (EuclideanSpace ℝ (Fin 1)) (Function.support ψ) := by
      have hu₀_supp : u₀ ∈ (stdGaussian (EuclideanSpace ℝ (Fin 1))).support := by
        rw [TauCeti.Probability.support_stdGaussian]; trivial
      rw [Measure.support_eq_forall_isOpen] at hu₀_supp
      exact hu₀_supp (Function.support ψ) hψ_u₀ hψ_supp_open
    have hψ_int_pos : 0 < ∫ u, ψ u ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hψ_int).2 hψ_supp_pos
    have hprod_eq :
        ∫ q : Unit × EuclideanSpace ℝ (Fin 1),
            ‖zoSampleGradEst F μ H 0 (ω q.1) q.2 (WOracle 0 (ω q.1))‖ ^ 2
              ∂P.prod (stdGaussian (EuclideanSpace ℝ (Fin 1))) =
          ∫ u, ψ u ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
      have hfun : (fun q : Unit × EuclideanSpace ℝ (Fin 1) ↦
          ‖zoSampleGradEst F μ H 0 (ω q.1) q.2 (WOracle 0 (ω q.1))‖ ^ 2) =
          fun q ↦ ψ q.2 := rfl
      rw [hfun, integral_prod _ (hψ_int.comp_snd (μ := P))]
      simp [P, ψ]
    exact ⟨hbias, hprod_eq ▸ hψ_int_pos⟩
  exact ⟨hAssumpAExt, fun Δ_Θ ↦ by simp [zosgaC1_apply], by simp [zosgaC2_apply], by simp [Θ],
    hH_cd, fun θ _ ↦ ae_of_all P fun _ ↦ (mem_secondStageArgmax_iff.2 ⟨rfl, fun W hW ↦ by
      simp [WOracle, mem_singleton_iff.1 hW]⟩),
    measurable_const, hobj_zero, hgrad_zero, hbias_pos⟩

end Erratum2

/-! ### Erratum 3: Wrong Sign on the Appendix B Second-Stage Lagrangian Multiplier -/

section Erratum3

/-- **Erratum 3 Counterexample (radial norm-squared toy)**: on `Wset = powerBall 1 1 1` with
`F W _ = ‖W‖ ^ 2`, the boundary maximizer `WStar = 1` satisfies stationarity for the repaired
Lagrangian `ssrmLagrangian` with multiplier `lam = 1 > 0`, whereas the source-printed Lagrangian
`ssrmLagrangianWrongSign` has nonzero gradient at `WStar` for every `lam ≥ 0`. -/
theorem erratum3_lagrangian_wrong_sign_counterexample :
    let Wset : Set (EuclideanSpace ℂ (Fin (1 * 1))) := powerBall 1 1 1
    let F : EuclideanSpace ℂ (Fin (1 * 1)) → EuclideanSpace ℂ (Fin (1 * 1)) → ℝ :=
      fun W _ ↦ ‖W‖ ^ 2
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) :=
      fun _ _ ↦ 0
    let θ : EuclideanSpace ℝ (Fin 1) := 0
    let WStar : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    WStar ∈ secondStageArgmax F Wset H θ () ∧
      ‖WStar‖ ^ 2 = 1 ∧
      fderiv ℝ (fun W ↦ ssrmLagrangian F H 1 θ () W 1) WStar = 0 ∧
      ∀ lam : ℝ, 0 ≤ lam →
        fderiv ℝ (fun W ↦ ssrmLagrangianWrongSign F H 1 θ () W lam) WStar ≠ 0 := by
  intro Wset F H θ WStar
  have hnorm : ‖WStar‖ ^ 2 = 1 := by
    rw [norm_sq_eucl_complex_fin1_prod]; simp [WStar]
  have hmem : WStar ∈ Wset := (mem_powerBall_iff_norm_sq_le zero_le_one).2 hnorm.le
  have hargmax : WStar ∈ secondStageArgmax F Wset H θ () := by
    rw [mem_secondStageArgmax_iff]
    refine ⟨hmem, fun W hW ↦ ?_⟩
    change ‖W‖ ^ 2 ≤ ‖WStar‖ ^ 2
    rw [hnorm]
    exact (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW
  have hrep : fderiv ℝ (fun W ↦ ssrmLagrangian F H 1 θ () W 1) WStar = 0 := by
    have hconst : (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦
        ssrmLagrangian F H 1 θ () W 1) = fun _ ↦ (1 : ℝ) := by
      ext W
      simp [ssrmLagrangian_apply, F]
    rw [hconst, (hasFDerivAt_const (1 : ℝ) WStar).fderiv]
  have hwrong : ∀ lam : ℝ, 0 ≤ lam →
      fderiv ℝ (fun W ↦ ssrmLagrangianWrongSign F H 1 θ () W lam) WStar ≠ 0 := by
    intro lam hlam hzero
    have hfn : (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦
        ssrmLagrangianWrongSign F H 1 θ () W lam) =
        fun W ↦ (1 + lam) * ‖W‖ ^ 2 - lam := by
      ext W; simp only [ssrmLagrangianWrongSign_apply, F]; ring
    have hfd : HasFDerivAt (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦
        ssrmLagrangianWrongSign F H 1 θ () W lam)
        ((1 + lam) • ((2 : ℕ) • innerSL ℝ WStar)) WStar := by
      rw [hfn]
      exact ((hasStrictFDerivAt_norm_sq WStar).hasFDerivAt.const_mul (1 + lam)).sub_const lam
    have heval := DFunLike.congr_fun (hfd.fderiv.symm.trans hzero) WStar
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, hnorm, zero_apply] at heval
    linarith
  exact ⟨hargmax, hnorm, hrep, hwrong⟩

/-- **Erratum 3 Counterexample on `(2SSRM)` `sumrateUtility`**: on the actual Section IV
MISO downlink sumrate utility (`M = 1`, `K = 1`, `P = 1`, `α ≡ 1`, `σ_sq ≡ 1`, `Hvec = 1`),
the boundary maximizer `WStar = 1` admits a strictly positive KKT multiplier for the repaired
Lagrangian `ssrmLagrangian`, while the source-printed `ssrmLagrangianWrongSign` has nonzero
derivative at `WStar` for every `lam ≥ 0`. -/
theorem erratum3_sumrate_wrong_sign_counterexample :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let σ_sq : Fin 1 → ℝ := fun _ ↦ 1
    let F := sumrateUtility (M := 1) α σ_sq
    let Wset := powerBall 1 1 1
    let Hvec : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) :=
      fun _ _ ↦ Hvec
    let θ : EuclideanSpace ℝ (Fin 1) := 0
    let WStar : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    WStar ∈ secondStageArgmax F Wset H θ () ∧
      ‖WStar‖ ^ 2 = 1 ∧
      (∃ lam : ℝ, 0 < lam ∧
        fderiv ℝ (fun W ↦ ssrmLagrangian F H 1 θ () W lam) WStar = 0) ∧
      ∀ lam : ℝ, 0 ≤ lam →
        fderiv ℝ (fun W ↦ ssrmLagrangianWrongSign F H 1 θ () W lam) WStar ≠ 0 := by
  intro α σ_sq F Wset Hvec H θ WStar
  obtain ⟨hmem, hmax, _, hnorm, hlam_pos, hstat⟩ :=
    exists_sumrate_strict_complementarity_witness
  have hargmax : WStar ∈ secondStageArgmax F Wset H θ () :=
    mem_secondStageArgmax_iff.2 ⟨hmem, hmax⟩
  have hwrong : ∀ lam : ℝ, 0 ≤ lam →
      fderiv ℝ (fun W ↦ ssrmLagrangianWrongSign F H 1 θ () W lam) WStar ≠ 0 := by
    intro lam hlam hzero
    have hrad : 0 < fderiv ℝ (fun W ↦ F W Hvec) WStar WStar :=
      radial_deriv_sumrateUtility_pos zero_lt_one (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one)
        ⟨0, zero_lt_one, fun h ↦ by
          have := congrFun h 0
          simp [userSlice_apply, Hvec] at this⟩
        hmax
    have hF_diff : DifferentiableAt ℝ (fun W ↦ F W Hvec) WStar :=
      ((contDiff_sumrateUtility α (fun _ ↦ zero_lt_one)).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) WStar
    have hpen : HasFDerivAt (fun W : EuclideanSpace ℂ (Fin (1 * 1)) ↦ lam * (‖W‖ ^ 2 - 1))
        (lam • ((2 : ℕ) • innerSL ℝ WStar)) WStar :=
      ((hasStrictFDerivAt_norm_sq WStar).hasFDerivAt.sub_const 1).const_mul lam
    have hL : HasFDerivAt (fun W ↦ ssrmLagrangianWrongSign F H 1 θ () W lam)
        (fderiv ℝ (fun W ↦ F W Hvec) WStar + lam • ((2 : ℕ) • innerSL ℝ WStar)) WStar :=
      (hF_diff.hasFDerivAt.add hpen).congr_of_eventuallyEq (Eventually.of_forall fun W ↦ by
        simp [ssrmLagrangianWrongSign_apply, H])
    have heval := DFunLike.congr_fun (hL.fderiv.symm.trans hzero) WStar
    simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at heval
    have hnonneg : 0 ≤ lam * (2 * ‖WStar‖ ^ 2) := by positivity
    linarith
  exact ⟨hargmax, hnorm, ⟨(2 * Real.log 2)⁻¹, hlam_pos, hstat⟩, hwrong⟩

end Erratum3

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint Non-Vacuity Witness for Repaired `(2SSRM)` Assumptions**: for `M = 1`, `K = 1`,
`S = 1`, `P = 1`, `α ≡ 1`, `σ_sq ≡ 1`, `Θ = closedBall 0 1`, `Θ' = ball 0 2`, `𝒰 = univ`,
non-constant channel `H θ _ = 1 + (1 / 4) * sin (θ 0)`, and exact oracle `WOracle _ _ = 1`, the
repaired assumptions `AssumptionAExtended`, `AssumptionAZO`, and `AssumptionB` all hold
simultaneously, together with active power saturation, strictly positive SINR, and strict
complementarity. -/
theorem joint_standing_hypotheses_nonvacuous :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let σ_sq : Fin 1 → ℝ := fun _ ↦ 1
    let F := sumrateUtility (M := 1) α σ_sq
    let Wset := powerBall 1 1 1
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Θ' : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    let 𝒰 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) :=
      fun θ _ ↦ WithLp.toLp 2 fun _ ↦
        ((1 + (1 / 4 : ℝ) * Real.sin (θ 0) : ℝ) : ℂ)
    let WOracle : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) :=
      fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let Pmeas : Measure Unit := Measure.dirac ()
    let ω : Unit → Unit := fun _ ↦ ()
    ∃ rho : ℝ, 0 < rho ∧
      let rho_tilde : Unit → ℝ := fun _ ↦ rho
      AssumptionAExtended Pmeas ω F Wset Θ Θ' H 𝒰 (5 / 4) (1 / 4) (1 / 4) rho_tilde ∧
      AssumptionAZO Pmeas ω H (1 / 4) (1 / 4) ∧
      AssumptionB Pmeas ω F Wset Θ H 𝒰 (5 / 4) (1 / 4) (1 / 4) rho_tilde WOracle ∧
      ‖WOracle 0 ()‖ ^ 2 = 1 ∧
      H 0 () ≠ H (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) () ∧
      0 < sumrateSINR (M := 1) 0 σ_sq (WOracle 0 ()) (H 0 ()) ∧
      ∃ lam : ℝ, 0 < lam ∧
        fderiv ℝ (fun W ↦ ssrmLagrangian F H 1 0 () W lam) (WOracle 0 ()) = 0 := by
  intro α σ_sq F Wset Θ Θ' 𝒰 H WOracle Pmeas ω
  let e1C : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ 1 + (1 / 4 : ℝ) * Real.sin (θ 0)
  have he1C_norm : ‖e1C‖ = 1 := by
    rw [norm_eucl_complex_fin1_prod]; simp [e1C]
  have hH_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ H θ ()) = fun θ ↦ h θ • e1C := by
    ext θ i
    fin_cases i
    simp [H, h, e1C, Complex.real_smul]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0
  have hh_cd : ContDiff ℝ 2 h :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp proj0.contDiff))
  have hH_cd : ContDiff ℝ 2 (fun θ ↦ H θ ()) := by
    rw [hH_eq]
    exact hh_cd.smul contDiff_const
  have hh_fd : ∀ θ : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt h (((1 / 4 : ℝ) * Real.cos (θ 0)) • proj0) θ := fun θ ↦ by
    have hs := (Real.hasDerivAt_sin (θ 0)).comp_hasFDerivAt θ proj0.hasFDerivAt
    have hadd := (hs.const_mul (1 / 4 : ℝ)).const_add (1 : ℝ)
    rw [smul_smul] at hadd
    exact hadd
  have hH_fd : ∀ θ : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun θ' ↦ H θ' ()) θ =
        ((1 / 4 : ℝ) * Real.cos (θ 0)) • proj0.smulRight e1C := fun θ ↦ by
    have hsm : HasFDerivAt (fun θ' ↦ h θ' • e1C)
        ((((1 / 4 : ℝ) * Real.cos (θ 0)) • proj0).smulRight e1C) θ :=
      (hh_fd θ).smul_const e1C
    have heq : (((1 / 4 : ℝ) * Real.cos (θ 0)) • proj0).smulRight e1C =
        ((1 / 4 : ℝ) * Real.cos (θ 0)) • proj0.smulRight e1C := by
      ext v; simp [ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [hH_eq, hsm.fderiv, heq]
  have hH_bd : ∀ θ : EuclideanSpace ℝ (Fin 1), ‖H θ ()‖ ≤ 5 / 4 := fun θ ↦ by
    have hHθ : H θ () = h θ • e1C := congrFun hH_eq θ
    rw [hHθ, norm_smul, Real.norm_eq_abs, he1C_norm, mul_one]
    have hsin : |Real.sin (θ 0)| ≤ 1 := Real.abs_sin_le_one _
    have hlo : 0 ≤ h θ := by
      dsimp only [h]
      linarith [abs_le.1 hsin]
    rw [abs_of_nonneg hlo]
    dsimp only [h]
    linarith [abs_le.1 hsin]
  have hH_lip0 : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin 1),
      ‖H θ₁ () - H θ₂ ()‖ ≤ (1 / 4 : ℝ) * ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    have hH1 : H θ₁ () = h θ₁ • e1C := congrFun hH_eq θ₁
    have hH2 : H θ₂ () = h θ₂ • e1C := congrFun hH_eq θ₂
    rw [hH1, hH2, ← sub_smul, norm_smul, Real.norm_eq_abs, he1C_norm, mul_one]
    have hsub : h θ₁ - h θ₂ = (1 / 4 : ℝ) * (Real.sin (θ₁ 0) - Real.sin (θ₂ 0)) := by
      dsimp only [h]; ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hsin : |Real.sin (θ₁ 0) - Real.sin (θ₂ 0)| ≤ |θ₁ 0 - θ₂ 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (θ₁ 0) (θ₂ 0)
    have hsub0 : |(θ₁ - θ₂) 0| = |θ₁ 0 - θ₂ 0| := by simp
    rw [← hsub0, ← norm_eucl_real_fin1 (θ₁ - θ₂)] at hsin
    exact mul_le_mul_of_nonneg_left hsin (by norm_num)
  have hH_lip1 : ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (fun θ' ↦ H θ' ()) θ₁ - fderiv ℝ (fun θ' ↦ H θ' ()) θ₂‖ ≤
        (1 / 4 : ℝ) * ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    have hdiff : ((1 / 4 : ℝ) * Real.cos (θ₁ 0)) • proj0.smulRight e1C -
        ((1 / 4 : ℝ) * Real.cos (θ₂ 0)) • proj0.smulRight e1C =
        ((1 / 4 : ℝ) * (Real.cos (θ₁ 0) - Real.cos (θ₂ 0))) • proj0.smulRight e1C := by
      ext v m
      simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.sub_apply, PiLp.smul_apply, Complex.real_smul]
      push_cast
      ring
    rw [hH_fd θ₁, hH_fd θ₂, hdiff, norm_smul, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hcos : |Real.cos (θ₁ 0) - Real.cos (θ₂ 0)| ≤ |θ₁ 0 - θ₂ 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (θ₁ 0) (θ₂ 0)
    have hproj_norm : ‖proj0.smulRight e1C‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, he1C_norm, mul_one,
        one_mul]
      change |v 0| ≤ ‖v‖
      rw [norm_eucl_real_fin1 v]
    have hsub0 : |(θ₁ - θ₂) 0| = |θ₁ 0 - θ₂ 0| := by simp
    rw [← hsub0, ← norm_eucl_real_fin1 (θ₁ - θ₂)] at hcos
    calc (1 / 4 : ℝ) * |Real.cos (θ₁ 0) - Real.cos (θ₂ 0)| * ‖proj0.smulRight e1C‖
        ≤ (1 / 4 : ℝ) * ‖θ₁ - θ₂‖ * 1 := by gcongr
      _ = (1 / 4 : ℝ) * ‖θ₁ - θ₂‖ := mul_one _
  have hH_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Unit ↦ H p.1 (ω p.2)) :=
    (hH_cd.continuous.comp continuous_fst).measurable
  have hAZO : AssumptionAZO Pmeas ω H (1 / 4) (1 / 4) := by
    rw [assumptionAZO_iff]
    exact ⟨by norm_num, by norm_num, hH_meas, ae_of_all Pmeas fun _ ↦
      ⟨hH_cd, hH_lip0, hH_lip1⟩⟩
  have hW_mem : ∀ θ : EuclideanSpace ℝ (Fin 1), WOracle θ () ∈ Wset := fun _ ↦ by
    rw [mem_powerBall_iff_norm_sq_le zero_le_one, norm_sq_eucl_complex_fin1_prod]
    simp [WOracle]
  have hutil_eq : ∀ (W : EuclideanSpace ℂ (Fin (1 * 1))) (θ : EuclideanSpace ℝ (Fin 1)),
      F W (H θ ()) = Real.log (1 + h θ ^ 2 * ‖W‖ ^ 2) / Real.log 2 := by
    intro W θ
    have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin (1 * 1)) := by decide
    have hnormW : ‖W (finProdFinEquiv (0, 0))‖ ^ 2 = ‖W‖ ^ 2 := by
      rw [h0, norm_sq_eucl_complex_fin1_prod]
    have hH0 : H θ () (finProdFinEquiv (0, 0)) = (h θ : ℂ) := rfl
    dsimp only [F]
    simp [sumrateUtility_apply, sumrateSINR_apply, userSlice_apply, α, σ_sq, hH0, mul_pow,
      hnormW]
  have hW_argmax : ∀ θ : EuclideanSpace ℝ (Fin 1),
      WOracle θ () ∈ secondStageArgmax F Wset H θ () := by
    intro θ
    rw [mem_secondStageArgmax_iff]
    refine ⟨hW_mem θ, fun W hW ↦ ?_⟩
    change F W (H θ ()) ≤ F (WOracle θ ()) (H θ ())
    have hW_le : ‖W‖ ^ 2 ≤ 1 := (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW
    have hWO_norm : ‖WOracle θ ()‖ ^ 2 = 1 := by
      rw [norm_sq_eucl_complex_fin1_prod]; simp [WOracle]
    rw [hutil_eq W θ, hutil_eq (WOracle θ ()) θ]
    simp only [hWO_norm, mul_one]
    refine div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (h θ)]))
      (Real.log_nonneg (by norm_num))
  have hval_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ secondStageVal F Wset H θ ()) =
      fun θ ↦ F e1C (H θ ()) := by
    ext θ
    exact (secondStageVal_eq_of_mem_argmax (hW_argmax θ)).symm
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ secondStageVal F Wset H θ ()
  have hv_cd : ContDiff ℝ 2 v := by
    have hfn : v = fun θ ↦ F e1C (H θ ()) := hval_eq
    rw [hfn]
    have hF_cd := contDiff_sumrateUtility (M := 1) α (fun _ ↦ zero_lt_one)
    exact hF_cd.comp (contDiff_const.prodMk hH_cd)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ v) Set.univ :=
    hv_cd.contDiffOn.fderiv_of_isOpen isOpen_univ (m := 1) le_rfl
  obtain ⟨L_lip, hL_lip⟩ := ((hfd_cd.locallyLipschitzOn convex_univ).mono
    (subset_univ _)).exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 2)
  let rho : ℝ := max (L_lip : ℝ) 1
  have hrho_pos : 0 < rho := lt_of_lt_of_le zero_lt_one (le_max_right (L_lip : ℝ) 1)
  have hlip_bd : ∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ',
      ‖fderiv ℝ v θ₁ - fderiv ℝ v θ₂‖ ≤ rho * ‖θ₁ - θ₂‖ := by
    intro θ₁ hθ₁ θ₂ hθ₂
    have hd := hL_lip.dist_le_mul θ₁ (Metric.ball_subset_closedBall hθ₁)
      θ₂ (Metric.ball_subset_closedBall hθ₂)
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hv_wconc : NonsmoothOptimization.IsWeaklyConcaveOn rho Θ' v :=
    NonsmoothOptimization.isWeaklyConcaveOn_of_fderiv_lipschitzOn (convex_ball 0 2)
      hrho_pos.le (fun θ _ ↦ (hv_cd.differentiable (by norm_num) θ).hasFDerivAt) hlip_bd
  obtain ⟨hA1, hA2, hA5_mem, c_low, _, hA5_low⟩ :=
    sumrate_satisfies_A1_A2_A5 (M := 1) α σ_sq (fun _ ↦ zero_lt_one) zero_le_one (by norm_num)
      (isCompact_closedBall 0 1) (convex_closedBall 0 1) ⟨0, by simp⟩
      (fun θ _ ↦ aestronglyMeasurable_const) (ae_of_all Pmeas fun _ θ _ ↦ hH_bd θ)
  have hAExt : AssumptionAExtended Pmeas ω F Wset Θ Θ' H 𝒰 (5 / 4) (1 / 4) (1 / 4)
      (fun _ ↦ rho) := by
    rw [assumptionAExtended_iff]
    refine ⟨hA1, hA2, ⟨isOpen_ball, convex_ball 0 2, isOpen_univ,
      Metric.closedBall_subset_ball (by norm_num), subset_univ Θ', by norm_num, by norm_num,
      by norm_num, fun _ _ ↦ aestronglyMeasurable_const,
      ae_of_all Pmeas fun _ ↦ ⟨hH_cd.contDiffOn, fun θ _ ↦ hH_bd θ,
        fun θ₁ _ θ₂ _ ↦ hH_lip0 θ₁ θ₂, fun θ₁ _ θ₂ _ ↦ hH_lip1 θ₁ θ₂⟩⟩,
      ⟨ae_of_all Pmeas fun _ ↦ ⟨hrho_pos, hv_wconc⟩, integrable_const rho⟩,
      ⟨hA5_mem, c_low, fun θ hθ ↦ hA5_low θ hθ⟩⟩
  have hAssumpB : AssumptionB Pmeas ω F Wset Θ H 𝒰 (5 / 4) (1 / 4) (1 / 4)
      (fun _ ↦ rho) WOracle := by
    rw [assumptionB_iff]
    exact ⟨hAExt.toAssumptionA, hAZO, fun θ _ ↦ ae_of_all Pmeas fun _ ↦ hW_argmax θ,
      measurable_const⟩
  have hH_ne : H 0 () ≠ H (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) () := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (1 * 1)) ↦ (v 0).re) heq
    simp only [H, PiLp.zero_apply, Real.sin_zero, mul_zero, add_zero, Complex.ofReal_one,
      Complex.one_re, Complex.ofReal_re] at h0
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith
  have hsinr_pos : 0 < sumrateSINR (M := 1) 0 σ_sq (WOracle 0 ()) (H 0 ()) := by
    simp [sumrateSINR_apply, userSlice_apply, H, WOracle, σ_sq]
  obtain ⟨_, _, _, _, hlam_pos, hstat⟩ := exists_sumrate_strict_complementarity_witness
  have hH0_eq : H 0 () = e1C := by
    ext i; fin_cases i; simp [H, e1C]
  have hstat' : fderiv ℝ (fun W ↦ ssrmLagrangian F H 1 0 () W (2 * Real.log 2)⁻¹)
      (WOracle 0 ()) = 0 := by
    have hfn : (fun W ↦ ssrmLagrangian F H 1 0 () W (2 * Real.log 2)⁻¹) =
        fun W ↦ ssrmLagrangian (sumrateUtility (M := 1) α σ_sq)
          (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : Unit) ↦ e1C) 1 0 () W (2 * Real.log 2)⁻¹ := by
      ext W
      dsimp only [F]
      rw [ssrmLagrangian_apply, ssrmLagrangian_apply, hH0_eq]
    rw [hfn]
    exact hstat
  exact ⟨rho, hrho_pos, hAExt, hAZO, hAssumpB,
    by rw [norm_sq_eucl_complex_fin1_prod]; simp [WOracle],
    hH_ne, hsinr_pos, (2 * Real.log 2)⁻¹, hlam_pos, hstat'⟩

/-- **Appendix B Case 1 SSOSC Witness**: for `F W z = -(‖W - z‖ ^ 2) + ‖z‖ ^ 2` on
`powerBall 1 1 1` and `H θ _ = (1 / 4) * sin (θ 0)`, `WStar θ = H θ ()` is the strict-interior
unique second-stage maximizer (`‖H θ ()‖ ^ 2 < 1`), satisfies
`SecondStageSSOSC F H 1 θ () (H θ ()) 0` at every `θ` (via invertible unconstrained Hessian),
achieves non-constant optimal value on `Θ = closedBall 0 1`, and yields Case 1 `ContDiffOn ℝ 2`
and weak convexity/concavity of `secondStageVal`. -/
theorem case1_ssosc_witness :
    let F : EuclideanSpace ℂ (Fin (1 * 1)) → EuclideanSpace ℂ (Fin (1 * 1)) → ℝ :=
      fun W z ↦ -(‖W - z‖ ^ 2) + ‖z‖ ^ 2
    let H : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℂ (Fin (1 * 1)) :=
      fun θ _ ↦ WithLp.toLp 2 fun _ ↦ (((1 / 4 : ℝ) * Real.sin (θ 0) : ℝ) : ℂ)
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let 𝒰 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    (∀ θ : EuclideanSpace ℝ (Fin 1),
      ‖H θ ()‖ ^ 2 < 1 ∧
      H θ () ∈ secondStageArgmax F (powerBall 1 1 1) H θ () ∧
      (∀ W ∈ secondStageArgmax F (powerBall 1 1 1) H θ (), W = H θ ()) ∧
      SecondStageSSOSC F H 1 θ () (H θ ()) 0) ∧
      secondStageVal F (powerBall 1 1 1) H (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) () ≠
        secondStageVal F (powerBall 1 1 1) H 0 () ∧
      (∃ V_open : Set (EuclideanSpace ℝ (Fin 1)),
        IsOpen V_open ∧ Θ ⊆ V_open ∧ V_open ⊆ 𝒰 ∧
        ContDiffOn ℝ 2 (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ()) V_open) ∧
      (∃ ρ : ℝ, 0 < ρ ∧
        NonsmoothOptimization.IsWeaklyConvexOn ρ Θ
          (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ()) ∧
        NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ
          (fun θ ↦ secondStageVal F (powerBall 1 1 1) H θ ())) := by
  intro F H Θ 𝒰
  let e1C : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have he1C_norm : ‖e1C‖ = 1 := by
    rw [norm_eucl_complex_fin1_prod]; simp [e1C]
  have hF_cd : ContDiff ℝ 2 (Function.uncurry F) := by
    have hfn : Function.uncurry F =
        fun p : EuclideanSpace ℂ (Fin (1 * 1)) × EuclideanSpace ℂ (Fin (1 * 1)) ↦
          -(‖p.1 - p.2‖ ^ 2) + ‖p.2‖ ^ 2 := rfl
    rw [hfn]
    exact (((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)).neg).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd)
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0
  have hH_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ H θ ()) =
      fun θ ↦ ((1 / 4 : ℝ) * Real.sin (θ 0)) • e1C := by
    ext θ i
    fin_cases i
    simp [H, e1C, Complex.real_smul]
  have hH_cd : ContDiff ℝ 2 (fun θ ↦ H θ ()) := by
    rw [hH_eq]
    exact (contDiff_const.mul (Real.contDiff_sin.comp proj0.contDiff)).smul contDiff_const
  have hnorm_lt : ∀ θ : EuclideanSpace ℝ (Fin 1), ‖H θ ()‖ ^ 2 < 1 := fun θ ↦ by
    have hHθ : H θ () = ((1 / 4 : ℝ) * Real.sin (θ 0)) • e1C := congrFun hH_eq θ
    rw [hHθ, norm_smul, Real.norm_eq_abs, he1C_norm, mul_one]
    have hle : |(1 / 4 : ℝ) * Real.sin (θ 0)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [Real.abs_sin_le_one (θ 0)]
    nlinarith [abs_nonneg ((1 / 4 : ℝ) * Real.sin (θ 0))]
  have hmem : ∀ θ : EuclideanSpace ℝ (Fin 1), H θ () ∈ powerBall 1 1 1 := fun θ ↦
    (mem_powerBall_iff_norm_sq_le zero_le_one).2 (hnorm_lt θ).le
  have hmax : ∀ θ : EuclideanSpace ℝ (Fin 1),
      IsMaxOn (fun W' ↦ F W' (H θ ())) (powerBall 1 1 1) (H θ ()) := by
    intro θ W _
    change -(‖W - H θ ()‖ ^ 2) + ‖H θ ()‖ ^ 2 ≤ -(‖H θ () - H θ ()‖ ^ 2) + ‖H θ ()‖ ^ 2
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add]
    linarith [sq_nonneg ‖W - H θ ()‖]
  have huniq : ∀ θ : EuclideanSpace ℝ (Fin 1), ∀ W ∈ powerBall 1 1 1,
      IsMaxOn (fun W' ↦ F W' (H θ ())) (powerBall 1 1 1) W → W = H θ () := by
    intro θ W _ hWmax
    have hle := hWmax (hmem θ)
    change -(‖H θ () - H θ ()‖ ^ 2) + ‖H θ ()‖ ^ 2 ≤ -(‖W - H θ ()‖ ^ 2) + ‖H θ ()‖ ^ 2 at hle
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add] at hle
    have hsq0 : ‖W - H θ ()‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
  have hssosc : ∀ θ : EuclideanSpace ℝ (Fin 1), SecondStageSSOSC F H 1 θ () (H θ ()) 0 := by
    intro θ
    rw [secondStageSSOSC_iff]
    refine ⟨zero_lt_one, (hnorm_lt θ).le, le_rfl, Or.inr rfl, fun _ ↦ rfl, ?_,
      fun heq ↦ absurd heq (hnorm_lt θ).ne, fun _ ↦ ?_,
      fun heq ↦ absurd heq (hnorm_lt θ).ne⟩
    · have hlag : (fun W ↦ ssrmLagrangian F H 1 θ () W 0) = fun W ↦ F W (H θ ()) := by
        ext W; simp [ssrmLagrangian_apply]
      rw [hlag]
      have hloc : IsLocalMax (fun W ↦ F W (H θ ())) (H θ ()) := by
        refine Filter.Eventually.of_forall fun W ↦ ?_
        change -(‖W - H θ ()‖ ^ 2) + ‖H θ ()‖ ^ 2 ≤ -(‖H θ () - H θ ()‖ ^ 2) + ‖H θ ()‖ ^ 2
        simp only [sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add]
        linarith [sq_nonneg ‖W - H θ ()‖]
      exact hloc.fderiv_eq_zero
    · let E_W := EuclideanSpace ℂ (Fin (1 * 1))
      let J : E_W × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -F p.1 (H p.2 ())
      have hJ_cd : ContDiff ℝ 2 J := by
        have hp : ContDiff ℝ 2
            (fun p : E_W × EuclideanSpace ℝ (Fin 1) ↦ (p.1, H p.2 ())) :=
          contDiff_fst.prodMk (hH_cd.comp contDiff_snd)
        exact (hF_cd.comp hp).neg
      have hpartial : ∀ W : E_W, Optimization.paramPartialFDerivM J W θ =
          (2 : ℝ) • innerSL ℝ (W - H θ ()) := fun W ↦ by
        have hdiff_J : DifferentiableAt ℝ J (W, θ) :=
          hJ_cd.differentiable (by norm_num) (W, θ)
        rw [Optimization.paramPartialFDerivM_eq_fderiv hdiff_J]
        have hfn : (fun W' : E_W ↦ J (W', θ)) = fun W' ↦ ‖W' - H θ ()‖ ^ 2 - ‖H θ ()‖ ^ 2 := by
          ext W'; simp only [J, F]; ring
        have hfd : HasFDerivAt (fun W' : E_W ↦ ‖W' - H θ ()‖ ^ 2 - ‖H θ ()‖ ^ 2)
            ((2 : ℝ) • innerSL ℝ (W - H θ ())) W := by
          have hsub : HasFDerivAt (fun W' : E_W ↦ W' - H θ ())
              (ContinuousLinearMap.id ℝ E_W) W :=
            (hasFDerivAt_id W).sub_const (H θ ())
          have hcomp := (hasStrictFDerivAt_norm_sq (W - H θ ())).hasFDerivAt.comp W hsub
          exact (hcomp.sub_const (‖H θ ()‖ ^ 2)).congr_fderiv (by ext v; simp)
        rw [hfn, hfd.fderiv]
      have hgrad : (fun W : E_W ↦ Optimization.paramGradM J W θ) =
          fun W ↦ (2 : ℝ) • (W - H θ ()) := by
        ext W
        rw [Optimization.paramGradM_def, hpartial W, map_smul]
        have hdual : (InnerProductSpace.toDual ℝ E_W).symm (innerSL ℝ (W - H θ ())) =
            W - H θ () :=
          (InnerProductSpace.toDual ℝ E_W).symm_apply_apply _
        rw [hdual]
      have hop : Optimization.paramHessianOp J (H θ ()) θ =
          (2 : ℝ) • ContinuousLinearMap.id ℝ E_W := by
        rw [Optimization.paramHessianOp_def, hgrad]
        have hfd : HasFDerivAt (fun W' : E_W ↦ (2 : ℝ) • (W' - H θ ()))
            ((2 : ℝ) • ContinuousLinearMap.id ℝ E_W) (H θ ()) :=
          ((hasFDerivAt_id (H θ ())).sub_const (H θ ())).const_smul (2 : ℝ)
        exact hfd.fderiv
      refine Optimization.isInvertible_paramHessianM_of_pos_inner fun v hv ↦ ?_
      rw [hop, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.2 hv))
  have hcase1 := case1_secondStageVal_contDiff_and_weaklyConcave zero_lt_one hF_cd
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) isOpen_univ isOpen_univ
    (subset_univ Θ) Subset.rfl hH_cd.contDiffOn (fun θ _ ↦ hmem θ)
    (fun θ _ ↦ hmax θ) (fun θ _ W hW hWm ↦ huniq θ W hW hWm)
    (fun θ _ ↦ ⟨0, hssosc θ⟩)
  have hval_pt : ∀ θ : EuclideanSpace ℝ (Fin 1),
      secondStageVal F (powerBall 1 1 1) H θ () = ‖H θ ()‖ ^ 2 := fun θ ↦ by
    have hargmax : H θ () ∈ secondStageArgmax F (powerBall 1 1 1) H θ () :=
      mem_secondStageArgmax_iff.2 ⟨hmem θ, hmax θ⟩
    simpa [F] using (secondStageVal_eq_of_mem_argmax hargmax).symm
  have hnonconst :
      secondStageVal F (powerBall 1 1 1) H (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) () ≠
        secondStageVal F (powerBall 1 1 1) H 0 () := by
    rw [hval_pt, hval_pt, norm_sq_eucl_complex_fin1_prod, norm_sq_eucl_complex_fin1_prod]
    simp only [H, PiLp.zero_apply, Real.sin_zero, mul_zero, Complex.ofReal_zero, norm_zero,
      zero_pow two_ne_zero]
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    have hpos : 0 < ‖(((1 / 4 : ℝ) * Real.sin 1 : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) hsin1.le)]
      exact sq_pos_of_pos (mul_pos (by norm_num) hsin1)
    exact hpos.ne'
  refine ⟨fun θ ↦ ⟨hnorm_lt θ, mem_secondStageArgmax_iff.2 ⟨hmem θ, hmax θ⟩,
    fun W hW ↦ huniq θ W (mem_secondStageArgmax_iff.1 hW).1 (mem_secondStageArgmax_iff.1 hW).2,
    hssosc θ⟩, hnonconst, hcase1.1, hcase1.2⟩

end NonVacuity

end Papers.arxiv_2304_11464
