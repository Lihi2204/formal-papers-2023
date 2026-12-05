module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemdar Hasanov, Onur Baysal, Alexandre
   Kawano, "Reconstruction of shear force in Atomic Force Microscopy from measured displacement
   of the cone-shaped cantilever tip", arXiv:2306.03037 (v1), https://arxiv.org/abs/2306.03037.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03037.FrechetGradient

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Semi-Discrete Galerkin Forward Solver (`\label{semidisc}`, Section 6.1)

Formalizes the semi-discrete variational formulation (`\label{semidisc}`, Section 6.1) on the
clamped-free cubic Hermite mode subspace `V_h = span {ψ₀} ≤ 𝒱²(0, ℓ)` with
`ψ₀(x) = x² - x³ / (3 ℓ)` and constructs a concrete linear `ForwardBeamSolver` for every
`CantileverBeam` via the `2 × 2` state-space matrix exponential.

## Main declarations

* `Papers.arxiv_2306_03037.galerkinShape` & `Papers.arxiv_2306_03037.galerkinModeSubmodule`:
  cubic Hermite cantilever shape function `ψ₀(x) = x² - x³ / (3 ℓ) ∈ 𝒱²(0, ℓ)` and its linear
  span (`\label{semidisc}`, Section 6.1).
* `Papers.arxiv_2306_03037.galerkinMass`, `Papers.arxiv_2306_03037.galerkinDamping`,
  `Papers.arxiv_2306_03037.galerkinStiffness`, & `Papers.arxiv_2306_03037.galerkinCoupling`:
  modal mass `M₀ > 0`, modal damping `C₀ > 0`, modal stiffness `K₀ > 0`, and tip load coupling.
* `Papers.arxiv_2306_03037.galerkinWeakSolution` &
  `Papers.arxiv_2306_03037.galerkinForwardSolver`: concrete linear forward solver
  `ForwardBeamSolver beam (galerkinModeSubmodule beam)` for every `CantileverBeam`.

## Source correspondence

* `AH-OB-AK-AFM2023.tex` (`arXiv:2306.03037v1`):
  * Section 6.1: `galerkinShape`, `galerkinModeSubmodule`,
    `galerkinWeakSolution`, `galerkinForwardSolver`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_03037

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Real Topology

/-! ### 1. Smooth Polynomial and `C²` Embedders into `H¹` and `𝒱²(0, ℓ)` -/

section SmoothSobolev

/-- Continuous functions belong to `L²(a, b)`. -/
lemma continuous_memLp_Ioo {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    (((hf.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)

/-- Embed a `C¹` function `f : ℝ → ℝ` into `H¹(a, b)`. -/
def h1OfContDiff {a b : ℝ} (_hab : a < b) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  let uLp : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    (continuous_memLp_Ioo f hf.continuous).toLp f
  let gLp : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    (continuous_memLp_Ioo (deriv f) (hf.continuous_deriv le_rfl)).toLp (deriv f)
  have hw0 : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (fderiv ℝ f) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hf.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
        isOpen_Ioo.measurableSet)
      fun x _ ↦ (hf.differentiable one_ne_zero).differentiableAt
  have hw1 : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (uLp : ℝ → ℝ) (fun x ↦ (innerSL ℝ) ((gLp : ℝ → ℝ) x)) := by
    refine (hw0.congr_ae (continuous_memLp_Ioo f hf.continuous).coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [(continuous_memLp_Ioo (deriv f)
      (hf.continuous_deriv le_rfl)).coeFn_toLp] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hfd : fderiv ℝ f x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f x) :=
      ((hf.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasFDerivAt).fderiv
    have hv : v = v • (1 : ℝ) := by simp
    rw [hv, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfd, hx]
    simp [innerSL_apply_apply]
  TauCeti.W1p.mk uLp gLp hw1

private lemma h1OfContDiff_value_ae {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (TauCeti.W1p.value (h1OfContDiff hab f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f := by
  dsimp only [h1OfContDiff]
  rw [TauCeti.W1p.value_mk]
  exact (continuous_memLp_Ioo f hf.continuous).coeFn_toLp

private lemma h1OfContDiff_gradient_ae {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (TauCeti.W1p.gradient (h1OfContDiff hab f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      deriv f := by
  dsimp only [h1OfContDiff]
  rw [TauCeti.W1p.gradient_mk]
  exact (continuous_memLp_Ioo (deriv f) (hf.continuous_deriv le_rfl)).coeFn_toLp

/-- Pointwise continuous representative of `h1OfContDiff hab f hf` on `[a, b]`. -/
lemma h1OfContDiff_rep {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (t : Icc a b) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) hab (h1OfContDiff hab f hf) t = f t.1 := by
  have heq : TauCeti.W1p.intervalRepresentativeL (p := 2) hab (h1OfContDiff hab f hf) =
      ⟨fun s : Icc a b ↦ f s.1, hf.continuous.comp continuous_subtype_val⟩ := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab _ _).2
    filter_upwards [h1OfContDiff_value_ae hab f hf, ae_restrict_mem measurableSet_Ioo]
      with x hx hmem
    simpa only [ContinuousMap.coe_mk,
      projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)] using hx
  exact congrArg (fun w : C(Icc a b, ℝ) ↦ w t) heq

private lemma h1Time_eq_of_rep_eq {T : ℝ} (hT : 0 < T) {u v : H1Time T}
    (hrep : ∀ t : Icc 0 T,
      TauCeti.W1p.intervalRepresentativeL (p := 2) hT u t =
        TauCeti.W1p.intervalRepresentativeL (p := 2) hT v t) :
    u = v := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) hT u,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) hT v] with x hu hv
  rw [hu, hv, hrep _]

/-- Embed a `C¹` function `f : ℝ → ℝ` with `f 0 = 0` into `H¹_{{0}}(0, T)`. -/
def h1ZeroTimeOfContDiff {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) : H1ZeroTime T hT :=
  ⟨h1OfContDiff hT f hf, by
    change intervalEvalL hT ⟨0, left_mem_Icc.2 hT.le⟩ (h1OfContDiff hT f hf) ∈ (⊥ : Submodule ℝ ℝ)
    rw [Submodule.mem_bot, intervalEvalL_apply, h1OfContDiff_rep]
    exact hf0⟩

/-- Existence of an `H²(0, ℓ)` element representing a `C²` function and its first two weak
derivatives. -/
lemma h2_exists_of_contDiff {ℓ : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ w : H2Space ℓ,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 ℓ)] f ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 ℓ)] deriv f ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[
        volume.restrict (Ioo 0 ℓ)] iteratedDeriv 2 f := by
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have hiter : iteratedDeriv 2 f = deriv (deriv f) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine TauCeti.Wkp.exists_two_of_contDiffOn (a := 0) (b := ℓ) (p := 2)
    hf.contDiffOn
    (continuous_memLp_Ioo f hf.continuous)
    (continuous_memLp_Ioo (deriv f) hdf1.continuous) ?_
  rw [hiter]
  exact continuous_memLp_Ioo (deriv (deriv f)) (hdf1.continuous_deriv le_rfl)

/-- Embed a `C²` function `f : ℝ → ℝ` into `H²(0, ℓ)`. -/
def h2OfContDiff {ℓ : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) : H2Space ℓ :=
  Classical.choose (h2_exists_of_contDiff f hf)

private lemma h2OfContDiff_value_ae {ℓ : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    TauCeti.Wkp.value 2 (h2OfContDiff (ℓ := ℓ) f hf) =ᵐ[volume.restrict (Ioo 0 ℓ)] f :=
  (Classical.choose_spec (h2_exists_of_contDiff (ℓ := ℓ) f hf)).1

private lemma h2OfContDiff_grad_ae {ℓ : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (h2OfContDiff (ℓ := ℓ) f hf)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 ℓ)] deriv f :=
  (Classical.choose_spec (h2_exists_of_contDiff (ℓ := ℓ) f hf)).2.1

private lemma h2OfContDiff_iter2_ae {ℓ : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    (fun x ↦ TauCeti.Wkp.iteratedGradient 1 (h2OfContDiff (ℓ := ℓ) f hf) x 1) =ᵐ[
      volume.restrict (Ioo 0 ℓ)] iteratedDeriv 2 f :=
  (Classical.choose_spec (h2_exists_of_contDiff (ℓ := ℓ) f hf)).2.2

private lemma h2OfContDiff_rep {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Icc 0 ℓ) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ
      (TauCeti.Wkp.firstOrderL 1 (h2OfContDiff (ℓ := ℓ) f hf)) x = f x.1 := by
  have heq : TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ
      (TauCeti.Wkp.firstOrderL 1 (h2OfContDiff (ℓ := ℓ) f hf)) =
      ⟨fun s : Icc 0 ℓ ↦ f s.1, hf.continuous.comp continuous_subtype_val⟩ := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hℓ _ _).2
    have hval : (TauCeti.W1p.value (TauCeti.Wkp.firstOrderL 1
        (h2OfContDiff (ℓ := ℓ) f hf)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] f := by
      rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one,
        TauCeti.Wkp.value_lowerOrder_one]
      exact h2OfContDiff_value_ae f hf
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simpa only [ContinuousMap.coe_mk,
      projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hmem)] using ht
  exact congrArg (fun w : C(Icc 0 ℓ, ℝ) ↦ w x) heq

private lemma h2OfContDiff_derivW1pL_rep {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Icc 0 ℓ) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ
      (TauCeti.Wkp.derivW1pL 0 ℓ 2 (h2OfContDiff (ℓ := ℓ) f hf)) x = deriv f x.1 := by
  have hdf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have heq : TauCeti.W1p.intervalRepresentativeL (p := 2) hℓ
      (TauCeti.Wkp.derivW1pL 0 ℓ 2 (h2OfContDiff (ℓ := ℓ) f hf)) =
      ⟨fun s : Icc 0 ℓ ↦ deriv f s.1, hdf1.continuous.comp continuous_subtype_val⟩ := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hℓ _ _).2
    have hval : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 ℓ 2
        (h2OfContDiff (ℓ := ℓ) f hf)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] deriv f := by
      rw [TauCeti.Wkp.value_derivW1pL]
      exact h2OfContDiff_grad_ae f hf
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simpa only [ContinuousMap.coe_mk,
      projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hmem)] using ht
  exact congrArg (fun w : C(Icc 0 ℓ, ℝ) ↦ w x) heq

/-- Embed a clamped `C²` function `f : ℝ → ℝ` with `f 0 = f' 0 = 0` into `𝒱²(0, ℓ)`. -/
def v2BeamOfContDiff {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) : V2Beam ℓ hℓ :=
  ⟨h2OfContDiff (ℓ := ℓ) f hf, by
    refine ⟨?_, ?_⟩
    · change intervalEvalL hℓ ⟨0, left_mem_Icc.2 hℓ.le⟩
        (TauCeti.Wkp.firstOrderL 1 (h2OfContDiff (ℓ := ℓ) f hf)) ∈ (⊥ : Submodule ℝ ℝ)
      rw [Submodule.mem_bot, intervalEvalL_apply, h2OfContDiff_rep]
      exact hf0
    · change intervalEvalL hℓ ⟨0, left_mem_Icc.2 hℓ.le⟩
        (TauCeti.Wkp.derivW1pL 0 ℓ 2 (h2OfContDiff (ℓ := ℓ) f hf)) ∈ (⊥ : Submodule ℝ ℝ)
      rw [Submodule.mem_bot, intervalEvalL_apply, h2OfContDiff_derivW1pL_rep]
      exact hdf0⟩

private lemma v2BeamOfContDiff_eval {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) (x : Icc 0 ℓ) :
    (v2BeamOfContDiff hℓ f hf hf0 hdf0).eval x = f x.1 :=
  h2OfContDiff_rep hℓ f hf x

private lemma v2BeamOfContDiff_slope {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) (x : Icc 0 ℓ) :
    (v2BeamOfContDiff hℓ f hf hf0 hdf0).slope x = deriv f x.1 := by
  rw [V2Beam.slope_def]
  dsimp only [v2BeamOfContDiff]
  rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
  exact h2OfContDiff_derivW1pL_rep hℓ f hf x

private lemma v2BeamOfContDiff_curvature_ae {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) :
    ((v2BeamOfContDiff hℓ f hf hf0 hdf0).curvature : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      deriv (deriv f) := by
  have hiter : iteratedDeriv 2 f = deriv (deriv f) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [V2Beam.curvature_def]
  dsimp only [v2BeamOfContDiff]
  filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (a := 0) (b := ℓ) (p := 2)
      (h2OfContDiff (ℓ := ℓ) f hf),
    h2OfContDiff_iter2_ae f hf] with x hx1 hx2
  rw [hx1, hx2, hiter]

end SmoothSobolev

/-! ### 2. Cubic Hermite Cantilever Mode (`\label{semidisc}`, Section 6.1) -/

section GalerkinShape

/-- Cubic Hermite cantilever mode shape function `ψ₀(x) = x² - x³ / (3 ℓ)` (`\label{semidisc}`,
Section 6.1), satisfying `ψ₀(0) = ψ₀'(0) = 0`, `ψ₀''(ℓ) = 0`, `ψ₀'(ℓ) = ℓ`, and
`ψ₀(ℓ) = (2 / 3) ℓ²`. -/
def galerkinShapeFn (ℓ x : ℝ) : ℝ :=
  x ^ 2 - (1 / (3 * ℓ)) * x ^ 3

theorem galerkinShapeFn_def (ℓ x : ℝ) :
    galerkinShapeFn ℓ x = x ^ 2 - (1 / (3 * ℓ)) * x ^ 3 := rfl

/-- Smoothness (`C²`) of the cubic Hermite cantilever shape function `galerkinShapeFn`. -/
lemma galerkinShapeFn_contDiff (ℓ : ℝ) : ContDiff ℝ 2 (galerkinShapeFn ℓ) := by
  unfold galerkinShapeFn
  fun_prop

/-- First derivative `ψ₀'(x) = 2 x - x² / ℓ` of the cubic Hermite shape function. -/
lemma galerkinShapeFn_deriv (ℓ x : ℝ) :
    deriv (galerkinShapeFn ℓ) x = 2 * x - (1 / ℓ) * x ^ 2 := by
  have hd : HasDerivAt (galerkinShapeFn ℓ) (2 * x - (1 / ℓ) * x ^ 2) x := by
    unfold galerkinShapeFn
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / (3 * ℓ)) * s ^ 3)
        ((1 / (3 * ℓ)) * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul (1 / (3 * ℓ))
    exact (h1.sub h2).congr_deriv (by ring)
  exact hd.deriv

private lemma galerkinShapeFn_deriv2 (ℓ x : ℝ) :
    deriv (deriv (galerkinShapeFn ℓ)) x = 2 - (2 / ℓ) * x := by
  have heq : deriv (galerkinShapeFn ℓ) = fun s ↦ 2 * s - (1 / ℓ) * s ^ 2 :=
    funext (galerkinShapeFn_deriv ℓ)
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * s - (1 / ℓ) * s ^ 2) (2 - (2 / ℓ) * x) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / ℓ) * s ^ 2) ((1 / ℓ) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1 / ℓ)
    exact (h1.sub h2).congr_deriv (by ring)
  exact hd.deriv

/-- Canonical cubic Hermite cantilever shape element `ψ₀ ∈ 𝒱²(0, ℓ)`. -/
def galerkinShape (ℓ : ℝ) (hℓ : 0 < ℓ) : V2Beam ℓ hℓ :=
  v2BeamOfContDiff hℓ (galerkinShapeFn ℓ) (galerkinShapeFn_contDiff ℓ)
    (by simp [galerkinShapeFn])
    (by simp [galerkinShapeFn_deriv])

theorem galerkinShape_eval {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Icc 0 ℓ) :
    (galerkinShape ℓ hℓ).eval x = galerkinShapeFn ℓ x.1 :=
  v2BeamOfContDiff_eval hℓ (galerkinShapeFn ℓ) (galerkinShapeFn_contDiff ℓ)
    (by simp [galerkinShapeFn]) (by simp [galerkinShapeFn_deriv]) x

theorem galerkinShape_tipDisp {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (galerkinShape ℓ hℓ).tipDisp = (2 / 3) * ℓ ^ 2 := by
  rw [V2Beam.tipDisp_def, galerkinShape_eval]
  dsimp only [galerkinShapeFn]
  have hne : ℓ ≠ 0 := ne_of_gt hℓ
  field_simp
  ring

theorem galerkinShape_tipSlope {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (galerkinShape ℓ hℓ).tipSlope = ℓ := by
  rw [V2Beam.tipSlope_def]
  dsimp only [galerkinShape]
  rw [v2BeamOfContDiff_slope, galerkinShapeFn_deriv]
  have hne : ℓ ≠ 0 := ne_of_gt hℓ
  field_simp
  ring

theorem galerkinShape_curvature_ae {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ((galerkinShape ℓ hℓ).curvature : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)]
      fun x ↦ 2 - (2 / ℓ) * x := by
  dsimp only [galerkinShape]
  filter_upwards [v2BeamOfContDiff_curvature_ae hℓ (galerkinShapeFn ℓ)
    (galerkinShapeFn_contDiff ℓ) (by simp [galerkinShapeFn])
    (by simp [galerkinShapeFn_deriv])] with x hx
  rw [hx, galerkinShapeFn_deriv2]

/-- One-dimensional semi-discrete Galerkin subspace `V_h = span {ψ₀} ≤ 𝒱²(0, ℓ)`
(Section 6.1). -/
def galerkinModeSubmodule (beam : CantileverBeam) : Submodule ℝ (V2Beam beam.ℓ beam.hℓ) :=
  Submodule.span ℝ {galerkinShape beam.ℓ beam.hℓ}

/-- Modal mass `M₀ = ∫_0^ℓ ρ_A(x) ψ₀(x)² dx > 0` on `galerkinShape`. -/
def galerkinMass (beam : CantileverBeam) : ℝ :=
  ∫ x in (0 : ℝ)..beam.ℓ, beam.ρA x * galerkinShapeFn beam.ℓ x ^ 2

/-- Modal damping `C₀ = ∫_0^ℓ μ(x) ψ₀(x)² dx + ∫_0^ℓ κ(x) ψ₀''(x)² dx > 0`. -/
def galerkinDamping (beam : CantileverBeam) : ℝ :=
  (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * galerkinShapeFn beam.ℓ x ^ 2) +
    (∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2)

theorem galerkinDamping_def (beam : CantileverBeam) :
    galerkinDamping beam =
      (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * galerkinShapeFn beam.ℓ x ^ 2) +
        (∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2) := rfl

/-- Modal flexural stiffness `K₀ = ∫_0^ℓ r(x) ψ₀''(x)² dx > 0`. -/
def galerkinStiffness (beam : CantileverBeam) : ℝ :=
  ∫ x in (0 : ℝ)..beam.ℓ, beam.r x * (2 - (2 / beam.ℓ) * x) ^ 2

/-- Modal tip force coupling `F₀ = C_θ ψ₀'(ℓ) + ψ₀(ℓ) = C_θ ℓ + (2 / 3) ℓ² > 0`. -/
def galerkinCoupling (beam : CantileverBeam) : ℝ :=
  beam.tipMomentCoeff * beam.ℓ + (2 / 3) * beam.ℓ ^ 2

private lemma isFiniteMeasure_Ioo {a b : ℝ} :
    IsFiniteMeasure (volume.restrict (Ioo a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact measure_Ioo_lt_top

theorem galerkinMass_pos (beam : CantileverBeam) : 0 < galerkinMass beam := by
  unfold galerkinMass
  have hℓ := beam.hℓ
  have hρ₀ := beam.hρ₀
  have hsub : Ioo (beam.ℓ / 2) beam.ℓ ⊆ Ioo 0 beam.ℓ :=
    Ioo_subset_Ioo_left (by linarith)
  have hint_full : IntegrableOn (fun x ↦ beam.ρA x * galerkinShapeFn beam.ℓ x ^ 2)
      (Ioo 0 beam.ℓ) volume := by
    have hcont : Continuous fun x ↦ galerkinShapeFn beam.ℓ x ^ 2 :=
      ((galerkinShapeFn_contDiff beam.ℓ).continuous.pow 2)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    have hρ_int : IntegrableOn beam.ρA (Ioo 0 beam.ℓ) volume := by
      have hm : MemLp beam.ρA ⊤ (volume.restrict (Ioo 0 beam.ℓ)) :=
        memLp_top_of_bound beam.hρA_meas beam.ρ₁ (by
          filter_upwards [beam.hρA_bounds] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ₀.le.trans hx.1)]
          exact hx.2)
      have := isFiniteMeasure_Ioo (a := 0) (b := beam.ℓ)
      exact (hm.mono_exponent le_top).integrable le_rfl
    have hbnd : ∀ᵐ x ∂volume.restrict (Ioo 0 beam.ℓ), ‖galerkinShapeFn beam.ℓ x ^ 2‖ ≤ C := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      exact hC x (Ioo_subset_Icc_self hx)
    exact (hρ_int.bdd_mul (f := fun x ↦ galerkinShapeFn beam.ℓ x ^ 2)
      (c := C) hcont.aestronglyMeasurable hbnd).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
  set c : ℝ := beam.ρ₀ * ((2 / 3) * (beam.ℓ / 2) ^ 2) ^ 2
  have hc_pos : 0 < c := by positivity
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Ioo (beam.ℓ / 2) beam.ℓ) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle_sub : ∫ x in Ioo (beam.ℓ / 2) beam.ℓ, c ≤
      ∫ x in Ioo (beam.ℓ / 2) beam.ℓ, beam.ρA x * galerkinShapeFn beam.ℓ x ^ 2 := by
    refine setIntegral_mono_ae_restrict hint_c (hint_full.mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub beam.hρA_bounds,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hshape_ge : (2 / 3) * (beam.ℓ / 2) ^ 2 ≤ galerkinShapeFn beam.ℓ x := by
      dsimp only [galerkinShapeFn]
      have h1 : (1 / (3 * beam.ℓ)) * x ^ 3 ≤ (1 / 3) * x ^ 2 := by
        have hmul : (1 / (3 * beam.ℓ)) * x ^ 3 = ((x / beam.ℓ) * (1 / 3)) * x ^ 2 := by
          have hne : beam.ℓ ≠ 0 := ne_of_gt hℓ
          field_simp
        rw [hmul]
        have hxl : x / beam.ℓ ≤ 1 := (div_le_one hℓ).2 hmem.2.le
        nlinarith [sq_nonneg x]
      have h2 : (beam.ℓ / 2) ^ 2 ≤ x ^ 2 := by nlinarith [hmem.1]
      linarith
    have hsq_ge : ((2 / 3) * (beam.ℓ / 2) ^ 2) ^ 2 ≤ galerkinShapeFn beam.ℓ x ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (2 / 3) * (beam.ℓ / 2) ^ 2 by positivity]
    dsimp only [c]
    nlinarith [hx.1]
  have hsub_le_full : ∫ x in Ioo (beam.ℓ / 2) beam.ℓ, beam.ρA x * galerkinShapeFn beam.ℓ x ^ 2 ≤
      ∫ x in Ioo 0 beam.ℓ, beam.ρA x * galerkinShapeFn beam.ℓ x ^ 2 := by
    refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall fun _ h ↦ hsub h)
    filter_upwards [beam.hρA_bounds] with x hx
    exact mul_nonneg (hρ₀.le.trans hx.1) (sq_nonneg _)
  have hc_int : ∫ x in Ioo (beam.ℓ / 2) beam.ℓ, c = c * (beam.ℓ / 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      show beam.ℓ - beam.ℓ / 2 = beam.ℓ / 2 by ring,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
  rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
  have hprod : 0 < c * (beam.ℓ / 2) := by positivity
  linarith

theorem galerkinStiffness_pos (beam : CantileverBeam) : 0 < galerkinStiffness beam := by
  unfold galerkinStiffness
  have hℓ := beam.hℓ
  have hr₀ := beam.hr₀
  have hsub : Ioo 0 (beam.ℓ / 2) ⊆ Ioo 0 beam.ℓ := Ioo_subset_Ioo_right (by linarith)
  have hint_full : IntegrableOn (fun x ↦ beam.r x * (2 - (2 / beam.ℓ) * x) ^ 2)
      (Ioo 0 beam.ℓ) volume := by
    have hcont : Continuous fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2 := by fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    have hr_int : IntegrableOn beam.r (Ioo 0 beam.ℓ) volume := by
      have hm : MemLp beam.r ⊤ (volume.restrict (Ioo 0 beam.ℓ)) :=
        memLp_top_of_bound beam.hr_meas beam.r₁ (by
          filter_upwards [beam.hr_bounds] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hr₀.le.trans hx.1)]
          exact hx.2)
      have := isFiniteMeasure_Ioo (a := 0) (b := beam.ℓ)
      exact (hm.mono_exponent le_top).integrable le_rfl
    have hbnd : ∀ᵐ x ∂volume.restrict (Ioo 0 beam.ℓ), ‖(2 - (2 / beam.ℓ) * x) ^ 2‖ ≤ C := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      exact hC x (Ioo_subset_Icc_self hx)
    exact (hr_int.bdd_mul (f := fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2)
      (c := C) hcont.aestronglyMeasurable hbnd).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hint_c : IntegrableOn (fun _ : ℝ ↦ beam.r₀) (Ioo 0 (beam.ℓ / 2)) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle_sub : ∫ x in Ioo 0 (beam.ℓ / 2), beam.r₀ ≤
      ∫ x in Ioo 0 (beam.ℓ / 2), beam.r x * (2 - (2 / beam.ℓ) * x) ^ 2 := by
    refine setIntegral_mono_ae_restrict hint_c (hint_full.mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub beam.hr_bounds,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hge1 : 1 ≤ 2 - (2 / beam.ℓ) * x := by
      have hmul : (2 / beam.ℓ) * x ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hℓ]
        linarith [hmem.2]
      linarith
    have hsq1 : 1 ≤ (2 - (2 / beam.ℓ) * x) ^ 2 := by nlinarith
    nlinarith [hx.1]
  have hsub_le_full : ∫ x in Ioo 0 (beam.ℓ / 2), beam.r x * (2 - (2 / beam.ℓ) * x) ^ 2 ≤
      ∫ x in Ioo 0 beam.ℓ, beam.r x * (2 - (2 / beam.ℓ) * x) ^ 2 := by
    refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall fun _ h ↦ hsub h)
    filter_upwards [beam.hr_bounds] with x hx
    exact mul_nonneg (hr₀.le.trans hx.1) (sq_nonneg _)
  have hc_int : ∫ x in Ioo 0 (beam.ℓ / 2), beam.r₀ = beam.r₀ * (beam.ℓ / 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
  rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
  have hprod : 0 < beam.r₀ * (beam.ℓ / 2) := by positivity
  linarith

theorem galerkinDamping_pos (beam : CantileverBeam) : 0 < galerkinDamping beam := by
  unfold galerkinDamping
  have hℓ := beam.hℓ
  have hμ₀ := beam.hμ₀
  have hκ₀ := beam.hκ₀
  have h1_nn : 0 ≤ ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * galerkinShapeFn beam.ℓ x ^ 2 := by
    rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [beam.hμ_bounds] with x hx
    exact mul_nonneg (hμ₀.trans hx.1) (sq_nonneg _)
  have hsub : Ioo 0 (beam.ℓ / 2) ⊆ Ioo 0 beam.ℓ := Ioo_subset_Ioo_right (by linarith)
  have hint_full : IntegrableOn (fun x ↦ beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2)
      (Ioo 0 beam.ℓ) volume := by
    have hcont : Continuous fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2 := by fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    have hκ_int : IntegrableOn beam.κ (Ioo 0 beam.ℓ) volume := by
      have hm : MemLp beam.κ ⊤ (volume.restrict (Ioo 0 beam.ℓ)) :=
        memLp_top_of_bound beam.hκ_meas beam.κ₁ (by
          filter_upwards [beam.hκ_bounds] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hκ₀.le.trans hx.1)]
          exact hx.2)
      have := isFiniteMeasure_Ioo (a := 0) (b := beam.ℓ)
      exact (hm.mono_exponent le_top).integrable le_rfl
    have hbnd : ∀ᵐ x ∂volume.restrict (Ioo 0 beam.ℓ), ‖(2 - (2 / beam.ℓ) * x) ^ 2‖ ≤ C := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      exact hC x (Ioo_subset_Icc_self hx)
    exact (hκ_int.bdd_mul (f := fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2)
      (c := C) hcont.aestronglyMeasurable hbnd).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hint_c : IntegrableOn (fun _ : ℝ ↦ beam.κ₀) (Ioo 0 (beam.ℓ / 2)) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hle_sub : ∫ x in Ioo 0 (beam.ℓ / 2), beam.κ₀ ≤
      ∫ x in Ioo 0 (beam.ℓ / 2), beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2 := by
    refine setIntegral_mono_ae_restrict hint_c (hint_full.mono_set hsub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub beam.hκ_bounds,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hge1 : 1 ≤ 2 - (2 / beam.ℓ) * x := by
      have hmul : (2 / beam.ℓ) * x ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hℓ]
        linarith [hmem.2]
      linarith
    have hsq1 : 1 ≤ (2 - (2 / beam.ℓ) * x) ^ 2 := by nlinarith
    nlinarith [hx.1]
  have hsub_le_full : ∫ x in Ioo 0 (beam.ℓ / 2), beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2 ≤
      ∫ x in Ioo 0 beam.ℓ, beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2 := by
    refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall fun _ h ↦ hsub h)
    filter_upwards [beam.hκ_bounds] with x hx
    exact mul_nonneg (hκ₀.le.trans hx.1) (sq_nonneg _)
  have hc_int : ∫ x in Ioo 0 (beam.ℓ / 2), beam.κ₀ = beam.κ₀ * (beam.ℓ / 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
  have h2_pos : 0 < ∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2 := by
    rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    have hprod : 0 < beam.κ₀ * (beam.ℓ / 2) := by positivity
    linarith
  linarith

end GalerkinShape

/-! ### 3. Exact Matrix-Exponential Galerkin Forward Solver (Section 6.1) -/

section GalerkinForwardSolver

/-- `2 × 2` linear operator carrier `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` for the semi-discrete
Galerkin state-space ODE. -/
abbrev Mat2 := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)

/-- Convert a `2 × 2` real matrix into a continuous linear operator in `Mat2`. -/
def toMat2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Mat2 :=
  (Matrix.toLin' M).toContinuousLinearMap

/-- Extract the `(i, j)` matrix entry `T (Pi.single j 1) i` of an operator `T : Mat2`. -/
def mat2Entry (T : Mat2) (i j : Fin 2) : ℝ :=
  T (Pi.single j 1) i

/-- Companion state matrix `[[0, 1], [-K₀ / M₀, -C₀ / M₀]]` for the scalar modal oscillator. -/
def stateMatrix (M₀ C₀ K₀ : ℝ) : Mat2 :=
  toMat2 !![0, 1; -K₀ / M₀, -C₀ / M₀]

/-- Unit lower-left forcing matrix `[[0, 0], [1, 0]]` in `Mat2`. -/
def forcingBasis : Mat2 :=
  toMat2 !![0, 0; 1, 0]

/-- Time-dependent forcing matrix `(f(s) / M₀) • forcingBasis` in `Mat2`. -/
def forcingMatrix (M₀ : ℝ) (f : ℝ → ℝ) (s : ℝ) : Mat2 :=
  (f s / M₀) • forcingBasis

/-- Matrix-exponential Duhamel state `exp(t A) ∫_0^t exp(-s A) B(s) ds` in `Mat2`. -/
def odeState (M₀ C₀ K₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : Mat2 :=
  NormedSpace.exp (t • stateMatrix M₀ C₀ K₀) *
    ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • stateMatrix M₀ C₀ K₀) * forcingMatrix M₀ f s

private lemma odeState_zero (M₀ C₀ K₀ : ℝ) (f : ℝ → ℝ) :
    odeState M₀ C₀ K₀ f 0 = 0 := by
  simp [odeState]

private lemma continuous_forcingMatrix (M₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (forcingMatrix M₀ f) :=
  (hf.div_const M₀).smul continuous_const

private lemma odeState_hasDerivAt (M₀ C₀ K₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (odeState M₀ C₀ K₀ f)
      (stateMatrix M₀ C₀ K₀ * odeState M₀ C₀ K₀ f t + forcingMatrix M₀ f t) t := by
  have : NormedAlgebra ℚ Mat2 := NormedAlgebra.restrictScalars ℚ ℝ Mat2
  set A : Mat2 := stateMatrix M₀ C₀ K₀
  let Y : ℝ → Mat2 := fun u ↦
    ∫ s in (0 : ℝ)..u, NormedSpace.exp ((-s) • A) * forcingMatrix M₀ f s
  have hint_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * forcingMatrix M₀ f s :=
    (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).mul
      (continuous_forcingMatrix M₀ hf)
  have hY : HasDerivAt Y (NormedSpace.exp ((-t) • A) * forcingMatrix M₀ f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hint_cont.intervalIntegrable 0 t)
      hint_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hint_cont.continuousAt
  have hE : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hprod := hE.mul hY
  have hcomm : Commute (t • A) ((-t) • A) := (Commute.refl A).smul_left t |>.smul_right (-t)
  have hexp_inv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  refine hprod.congr_deriv ?_
  dsimp only [odeState, Y, A]
  calc
    (A * NormedSpace.exp (t • A)) * Y t +
        NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * forcingMatrix M₀ f t) =
      A * (NormedSpace.exp (t • A) * Y t) +
        (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * forcingMatrix M₀ f t := by
      simp only [mul_assoc]
    _ = A * (NormedSpace.exp (t • A) * Y t) + forcingMatrix M₀ f t := by
      rw [hexp_inv, one_mul]

/-- Displacement entry `(0, 0)` of the Duhamel operator state `odeState`. -/
def odeAmp (M₀ C₀ K₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  mat2Entry (odeState M₀ C₀ K₀ f t) 0 0

/-- Velocity entry `(1, 0)` of the Duhamel operator state `odeState`. -/
def odeVel (M₀ C₀ K₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  mat2Entry (odeState M₀ C₀ K₀ f t) 1 0

/-- Second-order modal acceleration `-(K₀/M₀) q - (C₀/M₀) q' + f(t)/M₀`. -/
def odeAcc (M₀ C₀ K₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(K₀ / M₀) * odeAmp M₀ C₀ K₀ f t - (C₀ / M₀) * odeVel M₀ C₀ K₀ f t + f t / M₀

private lemma hasDerivAt_matrix_entry {F F' : ℝ → Mat2} {t : ℝ}
    (h : ∀ u, HasDerivAt F (F' u) u) (i j : Fin 2) :
    HasDerivAt (fun u ↦ mat2Entry (F u) i j) (mat2Entry (F' t) i j) t := by
  let L : Mat2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1))
  exact L.hasFDerivAt.comp_hasDerivAt t (h t)

private lemma odeAmp_hasDerivAt (M₀ C₀ K₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (odeAmp M₀ C₀ K₀ f) (odeVel M₀ C₀ K₀ f t) t := by
  have hd := hasDerivAt_matrix_entry (t := t) (odeState_hasDerivAt M₀ C₀ K₀ hf) 0 0
  refine hd.congr_deriv ?_
  simp [mat2Entry, stateMatrix, forcingMatrix, forcingBasis, toMat2, Matrix.toLin'_apply,
    dotProduct, Fin.sum_univ_two, odeVel]

private lemma odeVel_hasDerivAt (M₀ C₀ K₀ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (odeVel M₀ C₀ K₀ f) (odeAcc M₀ C₀ K₀ f t) t := by
  have hd := hasDerivAt_matrix_entry (t := t) (odeState_hasDerivAt M₀ C₀ K₀ hf) 1 0
  refine hd.congr_deriv ?_
  simp [mat2Entry, stateMatrix, forcingMatrix, forcingBasis, toMat2, Matrix.toLin'_apply,
    dotProduct, Fin.sum_univ_two, odeAcc, odeAmp, odeVel]
  ring

private lemma ode_eq {M₀ : ℝ} (hM : M₀ ≠ 0) (C₀ K₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    M₀ * odeAcc M₀ C₀ K₀ f t + C₀ * odeVel M₀ C₀ K₀ f t + K₀ * odeAmp M₀ C₀ K₀ f t = f t := by
  dsimp only [odeAcc]
  field_simp
  ring

private lemma odeAmp_add (M₀ C₀ K₀ : ℝ) {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (t : ℝ) :
    odeAmp M₀ C₀ K₀ (fun s ↦ f₁ s + f₂ s) t =
      odeAmp M₀ C₀ K₀ f₁ t + odeAmp M₀ C₀ K₀ f₂ t := by
  have : NormedAlgebra ℚ Mat2 := NormedAlgebra.restrictScalars ℚ ℝ Mat2
  set A : Mat2 := stateMatrix M₀ C₀ K₀
  have h1 : IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • A) * forcingMatrix M₀ f₁ s)
      volume 0 t :=
    ((NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).mul
      (continuous_forcingMatrix M₀ hf₁)).intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • A) * forcingMatrix M₀ f₂ s)
      volume 0 t :=
    ((NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).mul
      (continuous_forcingMatrix M₀ hf₂)).intervalIntegrable 0 t
  have hsplit : (fun s ↦ NormedSpace.exp ((-s) • A) * forcingMatrix M₀ (fun u ↦ f₁ u + f₂ u) s) =
      fun s ↦ NormedSpace.exp ((-s) • A) * forcingMatrix M₀ f₁ s +
        NormedSpace.exp ((-s) • A) * forcingMatrix M₀ f₂ s := by
    ext s
    dsimp only [forcingMatrix]
    rw [add_div, add_smul, mul_add]
  dsimp only [odeAmp, odeState]
  rw [hsplit, intervalIntegral.integral_add h1 h2, mul_add]
  rfl

private lemma odeAmp_smul (M₀ C₀ K₀ : ℝ) (c : ℝ) {f : ℝ → ℝ} (_hf : Continuous f) (t : ℝ) :
    odeAmp M₀ C₀ K₀ (fun s ↦ c * f s) t = c * odeAmp M₀ C₀ K₀ f t := by
  set A : Mat2 := stateMatrix M₀ C₀ K₀
  have hsplit : (fun s ↦ NormedSpace.exp ((-s) • A) * forcingMatrix M₀ (fun u ↦ c * f u) s) =
      fun s ↦ c • (NormedSpace.exp ((-s) • A) * forcingMatrix M₀ f s) := by
    ext s
    dsimp only [forcingMatrix]
    rw [mul_div_assoc, mul_smul, mul_smul_comm]
  dsimp only [odeAmp, odeState]
  rw [hsplit, intervalIntegral.integral_smul, mul_smul_comm]
  rfl

/-- Modal amplitude `q_g(t)` for the semi-discrete Galerkin problem driven by
`g ∈ H¹_{{0}}(0, T)`. -/
def galerkinAmp (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) (t : ℝ) : ℝ :=
  odeAmp (galerkinMass beam) (galerkinDamping beam) (galerkinStiffness beam)
    (fun s ↦ galerkinCoupling beam * g.eval (projIcc 0 beam.T beam.hT.le s)) t

/-- Modal velocity `q_g'(t)` for the semi-discrete Galerkin problem. -/
def galerkinVel (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) (t : ℝ) : ℝ :=
  odeVel (galerkinMass beam) (galerkinDamping beam) (galerkinStiffness beam)
    (fun s ↦ galerkinCoupling beam * g.eval (projIcc 0 beam.T beam.hT.le s)) t

/-- Modal acceleration `q_g''(t)` for the semi-discrete Galerkin problem. -/
def galerkinAcc (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) (t : ℝ) : ℝ :=
  odeAcc (galerkinMass beam) (galerkinDamping beam) (galerkinStiffness beam)
    (fun s ↦ galerkinCoupling beam * g.eval (projIcc 0 beam.T beam.hT.le s)) t

/-- Initial zero modal amplitude `q_g(0) = 0`. -/
lemma galerkinAmp_zero (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) :
    galerkinAmp beam g 0 = 0 := by
  dsimp only [galerkinAmp, odeAmp]
  rw [odeState_zero]
  rfl

private lemma galerkinVel_zero (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) :
    galerkinVel beam g 0 = 0 := by
  dsimp only [galerkinVel, odeVel]
  rw [odeState_zero]
  rfl

private lemma galerkinForce_continuous (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) :
    Continuous fun s : ℝ ↦ galerkinCoupling beam * g.eval (projIcc 0 beam.T beam.hT.le s) :=
  continuous_const.mul
    ((TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT (g : H1Time beam.T)).continuous.comp
      continuous_projIcc)

private lemma galerkinAmp_hasDerivAt (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT)
    (t : ℝ) : HasDerivAt (galerkinAmp beam g) (galerkinVel beam g t) t :=
  odeAmp_hasDerivAt _ _ _ (galerkinForce_continuous beam g) t

private lemma galerkinVel_hasDerivAt (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT)
    (t : ℝ) : HasDerivAt (galerkinVel beam g) (galerkinAcc beam g t) t :=
  odeVel_hasDerivAt _ _ _ (galerkinForce_continuous beam g) t

/-- Continuous differentiability (`C¹`) of the Galerkin modal amplitude `galerkinAmp`. -/
lemma galerkinAmp_contDiff (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) :
    ContDiff ℝ 1 (galerkinAmp beam g) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (galerkinAmp_hasDerivAt beam g t).differentiableAt, ?_⟩
  have hderiv_eq : deriv (galerkinAmp beam g) = galerkinVel beam g :=
    funext fun t ↦ (galerkinAmp_hasDerivAt beam g t).deriv
  rw [hderiv_eq]
  exact continuous_iff_continuousAt.2 fun t ↦ (galerkinVel_hasDerivAt beam g t).continuousAt

private lemma galerkinShape_value_ae {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (TauCeti.Wkp.value 2 (galerkinShape ℓ hℓ : H2Space ℓ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 ℓ)] galerkinShapeFn ℓ := by
  have hv1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) hℓ
    (TauCeti.Wkp.firstOrderL 1 (galerkinShape ℓ hℓ : H2Space ℓ))
  filter_upwards [hv1, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  conv_lhs at hx =>
    rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one,
      TauCeti.Wkp.value_lowerOrder_one]
  rw [hx]
  change (galerkinShape ℓ hℓ).eval (projIcc 0 ℓ hℓ.le x) = galerkinShapeFn ℓ x
  rw [galerkinShape_eval, projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hmem)]

private lemma galerkinShape_smul_eval {ℓ : ℝ} (hℓ : 0 < ℓ) (a x : ℝ) :
    (a • galerkinShape ℓ hℓ).eval (projIcc 0 ℓ hℓ.le x) =
      a * galerkinShapeFn ℓ (projIcc 0 ℓ hℓ.le x).1 := by
  have hev1 : (a • galerkinShape ℓ hℓ).eval (projIcc 0 ℓ hℓ.le x) =
      a * (galerkinShape ℓ hℓ).eval (projIcc 0 ℓ hℓ.le x) := by
    rw [V2Beam.eval_smul]
  rw [hev1, galerkinShape_eval]

private lemma galerkinShape_smul_curvature_ae {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) :
    ((a • galerkinShape ℓ hℓ).curvature : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 ℓ)] fun x ↦ a * (2 - (2 / ℓ) * x) := by
  have hc1 : (a • galerkinShape ℓ hℓ).curvature =
      a • (galerkinShape ℓ hℓ).curvature := by
    rw [V2Beam.curvature_def, V2Beam.curvature_def, Submodule.coe_smul, map_smul,
      ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  rw [hc1]
  filter_upwards [Lp.coeFn_smul a (galerkinShape ℓ hℓ).curvature,
    galerkinShape_curvature_ae hℓ] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

/-- Semi-discrete Galerkin weak solution `u_h(x, t; g) = q_g(t) ψ₀(x) ∈ V_h` (`\label{semidisc}`,
Section 6.1) for any `CantileverBeam` and any causal shear force `g ∈ H¹_{{0}}(0, T)`. -/
def galerkinWeakSolution (beam : CantileverBeam) (g : H1ZeroTime beam.T beam.hT) :
    WeakBeamSolution beam (galerkinModeSubmodule beam) g where
  disp t := galerkinAmp beam g t.1 • galerkinShape beam.ℓ beam.hℓ
  vel t := galerkinVel beam g t.1 •
    TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)
  velBeam t := galerkinVel beam g t.1 • galerkinShape beam.ℓ beam.hℓ
  acc t := galerkinAcc beam g t.1 •
    TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)
  tipDisp := (galerkinShape beam.ℓ beam.hℓ).tipDisp •
    h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam g) (galerkinAmp_contDiff beam g)
      (galerkinAmp_zero beam g)
  tipSlope := (galerkinShape beam.ℓ beam.hℓ).tipSlope •
    h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam g) (galerkinAmp_contDiff beam g)
      (galerkinAmp_zero beam g)
  disp_mem _ := Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  velBeam_mem _ := Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  disp_init := by
    change galerkinAmp beam g 0 • galerkinShape beam.ℓ beam.hℓ = 0
    rw [galerkinAmp_zero, zero_smul]
  vel_init := by
    change galerkinVel beam g 0 •
      TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ) = 0
    rw [galerkinVel_zero, zero_smul]
  velBeam_ae t := by
    filter_upwards [galerkinShape_value_ae beam.hℓ, Lp.coeFn_smul (galerkinVel beam g t.1)
      (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
    rw [hx2, Pi.smul_apply, smul_eq_mul, hx1, galerkinShape_smul_eval,
      projIcc_of_mem beam.hℓ.le (Ioo_subset_Icc_self hmem)]
  tipDisp_eq t := by
    change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
      (((galerkinShape beam.ℓ beam.hℓ).tipDisp •
        h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam g) (galerkinAmp_contDiff beam g)
          (galerkinAmp_zero beam g) : H1ZeroTime beam.T beam.hT) :
        H1Time beam.T) t = _
    rw [Submodule.coe_smul]
    dsimp only [h1ZeroTimeOfContDiff]
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      h1OfContDiff_rep, V2Beam.tipDisp_smul]
    ring
  tipSlope_eq t := by
    change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
      (((galerkinShape beam.ℓ beam.hℓ).tipSlope •
        h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam g) (galerkinAmp_contDiff beam g)
          (galerkinAmp_zero beam g) : H1ZeroTime beam.T beam.hT) :
        H1Time beam.T) t = _
    rw [Submodule.coe_smul]
    dsimp only [h1ZeroTimeOfContDiff]
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      h1OfContDiff_rep, V2Beam.tipSlope_smul]
    ring
  tipDisp_deriv_ae := by
    have hd_eq : deriv (galerkinAmp beam g) = galerkinVel beam g :=
      funext fun τ ↦ (galerkinAmp_hasDerivAt beam g τ).deriv
    have hgrad := h1OfContDiff_gradient_ae beam.hT (galerkinAmp beam g)
      (galerkinAmp_contDiff beam g)
    have hsmul : TauCeti.W1p.gradient ((galerkinShape beam.ℓ beam.hℓ).tipDisp •
        h1OfContDiff beam.hT (galerkinAmp beam g) (galerkinAmp_contDiff beam g)) =
        (galerkinShape beam.ℓ beam.hℓ).tipDisp •
          TauCeti.W1p.gradient (h1OfContDiff beam.hT (galerkinAmp beam g)
            (galerkinAmp_contDiff beam g)) := by
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    have hlp := Lp.coeFn_smul (galerkinShape beam.ℓ beam.hℓ).tipDisp
      (TauCeti.W1p.gradient (h1OfContDiff beam.hT (galerkinAmp beam g)
        (galerkinAmp_contDiff beam g)))
    filter_upwards [hgrad, hlp, ae_restrict_mem measurableSet_Ioo] with τ h1 h2 hmem
    rw [H1ZeroTime.deriv_def, Submodule.coe_smul]
    dsimp only [h1ZeroTimeOfContDiff]
    rw [hsmul, h2, Pi.smul_apply, smul_eq_mul, h1, hd_eq, V2Beam.tipDisp_smul,
      projIcc_of_mem beam.hT.le (Ioo_subset_Icc_self hmem)]
    ring
  tipSlope_deriv_ae := by
    have hd_eq : deriv (galerkinAmp beam g) = galerkinVel beam g :=
      funext fun τ ↦ (galerkinAmp_hasDerivAt beam g τ).deriv
    have hgrad := h1OfContDiff_gradient_ae beam.hT (galerkinAmp beam g)
      (galerkinAmp_contDiff beam g)
    have hsmul : TauCeti.W1p.gradient ((galerkinShape beam.ℓ beam.hℓ).tipSlope •
        h1OfContDiff beam.hT (galerkinAmp beam g) (galerkinAmp_contDiff beam g)) =
        (galerkinShape beam.ℓ beam.hℓ).tipSlope •
          TauCeti.W1p.gradient (h1OfContDiff beam.hT (galerkinAmp beam g)
            (galerkinAmp_contDiff beam g)) := by
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    have hlp := Lp.coeFn_smul (galerkinShape beam.ℓ beam.hℓ).tipSlope
      (TauCeti.W1p.gradient (h1OfContDiff beam.hT (galerkinAmp beam g)
        (galerkinAmp_contDiff beam g)))
    filter_upwards [hgrad, hlp, ae_restrict_mem measurableSet_Ioo] with τ h1 h2 hmem
    rw [H1ZeroTime.deriv_def, Submodule.coe_smul]
    dsimp only [h1ZeroTimeOfContDiff]
    rw [hsmul, h2, Pi.smul_apply, smul_eq_mul, h1, hd_eq, V2Beam.tipSlope_smul,
      projIcc_of_mem beam.hT.le (Ioo_subset_Icc_self hmem)]
    ring
  weak_pde t v hv := by
    rw [galerkinModeSubmodule, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    have h1 : ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (galerkinAcc beam g t.1 •
          TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x *
          (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) =
        c * galerkinAcc beam g t.1 * galerkinMass beam := by
      dsimp only [galerkinMass]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinAcc beam g t.1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_smul_eval,
        projIcc_of_mem beam.hℓ.le (Ioo_subset_Icc_self hmem)]
      ring
    have h2 : ∫ x in (0 : ℝ)..beam.ℓ,
        beam.μ x * (galerkinVel beam g t.1 •
          TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x *
          (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) =
        c * galerkinVel beam g t.1 *
          (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * galerkinShapeFn beam.ℓ x ^ 2) := by
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinVel beam g t.1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_smul_eval,
        projIcc_of_mem beam.hℓ.le (Ioo_subset_Icc_self hmem)]
      ring
    have h3 : ∫ x in (0 : ℝ)..beam.ℓ,
        (beam.r x * (galerkinAmp beam g t.1 • galerkinShape beam.ℓ beam.hℓ).curvature x +
          beam.κ x * (galerkinVel beam g t.1 • galerkinShape beam.ℓ beam.hℓ).curvature x) *
          (c • galerkinShape beam.ℓ beam.hℓ).curvature x =
        c * galerkinAmp beam g t.1 * galerkinStiffness beam +
          c * galerkinVel beam g t.1 *
            (∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2) := by
      dsimp only [galerkinStiffness]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        intervalIntegral.integral_of_le beam.hℓ.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_const_mul]
      have hfin : volume.restrict (Ioo 0 beam.ℓ) Set.univ < ⊤ := by
        rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top
      have : IsFiniteMeasure (volume.restrict (Ioo 0 beam.ℓ)) := ⟨hfin⟩
      have hsum : (∫ x in Ioo 0 beam.ℓ,
          c * galerkinAmp beam g t.1 * (beam.r x * (2 - (2 / beam.ℓ) * x) ^ 2)) +
          (∫ x in Ioo 0 beam.ℓ,
            c * galerkinVel beam g t.1 * (beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2)) =
          ∫ x in Ioo 0 beam.ℓ,
            (c * galerkinAmp beam g t.1 * (beam.r x * (2 - (2 / beam.ℓ) * x) ^ 2) +
              c * galerkinVel beam g t.1 * (beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2)) := by
        refine (integral_add ?_ ?_).symm
        · have hm : IntegrableOn beam.r (Ioo 0 beam.ℓ) volume :=
            (memLp_top_of_bound beam.hr_meas beam.r₁ (by
              filter_upwards [beam.hr_bounds] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (beam.hr₀.le.trans hx.1)]
              exact hx.2)).mono_exponent le_top |>.integrable le_rfl
          have hcont : Continuous fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2 := by fun_prop
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
          exact ((hm.bdd_mul (f := fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2) (c := C)
            hcont.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              hC x (Ioo_subset_Icc_self hx))).congr
            (Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _
        · have hm : IntegrableOn beam.κ (Ioo 0 beam.ℓ) volume :=
            (memLp_top_of_bound beam.hκ_meas beam.κ₁ (by
              filter_upwards [beam.hκ_bounds] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (beam.hκ₀.le.trans hx.1)]
              exact hx.2)).mono_exponent le_top |>.integrable le_rfl
          have hcont : Continuous fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2 := by fun_prop
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
          exact ((hm.bdd_mul (f := fun x ↦ (2 - (2 / beam.ℓ) * x) ^ 2) (c := C)
            hcont.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              hC x (Ioo_subset_Icc_self hx))).congr
            (Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _
      rw [hsum]
      refine integral_congr_ae ?_
      filter_upwards [galerkinShape_smul_curvature_ae beam.hℓ (galerkinAmp beam g t.1),
        galerkinShape_smul_curvature_ae beam.hℓ (galerkinVel beam g t.1),
        galerkinShape_smul_curvature_ae beam.hℓ c] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      ring
    rw [h1, h2, h3, V2Beam.tipSlope_smul, V2Beam.tipDisp_smul,
      galerkinShape_tipSlope beam.hℓ, galerkinShape_tipDisp beam.hℓ]
    have hode :
        galerkinMass beam * galerkinAcc beam g t.1 +
          galerkinDamping beam * galerkinVel beam g t.1 +
          galerkinStiffness beam * galerkinAmp beam g t.1 =
        galerkinCoupling beam * g.eval t := by
      simpa only [galerkinAcc, galerkinVel, galerkinAmp, projIcc_val] using
        ode_eq (ne_of_gt (galerkinMass_pos beam))
          (galerkinDamping beam) (galerkinStiffness beam)
          (fun s ↦ galerkinCoupling beam * g.eval (projIcc 0 beam.T beam.hT.le s)) t.1
    have hdamp : galerkinDamping beam =
        (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * galerkinShapeFn beam.ℓ x ^ 2) +
          (∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2) := rfl
    have hcoup : galerkinCoupling beam =
        beam.tipMomentCoeff * beam.ℓ + (2 / 3) * beam.ℓ ^ 2 := rfl
    rw [hdamp, hcoup] at hode
    linear_combination c * hode
  disp_vel_hasDerivAt v hv t := by
    rw [galerkinModeSubmodule, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    have h1 : ∀ τ : ℝ,
        (∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x *
            (galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 •
              galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
            (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =
        c * galerkinMass beam * galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 := by
      intro τ
      dsimp only [galerkinMass]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hmem
      rw [galerkinShape_smul_eval, galerkinShape_smul_eval,
        projIcc_of_mem beam.hℓ.le (Ioo_subset_Icc_self hmem)]
      ring
    have hrhs :
        (∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x *
            (galerkinVel beam g t.1 •
              TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x *
            (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =
        c * galerkinMass beam * galerkinVel beam g t.1 := by
      dsimp only [galerkinMass]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinVel beam g t.1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_smul_eval,
        projIcc_of_mem beam.hℓ.le (Ioo_subset_Icc_self hmem)]
      ring
    have hd_mul : HasDerivAt (fun τ : ℝ ↦ c * galerkinMass beam * galerkinAmp beam g τ)
        (c * galerkinMass beam * galerkinVel beam g t.1) t.1 :=
      (galerkinAmp_hasDerivAt beam g t.1).const_mul (c * galerkinMass beam)
    have hcongr : EqOn (fun τ : ℝ ↦ c * galerkinMass beam *
          galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1)
        (fun τ : ℝ ↦ c * galerkinMass beam * galerkinAmp beam g τ) (Icc 0 beam.T) := by
      intro τ hτ
      dsimp only
      rw [projIcc_of_mem beam.hT.le hτ]
    have hfun : (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x *
          (galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 •
            galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x) *
          (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =
        fun τ : ℝ ↦ c * galerkinMass beam *
          galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 := funext h1
    rw [hfun, hrhs]
    exact (hd_mul.hasDerivWithinAt).congr hcongr (hcongr t.2)
  vel_acc_hasDerivAt v hv t := by
    rw [galerkinModeSubmodule, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    have h1 : ∀ τ : ℝ,
        (∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x *
            (galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 •
              TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x *
            (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =
        c * galerkinMass beam * galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 := by
      intro τ
      dsimp only [galerkinMass]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_smul_eval,
        projIcc_of_mem beam.hℓ.le (Ioo_subset_Icc_self hmem)]
      ring
    have hrhs :
        (∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x *
            (galerkinAcc beam g t.1 •
              TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x *
            (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =
        c * galerkinMass beam * galerkinAcc beam g t.1 := by
      dsimp only [galerkinMass]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinAcc beam g t.1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hmem
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, galerkinShape_smul_eval,
        projIcc_of_mem beam.hℓ.le (Ioo_subset_Icc_self hmem)]
      ring
    have hd_mul : HasDerivAt (fun τ : ℝ ↦ c * galerkinMass beam * galerkinVel beam g τ)
        (c * galerkinMass beam * galerkinAcc beam g t.1) t.1 :=
      (galerkinVel_hasDerivAt beam g t.1).const_mul (c * galerkinMass beam)
    have hcongr : EqOn (fun τ : ℝ ↦ c * galerkinMass beam *
          galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1)
        (fun τ : ℝ ↦ c * galerkinMass beam * galerkinVel beam g τ) (Icc 0 beam.T) := by
      intro τ hτ
      dsimp only
      rw [projIcc_of_mem beam.hT.le hτ]
    have hfun : (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x *
          (galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 •
            TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x *
          (c • galerkinShape beam.ℓ beam.hℓ).eval (projIcc 0 beam.ℓ beam.hℓ.le x)) =
        fun τ : ℝ ↦ c * galerkinMass beam *
          galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 := funext h1
    rw [hfun, hrhs]
    exact (hd_mul.hasDerivWithinAt).congr hcongr (hcongr t.2)
  kinetic_energy_hasDerivAt t := by
    have hkin_eq : ∀ τ : ℝ,
        (∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x * (galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 •
            TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x ^ 2) =
        galerkinMass beam * galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 ^ 2 := by
      intro τ
      dsimp only [galerkinMass]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      ring
    have hrhs_eq :
        (2 * ∫ x in (0 : ℝ)..beam.ℓ,
          beam.ρA x * (galerkinAcc beam g t.1 •
            TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x *
            (galerkinVel beam g t.1 •
              TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x) =
        galerkinMass beam * (2 * galerkinVel beam g t.1 * galerkinAcc beam g t.1) := by
      dsimp only [galerkinMass]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinAcc beam g t.1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        Lp.coeFn_smul (galerkinVel beam g t.1)
          (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ] with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx3]
      ring
    have hd_vel := galerkinVel_hasDerivAt beam g t.1
    have hd_sq : HasDerivAt (fun τ : ℝ ↦ galerkinMass beam * galerkinVel beam g τ ^ 2)
        (galerkinMass beam * (2 * galerkinVel beam g t.1 * galerkinAcc beam g t.1)) t.1 := by
      have hm := (hd_vel.mul hd_vel).const_mul (galerkinMass beam)
      convert hm using 1
      · ext τ
        simp only [Pi.mul_apply]
        ring
      · ring
    have hcongr : EqOn (fun τ : ℝ ↦ galerkinMass beam *
          galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 ^ 2)
        (fun τ : ℝ ↦ galerkinMass beam * galerkinVel beam g τ ^ 2) (Icc 0 beam.T) := by
      intro τ hτ
      dsimp only
      rw [projIcc_of_mem beam.hT.le hτ]
    have hfun : (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.ρA x * (galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 •
          TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x ^ 2) =
        fun τ : ℝ ↦ galerkinMass beam *
          galerkinVel beam g (projIcc 0 beam.T beam.hT.le τ).1 ^ 2 := funext hkin_eq
    rw [hfun, hrhs_eq]
    exact (hd_sq.hasDerivWithinAt).congr hcongr (hcongr t.2)
  bending_energy_hasDerivAt t := by
    have hbend_eq : ∀ τ : ℝ,
        (∫ x in (0 : ℝ)..beam.ℓ,
          beam.r x * (galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 •
            galerkinShape beam.ℓ beam.hℓ).curvature x ^ 2) =
        galerkinStiffness beam * galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 ^ 2 := by
      intro τ
      dsimp only [galerkinStiffness]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [galerkinShape_smul_curvature_ae beam.hℓ
        (galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1)] with x hx
      rw [hx]
      ring
    have hrhs_eq :
        (2 * ∫ x in (0 : ℝ)..beam.ℓ,
          beam.r x * (galerkinAmp beam g t.1 • galerkinShape beam.ℓ beam.hℓ).curvature x *
            (galerkinVel beam g t.1 • galerkinShape beam.ℓ beam.hℓ).curvature x) =
        galerkinStiffness beam * (2 * galerkinAmp beam g t.1 * galerkinVel beam g t.1) := by
      dsimp only [galerkinStiffness]
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [galerkinShape_smul_curvature_ae beam.hℓ (galerkinAmp beam g t.1),
        galerkinShape_smul_curvature_ae beam.hℓ (galerkinVel beam g t.1)] with x hx1 hx2
      rw [hx1, hx2]
      ring
    have hd_amp := galerkinAmp_hasDerivAt beam g t.1
    have hd_sq : HasDerivAt (fun τ : ℝ ↦ galerkinStiffness beam * galerkinAmp beam g τ ^ 2)
        (galerkinStiffness beam * (2 * galerkinAmp beam g t.1 * galerkinVel beam g t.1)) t.1 := by
      have hm := (hd_amp.mul hd_amp).const_mul (galerkinStiffness beam)
      convert hm using 1
      · ext τ
        simp only [Pi.mul_apply]
        ring
      · ring
    have hcongr : EqOn (fun τ : ℝ ↦ galerkinStiffness beam *
          galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 ^ 2)
        (fun τ : ℝ ↦ galerkinStiffness beam * galerkinAmp beam g τ ^ 2) (Icc 0 beam.T) := by
      intro τ hτ
      dsimp only
      rw [projIcc_of_mem beam.hT.le hτ]
    have hfun : (fun τ : ℝ ↦ ∫ x in (0 : ℝ)..beam.ℓ,
        beam.r x * (galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 •
          galerkinShape beam.ℓ beam.hℓ).curvature x ^ 2) =
        fun τ : ℝ ↦ galerkinStiffness beam *
          galerkinAmp beam g (projIcc 0 beam.T beam.hT.le τ).1 ^ 2 := funext hbend_eq
    rw [hfun, hrhs_eq]
    exact (hd_sq.hasDerivWithinAt).congr hcongr (hcongr t.2)
  continuous_bendingEnergy := by
    have heq : (fun t : Icc 0 beam.T ↦
        ∫ x in (0 : ℝ)..beam.ℓ,
          (galerkinAmp beam g t.1 • galerkinShape beam.ℓ beam.hℓ).curvature x ^ 2) =
        fun t : Icc 0 beam.T ↦
          (∫ x in (0 : ℝ)..beam.ℓ, (2 - (2 / beam.ℓ) * x) ^ 2) * galerkinAmp beam g t.1 ^ 2 := by
      ext t
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [galerkinShape_smul_curvature_ae beam.hℓ (galerkinAmp beam g t.1)] with x hx
      rw [hx]
      ring
    rw [heq]
    have hcont_q := (galerkinAmp_contDiff beam g).continuous
    fun_prop
  continuous_velEnergy := by
    have heq : (fun t : Icc 0 beam.T ↦
        ∫ x in (0 : ℝ)..beam.ℓ, (galerkinVel beam g t.1 •
          TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x ^ 2) =
        fun t : Icc 0 beam.T ↦
          (∫ x in (0 : ℝ)..beam.ℓ, galerkinShapeFn beam.ℓ x ^ 2) * galerkinVel beam g t.1 ^ 2 := by
      ext t
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinVel beam g t.1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      ring
    rw [heq]
    have hcont_v : Continuous (galerkinVel beam g) :=
      continuous_iff_continuousAt.2 fun t ↦ (galerkinVel_hasDerivAt beam g t).continuousAt
    fun_prop
  continuous_bendRateEnergy := by
    have heq : (fun t : Icc 0 beam.T ↦
        ∫ x in (0 : ℝ)..beam.ℓ,
          (galerkinVel beam g t.1 • galerkinShape beam.ℓ beam.hℓ).curvature x ^ 2) =
        fun t : Icc 0 beam.T ↦
          (∫ x in (0 : ℝ)..beam.ℓ, (2 - (2 / beam.ℓ) * x) ^ 2) * galerkinVel beam g t.1 ^ 2 := by
      ext t
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [galerkinShape_smul_curvature_ae beam.hℓ (galerkinVel beam g t.1)] with x hx
      rw [hx]
      ring
    rw [heq]
    have hcont_v : Continuous (galerkinVel beam g) :=
      continuous_iff_continuousAt.2 fun t ↦ (galerkinVel_hasDerivAt beam g t).continuousAt
    fun_prop
  continuous_viscousRate := by
    have heq : (fun t : Icc 0 beam.T ↦
        ∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * (galerkinVel beam g t.1 •
          TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)) x ^ 2) =
        fun t : Icc 0 beam.T ↦
          (∫ x in (0 : ℝ)..beam.ℓ, beam.μ x * galerkinShapeFn beam.ℓ x ^ 2) *
            galerkinVel beam g t.1 ^ 2 := by
      ext t
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (galerkinVel beam g t.1)
        (TauCeti.Wkp.value 2 (galerkinShape beam.ℓ beam.hℓ : H2Space beam.ℓ)),
        galerkinShape_value_ae beam.hℓ] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      ring
    rw [heq]
    have hcont_v : Continuous (galerkinVel beam g) :=
      continuous_iff_continuousAt.2 fun t ↦ (galerkinVel_hasDerivAt beam g t).continuousAt
    fun_prop
  continuous_kelvinVoigtRate := by
    have heq : (fun t : Icc 0 beam.T ↦
        ∫ x in (0 : ℝ)..beam.ℓ, beam.κ x *
          (galerkinVel beam g t.1 • galerkinShape beam.ℓ beam.hℓ).curvature x ^ 2) =
        fun t : Icc 0 beam.T ↦
          (∫ x in (0 : ℝ)..beam.ℓ, beam.κ x * (2 - (2 / beam.ℓ) * x) ^ 2) *
            galerkinVel beam g t.1 ^ 2 := by
      ext t
      rw [intervalIntegral.integral_of_le beam.hℓ.le, intervalIntegral.integral_of_le beam.hℓ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [galerkinShape_smul_curvature_ae beam.hℓ (galerkinVel beam g t.1)] with x hx
      rw [hx]
      ring
    rw [heq]
    have hcont_v : Continuous (galerkinVel beam g) :=
      continuous_iff_continuousAt.2 fun t ↦ (galerkinVel_hasDerivAt beam g t).continuousAt
    fun_prop

/-- Concrete linear forward solver `ForwardBeamSolver beam (galerkinModeSubmodule beam)`
realizing the semi-discrete Galerkin formulation (`\label{semidisc}`, Section 6.1) for every
`CantileverBeam`. -/
def galerkinForwardSolver (beam : CantileverBeam) :
    ForwardBeamSolver beam (galerkinModeSubmodule beam) where
  solve := galerkinWeakSolution beam
  tipDisp_add g₁ g₂ := by
    apply Subtype.ext
    apply h1Time_eq_of_rep_eq beam.hT
    intro t
    change ((galerkinWeakSolution beam (g₁ + g₂)).tipDisp).eval t =
      ((galerkinWeakSolution beam g₁).tipDisp + (galerkinWeakSolution beam g₂).tipDisp).eval t
    have hev_add : ((galerkinWeakSolution beam g₁).tipDisp +
        (galerkinWeakSolution beam g₂).tipDisp).eval t =
        (galerkinWeakSolution beam g₁).tipDisp.eval t +
          (galerkinWeakSolution beam g₂).tipDisp.eval t := by
      simp
    rw [hev_add]
    dsimp only [galerkinWeakSolution]
    have heval : ∀ (h : H1ZeroTime beam.T beam.hT),
        (((galerkinShape beam.ℓ beam.hℓ).tipDisp •
          h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam h) (galerkinAmp_contDiff beam h)
            (galerkinAmp_zero beam h) :
          H1ZeroTime beam.T beam.hT)).eval t =
        (galerkinShape beam.ℓ beam.hℓ).tipDisp * galerkinAmp beam h t.1 := by
      intro h
      change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
        (((galerkinShape beam.ℓ beam.hℓ).tipDisp •
          h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam h) (galerkinAmp_contDiff beam h)
            (galerkinAmp_zero beam h) :
          H1ZeroTime beam.T beam.hT) : H1Time beam.T) t = _
      rw [Submodule.coe_smul]
      dsimp only [h1ZeroTimeOfContDiff]
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, h1OfContDiff_rep]
    rw [heval (g₁ + g₂), heval g₁, heval g₂]
    have hamp_add : galerkinAmp beam (g₁ + g₂) t.1 =
        galerkinAmp beam g₁ t.1 + galerkinAmp beam g₂ t.1 := by
      have hfn : (fun s : ℝ ↦ galerkinCoupling beam *
          (g₁ + g₂).eval (projIcc 0 beam.T beam.hT.le s)) =
          fun s : ℝ ↦ galerkinCoupling beam * g₁.eval (projIcc 0 beam.T beam.hT.le s) +
            galerkinCoupling beam * g₂.eval (projIcc 0 beam.T beam.hT.le s) := by
        ext s
        have hg_add : (g₁ + g₂).eval (projIcc 0 beam.T beam.hT.le s) =
            g₁.eval (projIcc 0 beam.T beam.hT.le s) +
              g₂.eval (projIcc 0 beam.T beam.hT.le s) := by
          simp
        rw [hg_add]
        ring
      dsimp only [galerkinAmp]
      rw [hfn]
      exact odeAmp_add _ _ _ (galerkinForce_continuous beam g₁)
        (galerkinForce_continuous beam g₂) t.1
    rw [hamp_add]
    ring
  tipDisp_smul c g := by
    apply Subtype.ext
    apply h1Time_eq_of_rep_eq beam.hT
    intro t
    change ((galerkinWeakSolution beam (c • g)).tipDisp).eval t =
      (c • (galerkinWeakSolution beam g).tipDisp).eval t
    have hev_smul : (c • (galerkinWeakSolution beam g).tipDisp).eval t =
        c * (galerkinWeakSolution beam g).tipDisp.eval t := by
      simp
    rw [hev_smul]
    dsimp only [galerkinWeakSolution]
    have heval : ∀ (h : H1ZeroTime beam.T beam.hT),
        (((galerkinShape beam.ℓ beam.hℓ).tipDisp •
          h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam h) (galerkinAmp_contDiff beam h)
            (galerkinAmp_zero beam h) :
          H1ZeroTime beam.T beam.hT)).eval t =
        (galerkinShape beam.ℓ beam.hℓ).tipDisp * galerkinAmp beam h t.1 := by
      intro h
      change TauCeti.W1p.intervalRepresentativeL (p := 2) beam.hT
        (((galerkinShape beam.ℓ beam.hℓ).tipDisp •
          h1ZeroTimeOfContDiff beam.hT (galerkinAmp beam h) (galerkinAmp_contDiff beam h)
            (galerkinAmp_zero beam h) :
          H1ZeroTime beam.T beam.hT) : H1Time beam.T) t = _
      rw [Submodule.coe_smul]
      dsimp only [h1ZeroTimeOfContDiff]
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, h1OfContDiff_rep]
    rw [heval (c • g), heval g]
    have hamp_smul : galerkinAmp beam (c • g) t.1 = c * galerkinAmp beam g t.1 := by
      have hfn : (fun s : ℝ ↦ galerkinCoupling beam *
          (c • g).eval (projIcc 0 beam.T beam.hT.le s)) =
          fun s : ℝ ↦ c * (galerkinCoupling beam * g.eval (projIcc 0 beam.T beam.hT.le s)) := by
        ext s
        have hg_smul : (c • g).eval (projIcc 0 beam.T beam.hT.le s) =
            c * g.eval (projIcc 0 beam.T beam.hT.le s) := by
          simp
        rw [hg_smul]
        ring
      dsimp only [galerkinAmp]
      rw [hfn]
      exact odeAmp_smul _ _ _ c (galerkinForce_continuous beam g) t.1
    rw [hamp_smul]
    ring

end GalerkinForwardSolver

end Papers.arxiv_2306_03037
