module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.RiccatiBlowUp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Nonlinear Heat Equation: Core Predicates, Symmetries, Transforms, and Mean Blow-Up

Core mathematical definitions and foundational theorems for the quadratic nonlinear heat equation
(NLH) `u_t = u_{xx} + u ^ 2` on the `2 * π`-periodic real domain and in the complex spatial plane.

## Main declarations

* `Papers.arxiv_2308_03452.IsPeriodicNLHSol`,
  `Papers.arxiv_2308_03452.IsComplexNLHSolOn`: classical periodic real and complex-spatial
  solutions to `u_t = u_{xx} + u ^ 2`.
* `Papers.arxiv_2308_03452.isComplexNLHSolOn_conj`,
  `Papers.arxiv_2308_03452.isPeriodicNLHSol_neg_space`,
  `Papers.arxiv_2308_03452.isPeriodicNLHSol_add_pi`: conjugation, reflection, and
  half-period translation symmetries.
* `Papers.arxiv_2308_03452.spatialMean`,
  `Papers.arxiv_2308_03452.hasDerivAt_spatialMean`,
  `Papers.arxiv_2308_03452.spatialMean_sq_le`,
  `Papers.arxiv_2308_03452.lifespan_le_of_spatialMean_pos`,
  `Papers.arxiv_2308_03452.no_global_periodic_nlh_of_spatialMean_nonneg_ne_zero`,
  `Papers.arxiv_2308_03452.no_global_periodic_nlh_cos_init`: spatial mean evolution
  `d/dt ⟨u⟩ = ⟨u^2⟩ ≥ ⟨u⟩^2` and finite-time blow-up for nonzero data with `⟨u₀⟩ ≥ 0`
  (including `u(x, 0) = α * cos x` for all `α ≠ 0`).
* `Papers.arxiv_2308_03452.kellerLowengrub_pde_iff`: equivalence between `u_t = u_{xx} + u^2`
  and `v_t = v_{xx} - 2 * v_x^2 / v - 1` under `v = 1 / u`.
* `Papers.arxiv_2308_03452.fourierCoeff2Pi`,
  `Papers.arxiv_2308_03452.hasDerivAt_fourierCoeff2Pi`: exact ODE system for Fourier
  coefficients of a spatially `2 * π`-periodic NLH solution.

## Source correspondence

Corresponds to `main_Nonlinearity.tex` (`arXiv:2308.03452`):
* Section 1 (`sec:intro`, `eq:pde`, `eq:ic`, `eq:icab`, lines 161, 181 fn. 1, 239):
  `IsPeriodicNLHSol`, `IsComplexNLHSolOn`, `isComplexNLHSolOn_conj`,
  `isPeriodicNLHSol_neg_space`, `isPeriodicNLHSol_add_pi`, `spatialMean`,
  `hasDerivAt_spatialMean`.
* Section 2 (`sec:fourier`, `eq:uFourier`, lines 338–346): `kellerLowengrub_pde_iff`,
  `fourierCoeff2Pi`, `hasDerivAt_fourierCoeff2Pi`.
* Appendix F.1 (`sect:appicab`, line 3177): `lifespan_le_of_spatialMean_pos`,
  `no_global_periodic_nlh_of_spatialMean_nonneg_ne_zero`,
  `no_global_periodic_nlh_cos_init`.

## Formalization Notes

None in these foundational equations.
-/

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory
open scoped Interval Topology

namespace Papers.arxiv_2308_03452

/-! ### 1. Classical Periodic and Complex-Spatial NLH Solutions -/

/-- A `2 * π`-periodic classical solution `u x t` to the quadratic nonlinear heat equation
`u_t = u_{xx} + u ^ 2` on `ℝ × [0, T)`. -/
def IsPeriodicNLHSol (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Ico 0 T ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T, ContDiff ℝ 2 (fun x ↦ u x t) ∧ ∀ x : ℝ, u (x + 2 * π) t = u x t) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun x ↦ u x p.1)) p.2) (Ico 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      DifferentiableAt ℝ (u x) t ∧
        deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2

/-- Unfolding lemma for `IsPeriodicNLHSol`. -/
theorem isPeriodicNLHSol_def (u : ℝ → ℝ → ℝ) (T : ℝ) :
    IsPeriodicNLHSol u T ↔
      0 < T ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Ico 0 T ×ˢ univ) ∧
      (∀ t ∈ Ico 0 T, ContDiff ℝ 2 (fun x ↦ u x t) ∧ ∀ x : ℝ, u (x + 2 * π) t = u x t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun x ↦ u x p.1)) p.2) (Ico 0 T ×ˢ univ) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
        DifferentiableAt ℝ (u x) t ∧
          deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2 :=
  Iff.rfl

/-- A complex-spatial solution `u z t` to `u_t = u_{zz} + u ^ 2` on `Ω × S ⊆ ℂ × ℝ`. -/
def IsComplexNLHSolOn (u : ℂ → ℝ → ℂ) (Ω : Set ℂ) (S : Set ℝ) : Prop :=
  ∀ z ∈ Ω, ∀ t ∈ S,
    DifferentiableAt ℂ (fun w ↦ u w t) z ∧
      DifferentiableAt ℂ (fun w ↦ deriv (fun ζ ↦ u ζ t) w) z ∧
      DifferentiableAt ℝ (u z) t ∧
      deriv (u z) t = deriv (deriv (fun ζ ↦ u ζ t)) z + (u z t) ^ 2

/-- Unfolding lemma for `IsComplexNLHSolOn`. -/
theorem isComplexNLHSolOn_def (u : ℂ → ℝ → ℂ) (Ω : Set ℂ) (S : Set ℝ) :
    IsComplexNLHSolOn u Ω S ↔
      ∀ z ∈ Ω, ∀ t ∈ S,
        DifferentiableAt ℂ (fun w ↦ u w t) z ∧
          DifferentiableAt ℂ (fun w ↦ deriv (fun ζ ↦ u ζ t) w) z ∧
          DifferentiableAt ℝ (u z) t ∧
          deriv (u z) t = deriv (deriv (fun ζ ↦ u ζ t)) z + (u z t) ^ 2 :=
  Iff.rfl

/-! ### 2. Conjugation, Reflection, and Translation Symmetries -/

private lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' z) :
    HasDerivAt (fun w ↦ star (f (star w))) (star f') (star z) := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have htend : Tendsto (fun w : ℂ ↦ star w) (𝓝 (star z)) (𝓝 z) := by
    simpa [star_star] using (Complex.continuous_conj.continuousAt (x := star z)).tendsto
  refine (hf.comp htend).congr fun w ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, Complex.star_def, Complex.conj_conj]
  rw [show (starRingEnd ℂ) w - z = (starRingEnd ℂ) (w - (starRingEnd ℂ) z) by simp,
    Complex.norm_conj]
  rw [show f ((starRingEnd ℂ) w) - f z - (starRingEnd ℂ) (w - (starRingEnd ℂ) z) * f' =
    (starRingEnd ℂ) ((starRingEnd ℂ) (f ((starRingEnd ℂ) w)) - (starRingEnd ℂ) (f z) -
      (w - (starRingEnd ℂ) z) * (starRingEnd ℂ) f') by simp, Complex.norm_conj]

private lemma hasDerivAt_real_conj_comp {g : ℝ → ℂ} {t : ℝ} {g' : ℂ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ star (g s)) (star g') t := by
  simpa [Function.comp_def, Complex.star_def] using
    (Complex.conjCLE.hasFDerivAt.comp t hg.hasFDerivAt).hasDerivAt

/-- Complex conjugation symmetry of the complexified NLH: if `u z t` solves `u_t = u_{zz} + u^2`
on an open domain `Ω × S`, then `fun z t ↦ star (u (star z) t)` solves the same PDE on
`(star '' Ω) × S`. -/
theorem isComplexNLHSolOn_conj {u : ℂ → ℝ → ℂ} {Ω : Set ℂ} {S : Set ℝ}
    (hΩ : IsOpen Ω) (hu : IsComplexNLHSolOn u Ω S) :
    IsComplexNLHSolOn (fun z t ↦ star (u (star z) t)) (star '' Ω) S := by
  rintro _ ⟨z, hz, rfl⟩ t ht
  obtain ⟨hd1, hd2, hdt, hpde⟩ := hu z hz t ht
  have hd1_star : HasDerivAt (fun w ↦ star (u (star w) t))
      (star (deriv (fun ζ ↦ u ζ t) z)) (star z) :=
    hasDerivAt_conj_comp hd1.hasDerivAt
  have hpre : star '' Ω = (fun w : ℂ ↦ star w) ⁻¹' Ω := by
    ext w
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨ζ, hζ, h⟩ ↦ by simpa [← h] using hζ, fun hw ↦ ⟨star w, hw, by simp⟩⟩
  have hev : (fun w ↦ deriv (fun ζ ↦ star (u (star ζ) t)) w) =ᶠ[𝓝 (star z)]
      fun w ↦ star (deriv (fun ζ ↦ u ζ t) (star w)) := by
    have hnhd : (star '' Ω) ∈ 𝓝 (star z) := by
      rw [hpre]
      exact (Complex.continuous_conj.isOpen_preimage Ω hΩ).mem_nhds
        (by simpa [Complex.star_def] using hz)
    filter_upwards [hnhd] with w hw
    obtain ⟨ζ, hζ, rfl⟩ := hw
    have hζd := (hu ζ hζ t ht).1
    simpa [star_star] using (hasDerivAt_conj_comp hζd.hasDerivAt).deriv
  have hd2_star : HasDerivAt (fun w ↦ deriv (fun ζ ↦ star (u (star ζ) t)) w)
      (star (deriv (deriv (fun ζ ↦ u ζ t)) z)) (star z) :=
    (hasDerivAt_conj_comp hd2.hasDerivAt).congr_of_eventuallyEq hev
  have hdt_star : HasDerivAt (fun s ↦ star (u (star (star z)) s))
      (star (deriv (u z) t)) t := by
    simpa [star_star] using hasDerivAt_real_conj_comp hdt.hasDerivAt
  refine ⟨hd1_star.differentiableAt, hd2_star.differentiableAt, ?_, ?_⟩
  · simpa [star_star] using hdt_star.differentiableAt
  · rw [show deriv (fun s ↦ star (u (star (star z)) s)) t = star (deriv (u z) t) by
      simpa [star_star] using hdt_star.deriv]
    rw [hd2_star.deriv, hpde]
    simp [sq]

private lemma neg_comp_deriv_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
  have h : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x := by
    simpa [Function.comp_def] using (hf (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg
  simpa [mul_neg_one] using h.deriv

private lemma add_const_comp_deriv_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    deriv (fun y ↦ f (y + c)) x = deriv f (x + c) := by
  have h : HasDerivAt (fun y ↦ f (y + c)) (deriv f (x + c) * 1) x := by
    simpa [Function.comp_def] using (hf (x + c)).hasDerivAt.comp x ((hasDerivAt_id x).add_const c)
  simpa using h.deriv

/-- Spatial reflection symmetry `x ↦ -x` of `IsPeriodicNLHSol`. -/
theorem isPeriodicNLHSol_neg_space {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsPeriodicNLHSol u T) :
    IsPeriodicNLHSol (fun x t ↦ u (-x) t) T := by
  obtain ⟨hT, hcont, hC2, hcont2, hpde⟩ := hu
  have hderiv2_eq : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      deriv (deriv (fun y ↦ u (-y) t)) x = deriv (deriv (fun y ↦ u y t)) (-x) := by
    intro t ht x
    have hcd := (hC2 t ht).1
    have hd1 : Differentiable ℝ (fun y ↦ u y t) := hcd.differentiable (by decide)
    have hd2 : Differentiable ℝ (deriv (fun y ↦ u y t)) := hcd.differentiable_deriv_two
    have hfun : deriv (fun y ↦ u (-y) t) = fun y ↦ -deriv (fun z ↦ u z t) (-y) :=
      funext (neg_comp_deriv_eq hd1)
    rw [hfun]
    have h : HasDerivAt (fun y ↦ -deriv (fun z ↦ u z t) (-y))
        (-(deriv (deriv (fun z ↦ u z t)) (-x) * (-1))) x :=
      ((hd2 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).neg
    simpa using h.deriv
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, -p.2)) :=
    continuous_fst.prodMk continuous_snd.neg
  refine ⟨hT, ?_, ?_, ?_, ?_⟩
  · exact hcont.comp hmap.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
  · intro t ht
    refine ⟨((hC2 t ht).1.comp (contDiff_id.neg)), fun x ↦ ?_⟩
    dsimp only
    have hper := (hC2 t ht).2 (-x - 2 * π)
    rw [show -(x + 2 * π) = -x - 2 * π by ring]
    simpa [sub_add_cancel] using hper.symm
  · have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun x ↦ u x p.1)) (-p.2))
        (Ico 0 T ×ˢ univ) :=
      hcont2.comp hmap.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
    exact hcomp.congr fun p hp ↦ hderiv2_eq p.1 hp.1 p.2
  · intro t ht x
    obtain ⟨hdt, heq⟩ := hpde t ht (-x)
    refine ⟨hdt, ?_⟩
    rw [hderiv2_eq t (Ioo_subset_Ico_self ht) x]
    exact heq

/-- Half-period translation symmetry `x ↦ x + π`: preserves `IsPeriodicNLHSol` and maps
initial data `α * cos x + β` to `(-α) * cos x + β`. -/
theorem isPeriodicNLHSol_add_pi {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsPeriodicNLHSol u T) :
    IsPeriodicNLHSol (fun x t ↦ u (x + π) t) T ∧
      ∀ α β : ℝ, (∀ x, u x 0 = α * Real.cos x + β) →
        ∀ x, u (x + π) 0 = (-α) * Real.cos x + β := by
  obtain ⟨hT, hcont, hC2, hcont2, hpde⟩ := hu
  have hderiv2_eq : ∀ t ∈ Ico 0 T, ∀ x : ℝ,
      deriv (deriv (fun y ↦ u (y + π) t)) x = deriv (deriv (fun y ↦ u y t)) (x + π) := by
    intro t ht x
    have hcd := (hC2 t ht).1
    have hd1 : Differentiable ℝ (fun y ↦ u y t) := hcd.differentiable (by decide)
    have hd2 : Differentiable ℝ (deriv (fun y ↦ u y t)) := hcd.differentiable_deriv_two
    have hfun : deriv (fun y ↦ u (y + π) t) = fun y ↦ deriv (fun z ↦ u z t) (y + π) :=
      funext (add_const_comp_deriv_eq hd1 π)
    rw [hfun]
    exact add_const_comp_deriv_eq hd2 π x
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + π)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨⟨hT, ?_, ?_, ?_, ?_⟩, fun α β hinit x ↦ ?_⟩
  · exact hcont.comp hmap.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
  · intro t ht
    refine ⟨((hC2 t ht).1.comp (contDiff_id.add contDiff_const)), fun x ↦ ?_⟩
    simpa [add_right_comm] using (hC2 t ht).2 (x + π)
  · have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun x ↦ u x p.1)) (p.2 + π))
        (Ico 0 T ×ˢ univ) :=
      hcont2.comp hmap.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
    exact hcomp.congr fun p hp ↦ hderiv2_eq p.1 hp.1 p.2
  · intro t ht x
    obtain ⟨hdt, heq⟩ := hpde t ht (x + π)
    refine ⟨hdt, ?_⟩
    rw [hderiv2_eq t (Ioo_subset_Ico_self ht) x]
    exact heq
  · rw [hinit (x + π), Real.cos_add_pi]
    ring

/-! ### 3. Spatial Mean Evolution and Finite-Time Blow-Up -/

/-- The spatial mean `⟨u⟩(t) = (2 * π)⁻¹ * ∫ x in (-π)..π, u x t` on `[-π, π]`. -/
def spatialMean (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ x in (-π)..π, u x t

/-- Definitional unfolding of `spatialMean`. -/
theorem spatialMean_def (u : ℝ → ℝ → ℝ) :
    spatialMean u = fun t ↦ (2 * π)⁻¹ * ∫ x in (-π)..π, u x t := rfl

private lemma periodic_deriv_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hper : ∀ x, f (x + 2 * π) = f x) :
    deriv f π = deriv f (-π) := by
  have hfun : (fun x ↦ f (x + 2 * π)) = f := funext hper
  have h1 : deriv (fun x ↦ f (x + 2 * π)) (-π) = deriv f (-π) := by rw [hfun]
  rw [add_const_comp_deriv_eq hf (2 * π) (-π)] at h1
  simpa [show -π + 2 * π = π by ring] using h1

/-- Spatial mean evolution: for any `2 * π`-periodic classical NLH solution `u` on `[0, T)`,
the spatial mean satisfies `d/dt ⟨u⟩ = ⟨u^2⟩` on `(0, T)`. -/
theorem hasDerivAt_spatialMean {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsPeriodicNLHSol u T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (spatialMean u) (spatialMean (fun x s ↦ (u x s) ^ 2) t) t := by
  obtain ⟨_, hcont, hC2, hcont2, hpde⟩ := hu
  set a : ℝ := t / 2
  set b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hIoo_mem : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hat, htb⟩
  let rhs : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (fun x ↦ u x p.1)) p.2 + (u p.2 p.1) ^ 2
  have hrhs_cont : ContinuousOn rhs (Icc a b ×ˢ Icc (-π) π) := by
    have hsub : Icc a b ×ˢ Icc (-π) π ⊆ Ico 0 T ×ˢ univ := fun p hp ↦
      ⟨⟨ha.le.trans hp.1.1, hp.1.2.trans_lt hbT⟩, mem_univ _⟩
    exact (hcont2.mono hsub).add ((hcont.mono hsub).pow 2)
  have hcomp : IsCompact (Icc a b ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.bddAbove_image hrhs_cont.norm
  let M : ℝ := max C 0
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ u x s) (volume.restrict (Ι (-π) π)) := by
    filter_upwards [hIoo_mem] with s hs
    have hsT : s ∈ Ico 0 T := ⟨(ha.trans hs.1).le, hs.2.trans hbT⟩
    exact (hC2 s hsT).1.continuous.aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun x ↦ u x t) volume (-π) π :=
    (hC2 t (Ioo_subset_Ico_self ht)).1.continuous.intervalIntegrable (-π) π
  have hF'_cont : Continuous (fun x ↦ deriv (u x) t) := by
    have hEq : (fun x ↦ deriv (u x) t) = fun x ↦ rhs (t, x) :=
      funext fun x ↦ (hpde t ht x).2
    rw [hEq]
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ rhs p) (Ico 0 T ×ˢ univ) :=
      hcont2.add (hcont.pow 2)
    exact continuous_iff_continuousAt.mpr fun x ↦
      ((hc.continuousWithinAt ⟨Ioo_subset_Ico_self ht, mem_univ x⟩).continuousAt
        (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
          fun p hp ↦ ⟨Ioo_subset_Ico_self hp.1, hp.2⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hF'_meas : AEStronglyMeasurable (fun x ↦ deriv (u x) t) (volume.restrict (Ι (-π) π)) :=
    hF'_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (-π) π → ∀ s ∈ Ioo a b, ‖deriv (u x) s‖ ≤ M := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    have hsT : s ∈ Ioo 0 T := ⟨ha.trans hs.1, hs.2.trans hbT⟩
    have hxIcc : x ∈ Icc (-π) π := by
      have hsub := Set.uIoc_subset_uIcc (a := -π) (b := π)
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hsub
      exact hsub hx
    rw [(hpde s hsT x).2]
    exact le_trans (hC ⟨(s, x), ⟨⟨hs.1.le, hs.2.le⟩, hxIcc⟩, rfl⟩) (le_max_left C 0)
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (-π) π → ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ u x r) (deriv (u x) s) s := by
    refine Filter.Eventually.of_forall fun x _ s hs ↦ ?_
    exact (hpde s ⟨ha.trans hs.1, hs.2.trans hbT⟩ x).1.hasDerivAt
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hIoo_mem hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hInt_eq : (∫ x in (-π)..π, deriv (u x) t) = ∫ x in (-π)..π, (u x t) ^ 2 := by
    have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
    have hC2t := (hC2 t htIco).1
    have hd1 : Differentiable ℝ (fun x ↦ u x t) := hC2t.differentiable (by decide)
    have hd2 : Continuous (fun x ↦ deriv (deriv (fun y ↦ u y t)) x) :=
      ((hC2t.deriv' (n := 1)).deriv' (n := 0)).continuous
    have hper : deriv (fun y ↦ u y t) π = deriv (fun y ↦ u y t) (-π) :=
      periodic_deriv_eq hd1 (hC2 t htIco).2
    have hftc : (∫ x in (-π)..π, deriv (deriv (fun y ↦ u y t)) x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := deriv (fun y ↦ u y t))
        (fun x _ ↦ (hC2t.differentiable_deriv_two x).hasDerivAt)
        (hd2.intervalIntegrable (-π) π), hper, sub_self]
    have hcongr : (∫ x in (-π)..π, deriv (u x) t) =
        ∫ x in (-π)..π, (deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2) :=
      intervalIntegral.integral_congr fun x _ ↦ (hpde t ht x).2
    rw [hcongr, intervalIntegral.integral_add (f := fun x ↦ deriv (deriv (fun y ↦ u y t)) x)
      (g := fun x ↦ (u x t) ^ 2) (hd2.intervalIntegrable _ _)
      ((hC2t.continuous.pow 2).intervalIntegrable _ _), hftc, zero_add]
  rw [hInt_eq] at hleib
  change HasDerivAt (fun s ↦ (2 * π)⁻¹ * ∫ x in (-π)..π, u x s)
    ((2 * π)⁻¹ * ∫ x in (-π)..π, (u x t) ^ 2) t
  exact hleib.const_mul (2 * π)⁻¹

/-- Cauchy–Schwarz lower bound on the `2 * π`-periodic interval: `⟨f⟩ ^ 2 ≤ ⟨f ^ 2⟩`. -/
theorem spatialMean_sq_le {f : ℝ → ℝ} (hf : Continuous f) :
    ((2 * π)⁻¹ * ∫ x in (-π)..π, f x) ^ 2 ≤ (2 * π)⁻¹ * ∫ x in (-π)..π, (f x) ^ 2 := by
  set m : ℝ := (2 * π)⁻¹ * ∫ x in (-π)..π, f x
  have hpi : 0 < 2 * π := by positivity
  have hle : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hint_nonneg : 0 ≤ ∫ x in (-π)..π, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hle fun x _ ↦ sq_nonneg _
  have h1 : (∫ x in (-π)..π, (f x - m) ^ 2) =
      ∫ x in (-π)..π, ((f x) ^ 2 - 2 * m * f x + m ^ 2) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hadd : (∫ x in (-π)..π, ((f x) ^ 2 - 2 * m * f x + m ^ 2)) =
      (∫ x in (-π)..π, ((f x) ^ 2 - 2 * m * f x)) + ∫ _ in (-π)..π, m ^ 2 :=
    intervalIntegral.integral_add
      (((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
  have hsub : (∫ x in (-π)..π, ((f x) ^ 2 - 2 * m * f x)) =
      (∫ x in (-π)..π, (f x) ^ 2) - ∫ x in (-π)..π, 2 * m * f x :=
    intervalIntegral.integral_sub ((hf.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable _ _)
  have hexp : (∫ x in (-π)..π, (f x - m) ^ 2) =
      (∫ x in (-π)..π, (f x) ^ 2) - 2 * m * (∫ x in (-π)..π, f x) + m ^ 2 * (2 * π) := by
    rw [h1, hadd, hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hm_eq : ∫ x in (-π)..π, f x = 2 * π * m := by
    dsimp [m]; field_simp [hpi.ne']
  rw [hexp, hm_eq] at hint_nonneg
  have hmul : (2 * π) * m ^ 2 ≤ ∫ x in (-π)..π, (f x) ^ 2 := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpi.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul] at hmul2

/-- Continuity of `spatialMean u` on `[0, T)` for any `IsPeriodicNLHSol u T`. -/
theorem continuousOn_spatialMean {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsPeriodicNLHSol u T) :
    ContinuousOn (spatialMean u) (Ico 0 T) := by
  obtain ⟨_, hcont, _⟩ := hu
  have hint_cont : ContinuousOn (fun t ↦ ∫ x in (-π)..π, u x t) (Ico 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (t : Ico 0 T) (x : ℝ) ↦ u x t.1) ?_ (-π) π
    exact hcont.comp_continuous (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      continuous_snd) fun p ↦ ⟨p.1.2, mem_univ _⟩
  exact hint_cont.const_mul (2 * π)⁻¹

/-- **Finite lifespan bound from positive initial mean**: if `u` is a `2 * π`-periodic classical
NLH solution on `[0, T)` with `⟨u⟩(0) > 0`, then `T ≤ 1 / ⟨u⟩(0)`. -/
theorem lifespan_le_of_spatialMean_pos {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsPeriodicNLHSol u T)
    (hm₀ : 0 < spatialMean u 0) :
    T ≤ (spatialMean u 0)⁻¹ := by
  have hm_cont : ContinuousOn (fun t ↦ -spatialMean u t) (Ico 0 T) :=
    (continuousOn_spatialMean hu).neg
  have hm_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ -spatialMean u s) (-spatialMean (fun x r ↦ (u x r) ^ 2) t) t :=
    fun t ht ↦ (hasDerivAt_spatialMean hu ht).neg
  have hm_ineq : ∀ t ∈ Ioo 0 T,
      -spatialMean (fun x r ↦ (u x r) ^ 2) t ≤ -(1 : ℝ) * (-spatialMean u t) ^ 2 := by
    intro t ht
    have hcs := spatialMean_sq_le (hu.2.2.1 t (Ioo_subset_Ico_self ht)).1.continuous
    dsimp [spatialMean] at hcs ⊢
    linarith [sq_nonneg (spatialMean u t)]
  have hlife := ODE.pure_riccati_subsolution_lifespan_le (c := 1) (T := T)
    one_pos hm_cont hm_deriv hm_ineq (by linarith)
  calc
    T ≤ -1 / (1 * -spatialMean u 0) := hlife
    _ = (spatialMean u 0)⁻¹ := by field_simp [hm₀.ne']

/-- **No global periodic NLH solution for nonzero data with nonnegative mean**:
if `⟨u⟩(0) ≥ 0` and `u(·, 0)` is not identically zero on `[-π, π]`, then `u` cannot extend to a
periodic classical solution on `[0, T)` for all `T > 0`. -/
theorem no_global_periodic_nlh_of_spatialMean_nonneg_ne_zero (u : ℝ → ℝ → ℝ)
    (hm₀ : 0 ≤ spatialMean u 0) (hne : ∃ x₀ ∈ Icc (-π) π, u x₀ 0 ≠ 0) :
    ¬ ∀ T > 0, IsPeriodicNLHSol u T := by
  intro hall
  have hu1 : IsPeriodicNLHSol u 1 := hall 1 one_pos
  have hC0 : Continuous (fun x ↦ u x 0) := (hu1.2.2.1 0 ⟨le_rfl, one_pos⟩).1.continuous
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hsq_pos : 0 < spatialMean (fun x s ↦ (u x s) ^ 2) 0 := by
    dsimp [spatialMean]
    refine mul_pos (by positivity) ?_
    have hlt : (-π : ℝ) < π := by linarith [Real.pi_pos]
    exact intervalIntegral.integral_pos hlt (hC0.pow 2).continuousOn
      (fun x _ ↦ sq_nonneg _) ⟨x₀, hx₀, sq_pos_of_ne_zero hx₀_ne⟩
  have hcont_sq : ContinuousOn (fun t ↦ spatialMean (fun x s ↦ (u x s) ^ 2) t) (Ico 0 1) := by
    have hcont_u := hu1.2.1
    have hint_cont : ContinuousOn (fun t ↦ ∫ x in (-π)..π, (u x t) ^ 2) (Ico 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (t : Ico (0 : ℝ) 1) (x : ℝ) ↦ (u x t.1) ^ 2) ?_ (-π) π
      exact (hcont_u.pow 2).comp_continuous
        (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) continuous_snd)
        fun p ↦ ⟨p.1.2, mem_univ _⟩
    exact hint_cont.const_mul (2 * π)⁻¹
  have hIco_mem : Ico (0 : ℝ) 1 ∈ 𝓝[≥] 0 :=
    Set.ordConnected_Ico.mem_nhdsGE (⟨le_rfl, one_pos⟩ : (0 : ℝ) ∈ Ico 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ico 0 1) (by norm_num)
  have htend : Tendsto (fun t ↦ spatialMean (fun x s ↦ (u x s) ^ 2) t)
      (𝓝[≥] 0) (𝓝 (spatialMean (fun x s ↦ (u x s) ^ 2) 0)) :=
    (hcont_sq.continuousWithinAt ⟨le_rfl, one_pos⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr hIco_mem)
  obtain ⟨δ, hδ_pos, hδ1, hδ_sq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ t ∈ Ico 0 δ, 0 < spatialMean (fun x s ↦ (u x s) ^ 2) t := by
    obtain ⟨u₀, hu₀, hsub⟩ :=
      mem_nhdsGE_iff_exists_Ico_subset.mp (htend.eventually (lt_mem_nhds hsq_pos))
    refine ⟨min u₀ (1 / 2), lt_min hu₀ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun t ht ↦
        hsub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
  have hm_half_pos : 0 < spatialMean u (δ / 2) := by
    have hcont_mean := (continuousOn_spatialMean hu1).mono
      (Icc_subset_Ico_right (by linarith : δ / 2 < 1))
    have hderiv_mean : ∀ t ∈ Ioo 0 (δ / 2),
        HasDerivAt (spatialMean u) (spatialMean (fun x s ↦ (u x s) ^ 2) t) t :=
      fun t ht ↦ hasDerivAt_spatialMean hu1 ⟨ht.1, ht.2.trans (by linarith)⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (spatialMean u)
      (fun t ↦ spatialMean (fun x s ↦ (u x s) ^ 2) t) (by positivity) hcont_mean hderiv_mean
    have hc_pos : 0 < spatialMean (fun x s ↦ (u x s) ^ 2) c :=
      hδ_sq c ⟨hc.1.le, hc.2.trans (by linarith)⟩
    have hsub_pos : 0 < (spatialMean u (δ / 2) - spatialMean u 0) / (δ / 2 - 0) :=
      hslope ▸ hc_pos
    have hmul := (div_pos_iff_of_pos_right (by linarith : 0 < δ / 2 - 0)).mp hsub_pos
    linarith
  let Tbig : ℝ := δ / 2 + (spatialMean u (δ / 2))⁻¹ + 1
  have hu_big := hall Tbig (by positivity)
  let v : ℝ → ℝ → ℝ := fun x t ↦ u x (t + δ / 2)
  have hv : IsPeriodicNLHSol v (Tbig - δ / 2) := by
    obtain ⟨_, hvc, hvC2, hvc2, hvpde⟩ := hu_big
    have hTdiff : 0 < Tbig - δ / 2 := by dsimp [Tbig]; linarith [inv_pos.mpr hm_half_pos]
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 + δ / 2, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    refine ⟨hTdiff, ?_, ?_, ?_, ?_⟩
    · exact hvc.comp hmap.continuousOn fun p hp ↦
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    · intro t ht
      exact hvC2 (t + δ / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact hvc2.comp hmap.continuousOn fun p hp ↦
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    · intro t ht x
      obtain ⟨hdt, heq⟩ := hvpde (t + δ / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
      have hdt_comp : HasDerivAt (fun s ↦ u x (s + δ / 2)) (deriv (u x) (t + δ / 2)) t := by
        simpa [Function.comp_def, mul_one] using
          hdt.hasDerivAt.comp t ((hasDerivAt_id t).add_const (δ / 2))
      refine ⟨hdt_comp.differentiableAt, ?_⟩
      rw [hdt_comp.deriv]
      exact heq
  have hlife := lifespan_le_of_spatialMean_pos hv (by simpa [v, spatialMean] using hm_half_pos)
  have hsm : spatialMean v 0 = spatialMean u (δ / 2) := by simp [spatialMean, v]
  rw [hsm] at hlife
  dsimp [Tbig] at hlife
  linarith

/-- Finite-time blow-up for `α * cos x + β` initial data: for any `β ≥ 0` and `(α, β) ≠ (0, 0)`
(in particular `β = 0, α ≠ 0`), no global `2 * π`-periodic classical NLH solution with
`u(x, 0) = α * cos x + β` exists. -/
theorem no_global_periodic_nlh_cos_init (u : ℝ → ℝ → ℝ) {α β : ℝ}
    (hβ : 0 ≤ β) (hne : α ≠ 0 ∨ β ≠ 0) (hinit : ∀ x, u x 0 = α * Real.cos x + β) :
    ¬ ∀ T > 0, IsPeriodicNLHSol u T := by
  have hm₀ : spatialMean u 0 = β := by
    dsimp [spatialMean]
    have hcongr : (∫ x in (-π)..π, u x 0) = ∫ x in (-π)..π, (α * Real.cos x + β) :=
      intervalIntegral.integral_congr fun x _ ↦ hinit x
    rw [hcongr, intervalIntegral.integral_add
      (f := fun x ↦ α * Real.cos x) (g := fun _ ↦ β)
      ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_neg, Real.sin_pi,
      intervalIntegral.integral_const, smul_eq_mul]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  refine no_global_periodic_nlh_of_spatialMean_nonneg_ne_zero u (by linarith) ?_
  rcases hne with hα | hβne
  · rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
    · refine ⟨π, ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
      rw [hinit π, Real.cos_pi]
      linarith
    · refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
      rw [hinit 0, Real.cos_zero]
      linarith
  · refine ⟨π / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rw [hinit (π / 2), Real.cos_pi_div_two, mul_zero, zero_add]
    exact hβne

/-! ### 4. Keller–Lowengrub Substitution and Fourier Mode Equations -/

/-- Keller–Lowengrub substitution: for a nonvanishing `C^{2,1}` function `u` and its reciprocal
`v = 1 / u`, the NLH `u_t = u_{xx} + u^2` holds at `(x, t)` iff
`v_t = v_{xx} - 2 * v_x^2 / v - 1` holds at `(x, t)`. -/
theorem kellerLowengrub_pde_iff {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : ∀ᶠ y in 𝓝 x, u y t ≠ 0) (hne_t : u x t ≠ 0)
    (hdiff_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hdiff_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x)
    (hdiff_t : DifferentiableAt ℝ (u x) t) :
    deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2 ↔
      deriv (fun s ↦ (u x s)⁻¹) t =
        deriv (deriv (fun y ↦ (u y t)⁻¹)) x -
          2 * (deriv (fun y ↦ (u y t)⁻¹) x) ^ 2 / (u x t)⁻¹ - 1 := by
  have hdt_inv : deriv (fun s ↦ (u x s)⁻¹) t = -(deriv (u x) t) / (u x t) ^ 2 :=
    (hdiff_t.hasDerivAt.inv hne_t).deriv
  have hd1_ev : (fun y ↦ deriv (fun z ↦ (u z t)⁻¹) y) =ᶠ[𝓝 x]
      fun y ↦ -(deriv (fun z ↦ u z t) y) / (u y t) ^ 2 := by
    filter_upwards [hne, hdiff_x] with y hy hdy
    exact (hdy.hasDerivAt.inv hy).deriv
  have hdx0 : HasDerivAt (fun z ↦ (u z t)⁻¹) (-(deriv (fun z ↦ u z t) x) / (u x t) ^ 2) x :=
    hdiff_x.self_of_nhds.hasDerivAt.inv hne_t
  have hux_d : HasDerivAt (fun y ↦ -(deriv (fun z ↦ u z t) y))
      (-(deriv (deriv (fun z ↦ u z t)) x)) x :=
    hdiff_xx.hasDerivAt.neg
  have hsq_d : HasDerivAt (fun y ↦ (u y t) ^ 2)
      (2 * u x t * deriv (fun z ↦ u z t) x) x := by
    have hd := hdiff_x.self_of_nhds.hasDerivAt
    have hmul : HasDerivAt (fun y ↦ (u y t) ^ 2)
        (deriv (fun z ↦ u z t) x * u x t + u x t * deriv (fun z ↦ u z t) x) x :=
      (hd.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring)
    rwa [show deriv (fun z ↦ u z t) x * u x t + u x t * deriv (fun z ↦ u z t) x =
      2 * u x t * deriv (fun z ↦ u z t) x by ring] at hmul
  have hquot_d : HasDerivAt (fun y ↦ -(deriv (fun z ↦ u z t) y) / (u y t) ^ 2)
      ((-(deriv (deriv (fun z ↦ u z t)) x) * (u x t) ^ 2 -
        -(deriv (fun z ↦ u z t) x) * (2 * u x t * deriv (fun z ↦ u z t) x)) /
          ((u x t) ^ 2) ^ 2) x :=
    hux_d.div hsq_d (pow_ne_zero 2 hne_t)
  have hxx_inv : deriv (deriv (fun y ↦ (u y t)⁻¹)) x =
      (-(deriv (deriv (fun z ↦ u z t)) x) * (u x t) ^ 2 +
        2 * u x t * (deriv (fun z ↦ u z t) x) ^ 2) / (u x t) ^ 4 := by
    rw [(hquot_d.congr_of_eventuallyEq hd1_ev).deriv]
    ring
  have hx_inv : deriv (fun y ↦ (u y t)⁻¹) x = -(deriv (fun z ↦ u z t) x) / (u x t) ^ 2 :=
    hdx0.deriv
  rw [hdt_inv, hxx_inv, hx_inv]
  constructor <;> intro h
  · rw [h]; field_simp [hne_t]; ring
  · have hmul := congrArg (· * (-(u x t) ^ 2)) h
    have hlhs : (-(deriv (u x) t) / (u x t) ^ 2) * (-(u x t) ^ 2) = deriv (u x) t := by
      field_simp [hne_t]
    have hrhs : ((-(deriv (deriv (fun z ↦ u z t)) x) * (u x t) ^ 2 +
          2 * u x t * (deriv (fun z ↦ u z t) x) ^ 2) / (u x t) ^ 4 -
          2 * (-(deriv (fun z ↦ u z t) x) / (u x t) ^ 2) ^ 2 / (u x t)⁻¹ - 1) *
            (-(u x t) ^ 2) =
        deriv (deriv (fun z ↦ u z t)) x + (u x t) ^ 2 := by
      field_simp [hne_t]; ring
    linarith

/-- The `k`-th complex Fourier coefficient on `[-π, π]`:
`c_k(f) = (2 * π)⁻¹ * ∫ x in (-π)..π, f x * exp (-k * x * I)`. -/
def fourierCoeff2Pi (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ x in (-π)..π, f x * Complex.exp (-(k : ℂ) * (x : ℂ) * I)

/-- Definitional unfolding of `fourierCoeff2Pi`. -/
theorem fourierCoeff2Pi_def (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeff2Pi f k =
      (2 * π : ℂ)⁻¹ * ∫ x in (-π)..π, f x * Complex.exp (-(k : ℂ) * (x : ℂ) * I) :=
  rfl

private lemma exp_neg_int_pi_periodic (k : ℤ) :
    Complex.exp (-(k : ℂ) * (π : ℂ) * I) = Complex.exp (-(k : ℂ) * (-π : ℂ) * I) := by
  have harg : -(k : ℂ) * (π : ℂ) * I =
      -(k : ℂ) * (-π : ℂ) * I + ((-k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Fourier mode ODE: the `k`-th Fourier coefficient
`c_k(t) = fourierCoeff2Pi (fun x ↦ (u x t : ℂ)) k` of any `2 * π`-periodic classical NLH
solution satisfies `d/dt c_k = -k^2 c_k + fourierCoeff2Pi (u^2) k`. -/
theorem hasDerivAt_fourierCoeff2Pi {u : ℝ → ℝ → ℝ} {T : ℝ} (hu : IsPeriodicNLHSol u T)
    (k : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ fourierCoeff2Pi (fun x ↦ (u x s : ℂ)) k)
      (-(k : ℂ) ^ 2 * fourierCoeff2Pi (fun x ↦ (u x t : ℂ)) k +
        fourierCoeff2Pi (fun x ↦ ((u x t : ℂ)) ^ 2) k) t := by
  obtain ⟨_, hcont, hC2, hcont2, hpde⟩ := hu
  set a : ℝ := t / 2
  set b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hIoo_mem : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hat, htb⟩
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-(k : ℂ) * (x : ℂ) * I)
  have he_cont : Continuous e := by dsimp [e]; fun_prop
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x ↦ by
    dsimp [e]
    rw [show -(k : ℂ) * (x : ℂ) * I = ((-(k : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  let rhs : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (fun x ↦ u x p.1)) p.2 + (u p.2 p.1) ^ 2
  have hrhs_cont : ContinuousOn rhs (Icc a b ×ˢ Icc (-π) π) := by
    have hsub : Icc a b ×ˢ Icc (-π) π ⊆ Ico 0 T ×ˢ univ := fun p hp ↦
      ⟨⟨ha.le.trans hp.1.1, hp.1.2.trans_lt hbT⟩, mem_univ _⟩
    exact (hcont2.mono hsub).add ((hcont.mono hsub).pow 2)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hrhs_cont.norm
  let M : ℝ := max C 0
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ (u x s : ℂ) * e x) (volume.restrict (Ι (-π) π)) := by
    filter_upwards [hIoo_mem] with s hs
    have hsT : s ∈ Ico 0 T := ⟨(ha.trans hs.1).le, hs.2.trans hbT⟩
    exact ((Complex.continuous_ofReal.comp (hC2 s hsT).1.continuous).mul
      he_cont).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun x ↦ (u x t : ℂ) * e x) volume (-π) π :=
    ((Complex.continuous_ofReal.comp (hC2 t (Ioo_subset_Ico_self ht)).1.continuous).mul
      he_cont).intervalIntegrable (-π) π
  have hF'_cont : Continuous (fun x ↦ Complex.ofReal (deriv (fun r ↦ u x r) t) * e x) := by
    have hEq : ∀ x, Complex.ofReal (deriv (fun r ↦ u x r) t) = Complex.ofReal (rhs (t, x)) :=
      fun x ↦ congrArg Complex.ofReal (hpde t ht x).2
    have hcrhs : Continuous (fun x ↦ rhs (t, x)) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ rhs p) (Ico 0 T ×ˢ univ) :=
        hcont2.add (hcont.pow 2)
      exact continuous_iff_continuousAt.mpr fun x ↦
        ((hc.continuousWithinAt ⟨Ioo_subset_Ico_self ht, mem_univ x⟩).continuousAt
          (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
            fun p hp ↦ ⟨Ioo_subset_Ico_self hp.1, hp.2⟩)).comp
          (continuous_const.prodMk continuous_id).continuousAt
    have hfn : (fun x ↦ Complex.ofReal (deriv (fun r ↦ u x r) t) * e x) =
        fun x ↦ Complex.ofReal (rhs (t, x)) * e x := funext fun x ↦ by rw [hEq x]
    rw [hfn]
    exact (Complex.continuous_ofReal.comp hcrhs).mul he_cont
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (-π) π → ∀ s ∈ Ioo a b,
      ‖Complex.ofReal (deriv (fun r ↦ u x r) s) * e x‖ ≤ M := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    have hsT : s ∈ Ioo 0 T := ⟨ha.trans hs.1, hs.2.trans hbT⟩
    have hxIcc : x ∈ Icc (-π) π := by
      have hsub := Set.uIoc_subset_uIcc (a := -π) (b := π)
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hsub
      exact hsub hx
    rw [norm_mul, he_norm x, mul_one, Complex.norm_real, (hpde s hsT x).2]
    exact le_trans (hC ⟨(s, x), ⟨⟨hs.1.le, hs.2.le⟩, hxIcc⟩, rfl⟩) (le_max_left C 0)
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (-π) π → ∀ s ∈ Ioo a b,
      HasDerivAt (fun r ↦ (u x r : ℂ) * e x)
        (Complex.ofReal (deriv (fun r ↦ u x r) s) * e x) s := by
    refine Filter.Eventually.of_forall fun x _ s hs ↦ ?_
    exact ((hpde s ⟨ha.trans hs.1, hs.2.trans hbT⟩ x).1.hasDerivAt.ofReal_comp).mul_const (e x)
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hIoo_mem hF_meas hF_int hF'_cont.aestronglyMeasurable h_bound
    intervalIntegrable_const h_diff).2
  have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hC2t := (hC2 t htIco).1
  have hu_d1 : Differentiable ℝ (fun x ↦ u x t) := hC2t.differentiable (by decide)
  have hu'_d1 : Differentiable ℝ (deriv (fun x ↦ u x t)) := hC2t.differentiable_deriv_two
  have hu_cont : Continuous (fun x ↦ Complex.ofReal (u x t)) :=
    Complex.continuous_ofReal.comp hC2t.continuous
  have hu'_cont : Continuous (fun x ↦ Complex.ofReal (deriv (fun y ↦ u y t) x)) :=
    Complex.continuous_ofReal.comp (hC2t.deriv' (n := 1)).continuous
  have hu''_cont : Continuous (fun x ↦ Complex.ofReal (deriv (deriv (fun y ↦ u y t)) x)) :=
    Complex.continuous_ofReal.comp ((hC2t.deriv' (n := 1)).deriv' (n := 0)).continuous
  have he_deriv : ∀ x : ℝ, HasDerivAt e ((-(k : ℂ) * I) * e x) x := fun x ↦ by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ ↦ -(k : ℂ) * (y : ℂ) * I) (-(k : ℂ) * I) x := by
      simpa using ((hid.const_mul (-(k : ℂ))).mul_const I)
    simpa [e, mul_comm, mul_assoc] using hlin.cexp
  have he'_cont : Continuous (fun x ↦ (-(k : ℂ) * I) * e x) := continuous_const.mul he_cont
  have hibp1 : (∫ x in (-π)..π, Complex.ofReal (deriv (deriv (fun y ↦ u y t)) x) * e x) =
      -((-(k : ℂ) * I) * ∫ x in (-π)..π, Complex.ofReal (deriv (fun y ↦ u y t) x) * e x) := by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -π) (b := π)
      (u := fun x ↦ Complex.ofReal (deriv (fun y ↦ u y t) x))
      (u' := fun x ↦ Complex.ofReal (deriv (deriv (fun y ↦ u y t)) x))
      (v := e) (v' := fun x ↦ (-(k : ℂ) * I) * e x)
      (fun x _ ↦ (hu'_d1 x).hasDerivAt.ofReal_comp) (fun x _ ↦ he_deriv x)
      (hu''_cont.intervalIntegrable _ _) (he'_cont.intervalIntegrable _ _)
    have hbdry : Complex.ofReal (deriv (fun y ↦ u y t) π) * e π -
        Complex.ofReal (deriv (fun y ↦ u y t) (-π)) * e (-π) = 0 := by
      rw [periodic_deriv_eq hu_d1 (hC2 t htIco).2]
      dsimp [e]
      rw [exp_neg_int_pi_periodic k]
      push_cast; ring
    have hmul_int : (∫ x in (-π)..π,
        Complex.ofReal (deriv (fun y ↦ u y t) x) * ((-(k : ℂ) * I) * e x)) =
        (-(k : ℂ) * I) * ∫ x in (-π)..π, Complex.ofReal (deriv (fun y ↦ u y t) x) * e x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hbdry, zero_sub, hmul_int] at hparts
    linear_combination hparts
  have hibp2 : (∫ x in (-π)..π, Complex.ofReal (deriv (fun y ↦ u y t) x) * e x) =
      -((-(k : ℂ) * I) * ∫ x in (-π)..π, Complex.ofReal (u x t) * e x) := by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -π) (b := π)
      (u := fun x ↦ Complex.ofReal (u x t))
      (u' := fun x ↦ Complex.ofReal (deriv (fun y ↦ u y t) x))
      (v := e) (v' := fun x ↦ (-(k : ℂ) * I) * e x)
      (fun x _ ↦ (hu_d1 x).hasDerivAt.ofReal_comp) (fun x _ ↦ he_deriv x)
      (hu'_cont.intervalIntegrable _ _) (he'_cont.intervalIntegrable _ _)
    have hper_u : u π t = u (-π) t := by
      simpa [show -π + 2 * π = π by ring] using (hC2 t htIco).2 (-π)
    have hbdry : Complex.ofReal (u π t) * e π - Complex.ofReal (u (-π) t) * e (-π) = 0 := by
      rw [hper_u]
      dsimp [e]
      rw [exp_neg_int_pi_periodic k]
      push_cast; ring
    have hmul_int : (∫ x in (-π)..π, Complex.ofReal (u x t) * ((-(k : ℂ) * I) * e x)) =
        (-(k : ℂ) * I) * ∫ x in (-π)..π, Complex.ofReal (u x t) * e x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hbdry, zero_sub, hmul_int] at hparts
    linear_combination hparts
  have hxx_eval : (∫ x in (-π)..π, Complex.ofReal (deriv (deriv (fun y ↦ u y t)) x) * e x) =
      -(k : ℂ) ^ 2 * ∫ x in (-π)..π, Complex.ofReal (u x t) * e x := by
    rw [hibp1, hibp2]
    have hi2 : (-(k : ℂ) * I) * (-(k : ℂ) * I) = -(k : ℂ) ^ 2 := by
      rw [show (-(k : ℂ) * I) * (-(k : ℂ) * I) = (k : ℂ) ^ 2 * I ^ 2 by ring, Complex.I_sq]; ring
    linear_combination (∫ x in (-π)..π, Complex.ofReal (u x t) * e x) * hi2
  have hInt_pde : (∫ x in (-π)..π, Complex.ofReal (deriv (fun r ↦ u x r) t) * e x) =
      -(k : ℂ) ^ 2 * (∫ x in (-π)..π, Complex.ofReal (u x t) * e x) +
        ∫ x in (-π)..π, ((u x t : ℂ) ^ 2) * e x := by
    have hcongr : (∫ x in (-π)..π, Complex.ofReal (deriv (fun r ↦ u x r) t) * e x) =
        ∫ x in (-π)..π, (Complex.ofReal (deriv (deriv (fun y ↦ u y t)) x) * e x +
          ((u x t : ℂ) ^ 2) * e x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [(hpde t ht x).2, Complex.ofReal_add, Complex.ofReal_pow]
      ring
    rw [hcongr, intervalIntegral.integral_add
      (f := fun x ↦ Complex.ofReal (deriv (deriv (fun y ↦ u y t)) x) * e x)
      (g := fun x ↦ ((u x t : ℂ) ^ 2) * e x)
      ((hu''_cont.mul he_cont).intervalIntegrable _ _)
      (((hu_cont.pow 2).mul he_cont).intervalIntegrable _ _), hxx_eval]
  rw [hInt_pde] at hleib
  have hcm := hleib.const_mul (2 * (π : ℂ))⁻¹
  have hrhs : -(k : ℂ) ^ 2 * fourierCoeff2Pi (fun x ↦ (u x t : ℂ)) k +
      fourierCoeff2Pi (fun x ↦ ((u x t : ℂ)) ^ 2) k =
      (2 * (π : ℂ))⁻¹ * (-(k : ℂ) ^ 2 * (∫ x in (-π)..π, (u x t : ℂ) * e x) +
        ∫ x in (-π)..π, ((u x t : ℂ) ^ 2) * e x) := by
    dsimp [fourierCoeff2Pi, e]
    ring
  rw [hrhs]
  exact hcm

end Papers.arxiv_2308_03452
