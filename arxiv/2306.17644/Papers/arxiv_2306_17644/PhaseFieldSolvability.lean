module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.PhaseFieldUpscaling
public import Papers.arxiv_2306_17644.TwoScaleExpansion

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Solvability Constraint and Two-Scale Equation Integration

Formalizes the Section 3.2.1 solvability analysis and pore-cell integrations of Kelm, Bringedal,
and Flemisch (`arXiv:2306.17644`, 2023-06-30 preprint) under standard Lean axioms:

1. Differentiation under the pore integral (`deriv_integral_pore_eq`, `spatialDiv_integral_pore_eq`,
   `fredholmPotentialFunctional_spatialGrad_eq`, `fredholmPotentialFunctional_spatialGrad_eq_zero`);
2. Derivation of the integrated phase-field and mass balances directly from the
   $\mathcal{O}(\varepsilon^0)$ brackets of `phaseField_asymptotic_expansion_divGrad` and
   `mass_asymptotic_expansion`, both on general admissible pore cells and unconditionally on the
   full periodic unit cube;
3. Equivalence of `\label{eq:saturation_constraint_0}` and `IsMacroSaturationEq C 0`, solvability
   reduction (`isMacroSaturationEq_zero_of_pf_int_and_solvability`), and the counterexample
   `eq29_solvability_counterexample` to the Section 3.2.1 solvability step.

## Main declarations

- `fredholmPotentialFunctional`, `fredholmPotentialFunctional_spatialGrad_eq`,
  `fredholmPotentialFunctional_spatialGrad_eq_zero`, `deriv_integral_pore_eq`,
  `spatialDiv_integral_pore_eq`, `pf_zero_int_of_expansion`,
  `pf_zero_int_periodicCube_of_expansion`, `integratedMassBalance_of_expansion`,
  `isMacroSaturationEq_zero_iff_integral`, `isMacroSaturationEq_zero_of_pf_int_and_solvability`,
  `eq29_solvability_counterexample`.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  `\label{eq:expansion_pf_0}`,
  `\label{eq:mass_averaged:saturation}` (lines 752–878).

## Formalization Notes

- Section 3.2.1 (`preprint_kelm_20230630.tex`, lines 807–829) infers
  `\label{eq:saturation_constraint_0}` (`A(u_0, v_0) = 0`) from
  `⟨A(u_0, v_0), ∇_x u_0⟩_{L²(Ω)} = 0` together with `∇_x u_0 ∈ ker ℒ(u_0)`.
  `eq29_solvability_counterexample` exhibits a smooth, non-constant `∇_x u_0` satisfying
  `\label{eq:p'_int}`, `∇_x u_0 ∈ ker ℒ(u_0)`, `⟨A(u_0, v_0), ∇_x u_0⟩ = 0`, and
  `\label{eq:pf_0_int}`, while `A(u_0, v_0)(x) = 3 / 4 ≠ 0` everywhere on `Ω`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter Function InnerProductSpace Laplacian MeasureTheory Set
open PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

local notation3 "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Fredholm Potential Functional and Differentiation Under Pore Integrals -/

section SolvabilityAndIntegration

variable {d : ℕ}

/-- Linearized pore-integrated potential functional
$\mathcal{L}(u_0)(w) = \frac{S}{\xi} \int_{\mathcal{P}} P''(u_0) \, w \, dy$. -/
@[expose] def fredholmPotentialFunctional (C : PoreCell d) (S ξ : ℝ) (u₀ w : ℝ^d → ℝ) : ℝ :=
  (S / ξ) * ∫ y in C.pore, doubleWellSecondDeriv (u₀ y) * w y

theorem fredholmPotentialFunctional_def (C : PoreCell d) (S ξ : ℝ) (u₀ w : ℝ^d → ℝ) :
    fredholmPotentialFunctional C S ξ u₀ w =
      (S / ξ) * ∫ y in C.pore, doubleWellSecondDeriv (u₀ y) * w y := rfl

@[simp, grind =]
theorem fredholmPotentialFunctional_apply (C : PoreCell d) (S ξ : ℝ) (u₀ w : ℝ^d → ℝ) :
    fredholmPotentialFunctional C S ξ u₀ w =
      (S / ξ) * ∫ y in C.pore, doubleWellSecondDeriv (u₀ y) * w y := rfl

private lemma volume_pore_ne_top_solv {C : PoreCell d} (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc
  d) :
    MeasureTheory.volume C.pore ≠ ⊤ :=
  ((MeasureTheory.measure_mono hsub).trans_lt
    (by rw [MeasureTheory.volume_unitCubeIcc]; exact ENNReal.one_lt_top)).ne

/-- Differentiation under the pore integral gives
$\frac{S}{\xi} \nabla_x \int_{\mathcal{P}} P'(u_0) \, dy = \mathcal{L}(u_0)(\nabla_x u_0)$
coordinatewise on an open macroscopic neighborhood `U`. -/
theorem fredholmPotentialFunctional_spatialGrad_eq {C : PoreCell d}
    (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) (hmeas : MeasurableSet C.pore)
    {S ξ : ℝ} {U : Set (ℝ^d)} (hU : IsOpen U) {u₀ : ℝ^d → ℝ^d → ℝ}
    (hu₀ : ContDiffOn ℝ 1 (Function.uncurry u₀) (U ×ˢ MeasureTheory.unitCubeIcc d))
    {x : ℝ^d} (hx : x ∈ U) (i : Fin d) :
    spatialGrad (fun z ↦ (S / ξ) * ∫ y in C.pore, doubleWellDeriv (u₀ z y)) x i =
      fredholmPotentialFunctional C S ξ (u₀ x)
        (fun y ↦ partialDeriv i (fun z ↦ u₀ z y) x) := by
  let F : ℝ^d → ℝ^d → ℝ := fun z y ↦ doubleWellDeriv (u₀ z y)
  have hF_cd : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ MeasureTheory.unitCubeIcc d) :=
    (contDiff_doubleWellDeriv.of_le (by simp)).comp_contDiffOn hu₀
  have hFderiv := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) (f := F)
    (hU.mem_nhds hx) (MeasureTheory.isCompact_unitCubeIcc d) (volume_pore_ne_top_solv hsub) hsub
    hF_cd
  have hS := hFderiv.const_mul (S / ξ)
  have hcont_fderiv :
      ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ F z y) x) (MeasureTheory.unitCubeIcc d) :=
    ((hF_cd.fderiv_left hU (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩)
  have hint_fderiv : IntegrableOn (fun y ↦ fderiv ℝ (fun z ↦ F z y) x) C.pore :=
    (hcont_fderiv.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d)).mono_set hsub
  have hderiv_pt : ∀ y ∈ C.pore,
      fderiv ℝ (fun z ↦ F z y) x (EuclideanSpace.single i 1) =
        doubleWellSecondDeriv (u₀ x y) * partialDeriv i (fun z ↦ u₀ z y) x := by
    intro y hy
    have hu_slice : DifferentiableOn ℝ (fun z ↦ u₀ z y) U := fun z hz ↦
      (hu₀.differentiableOn one_ne_zero).comp
        (differentiableOn_id.prodMk (differentiableOn_const y)) (fun w hw ↦ ⟨hw, hsub hy⟩) z hz
    have hu_diff : DifferentiableAt ℝ (fun z ↦ u₀ z y) x :=
      hu_slice.differentiableAt (hU.mem_nhds hx)
    have hcomp := (hasDerivAt_doubleWellDeriv (u₀ x y)).comp_hasFDerivAt x hu_diff.hasFDerivAt
    rw [show (fun z ↦ F z y) = doubleWellDeriv ∘ fun z ↦ u₀ z y from rfl, hcomp.fderiv,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      partialDeriv_apply, mul_comm]
  rw [spatialGrad_apply, partialDeriv_apply, hS.fderiv,
    smul_apply, ContinuousLinearMap.integral_apply hint_fderiv,
    setIntegral_congr_fun hmeas hderiv_pt, fredholmPotentialFunctional_apply, smul_eq_mul]

/-- If $\int_{\mathcal{P}} P'(u_0) \, dy = 0$ on an open macroscopic neighborhood `U`, then
$\nabla_x u_0(x, \cdot)$ lies in the kernel of `fredholmPotentialFunctional C S ξ (u₀ x)`. -/
theorem fredholmPotentialFunctional_spatialGrad_eq_zero {C : PoreCell d}
    (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) (hmeas : MeasurableSet C.pore)
    {S ξ : ℝ} {U : Set (ℝ^d)} (hU : IsOpen U) {u₀ : ℝ^d → ℝ^d → ℝ}
    (hu₀ : ContDiffOn ℝ 1 (Function.uncurry u₀) (U ×ˢ MeasureTheory.unitCubeIcc d))
    (hp_zero : ∀ z ∈ U, ∫ y in C.pore, doubleWellDeriv (u₀ z y) = 0)
    {x : ℝ^d} (hx : x ∈ U) (i : Fin d) :
    fredholmPotentialFunctional C S ξ (u₀ x)
      (fun y ↦ partialDeriv i (fun z ↦ u₀ z y) x) = 0 := by
  rw [← fredholmPotentialFunctional_spatialGrad_eq hsub hmeas hU hu₀ hx i]
  have hev : (fun z ↦ (S / ξ) * ∫ y in C.pore, doubleWellDeriv (u₀ z y)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by dsimp only; rw [hp_zero z hz, mul_zero]
  rw [TauCeti.PDE.spatialGrad_congr_nhds hev, TauCeti.PDE.spatialGrad_const]
  rfl

/-- Leibniz time differentiation under the pore integral on an open interval `J`:
`∂_t ∫_P f(t, y) dy = ∫_P ∂_t f(t, y) dy`. -/
theorem deriv_integral_pore_eq {C : PoreCell d}
    (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) (hmeas : MeasurableSet C.pore)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → ℝ^d → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (J ×ˢ MeasureTheory.unitCubeIcc d))
    {t : ℝ} (ht : t ∈ J) :
    DifferentiableAt ℝ (fun s ↦ ∫ y in C.pore, f s y) t ∧
      deriv (fun s ↦ ∫ y in C.pore, f s y) t = ∫ y in C.pore, deriv (fun s ↦ f s y) t := by
  have hFderiv := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) (f := f)
    (hJ.mem_nhds ht) (MeasureTheory.isCompact_unitCubeIcc d) (volume_pore_ne_top_solv hsub) hsub hf
  have hcont_fderiv :
      ContinuousOn (fun y ↦ fderiv ℝ (fun s ↦ f s y) t) (MeasureTheory.unitCubeIcc d) :=
    ((hf.fderiv_left hJ (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨ht, hy⟩)
  have hint_fderiv : IntegrableOn (fun y ↦ fderiv ℝ (fun s ↦ f s y) t) C.pore :=
    (hcont_fderiv.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d)).mono_set hsub
  have hderiv_pt : ∀ y ∈ C.pore, fderiv ℝ (fun s ↦ f s y) t 1 = deriv (fun s ↦ f s y) t := by
    intro y hy
    have hf_slice : DifferentiableOn ℝ (fun s ↦ f s y) J := fun s hs ↦
      (hf.differentiableOn one_ne_zero).comp
        (differentiableOn_id.prodMk (differentiableOn_const y)) (fun w hw ↦ ⟨hw, hsub hy⟩) s hs
    exact (hf_slice.differentiableAt (hJ.mem_nhds ht)).hasFDerivAt.hasDerivAt.deriv.symm
  refine ⟨hFderiv.differentiableAt, ?_⟩
  rw [hFderiv.hasDerivAt.deriv, ContinuousLinearMap.integral_apply hint_fderiv,
    setIntegral_congr_fun hmeas hderiv_pt]

/-- Leibniz spatial divergence under the pore integral on an open macroscopic domain `U`:
`∇_x · ∫_P F(x, y) dy = ∫_P ∇_x · F(x, y) dy`. -/
theorem spatialDiv_integral_pore_eq {C : PoreCell d}
    (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) (hmeas : MeasurableSet C.pore)
    {U : Set (ℝ^d)} (hU : IsOpen U) {F : ℝ^d → ℝ^d → ℝ^d}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ MeasureTheory.unitCubeIcc d))
    {x : ℝ^d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun z ↦ ∫ y in C.pore, F z y) x ∧
      spatialDiv (fun z ↦ ∫ y in C.pore, F z y) x =
        ∫ y in C.pore, spatialDiv (fun z ↦ F z y) x := by
  have hFderiv := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) (f := F)
    (hU.mem_nhds hx) (MeasureTheory.isCompact_unitCubeIcc d) (volume_pore_ne_top_solv hsub) hsub hF
  have hcont_fderiv :
      ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ F z y) x) (MeasureTheory.unitCubeIcc d) :=
    ((hF.fderiv_left hU (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩)
  have hint_fderiv : IntegrableOn (fun y ↦ fderiv ℝ (fun z ↦ F z y) x) C.pore :=
    (hcont_fderiv.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d)).mono_set hsub
  have hint_dir : ∀ i : Fin d,
      IntegrableOn (fun y ↦ fderiv ℝ (fun z ↦ F z y) x (EuclideanSpace.single i 1)) C.pore :=
    fun i ↦
      let ev : (ℝ^d →L[ℝ] ℝ^d) →L[ℝ] ℝ^d :=
        ContinuousLinearMap.apply ℝ (ℝ^d) (EuclideanSpace.single i 1)
      IntegrableOn.congr_fun (ev.integrable_comp hint_fderiv)
        (fun y _ ↦ ContinuousLinearMap.apply_apply _ _) hmeas
  have hdiv_pt : ∀ i : Fin d, ∀ y ∈ C.pore,
      fderiv ℝ (fun z ↦ F z y) x (EuclideanSpace.single i 1) i =
        partialDeriv i (fun z ↦ F z y i) x := by
    intro i y hy
    have hF_slice : DifferentiableOn ℝ (fun z ↦ F z y) U := fun z hz ↦
      (hF.differentiableOn one_ne_zero).comp
        (differentiableOn_id.prodMk (differentiableOn_const y)) (fun w hw ↦ ⟨hw, hsub hy⟩) z hz
    have hFd := hF_slice.differentiableAt (hU.mem_nhds hx)
    have hproj : HasFDerivAt (fun z ↦ F z y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (fun z ↦ F z y) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hFd.hasFDerivAt
    rw [partialDeriv_apply, hproj.fderiv]
    rfl
  have hint_pd : ∀ i : Fin d,
      IntegrableOn (fun y ↦ partialDeriv i (fun z ↦ F z y i) x) C.pore := fun i ↦
    IntegrableOn.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hint_dir i))
      (fun y hy ↦ hdiv_pt i y hy) hmeas
  refine ⟨hFderiv.differentiableAt, ?_⟩
  rw [spatialDiv_apply]
  have hterm : ∀ i : Fin d,
      partialDeriv i (fun z ↦ (∫ y in C.pore, F z y) i) x =
        ∫ y in C.pore, partialDeriv i (fun z ↦ F z y i) x := fun i ↦ by
    have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hFderiv).fderiv
    rw [partialDeriv_apply, show (fun z ↦ (∫ y in C.pore, F z y) i) =
        (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun z ↦ ∫ y in C.pore, F z y from rfl, hcomp,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply hint_fderiv,
      ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint_dir i)]
    exact setIntegral_congr_fun hmeas (fun y hy ↦ hdiv_pt i y hy)
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun i _ ↦ hint_pd i,
    spatialDiv_apply]

/-- **Derivation of `\label{eq:pf_0_int}` from `\label{eq:expansion_pf_0}` on any admissible pore
cell**: integrating the $\mathcal{O}(\varepsilon^0)$ bracket of
`phaseField_asymptotic_expansion_divGrad` over `C.pore` (using Leibniz differentiation under the
pore integral and vanishing of the microscopic `y`-fluxes and `∫_P div_x (∇_y u₀)`) yields
`\label{eq:pf_0_int}`. -/
theorem pf_zero_int_of_expansion {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {S xi : ℝ} {J : Set ℝ} (hJ : IsOpen J) {U : Set (ℝ^d)} (hU : IsOpen U)
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} (ht : t ∈ J) {x : ℝ^d}
    (hx : x ∈ U)
    (hu₀t : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ u₀ s x y) (J ×ˢ MeasureTheory.unitCubeIcc d))
    (huvx : ContDiffOn ℝ 1 (Function.uncurry fun z y ↦ u₀ t z y • v₀ t z y)
      (U ×ˢ MeasureTheory.unitCubeIcc d))
    (hpde_zero : ∀ y ∈ C.pore,
      deriv (fun s ↦ u₀ s x y) t +
        spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
        spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
        (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
        (S * xi) *
          (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
          spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y +
          Δ (u₁ t x) y) = 0)
    (hint_dt : IntegrableOn (fun y ↦ deriv (fun s ↦ u₀ s x y) t) C.pore)
    (hint_advy : IntegrableOn
      (fun y ↦ spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y)
      C.pore)
    (hint_advx : IntegrableOn (fun y ↦ spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x)
      C.pore)
    (hint_pot : IntegrableOn (fun y ↦ (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)))
      C.pore)
    (hint_diff : IntegrableOn (fun y ↦ (S * xi) *
      (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
        spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y +
        Δ (u₁ t x) y)) C.pore)
    (hflux_adv : ∫ y in C.pore,
      spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y = 0)
    (hflux_diff : ∫ y in C.pore,
      (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
        spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y +
        Δ (u₁ t x) y) = 0) :
    DifferentiableAt ℝ (fun s ↦ ∫ y in C.pore, u₀ s x y) t ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x ∧
      deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) t +
        spatialDiv (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x +
        fredholmPotentialFunctional C S xi (u₀ t x) (u₁ t x) = 0 := by
  obtain ⟨hd_t, hdt⟩ := deriv_integral_pore_eq hC.pore_subset hC.measurableSet_pore hJ hu₀t ht
  obtain ⟨hd_x, hdx⟩ := spatialDiv_integral_pore_eq hC.pore_subset hC.measurableSet_pore hU huvx hx
  have hsum : ∫ y in C.pore, (deriv (fun s ↦ u₀ s x y) t +
      spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
      spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
      (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
      (S * xi) * (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
        spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y +
        Δ (u₁ t x) y)) = 0 := by
    rw [setIntegral_congr_fun hC.measurableSet_pore hpde_zero, integral_zero]
  have h1 := integral_sub (((hint_dt.add hint_advy).add hint_advx).add hint_pot) hint_diff
  have h2 := integral_add ((hint_dt.add hint_advy).add hint_advx) hint_pot
  have h3 := integral_add (hint_dt.add hint_advy) hint_advx
  have h4 := integral_add hint_dt hint_advy
  simp only [Pi.add_apply] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, hflux_adv, add_zero, integral_const_mul, integral_const_mul, hflux_diff,
    mul_zero, sub_zero, ← hdt, ← hdx] at hsum
  refine ⟨hd_t, hd_x, ?_⟩
  rw [fredholmPotentialFunctional_apply]
  have hpot : (S / xi) * ∫ y in C.pore, doubleWellSecondDeriv (u₀ t x y) * u₁ t x y =
      S * xi⁻¹ * ∫ y in C.pore, u₁ t x y * doubleWellSecondDeriv (u₀ t x y) := by
    rw [div_eq_mul_inv]
    congr 1
    exact setIntegral_congr_fun hC.measurableSet_pore fun y _ ↦ mul_comm _ _
  linarith

private lemma spatialDiv_integral_unitCube_of_periodic {F : ℝ^d → ℝ^d → ℝ^d}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hper : ∀ z : ℝ^d, MeasureTheory.IsZPeriodic (F z)) (x : ℝ^d) :
    ∫ y in MeasureTheory.unitCubeIcc d, spatialDiv (F x) y = 0 := by
  have h1 : ContDiff ℝ 1 (F x) := hF.comp (contDiff_const.prodMk contDiff_id)
  have h0 := MeasureTheory.integral_unitCube_div_eq_zero h1 (hper x)
  have hpt : (fun y ↦ ∑ k : Fin d, fderiv ℝ (F x) y (EuclideanSpace.single k 1) k) =
      spatialDiv (F x) := funext fun y ↦ by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← partialDeriv_apply,
      ← partialDeriv_proj k k (h1.differentiable one_ne_zero y)]
  rwa [hpt] at h0

private lemma integrableOn_spatialDiv_unitCube {F : ℝ^d → ℝ^d} (hF : ContDiff ℝ 1 F) :
    IntegrableOn (spatialDiv F) (MeasureTheory.unitCubeIcc d) := by
  have hpt : spatialDiv F = fun y ↦
      ∑ i : Fin d, fderiv ℝ F y (EuclideanSpace.single i 1) i := funext fun y ↦ by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← partialDeriv_apply,
      ← partialDeriv_proj i i (hF.differentiable one_ne_zero y)]
  rw [hpt]
  exact (continuous_finsetSum Finset.univ fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn
    |>.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d)

private lemma integrableOn_spatialDiv_fst_unitCube {F : ℝ^d → ℝ^d → ℝ^d}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (x : ℝ^d) :
    IntegrableOn (fun y ↦ spatialDiv (fun z ↦ F z y) x)
      (MeasureTheory.unitCubeIcc d) := by
  have hpt : (fun y ↦ spatialDiv (fun z ↦ F z y) x) =
      fun y ↦ ∑ i : Fin d, fderiv ℝ (Function.uncurry F) (x, y) (EuclideanSpace.single i 1, 0) i :=
    funext fun y ↦ by
      rw [spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfd := hasFDerivAt_twoScale_fst ((hF.differentiable one_ne_zero) (x, y))
      have hproj : HasFDerivAt (fun z ↦ F z y i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            ((fderiv ℝ (Function.uncurry F) (x, y)).comp
              (ContinuousLinearMap.inl ℝ (ℝ^d) (ℝ^d)))) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hfd
      rw [partialDeriv_apply, hproj.fderiv]
      rfl
  rw [hpt]
  exact (continuous_finsetSum Finset.univ fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (((hF.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const)).continuousOn
    |>.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d)

private lemma contDiff_spatialGrad_twoScale_pair {u : ℝ^d → ℝ^d → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun z w ↦ spatialGrad (u z) w) := by
  let L : (ℝ^d × ℝ^d →L[ℝ] ℝ) →L[ℝ] (ℝ^d) :=
    (InnerProductSpace.toDual ℝ (ℝ^d)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (ℝ^d) (ℝ^d × ℝ^d) ℝ).flip
        (ContinuousLinearMap.inr ℝ (ℝ^d) (ℝ^d)))
  have hpt : Function.uncurry (fun z w ↦ spatialGrad (u z) w) =
      L ∘ fderiv ℝ (Function.uncurry u) := by
    funext p
    have hu_snd := hasFDerivAt_twoScale_snd (F := u) ((hu.differentiable (by norm_num)) p)
    change spatialGrad (u p.1) p.2 =
      (InnerProductSpace.toDual ℝ (ℝ^d)).symm ((fderiv ℝ (Function.uncurry u) p).comp
        (ContinuousLinearMap.inr ℝ (ℝ^d) (ℝ^d)))
    ext i
    let φ := (fderiv ℝ (Function.uncurry u) p).comp
      (ContinuousLinearMap.inr ℝ (ℝ^d) (ℝ^d))
    have h_in : ((InnerProductSpace.toDual ℝ (ℝ^d)).symm φ).ofLp i =
        ⟪(InnerProductSpace.toDual ℝ (ℝ^d)).symm φ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    rw [spatialGrad_apply, partialDeriv_apply, hu_snd.fderiv, h_in,
      InnerProductSpace.toDual_symm_apply]
  rw [hpt]
  exact L.contDiff.comp (hu.fderiv_right (by norm_num))

private lemma contDiff_spatialGrad_fst_slice {u : ℝ^d → ℝ^d → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x : ℝ^d) :
    ContDiff ℝ 1 (fun w ↦ spatialGrad (fun z ↦ u z w) x) := by
  let L : (ℝ^d × ℝ^d →L[ℝ] ℝ) →L[ℝ] (ℝ^d) :=
    (InnerProductSpace.toDual ℝ (ℝ^d)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (ℝ^d) (ℝ^d × ℝ^d) ℝ).flip
        (ContinuousLinearMap.inl ℝ (ℝ^d) (ℝ^d)))
  have hpt : (fun w ↦ spatialGrad (fun z ↦ u z w) x) =
      fun w ↦ L (fderiv ℝ (Function.uncurry u) (x, w)) := by
    funext w
    have hu_fst := hasFDerivAt_twoScale_fst (F := u) ((hu.differentiable (by norm_num)) (x, w))
    change spatialGrad (fun z ↦ u z w) x =
      (InnerProductSpace.toDual ℝ (ℝ^d)).symm ((fderiv ℝ (Function.uncurry u) (x, w)).comp
        (ContinuousLinearMap.inl ℝ (ℝ^d) (ℝ^d)))
    ext i
    let φ := (fderiv ℝ (Function.uncurry u) (x, w)).comp
      (ContinuousLinearMap.inl ℝ (ℝ^d) (ℝ^d))
    have h_in : ((InnerProductSpace.toDual ℝ (ℝ^d)).symm φ).ofLp i =
        ⟪(InnerProductSpace.toDual ℝ (ℝ^d)).symm φ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    rw [spatialGrad_apply, partialDeriv_apply, hu_fst.fderiv, h_in,
      InnerProductSpace.toDual_symm_apply]
  rw [hpt]
  exact L.contDiff.comp ((hu.fderiv_right (by norm_num)).comp (contDiff_const.prodMk contDiff_id))

private lemma unitCube_poreCell_admissible (d : ℕ) :
    let C : PoreCell d := ⟨MeasureTheory.unitCubeIcc d, ∅, ∅, 0⟩
    IsAdmissiblePoreCell C := by
  intro C
  have hporo : C.porosity = 1 := by
    rw [PoreCell.porosity_def, MeasureTheory.measureReal_def, MeasureTheory.volume_unitCubeIcc,
      ENNReal.toReal_one]
  rw [isAdmissiblePoreCell_iff]
  refine ⟨Subset.rfl, Set.empty_subset _,
    by simpa only [C, Set.inter_eq_right.mpr interior_subset] using isOpen_interior,
    MeasureTheory.measurableSet_unitCubeIcc d, by rw [hporo]; norm_num,
    Set.disjoint_iff.mpr fun _ h ↦ h.2.elim, Set.union_empty _, by simp [C],
    fun _ hy ↦ False.elim hy⟩

/-- **Unconditional `\label{eq:pf_0_int}` integration on the full periodic unit cube**
`C = ⟨unitCubeIcc d, ∅, ∅, 0⟩`: global smoothness and `ℤ^d`-periodicity automatically kill every
`y`-divergence, `Δ_y u₁`, and `∫_Y div_x (∇_y u₀)` term in `\label{eq:expansion_pf_0}`. -/
theorem pf_zero_int_periodicCube_of_expansion {S xi : ℝ} {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ}
    {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x : ℝ^d}
    (hu₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ^d × ℝ^d ↦ u₀ p.1 p.2.1 p.2.2))
    (hu₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ^d × ℝ^d ↦ u₁ p.1 p.2.1 p.2.2))
    (hv₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ^d × ℝ^d ↦ v₀ p.1 p.2.1 p.2.2))
    (hv₁ : ContDiff ℝ 1 (fun p : ℝ × ℝ^d × ℝ^d ↦ v₁ p.1 p.2.1 p.2.2))
    (hu₀_per : ∀ s z, MeasureTheory.IsZPeriodic (u₀ s z))
    (hu₁_per : ∀ s z, MeasureTheory.IsZPeriodic (u₁ s z))
    (hv₀_per : ∀ s z, MeasureTheory.IsZPeriodic (v₀ s z))
    (hv₁_per : ∀ s z, MeasureTheory.IsZPeriodic (v₁ s z))
    (hpde_zero : ∀ y ∈ MeasureTheory.unitCubeIcc d,
      deriv (fun s ↦ u₀ s x y) t +
        spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
        spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
        (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
        (S * xi) *
          (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
          spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y +
          Δ (u₁ t x) y) = 0) :
    let C : PoreCell d := ⟨MeasureTheory.unitCubeIcc d, ∅, ∅, 0⟩
    DifferentiableAt ℝ (fun s ↦ ∫ y in C.pore, u₀ s x y) t ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x ∧
      deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) t +
        spatialDiv (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x +
        fredholmPotentialFunctional C S xi (u₀ t x) (u₁ t x) = 0 := by
  intro C
  have hC := unitCube_poreCell_admissible d
  have hu₀_t_cd : ContDiff ℝ 1 (Function.uncurry fun s y ↦ u₀ s x y) :=
    (hu₀.of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have huv_cd : ContDiff ℝ 1 (Function.uncurry fun z y ↦ u₀ t z y • v₀ t z y) :=
    ((hu₀.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).smul
      (hv₀.comp (contDiff_const.prodMk contDiff_id))
  have hu₀_sp : ContDiff ℝ 2 (Function.uncurry (u₀ t)) :=
    hu₀.comp (contDiff_const.prodMk contDiff_id)
  have hu₁_sp : ContDiff ℝ 2 (Function.uncurry (u₁ t)) :=
    hu₁.comp (contDiff_const.prodMk contDiff_id)
  have hgrad_xy_cd := contDiff_spatialGrad_twoScale_pair hu₀_sp
  have hgrad_x_cd := contDiff_spatialGrad_fst_slice hu₀_sp x
  have hint_dt : IntegrableOn (fun y ↦ deriv (fun s ↦ u₀ s x y) t) C.pore := by
    have hγ : ∀ y : ℝ^d, HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) t := fun y ↦
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y)
    have hpt : (fun y ↦ deriv (fun s ↦ u₀ s x y) t) =
        fun y ↦ fderiv ℝ (Function.uncurry fun s y ↦ u₀ s x y) (t, y) (1, 0) :=
      funext fun y ↦ by
        simpa only [Function.comp_def, Function.uncurry_apply_pair] using
          ((hu₀_t_cd.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
            (hγ y)).deriv
    rw [hpt]
    exact (((hu₀_t_cd.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const).continuousOn
      |>.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d)
  have hflux_adv_cd : ContDiff ℝ 1 (Function.uncurry fun z y ↦
      u₀ t z y • v₁ t z y + u₁ t z y • v₀ t z y) :=
    ((hu₀_sp.of_le (by norm_num)).smul (hv₁.comp (contDiff_const.prodMk contDiff_id))).add
      ((hu₁_sp.of_le (by norm_num)).smul (hv₀.comp (contDiff_const.prodMk contDiff_id)))
  have hint_advy : IntegrableOn
      (fun y ↦ spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y)
      C.pore :=
    integrableOn_spatialDiv_unitCube (hflux_adv_cd.comp (contDiff_const.prodMk contDiff_id))
  have hint_advx := integrableOn_spatialDiv_fst_unitCube huv_cd x
  have hint_pot : IntegrableOn
      (fun y ↦ (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y))) C.pore := by
    have hu₀c : Continuous (u₀ t x) :=
      hu₀_sp.continuous.comp (continuous_const.prodMk continuous_id)
    have hu₁c : Continuous (u₁ t x) :=
      hu₁_sp.continuous.comp (continuous_const.prodMk continuous_id)
    have hp2c : Continuous (fun y ↦ doubleWellSecondDeriv (u₀ t x y)) := by
      simp_rw [doubleWellSecondDeriv_def]
      exact continuous_const.mul ((continuous_const.sub (continuous_const.mul hu₀c)).add
        (continuous_const.mul (hu₀c.pow 2)))
    exact (continuous_const.mul (hu₁c.mul hp2c)).continuousOn.integrableOn_compact
      (MeasureTheory.isCompact_unitCubeIcc d)
  have hint_gradxy_x := integrableOn_spatialDiv_fst_unitCube hgrad_xy_cd x
  have hint_gradx_y := integrableOn_spatialDiv_unitCube hgrad_x_cd
  have hu₁_cd : ContDiff ℝ 2 (u₁ t x) := hu₁_sp.comp (contDiff_const.prodMk contDiff_id)
  have hint_lap_u1 : IntegrableOn (fun y ↦ Δ (u₁ t x) y) C.pore := by
    have hpt : (fun y ↦ Δ (u₁ t x) y) =
        fun y ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i (u₁ t x)) y :=
      funext fun y ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hu₁_cd.contDiffAt
    rw [hpt]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      (ContDiff.partialDeriv (ContDiff.partialDeriv hu₁_cd (m := 1) (by norm_num) i) (m := 0)
        (by norm_num) i).continuous).continuousOn.integrableOn_compact
        (MeasureTheory.isCompact_unitCubeIcc d)
  have hflux_adv : ∫ y in C.pore,
      spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y = 0 :=
    spatialDiv_integral_unitCube_of_periodic hflux_adv_cd
      (fun z ↦ ((hu₀_per t z).smul (hv₁_per t z)).add ((hu₁_per t z).smul (hv₀_per t z))) x
  have hflux_gradxy : ∫ y in C.pore,
      spatialDiv (fun z ↦ spatialGrad (u₀ t z) y) x = 0 := by
    obtain ⟨_, hdx⟩ := spatialDiv_integral_pore_eq hC.pore_subset hC.measurableSet_pore isOpen_univ
      hgrad_xy_cd.contDiffOn (Set.mem_univ x)
    rw [← hdx]
    have hint_zero : (fun z ↦ ∫ y in C.pore, spatialGrad (u₀ t z) y) = 0 := by
      funext z
      have hu_z : ContDiff ℝ 1 (u₀ t z) :=
        (hu₀_sp.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
      have hint_grad : IntegrableOn (fun y ↦ spatialGrad (u₀ t z) y) C.pore :=
        ((hgrad_xy_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          |>.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d))
      ext i
      rw [show (∫ y in C.pore, spatialGrad (u₀ t z) y) i =
          (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ y in C.pore, spatialGrad (u₀ t z) y)
        from rfl, ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_grad]
      change ∫ y in MeasureTheory.unitCubeIcc d, partialDeriv i (u₀ t z) y = 0
      rw [show (fun y ↦ partialDeriv i (u₀ t z) y) =
          fun y ↦ fderiv ℝ (u₀ t z) y (EuclideanSpace.single i 1) from
        funext fun y ↦ partialDeriv_apply i (u₀ t z) y]
      exact MeasureTheory.integral_unitCube_fderiv_single_eq_zero hu_z (hu₀_per t z) i
    rw [hint_zero, TauCeti.PDE.spatialDiv_zero]
  have hflux_gradx_y : ∫ y in C.pore,
      spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y = 0 := by
    have hgrad_x_per : MeasureTheory.IsZPeriodic
        (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) := fun w k ↦ by
      ext i; simp only [spatialGrad_apply, partialDeriv_apply]
      rw [show (fun z ↦ u₀ t z (w + WithLp.toLp 2 fun j ↦ (k j : ℝ))) = fun z ↦ u₀ t z w from
        funext fun z ↦ hu₀_per t z w k]
    have h0 := MeasureTheory.integral_unitCube_div_eq_zero hgrad_x_cd hgrad_x_per
    have hpt : (fun y ↦ ∑ k : Fin d, fderiv ℝ
        (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y (EuclideanSpace.single k 1) k) =
        spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) :=
      funext fun y ↦ by
        rw [spatialDiv_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← partialDeriv_apply,
          ← partialDeriv_proj k k (hgrad_x_cd.differentiable one_ne_zero y)]
    change ∫ y in MeasureTheory.unitCubeIcc d, _ = 0
    rwa [hpt] at h0
  have hflux_lap : ∫ y in C.pore, Δ (u₁ t x) y = 0 :=
    integral_unitCube_laplacian_eq_zero hu₁_cd (hu₁_per t x)
  have hflux_diff : ∫ y in C.pore,
      (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
        spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y +
        Δ (u₁ t x) y) = 0 := by
    have hsum1 := integral_add (hint_gradxy_x.add hint_gradx_y) hint_lap_u1
    have hsum2 := integral_add hint_gradxy_x hint_gradx_y
    simp only [Pi.add_apply] at hsum1 hsum2
    rw [hsum1, hsum2, hflux_gradxy, hflux_gradx_y, hflux_lap, add_zero, add_zero]
  have hint_diff_all : IntegrableOn (fun y ↦ (S * xi) *
      (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
        spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y +
        Δ (u₁ t x) y)) C.pore :=
    ((hint_gradxy_x.add hint_gradx_y).add hint_lap_u1).const_mul (S * xi)
  exact pf_zero_int_of_expansion hC isOpen_univ isOpen_univ trivial trivial
    hu₀_t_cd.contDiffOn huv_cd.contDiffOn hpde_zero hint_dt hint_advy hint_advx hint_pot
    hint_diff_all hflux_adv hflux_diff

/-- **Derivation of `\label{eq:mass_averaged:saturation}` from the $\mathcal{O}(\varepsilon^0)$
term of `\label{eq:expansions_mass_-1}`**: integrating the $\varepsilon^0$ mass balance
coefficient from `mass_asymptotic_expansion` over `C.pore` yields `IsIntegratedMassBalance`. -/
theorem integratedMassBalance_of_expansion {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {R : ℝ} {I : Set ℝ} {Ω : Set (ℝ^d)} {J : Set ℝ} (hJ : IsOpen J) (hIJ : I ⊆ J)
    {U : Set (ℝ^d)} (hU : IsOpen U) (hΩU : Ω ⊆ U)
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d}
    (hu_t : ∀ x ∈ Ω, ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ u₀ s x y)
      (J ×ˢ MeasureTheory.unitCubeIcc d))
    (huv_x : ∀ t ∈ I, ContDiffOn ℝ 1 (Function.uncurry fun z y ↦ u₀ t z y • v₀ t z y)
      (U ×ˢ MeasureTheory.unitCubeIcc d))
    (hv_x : ∀ t ∈ I, ContDiffOn ℝ 1 (Function.uncurry fun z y ↦ v₀ t z y)
      (U ×ˢ MeasureTheory.unitCubeIcc d))
    (hmass_zero : ∀ t ∈ I, ∀ x ∈ Ω, ∀ y ∈ C.pore,
      deriv (fun s ↦ dimlessLinearProp R (u₀ s x y)) t +
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₁ t x z +
          (u₁ t x z * (R - 1)) • v₀ t x z) y +
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t z y) • v₀ t z y) x = 0)
    (hint_dt : ∀ t ∈ I, ∀ x ∈ Ω,
      IntegrableOn (fun y ↦ (R - 1) * deriv (fun s ↦ u₀ s x y) t) C.pore)
    (hint_advy : ∀ t ∈ I, ∀ x ∈ Ω, IntegrableOn (fun y ↦ spatialDiv
      (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₁ t x z +
        (u₁ t x z * (R - 1)) • v₀ t x z) y) C.pore)
    (hint_uvx : ∀ t ∈ I, ∀ x ∈ Ω, IntegrableOn
      (fun y ↦ (R - 1) * spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x) C.pore)
    (hint_vx : ∀ t ∈ I, ∀ x ∈ Ω,
      IntegrableOn (fun y ↦ spatialDiv (fun z ↦ v₀ t z y) x) C.pore)
    (hflux_y : ∀ t ∈ I, ∀ x ∈ Ω, ∫ y in C.pore, spatialDiv
      (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₁ t x z +
        (u₁ t x z * (R - 1)) • v₀ t x z) y = 0) :
    IsIntegratedMassBalance C R I Ω u₀ v₀ := by
  rw [isIntegratedMassBalance_iff]
  intro t ht x hx
  obtain ⟨hd_t, hdt⟩ := deriv_integral_pore_eq hC.pore_subset hC.measurableSet_pore hJ
    (hu_t x hx) (hIJ ht)
  obtain ⟨_, hduvx⟩ := spatialDiv_integral_pore_eq hC.pore_subset hC.measurableSet_pore hU
    (huv_x t ht) (hΩU hx)
  obtain ⟨hd_vx, hdvx⟩ := spatialDiv_integral_pore_eq hC.pore_subset hC.measurableSet_pore hU
    (hv_x t ht) (hΩU hx)
  have hdt_pt : ∀ y ∈ C.pore,
      deriv (fun s ↦ dimlessLinearProp R (u₀ s x y)) t =
        (R - 1) * deriv (fun s ↦ u₀ s x y) t := fun y hy ↦ by
    have hslice : DifferentiableOn ℝ (fun s ↦ u₀ s x y) J := fun s hs ↦
      ((hu_t x hx).differentiableOn one_ne_zero).comp
        (differentiableOn_id.prodMk (differentiableOn_const y)) (fun w hw ↦ ⟨hw, hC.pore_subset hy⟩)
        s hs
    have hdiff := hslice.differentiableAt (hJ.mem_nhds (hIJ ht))
    simpa [mul_comm, Function.comp_def] using
      ((hasDerivAt_dimlessLinearProp R (u₀ t x y)).scomp t hdiff.hasDerivAt).deriv
  have hdiv_pt : ∀ y ∈ C.pore,
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t z y) • v₀ t z y) x =
        (R - 1) * spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
          spatialDiv (fun z ↦ v₀ t z y) x := fun y hy ↦ by
    have huv_slice : DifferentiableOn ℝ (fun z ↦ u₀ t z y • v₀ t z y) U := fun z hz ↦
      ((huv_x t ht).differentiableOn one_ne_zero).comp
        (differentiableOn_id.prodMk (differentiableOn_const y)) (fun w hw ↦ ⟨hw, hC.pore_subset hy⟩)
        z hz
    have hv_slice : DifferentiableOn ℝ (fun z ↦ v₀ t z y) U := fun z hz ↦
      ((hv_x t ht).differentiableOn one_ne_zero).comp
        (differentiableOn_id.prodMk (differentiableOn_const y)) (fun w hw ↦ ⟨hw, hC.pore_subset hy⟩)
        z hz
    have huv_d := huv_slice.differentiableAt (hU.mem_nhds (hΩU hx))
    have hv_d := hv_slice.differentiableAt (hU.mem_nhds (hΩU hx))
    have hfn : (fun z ↦ dimlessLinearProp R (u₀ t z y) • v₀ t z y) =
        fun z ↦ ((R - 1) • fun w ↦ u₀ t w y • v₀ t w y) z + v₀ t z y := by
      funext z; ext i; simp [dimlessLinearProp_def]; ring
    rw [hfn, TauCeti.PDE.spatialDiv_add (huv_d.const_smul (R - 1)) hv_d]
    change spatialDiv (fun w ↦ (R - 1) • (u₀ t w y • v₀ t w y)) x + _ = _
    rw [TauCeti.PDE.spatialDiv_const_smul (R - 1) huv_d]
  have hsum : ∫ y in C.pore, ((R - 1) * deriv (fun s ↦ u₀ s x y) t +
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₁ t x z +
        (u₁ t x z * (R - 1)) • v₀ t x z) y +
      ((R - 1) * spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
        spatialDiv (fun z ↦ v₀ t z y) x)) = 0 := by
    have heq : ∀ y ∈ C.pore, (R - 1) * deriv (fun s ↦ u₀ s x y) t +
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₁ t x z +
          (u₁ t x z * (R - 1)) • v₀ t x z) y +
        ((R - 1) * spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
          spatialDiv (fun z ↦ v₀ t z y) x) = 0 := fun y hy ↦ by
      rw [← hdt_pt y hy, ← hdiv_pt y hy]
      exact hmass_zero t ht x hx y hy
    rw [setIntegral_congr_fun hC.measurableSet_pore heq, integral_zero]
  have ha1 := integral_add ((hint_dt t ht x hx).add (hint_advy t ht x hx))
    ((hint_uvx t ht x hx).add (hint_vx t ht x hx))
  have ha2 := integral_add (hint_dt t ht x hx) (hint_advy t ht x hx)
  have ha3 := integral_add (hint_uvx t ht x hx) (hint_vx t ht x hx)
  simp only [Pi.add_apply] at ha1 ha2 ha3
  rw [ha1, ha2, ha3, hflux_y t ht x hx, add_zero, integral_const_mul, integral_const_mul,
    ← hdt, ← hduvx, ← hdvx] at hsum
  refine ⟨hd_vx, ?_⟩
  linarith

end SolvabilityAndIntegration

/-! ### 2. Macroscopic Saturation Equivalence and Section 3.2.1 Counterexample -/

section SolvabilityEquivalenceAndCounterexample

variable {d : ℕ}

private lemma differentiableAt_const_smul_iff_solv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ^d → E} {x : ℝ^d} {c : ℝ} (hc : c ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ c • F y) x ↔ DifferentiableAt ℝ F x :=
  ⟨fun h ↦ by
    rw [show F = fun y ↦ c⁻¹ • (c • F y) from funext fun y ↦ by rw [inv_smul_smul₀ hc]]
    exact h.const_smul c⁻¹, fun h ↦ h.const_smul c⟩

private lemma spatialDiv_const_smul_uncond_solv {F : ℝ^d → ℝ^d} {x : ℝ^d} {c : ℝ} (hc : c ≠ 0) :
    spatialDiv (fun y ↦ c • F y) x = c * spatialDiv F x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (c • F y) i) = fun y ↦ c * F y i := funext fun _ ↦ rfl
  rw [hfun]
  by_cases hf : DifferentiableAt ℝ (fun y ↦ F y i) x
  · simpa only [smul_eq_mul] using partialDeriv_const_smul i c hf
  · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * F y i) x := fun h ↦ hf <| by
      rw [show (fun y ↦ F y i) = fun y ↦ c⁻¹ * (c * F y i) from
        funext fun y ↦ by rw [inv_mul_cancel_left₀ hc]]
      exact h.const_mul c⁻¹
    rw [partialDeriv_apply, partialDeriv_apply,
      fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf]
    simp

/-- Equivalence between the normalized macroscopic saturation balance `IsMacroSaturationEq C 0`
and the unnormalized pore-integral conservation equation. -/
theorem isMacroSaturationEq_zero_iff_integral {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {I : Set ℝ} {Ω : Set (ℝ^d)}
    {u₀ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ : ℝ → ℝ^d → ℝ^d → ℝ^d} :
    IsMacroSaturationEq C 0 I Ω u₀ v₀ ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ ∫ y in C.pore, u₀ s x y) t ∧
        DifferentiableAt ℝ (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x ∧
        deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) t +
          spatialDiv (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x = 0 := by
  have hφ := porosity_ne_zero hC
  rw [isMacroSaturationEq_iff]
  refine forall₄_congr fun t _ x _ ↦ ?_
  have hu : (fun s ↦ ∫ y in C.pore, u₀ s x y) =
      fun s ↦ C.porosity * phaseSaturation C 0 (u₀ s x) :=
    funext fun s ↦ by rw [phaseSaturation_zero, mul_inv_cancel_left₀ hφ]
  have huv : (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) =
      fun z ↦ C.porosity • macroAvgPhaseVel C 0 (u₀ t z) (v₀ t z) :=
    funext fun z ↦ by rw [macroAvgPhaseVel_zero, smul_inv_smul₀ hφ]
  have hdt : DifferentiableAt ℝ (fun s ↦ C.porosity * phaseSaturation C 0 (u₀ s x)) t ↔
      DifferentiableAt ℝ (fun s ↦ phaseSaturation C 0 (u₀ s x)) t :=
    ⟨fun h ↦ by
      rw [show (fun s ↦ phaseSaturation C 0 (u₀ s x)) =
          fun s ↦ C.porosity⁻¹ * (C.porosity * phaseSaturation C 0 (u₀ s x)) from
        funext fun s ↦ by rw [inv_mul_cancel_left₀ hφ]]
      exact h.const_mul C.porosity⁻¹, fun h ↦ h.const_mul C.porosity⟩
  rw [hu, huv, hdt, differentiableAt_const_smul_iff_solv hφ, deriv_const_mul_field,
    spatialDiv_const_smul_uncond_solv hφ, ← mul_add, mul_eq_zero, or_iff_right hφ]

/-- From the integrated $\mathcal{O}(\varepsilon^0)$ phase-field equation
and vanishing of `fredholmPotentialFunctional C S ξ (u₀ t x) (u₁ t x)`, deduce the macroscopic
saturation conservation equation `IsMacroSaturationEq C 0`. -/
theorem isMacroSaturationEq_zero_of_pf_int_and_solvability {C : PoreCell d}
    (hC : IsAdmissiblePoreCell C) {S ξ : ℝ} {I : Set ℝ} {Ω : Set (ℝ^d)}
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ : ℝ → ℝ^d → ℝ^d → ℝ^d}
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ ∫ y in C.pore, u₀ s x y) t ∧
      DifferentiableAt ℝ (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x)
    (hint : ∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) t +
        spatialDiv (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x +
        fredholmPotentialFunctional C S ξ (u₀ t x) (u₁ t x) = 0)
    (hsolv : ∀ t ∈ I, ∀ x ∈ Ω, fredholmPotentialFunctional C S ξ (u₀ t x) (u₁ t x) = 0) :
    IsMacroSaturationEq C 0 I Ω u₀ v₀ := by
  rw [isMacroSaturationEq_zero_iff_integral hC]
  intro t ht x hx
  have heq := hint t ht x hx
  rw [hsolv t ht x hx, add_zero] at heq
  exact ⟨(hreg t ht x hx).1, (hreg t ht x hx).2, heq⟩

private def negCoord0IsomSolv : ℝ^2 ≃ₗᵢ[ℝ] ℝ^2 where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 0, x 1]
  invFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private noncomputable def reflCoord0MeasEquivSolv (a : ℝ) : ℝ^2 ≃ᵐ ℝ^2 :=
  negCoord0IsomSolv.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.addLeft (EuclideanSpace.single 0 a))

private lemma reflCoord0MeasEquivSolv_apply (a : ℝ) (x : ℝ^2) :
    reflCoord0MeasEquivSolv a x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a - x 0, x 1] := by
  ext i
  fin_cases i
  · simp [reflCoord0MeasEquivSolv, negCoord0IsomSolv, sub_eq_add_neg]
  · simp [reflCoord0MeasEquivSolv, negCoord0IsomSolv]

private lemma measurePreserving_reflCoord0_solv (a : ℝ) :
    MeasurePreserving (reflCoord0MeasEquivSolv a) volume volume :=
  (MeasureTheory.measurePreserving_add_left volume (EuclideanSpace.single 0 a)).comp
    negCoord0IsomSolv.measurePreserving

private lemma setIntegral_eq_zero_of_reflCoord0_solv (a : ℝ) {S : Set (ℝ^2)}
    (hS_meas : MeasurableSet S) (hS : ∀ y, reflCoord0MeasEquivSolv a y ∈ S ↔ y ∈ S) {f : ℝ^2 → ℝ}
    (hf : ∀ y ∈ S, f (reflCoord0MeasEquivSolv a y) = -f y) : ∫ y in S, f y = 0 := by
  have hpre : reflCoord0MeasEquivSolv a ⁻¹' S = S := Set.ext hS
  have h1 : ∫ y in S, f (reflCoord0MeasEquivSolv a y) = ∫ y in S, f y := by
    conv_lhs => rw [← hpre]
    exact ((measurePreserving_reflCoord0_solv a).setIntegral_preimage_emb
      (reflCoord0MeasEquivSolv a).measurableEmbedding f S)
  have h2 : ∫ y in S, f (reflCoord0MeasEquivSolv a y) = -∫ y in S, f y := by
    rw [setIntegral_congr_fun hS_meas hf, integral_neg]
  linarith

/-- **Section 3.2.1 Fredholm solvability counterexample
(`\label{eq:pf_0_int}`–`\label{eq:saturation_constraint_0}`)**: on `centerSquarePoreCell` (`d = 2`,
`φ = 3 / 4`), `Ω = (-1, 1)²`, `t = 0`,
`u₀(t, x, y) = 1 / 2 + t + (1 / 16) cos(x₀) sin(2π y₀)`, `v₀ = 0`, and
`u₁ = -(3 / 4) (∫_P P''(u₀))⁻¹`, all hypotheses of the Section 3.2.1 solvability derivation hold:
`u₀ ∈ [0, 1]`, `\label{eq:p'_int}` (`∫_P P'(u₀) = 0`), `∇_x u₀ ∈ ker ℒ(u₀)` (nonzero and
genuinely `x`-dependent on `Ω`), `⟨A(u₀, v₀), ∇_x u₀⟩_{L²(Ω)} = 0`, and `\label{eq:pf_0_int}`,
while `A(u₀, v₀)(x) = 3 / 4 ≠ 0` and `ℒ(u₀)(u₁) = -3 / 4 ≠ 0` everywhere on `Ω`, refuting
`\label{eq:saturation_constraint_0}`
(`¬ IsMacroSaturationEq centerSquarePoreCell 0 {0} Ω u₀ v₀`). -/
theorem eq29_solvability_counterexample :
    let C := centerSquarePoreCell
    let Ω : Set (ℝ^2) := {x | ∀ i : Fin 2, x i ∈ Set.Ioo (-1 : ℝ) 1}
    let u₀ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun t x y ↦
      1 / 2 + t + (1 / 16 : ℝ) * Real.cos (x 0) * Real.sin (2 * Real.pi * y 0)
    let v₀ : ℝ → ℝ^2 → ℝ^2 → ℝ^2 := fun _ _ _ ↦ 0
    let u₁ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun t x _ ↦
      -(3 / 4 : ℝ) * (∫ z in C.pore, doubleWellSecondDeriv (u₀ t x z))⁻¹
    IsAdmissiblePoreCell C ∧ IsOpen Ω ∧
    (∀ x ∈ Ω, ∀ y ∈ C.pore, u₀ 0 x y ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, ∫ y in C.pore, doubleWellDeriv (u₀ 0 x y) = 0) ∧
    (∀ x ∈ Ω, ∀ i : Fin 2, fredholmPotentialFunctional C 1 1 (u₀ 0 x)
      (fun y ↦ partialDeriv i (fun z ↦ u₀ 0 z y) x) = 0) ∧
    (∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, ∃ y ∈ C.pore,
      partialDeriv 0 (fun z ↦ u₀ 0 z y) x₁ ≠ 0 ∧
      partialDeriv 0 (fun z ↦ u₀ 0 z y) x₁ ≠
        partialDeriv 0 (fun z ↦ u₀ 0 z y) x₂) ∧
    (∀ y, ∀ i : Fin 2, ∫ x in Ω,
      (deriv (fun s ↦ ∫ z in C.pore, u₀ s x z) 0 +
        spatialDiv (fun z ↦ ∫ w in C.pore, u₀ 0 z w • v₀ 0 z w) x) *
        partialDeriv i (fun z ↦ u₀ 0 z y) x = 0) ∧
    (∀ x ∈ Ω,
      deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) 0 +
        spatialDiv (fun z ↦ ∫ y in C.pore, u₀ 0 z y • v₀ 0 z y) x +
        fredholmPotentialFunctional C 1 1 (u₀ 0 x) (u₁ 0 x) = 0) ∧
    (∀ x ∈ Ω,
      deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) 0 +
        spatialDiv (fun z ↦ ∫ y in C.pore, u₀ 0 z y • v₀ 0 z y) x = 3 / 4 ∧
      fredholmPotentialFunctional C 1 1 (u₀ 0 x) (u₁ 0 x) = -(3 / 4 : ℝ)) ∧
    ¬ IsMacroSaturationEq C 0 {0} Ω u₀ v₀ := by
  intro C Ω u₀ v₀ u₁
  have hC := isAdmissiblePoreCell_centerSquarePoreCell
  have hΩ : IsOpen Ω := by
    rw [show Ω = ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-1 : ℝ) 1 from by
      ext x; simp [Ω]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hporo : ∫ _ in C.pore, (1 : ℝ) = 3 / 4 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← PoreCell.porosity_def,
      porosity_centerSquarePoreCell]
  have hp_zero : ∀ x, ∫ y in C.pore, doubleWellDeriv (u₀ 0 x y) = 0 := fun x ↦ by
    refine setIntegral_eq_zero_of_reflCoord0_solv 1 hC.measurableSet_pore (fun y ↦ ?_)
      (fun y _ ↦ ?_)
    · have hmem : ∀ z : ℝ^2, z ∈ C.pore ↔
          (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1) ∧
            ¬ ((1 / 4 : ℝ) ≤ z 0 ∧ z 0 ≤ 3 / 4 ∧ (1 / 4 : ℝ) ≤ z 1 ∧ z 1 ≤ 3 / 4) := fun z ↦
        ⟨fun hz ↦ ⟨⟨(hz.1 0).1, (hz.1 0).2⟩, ⟨(hz.1 1).1, (hz.1 1).2⟩, fun h ↦
          hz.2 fun i ↦ by fin_cases i <;> [exact ⟨h.1, h.2.1⟩; exact ⟨h.2.2.1, h.2.2.2⟩]⟩,
         fun ⟨h0, h1, hns⟩ ↦ ⟨fun i ↦ by fin_cases i <;> [exact h0; exact h1],
          fun hs ↦ hns ⟨(hs 0).1, (hs 0).2, (hs 1).1, (hs 1).2⟩⟩⟩
      rw [hmem, hmem, reflCoord0MeasEquivSolv_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.equiv_symm_apply]
      constructor <;> rintro ⟨⟨h0a, h0b⟩, h1, hs⟩ <;> refine ⟨⟨by linarith, by linarith⟩, h1,
        fun hb ↦ hs ⟨by linarith [hb.1], by linarith [hb.2.1], hb.2.2⟩⟩
    · have hsin : Real.sin (2 * Real.pi * ((reflCoord0MeasEquivSolv 1 y) 0)) =
          -Real.sin (2 * Real.pi * y 0) := by
        rw [reflCoord0MeasEquivSolv_apply]; simp [mul_sub, Real.sin_two_pi_sub]
      set d := (1 / 16 : ℝ) * Real.cos (x 0) * Real.sin (2 * Real.pi * y 0)
      have hu1 : u₀ 0 x (reflCoord0MeasEquivSolv 1 y) = 1 / 2 - d := by
        simp only [u₀, add_zero, hsin]; ring
      have hu2 : u₀ 0 x y = 1 / 2 + d := by simp only [u₀, add_zero]; ring
      rw [hu1, hu2, doubleWellDeriv_def, doubleWellDeriv_def]; ring
  have hcd_sp : ContDiff ℝ ∞ (Function.uncurry (u₀ 0)) := by
    rw [show Function.uncurry (u₀ 0) = fun p : ℝ^2 × ℝ^2 ↦
        (1 / 2 + 0 : ℝ) + ((1 / 16 : ℝ) * Real.cos (p.1 0)) * Real.sin (2 * Real.pi * p.2 0) from
      funext fun _ ↦ rfl]
    exact contDiff_const.add ((contDiff_const.mul (Real.contDiff_cos.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd))))
  have hpd_formula : ∀ i : Fin 2, ∀ z y : ℝ^2,
      partialDeriv i (fun w ↦ u₀ 0 w y) z =
        if i = 0 then -(1 / 16 : ℝ) * Real.sin (z 0) * Real.sin (2 * Real.pi * y 0) else 0 := by
    intro i z y
    have hfd : HasFDerivAt (fun w : ℝ^2 ↦ u₀ 0 w y)
        ((-(1 / 16 : ℝ) * Real.sin (z 0) * Real.sin (2 * Real.pi * y 0)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
      have hc := (Real.hasDerivAt_cos (z 0)).comp_hasFDerivAt z
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      refine ((hasFDerivAt_const (1 / 2 + 0 : ℝ) z).fun_add
        ((hc.const_mul (1 / 16 : ℝ)).mul_const (Real.sin (2 * Real.pi * y 0)))).congr_fderiv ?_
      ext v; simp; ring
    rw [partialDeriv_apply, hfd.fderiv]
    fin_cases i <;> simp
  have hdt_int : ∀ x : ℝ^2, deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) 0 = 3 / 4 := fun x ↦ by
    have hsin_cd : ContDiff ℝ ∞ (fun y : ℝ^2 ↦ Real.sin (2 * Real.pi * y 0)) :=
      Real.contDiff_sin.comp
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    have hint_sin : IntegrableOn (fun y : ℝ^2 ↦ (1 / 16 : ℝ) * Real.cos (x 0) *
        Real.sin (2 * Real.pi * y 0)) C.pore :=
      ((continuous_const.mul hsin_cd.continuous).continuousOn.integrableOn_compact
        (MeasureTheory.isCompact_unitCubeIcc 2)).mono_set hC.pore_subset
    have hfn : (fun s : ℝ ↦ ∫ y in C.pore, u₀ s x y) = fun s ↦
        (3 / 4 : ℝ) * (1 / 2 + s) + ∫ y in C.pore,
          (1 / 16 : ℝ) * Real.cos (x 0) * Real.sin (2 * Real.pi * y 0) := funext fun s ↦ by
      have hsum : (fun y : ℝ^2 ↦ u₀ s x y) = fun y ↦ (1 / 2 + s) * 1 +
          (1 / 16 : ℝ) * Real.cos (x 0) * Real.sin (2 * Real.pi * y 0) :=
        funext fun y ↦ by simp [u₀]
      rw [hsum, integral_add (integrableOn_const (volume_pore_ne_top_solv hC.pore_subset)) hint_sin,
        integral_const_mul, hporo, mul_comm (1 / 2 + s)]
    rw [hfn]
    exact (((hasDerivAt_const 0 (1 / 2 : ℝ)).add (hasDerivAt_id' 0)).const_mul (3 / 4 : ℝ)
      |>.add_const _).congr_deriv (by ring) |>.deriv
  have hdiv_zero : ∀ x : ℝ^2,
      spatialDiv (fun z ↦ ∫ y in C.pore, u₀ 0 z y • v₀ 0 z y) x = 0 := fun x ↦ by
    rw [show (fun z ↦ ∫ y in C.pore, u₀ 0 z y • v₀ 0 z y) = 0 from funext fun z ↦ by
      simp [v₀], TauCeti.PDE.spatialDiv_zero]
  have hL_u1 : ∀ x, fredholmPotentialFunctional C 1 1 (u₀ 0 x) (u₁ 0 x) = -(3 / 4 : ℝ) := by
    intro x
    have hcd_p2 : Continuous (fun z : ℝ^2 ↦ doubleWellSecondDeriv (u₀ 0 x z)) :=
      (contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul (hcd_sp.comp
        (contDiff_const.prodMk contDiff_id)))).add (contDiff_const.mul ((hcd_sp.comp
          (contDiff_const.prodMk contDiff_id)).pow 2)))).continuous
    have hint_p2 : IntegrableOn (fun z : ℝ^2 ↦ doubleWellSecondDeriv (u₀ 0 x z)) C.pore :=
      (hcd_p2.continuousOn.integrableOn_compact
        (MeasureTheory.isCompact_unitCubeIcc 2)).mono_set hC.pore_subset
    have hbd_p2 : ∀ z ∈ C.pore, doubleWellSecondDeriv (u₀ 0 x z) ≤ -(61 / 8 : ℝ) := fun z _ ↦ by
      have h1 : |Real.cos (x 0) * Real.sin (2 * Real.pi * z 0)| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (Real.cos (x 0)), abs_nonneg (Real.sin (2 * Real.pi * z 0)),
          Real.abs_cos_le_one (x 0), Real.abs_sin_le_one (2 * Real.pi * z 0)]
      have hsq := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      rw [one_pow] at hsq
      have heq : doubleWellSecondDeriv (u₀ 0 x z) =
          -8 + 96 * (1 / 256 : ℝ) * (Real.cos (x 0) * Real.sin (2 * Real.pi * z 0)) ^ 2 := by
        simp only [doubleWellSecondDeriv_def, u₀, add_zero]; ring
      nlinarith
    have hint_ne : ∫ z in C.pore, doubleWellSecondDeriv (u₀ 0 x z) ≠ 0 := by
      have hle : ∫ z in C.pore, doubleWellSecondDeriv (u₀ 0 x z) ≤
          ∫ _ in C.pore, (-(61 / 8 : ℝ)) :=
        setIntegral_mono_on hint_p2 (integrableOn_const (volume_pore_ne_top_solv hC.pore_subset))
          hC.measurableSet_pore hbd_p2
      have hc : ∫ _ in C.pore, (-(61 / 8 : ℝ)) = -(183 / 32 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, ← PoreCell.porosity_def,
          porosity_centerSquarePoreCell]; norm_num
      linarith
    rw [fredholmPotentialFunctional_apply, div_one, one_mul]
    simp only [u₁, integral_mul_const]
    rw [mul_comm (-(3 / 4 : ℝ)), ← mul_assoc, mul_inv_cancel₀ hint_ne, one_mul]
  refine ⟨hC, hΩ, fun x _ y _ ↦ ?_, hp_zero, fun x hx i ↦ ?_, ?_, fun y i ↦ ?_,
    fun x _ ↦ ?_, fun x _ ↦ ⟨?_, hL_u1 x⟩, fun hsat ↦ ?_⟩
  · have h1 : |Real.cos (x 0) * Real.sin (2 * Real.pi * y 0)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (Real.cos (x 0)), abs_nonneg (Real.sin (2 * Real.pi * y 0)),
        Real.abs_cos_le_one (x 0), Real.abs_sin_le_one (2 * Real.pi * y 0)]
    have h2 := abs_le.mp h1
    exact ⟨by dsimp [u₀]; linarith [h2.1], by dsimp [u₀]; linarith [h2.2]⟩
  · exact fredholmPotentialFunctional_spatialGrad_eq_zero hC.pore_subset hC.measurableSet_pore hΩ
      (hcd_sp.contDiffOn.of_le (by simp)) (fun z _ ↦ hp_zero z) hx i
  · let x₁ : ℝ^2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
    let x₂ : ℝ^2 := 0
    let y₀ : ℝ^2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 4, 1 / 8]
    have hsin1_pos : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hsin2 : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hx1 : x₁ 0 = 1 / 2 := by norm_num [x₁]
    have hx2 : x₂ 0 = 0 := by norm_num [x₂]
    have hy0 : y₀ 0 = 1 / 4 := by norm_num [y₀]
    refine ⟨x₁, fun i ↦ by fin_cases i <;> norm_num [x₁],
      x₂, fun i ↦ by fin_cases i <;> norm_num [x₂], y₀, ?_, ?_, ?_⟩
    · refine ⟨MeasureTheory.mem_unitCubeIcc_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y₀],
        fun hs ↦ ?_⟩
      have h1 := (hs 1).1; norm_num [y₀] at h1
    · rw [hpd_formula 0 x₁ y₀, hx1, hy0, hsin2]
      dsimp only [↓reduceIte]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hsin1_pos.ne') one_ne_zero
    · rw [hpd_formula 0 x₁ y₀, hpd_formula 0 x₂ y₀, hx1, hx2, hy0, hsin2, Real.sin_zero]
      intro h
      simp only [↓reduceIte, mul_one, mul_zero] at h
      exact absurd h (mul_ne_zero (by norm_num) hsin1_pos.ne')
  · simp_rw [hdt_int, hdiv_zero, add_zero, hpd_formula i]
    fin_cases i
    · refine setIntegral_eq_zero_of_reflCoord0_solv 0 hΩ.measurableSet (fun x ↦ ?_) (fun x _ ↦ ?_)
      · simp only [Ω, Set.mem_ofPred_eq, Fin.forall_fin_two, reflCoord0MeasEquivSolv_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.equiv_symm_apply, zero_sub,
          Set.mem_Ioo]
        exact ⟨fun ⟨⟨a, b⟩, h1⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩,
          fun ⟨⟨a, b⟩, h1⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩⟩
      · rw [reflCoord0MeasEquivSolv_apply]; simp [Real.sin_neg]
    · simp
  · rw [hdt_int x, hdiv_zero x, hL_u1 x]; norm_num
  · rw [hdt_int x, hdiv_zero x]; norm_num
  · have hx0 : (0 : ℝ^2) ∈ Ω := fun _ ↦ ⟨by norm_num, by norm_num⟩
    have heq := ((isMacroSaturationEq_zero_iff_integral hC).mp hsat 0 (Set.mem_singleton 0) 0 hx0)
    rw [hdt_int 0, hdiv_zero 0] at heq
    norm_num at heq

end SolvabilityEquivalenceAndCounterexample

end Papers.arxiv_2306_17644
