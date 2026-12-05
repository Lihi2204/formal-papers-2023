module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IntervalHeat.Modes
public import Papers.arxiv_2303_12522.HigherDimIdentity
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counterexamples for Source Discrepancies (`arXiv:2303.12522`)

This file gives formal Lean 4 counterexamples on genuine Sobolev and classical PDE carriers
witnessing the three mathematical discrepancies documented under `## Formalization Notes` in
`Papers/arxiv-2303.12522/README.md` for `main.tex`:

* `Papers.«arxiv-2303.12522».erratum_section5_missing_abs_mu`: at `main.tex` lines 684, 690, and
  697 (Section 5, proof of Theorem 5.1), the upper bounds stated for `I₁`, `I₂`, and `I₃` omit
  absolute-value bars around `μ` (`2 μ ...` and `μ ...` instead of `2 |μ| ...` and `|μ| ...`),
  causing all three claimed inequalities to fail when `μ < 0` even for smooth positive
  `θ₁, θ₂ ∈ H¹(a, b)` and `u_{1,t}, u_t ∈ H¹₀(a, b)`.
* `Papers.«arxiv-2303.12522».erratum_section6_eq_dim_heat_laplacian`: at `main.tex` line 732
  (Section 6, `\label{eq_dim}`), the higher-dimensional entropy equation prints `θ_t - θ_{xx}`
  instead of `θ_t - Δθ`; a smooth periodic and homogeneous Neumann/Dirichlet solution in
  dimension `d = 2` satisfies `\eqref{eq_dim}` with `Δθ` while failing `θ_t - θ_{x₀ x₀} =
  μ θ div(u_t)`.
* `Papers.«arxiv-2303.12522».erratum_section6_dirichlet_neumann_boundary_terms`: at `main.tex`
  lines 726–761 (Section 6 Proposition), even after repairing `θ_{xx} → Δθ`, the Fisher identity
  fails under homogeneous Dirichlet boundary conditions on `u` and homogeneous Neumann boundary
  conditions on `θ` due to dropped boundary integrals (`main.tex` lines 756–759), as witnessed by
  an explicit 2D classical wave/constant-temperature solution on `[0, 1]²`.

## Source correspondence

* `main.tex`:
  * Lines 684, 690, 697 (Section 5, `I₁`, `I₂`, `I₃` bounds): `erratum_section5_missing_abs_mu`.
  * Line 732 (Section 6, `\label{eq_dim}`): `erratum_section6_eq_dim_heat_laplacian`.
  * Lines 726–761 (Section 6 Proposition):
    `erratum_section6_dirichlet_neumann_boundary_terms`.

## Formalization notes

* See `## Formalization Notes` in `Papers/arxiv-2303.12522/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma intervalIntegral_eq_setIntegral_Ioo_er {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- Counterexample witnessing that the intermediate bounds on `I₁`, `I₂`, and `I₃` at
`main.tex` lines 684, 690, and 697 fail as written when `μ < 0` because absolute-value bars
around `μ` are omitted, even for smooth strictly positive temperatures `θ₁, θ₂ ∈ H¹(0, 1)` and
velocities `u_{1,t}, u_t ∈ H¹₀(0, 1)`. -/
theorem erratum_section5_missing_abs_mu :
    let a : ℝ := 0
    let b : ℝ := 1
    let hab : a < b := by norm_num
    ∃ (μ : ℝ)
      (θ₁ θ₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (u_t₁ u_t₂ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (∀ x : Icc a b, 1 ≤ W1p.intervalRepresentativeL hab θ₁ x) ∧
      (∀ x : Icc a b, 1 ≤ W1p.intervalRepresentativeL hab θ₂ x) ∧
      (2 * μ * ‖W1p.intervalRepresentativeL hab u_t₁.1‖ *
          ‖W1p.value (θ₁ - θ₂)‖ * ‖W1p.gradient (θ₁ - θ₂)‖ <
        -2 * μ * ∫ x in a..b,
          (W1p.value (θ₁ - θ₂) : ℝ → ℝ) x * (W1p.gradient (θ₁ - θ₂) : ℝ → ℝ) x *
            (W1p.value u_t₁.1 : ℝ → ℝ) x) ∧
      (μ * ‖W1p.intervalRepresentativeL hab (θ₁ - θ₂)‖ *
          ‖W1p.value (u_t₁ - u_t₂).1‖ * ‖W1p.gradient θ₂‖ <
        -μ * ∫ x in a..b,
          (W1p.value (u_t₁ - u_t₂).1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x *
            (W1p.value (θ₁ - θ₂) : ℝ → ℝ) x) ∧
      (μ * ‖W1p.intervalRepresentativeL hab θ₂‖ *
          ‖W1p.value (u_t₁ - u_t₂).1‖ * ‖W1p.gradient (θ₁ - θ₂)‖ <
        -μ * ∫ x in a..b,
          (W1p.value (u_t₁ - u_t₂).1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x *
            (W1p.gradient (θ₁ - θ₂) : ℝ → ℝ) x) := by
  dsimp only
  have hab : (0 : ℝ) < 1 := by norm_num
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  let θ : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    W1p.intervalCoord + W1p.const 1
  let θ₁ : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := (2 : ℝ) • θ
  let θ₂ : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := θ
  let v : W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := intervalSineW1p0 hab 0
  let u_t₁ : W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := v
  let u_t₂ : W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := 0
  have hθ_sub : θ₁ - θ₂ = θ := by dsimp only [θ₁, θ₂]; rw [two_smul, add_sub_cancel_right]
  have hv_sub : u_t₁ - u_t₂ = v := sub_zero v
  have hrep_θ : ∀ x : Icc (0 : ℝ) 1, W1p.intervalRepresentativeL hab θ x = x.1 + 1 := fun x ↦ by
    dsimp only [θ]
    rw [map_add, ContinuousMap.add_apply, W1p.intervalRepresentativeL_intervalCoord,
      W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]
  have hrep_θ₁ : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL hab θ₁ x = 2 * (x.1 + 1) := fun x ↦ by
    dsimp only [θ₁]
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hrep_θ]
  have hθ_val : (W1p.value θ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x + 1 := by
    filter_upwards [W1p.value_add_const_ae (p := 2) W1p.intervalCoord 1,
      W1p.value_intervalCoord (a := 0) (b := 1) (p := 2)] with x h1 h2
    exact h1.trans (by rw [h2])
  have hθ_grad : (W1p.gradient θ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ 1 := by
    dsimp only [θ]
    rw [W1p.gradient_add_const]
    exact W1p.gradient_intervalCoord
  have hv_val : (W1p.value v.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      intervalSineMode 0 1 0 :=
    value_intervalSineW1p0_ae hab 0
  let f : ℝ → ℝ := fun x ↦ (x + 1) * intervalSineMode 0 1 0 x
  have hf_cont : Continuous f :=
    (continuous_id.add continuous_const).mul (contDiff_intervalSineMode 0 1 0).continuous
  have hf_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx ↦ by
    dsimp only [f]
    refine mul_nonneg (by linarith [hx.1]) ?_
    rw [intervalSineMode_apply]
    refine mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · have : 0 ≤ π := Real.pi_pos.le; nlinarith [hx.1]
    · have : 0 ≤ π := Real.pi_pos.le
      calc (((0 + 1 : ℕ) : ℝ) * π * (x - 0) / (1 - 0)) = π * x := by ring
        _ ≤ π * 1 := mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
        _ = π := mul_one _
  have hf_pos : 0 < ∫ x in (0 : ℝ)..1, f x := by
    refine intervalIntegral.integral_pos hab hf_cont.continuousOn
      (fun x hx ↦ hf_nn x (Ioc_subset_Icc_self hx)) ⟨1 / 2, by norm_num, ?_⟩
    dsimp only [f]
    rw [intervalSineMode_apply]
    have harg : (((0 + 1 : ℕ) : ℝ) * π * (1 / 2 - 0) / (1 - 0)) = π / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    positivity
  have hI_pos : 0 < ∫ x in (0 : ℝ)..1,
      (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value v.1 : ℝ → ℝ) x := by
    have heq : ∫ x in (0 : ℝ)..1,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value v.1 : ℝ → ℝ) x =
        ∫ x in (0 : ℝ)..1, f x := by
      rw [intervalIntegral_eq_setIntegral_Ioo_er hab.le,
        intervalIntegral_eq_setIntegral_Ioo_er hab.le]
      refine integral_congr_ae ?_
      filter_upwards [hθ_val, hθ_grad, hv_val] with x hx1 hx2 hx3
      dsimp only [f]; rw [hx1, hx2, hx3, mul_one]
    rwa [heq]
  have hI2_eq : (∫ x in (0 : ℝ)..1,
        (W1p.value v.1 : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x) =
      ∫ x in (0 : ℝ)..1,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value v.1 : ℝ → ℝ) x := by
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hI3_eq : (∫ x in (0 : ℝ)..1,
        (W1p.value v.1 : ℝ → ℝ) x * (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x) =
      ∫ x in (0 : ℝ)..1,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value v.1 : ℝ → ℝ) x := by
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  refine ⟨-1, θ₁, θ₂, u_t₁, u_t₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hrep_θ₁]; linarith [x.2.1]
  · intro x; dsimp only [θ₂]; rw [hrep_θ]; linarith [x.2.1]
  · rw [hθ_sub]
    have h1 : 2 * (-1 : ℝ) * ‖W1p.intervalRepresentativeL hab u_t₁.1‖ *
        ‖W1p.value θ‖ * ‖W1p.gradient θ‖ ≤ 0 := by
      have hnn : 0 ≤ ‖W1p.intervalRepresentativeL hab u_t₁.1‖ *
          ‖W1p.value θ‖ * ‖W1p.gradient θ‖ := by positivity
      linarith
    have h2 : 0 < -2 * (-1 : ℝ) * ∫ x in (0 : ℝ)..1,
        (W1p.value θ : ℝ → ℝ) x * (W1p.gradient θ : ℝ → ℝ) x * (W1p.value u_t₁.1 : ℝ → ℝ) x := by
      dsimp only [u_t₁]; linarith [hI_pos]
    exact h1.trans_lt h2
  · rw [hθ_sub, hv_sub]
    have h1 : (-1 : ℝ) * ‖W1p.intervalRepresentativeL hab θ‖ *
        ‖W1p.value v.1‖ * ‖W1p.gradient θ₂‖ ≤ 0 := by
      have hnn : 0 ≤ ‖W1p.intervalRepresentativeL hab θ‖ *
          ‖W1p.value v.1‖ * ‖W1p.gradient θ₂‖ := by positivity
      linarith
    have h2 : 0 < -(-1 : ℝ) * ∫ x in (0 : ℝ)..1,
        (W1p.value v.1 : ℝ → ℝ) x * (W1p.gradient θ₂ : ℝ → ℝ) x *
          (W1p.value θ : ℝ → ℝ) x := by
      dsimp only [θ₂]; rw [hI2_eq]; linarith [hI_pos]
    exact h1.trans_lt h2
  · rw [hθ_sub, hv_sub]
    have h1 : (-1 : ℝ) * ‖W1p.intervalRepresentativeL hab θ₂‖ *
        ‖W1p.value v.1‖ * ‖W1p.gradient θ‖ ≤ 0 := by
      have hnn : 0 ≤ ‖W1p.intervalRepresentativeL hab θ₂‖ *
          ‖W1p.value v.1‖ * ‖W1p.gradient θ‖ := by positivity
      linarith
    have h2 : 0 < -(-1 : ℝ) * ∫ x in (0 : ℝ)..1,
        (W1p.value v.1 : ℝ → ℝ) x * (W1p.value θ₂ : ℝ → ℝ) x *
          (W1p.gradient θ : ℝ → ℝ) x := by
      dsimp only [θ₂]; rw [hI3_eq]; linarith [hI_pos]
    exact h1.trans_lt h2

/-- Counterexample witnessing that the Section 6 higher-dimensional system (`\label{eq_dim}`,
`main.tex` line 732) writes `θ_t - θ_{xx}` instead of `θ_t - Δθ`: on the unit square
`[0, 1]² ⊂ ℝ²`, a smooth strictly positive temperature mode `θ(t, x) = 3 + exp(-(2π)² t)
cos(2π x₁)` with `u ≡ 0` and `μ = 0` satisfies `IsPeriodicSmoothSolutionND` (with `Δθ`),
homogeneous Dirichlet boundary conditions for `u`, and homogeneous Neumann boundary conditions
for `θ`, yet violates `θ_t - ∂²_{x₀} θ = μ θ div(u_t)` at `(t, x) = (0, 0)`. -/
theorem erratum_section6_eq_dim_heat_laplacian :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let T : ℝ := 1
    let μ : ℝ := 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let θ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
      3 + Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * x 1)
    IsPeriodicSmoothSolutionND a b T μ u θ ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ boxSet a b, ∀ i : Fin 2, x i = a i ∨ x i = b i →
        coordDeriv (fun y ↦ θ t y) i x = 0) ∧
      deriv (fun s ↦ θ s 0) 0 - coordDeriv (coordDeriv (fun y ↦ θ 0 y) 0) 0 0 ≠
        μ * θ 0 0 * spatialDiv (fun y ↦ deriv (fun s ↦ u s y) 0) 0 := by
  dsimp only
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let θ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    3 + Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * x 1)
  have hθ_cont3 : ContDiff ℝ 3 (Function.uncurry θ) := by
    have heq : Function.uncurry θ = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (3 : ℝ) + Real.exp (-(2 * π) ^ 2 * p.1) * Real.cos (2 * π * euclidCoordCLM 1 p.2) := by
      ext p; dsimp only [Function.uncurry, θ]; rw [euclidCoordCLM_apply]
    rw [heq]
    refine contDiff_const.add ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul
        ((euclidCoordCLM 1).contDiff.comp contDiff_snd))))
  have hθ_fderiv : ∀ t y, fderiv ℝ (fun z ↦ θ t z) y =
      (-(2 * π) * Real.exp (-(2 * π) ^ 2 * t) * Real.sin (2 * π * y 1)) •
        euclidCoordCLM 1 := fun t y ↦ by
    have hcoord : HasFDerivAt (euclidCoordCLM 1) (euclidCoordCLM 1) y :=
      (euclidCoordCLM 1).hasFDerivAt
    have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * z 1)
        ((2 * π : ℝ) • euclidCoordCLM 1) y := by
      simpa [euclidCoordCLM_apply] using hcoord.const_mul (2 * π)
    have hcos : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * π * z 1))
        ((-Real.sin (2 * π * y 1)) • ((2 * π : ℝ) • euclidCoordCLM 1)) y :=
      (Real.hasDerivAt_cos _).comp_hasFDerivAt y harg
    have hmul := (hcos.const_mul (Real.exp (-(2 * π) ^ 2 * t))).const_add (3 : ℝ)
    convert hmul.fderiv using 1
    ext v; simp only [smul_apply, smul_eq_mul, euclidCoordCLM_apply]; ring
  have hcd0 : ∀ t y, coordDeriv (fun z ↦ θ t z) 0 y = 0 := fun t y ↦ by
    rw [coordDeriv_def, hθ_fderiv]
    simp [EuclideanSpace.single]
  have hcd1 : ∀ t y, coordDeriv (fun z ↦ θ t z) 1 y =
      -(2 * π) * Real.exp (-(2 * π) ^ 2 * t) * Real.sin (2 * π * y 1) := fun t y ↦ by
    rw [coordDeriv_def, hθ_fderiv]
    simp [EuclideanSpace.single]
  have hcd1_fderiv : ∀ t y, fderiv ℝ (coordDeriv (fun z ↦ θ t z) 1) y =
      (-(2 * π) ^ 2 * Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * y 1)) •
        euclidCoordCLM 1 := fun t y ↦ by
    have heq : coordDeriv (fun z ↦ θ t z) 1 = fun z ↦
        -(2 * π) * Real.exp (-(2 * π) ^ 2 * t) * Real.sin (2 * π * z 1) := funext (hcd1 t)
    rw [heq]
    have harg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * z 1)
        ((2 * π : ℝ) • euclidCoordCLM 1) y := by
      simpa [euclidCoordCLM_apply] using (euclidCoordCLM 1).hasFDerivAt.const_mul (2 * π)
    have hsin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * π * z 1))
        ((Real.cos (2 * π * y 1)) • ((2 * π : ℝ) • euclidCoordCLM 1)) y :=
      (Real.hasDerivAt_sin _).comp_hasFDerivAt y harg
    convert (hsin.const_mul (-(2 * π) * Real.exp (-(2 * π) ^ 2 * t))).fderiv using 1
    ext v; simp only [smul_apply, smul_eq_mul, euclidCoordCLM_apply]; ring
  have hcd_cd : ∀ t y (i j : Fin 2), coordDeriv (coordDeriv (fun z ↦ θ t z) i) j y =
      if i = 1 ∧ j = 1 then
        -(2 * π) ^ 2 * Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * y 1)
      else 0 := fun t y i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj
      rw [coordDeriv_def, show coordDeriv (fun z ↦ θ t z) 0 = 0 from funext (hcd0 t)]
      simp
    · have hj1 : j = 1 := by omega
      subst hi hj1
      rw [coordDeriv_def, show coordDeriv (fun z ↦ θ t z) 0 = 0 from funext (hcd0 t)]
      simp
    · have hi1 : i = 1 := by omega
      subst hi1 hj
      rw [coordDeriv_def, hcd1_fderiv]
      simp [EuclideanSpace.single]
    · have hi1 : i = 1 := by omega
      have hj1 : j = 1 := by omega
      subst hi1 hj1
      rw [coordDeriv_def, hcd1_fderiv]
      simp [EuclideanSpace.single]
  have hlap : ∀ t x, spatialLaplacian (fun z ↦ θ t z) x =
      -(2 * π) ^ 2 * Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * x 1) := fun t x ↦ by
    rw [spatialLaplacian_def, Fin.sum_univ_two]
    have hfun0 : coordDeriv (fun z ↦ θ t z) 0 =
        fun y ↦ fderiv ℝ (fun z ↦ θ t z) y (EuclideanSpace.single 0 1) :=
      funext fun y ↦ coordDeriv_def _ _ y
    have hfun1 : coordDeriv (fun z ↦ θ t z) 1 =
        fun y ↦ fderiv ℝ (fun z ↦ θ t z) y (EuclideanSpace.single 1 1) :=
      funext fun y ↦ coordDeriv_def _ _ y
    have e0 := hcd_cd t x 0 0
    rw [coordDeriv_def, hfun0, ite_eq_right (by decide)] at e0
    have e1 := hcd_cd t x 1 1
    rw [coordDeriv_def, hfun1, ite_eq_left ⟨rfl, rfl⟩] at e1
    rw [e0, e1, zero_add]
  have hdt : ∀ t x, deriv (fun s ↦ θ s x) t =
      -(2 * π) ^ 2 * Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * x 1) := fun t x ↦ by
    have harg : HasDerivAt (fun s ↦ -(2 * π) ^ 2 * s) (-(2 * π) ^ 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-(2 * π) ^ 2)
    have hexp := (Real.hasDerivAt_exp _).comp t harg
    have hd := ((hexp.mul_const (Real.cos (2 * π * x 1))).const_add (3 : ℝ)).deriv
    exact hd.trans (by ring)
  have hper_1d : ∀ (F : ℝ → ℝ), F 0 = F 1 →
      IsPeriodicOnBox a b (fun x : EuclideanSpace ℝ (Fin 2) ↦ F (x 1)) := by
    intro F hF
    rw [isPeriodicOnBox_def]
    intro i x
    by_cases hi : i = 0
    · subst hi; rfl
    · have hi1 : i = 1 := by omega
      subst hi1; simp only [a, b]; exact hF
  refine ⟨⟨⟨contDiff_const, hθ_cont3.of_le (by norm_num), ?_, ?_, ?_⟩, hθ_cont3, ?_⟩, ?_, ?_⟩
  · intro t ht x _
    have hexp_pos : 0 < Real.exp (-(2 * π) ^ 2 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-(2 * π) ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1, sq_nonneg (2 * π)])
    have hcos_ge : -1 ≤ Real.cos (2 * π * x 1) := Real.neg_one_le_cos _
    have hprod_ge : -1 ≤ Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * x 1) := by
      nlinarith [hexp_pos, hexp_le, hcos_ge]
    dsimp only [θ]; linarith
  · intro t _ x _ i
    dsimp only [u]
    rw [spatialLaplacian_def, iteratedDeriv_const]
    have hf0 : ∀ y, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) y = 0 :=
      fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
    simp [hf0]
  · intro t _ x _
    dsimp only [u]
    rw [hdt t x, hlap t x, spatialDiv_def]
    simp [(hasFDerivAt_const _ x).fderiv]
  · intro t _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hper_1d (fun r ↦ 3 + Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * r))
        (by simp [Real.cos_two_pi])
    · intro i
      by_cases hi : i = 0
      · subst hi
        rw [show (fun x ↦ θ t x) = fun z ↦ θ t z from rfl]
        rw [show coordDeriv (fun z ↦ θ t z) 0 = fun _ ↦ 0 from funext (hcd0 t)]
        exact fun _ _ ↦ rfl
      · have hi1 : i = 1 := by omega
        subst hi1
        rw [show (fun x ↦ θ t x) = fun z ↦ θ t z from rfl]
        rw [show coordDeriv (fun z ↦ θ t z) 1 = fun y ↦
            -(2 * π) * Real.exp (-(2 * π) ^ 2 * t) * Real.sin (2 * π * y 1) from funext (hcd1 t)]
        exact hper_1d (fun r ↦ -(2 * π) * Real.exp (-(2 * π) ^ 2 * t) * Real.sin (2 * π * r))
          (by simp [Real.sin_two_pi])
    · intro i j
      rw [show (fun x ↦ θ t x) = fun z ↦ θ t z from rfl]
      rw [show coordDeriv (coordDeriv (fun z ↦ θ t z) i) j = fun y ↦
          if i = 1 ∧ j = 1 then
            -(2 * π) ^ 2 * Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * y 1)
          else 0 from funext fun y ↦ hcd_cd t y i j]
      by_cases hij : i = 1 ∧ j = 1
      · simp only [hij, and_self, ↓reduceIte]
        exact hper_1d
          (fun r ↦ -(2 * π) ^ 2 * Real.exp (-(2 * π) ^ 2 * t) * Real.cos (2 * π * r))
          (by simp [Real.cos_two_pi])
      · simp only [hij, ↓reduceIte]
        exact fun _ _ ↦ rfl
    · intro _ _ _; simp
    · intro k i _ _
      dsimp only [u]
      have hf0 : ∀ y, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) y = 0 :=
        fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
      simp [coordDeriv_def, hf0]
    · intro k i _ _
      dsimp only [u]
      have hf0 : ∀ y, fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) y = 0 :=
        fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
      simp [coordDeriv_def, hf0]
    · intro k i j _ _
      dsimp only [u]
      have h0k : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)) k) =
          fun _ ↦ 0 := rfl
      have hf0 : coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) i = 0 := by
        ext y; rw [coordDeriv_def]; simp [(hasFDerivAt_const (0 : ℝ) y).fderiv]
      rw [h0k, hf0]; simp [coordDeriv_def]
  · intro t _ x _ i hbc
    by_cases hi : i = 0
    · subst hi; exact hcd0 t x
    · have hi1 : i = 1 := by omega
      subst hi1
      rw [show (fun y ↦ θ t y) = fun z ↦ θ t z from rfl, hcd1 t x]
      rcases hbc with ha1 | hb1
      · simp [ha1]
      · simp [hb1, Real.sin_two_pi]
  · rw [hdt 0 0, hcd_cd 0 0 0 0]
    simp only [zero_ne_one, false_and, ↓reduceIte, sub_zero, mul_zero, zero_mul,
      PiLp.zero_apply, Real.cos_zero, mul_one, Real.exp_zero, ne_eq]
    have hpi : (0 : ℝ) < 2 * π := by positivity
    nlinarith [sq_pos_of_pos hpi]

private lemma integral_boxSet_two_prod (f₀ f₁ : ℝ → ℝ) :
    ∫ x in boxSet (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)), f₀ (x 0) * f₁ (x 1) =
      (∫ x₀ in (0 : ℝ)..1, f₀ x₀) * (∫ x₁ in (0 : ℝ)..1, f₁ x₁) := by
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hbox_eq : boxSet a b =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.pi univ (fun j ↦ Icc (a j) (b j)) := by
    ext x
    rw [boxSet_def]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin 2)
  have hemb : MeasurableEmbedding (@WithLp.ofLp 2 (Fin 2 → ℝ)) :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).toMeasurableEquiv.measurableEmbedding
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₀ (x 0) * f₁ (x 1)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        f₀ (WithLp.ofLp x 0) * f₁ (WithLp.ofLp x 1) := rfl
  rw [hbox_eq, heq, hmp.setIntegral_preimage_emb hemb
    (fun z : Fin 2 → ℝ ↦ f₀ (z 0) * f₁ (z 1)) (Set.pi univ fun j ↦ Icc (a j) (b j))]
  have hpi_vol : (volume : Measure (Fin 2 → ℝ)).restrict
      (Set.pi univ (fun j ↦ Icc (a j) (b j))) =
      Measure.pi (fun j : Fin 2 ↦ volume.restrict (Icc (a j) (b j))) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let f : Fin 2 → ℝ → ℝ := Fin.cons f₀ (Fin.cons f₁ finZeroElim)
  have hprod : (fun z : Fin 2 → ℝ ↦ f₀ (z 0) * f₁ (z 1)) =
      fun z : Fin 2 → ℝ ↦ ∏ i : Fin 2, f i (z i) := by
    ext z; rw [Fin.prod_univ_two]; rfl
  rw [hpi_vol, hprod, MeasureTheory.integral_fin_nat_prod_eq_prod f, Fin.prod_univ_two]
  simp only [f, Fin.cons_zero, Fin.cons_one, a, b, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_cos_3pi_sin_4pi :
    ∫ r in (0 : ℝ)..1, Real.cos (3 * π * r) * Real.sin (4 * π * r) = 8 / (7 * π) := by
  let F : ℝ → ℝ := fun r ↦ -(Real.cos (7 * π * r) / (14 * π) + Real.cos (π * r) / (2 * π))
  have hF : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (3 * π * r) * Real.sin (4 * π * r)) r := fun r _ ↦ by
    have h7 : HasDerivAt (fun x ↦ Real.cos (7 * π * x) / (14 * π))
        (-Real.sin (7 * π * r) * (7 * π) / (14 * π)) r := by
      have harg : HasDerivAt (fun x ↦ 7 * π * x) (7 * π) r := by
        simpa using (hasDerivAt_id' r).const_mul (7 * π)
      exact ((Real.hasDerivAt_cos _).comp r harg).div_const (14 * π)
    have h1 : HasDerivAt (fun x ↦ Real.cos (π * x) / (2 * π))
        (-Real.sin (π * r) * π / (2 * π)) r := by
      have harg : HasDerivAt (fun x ↦ π * x) π r := by
        simpa using (hasDerivAt_id' r).const_mul π
      exact ((Real.hasDerivAt_cos _).comp r harg).div_const (2 * π)
    have hid : Real.sin (7 * π * r) + Real.sin (π * r) =
        2 * Real.cos (3 * π * r) * Real.sin (4 * π * r) := by
      rw [show 7 * π * r = 4 * π * r + 3 * π * r by ring,
        show π * r = 4 * π * r - 3 * π * r by ring, Real.sin_add, Real.sin_sub]
      ring
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hval : -(-Real.sin (7 * π * r) * (7 * π) / (14 * π) +
          -Real.sin (π * r) * π / (2 * π)) =
        Real.cos (3 * π * r) * Real.sin (4 * π * r) := by
      calc -(-Real.sin (7 * π * r) * (7 * π) / (14 * π) + -Real.sin (π * r) * π / (2 * π))
          = (Real.sin (7 * π * r) + Real.sin (π * r)) / 2 := by field_simp [hpi]; ring
        _ = Real.cos (3 * π * r) * Real.sin (4 * π * r) := by linarith [hid]
    exact (h7.add h1).neg.congr_deriv hval
  have hc : Continuous (fun r ↦ Real.cos (3 * π * r) * Real.sin (4 * π * r)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 1)]
  have hcos7 : Real.cos (7 * π * 1) = -1 := by
    rw [mul_one, show (7 : ℝ) * π = ((7 : ℕ) : ℝ) * π by norm_num, Real.cos_nat_mul_pi]
    norm_num
  have hcos1 : Real.cos (π * 1) = -1 := by rw [mul_one, Real.cos_pi]
  dsimp only [F]
  rw [hcos7, hcos1, mul_zero, mul_zero, Real.cos_zero]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma integral_sin_3pi_cos_4pi :
    ∫ r in (0 : ℝ)..1, Real.sin (3 * π * r) * Real.cos (4 * π * r) = -6 / (7 * π) := by
  let F : ℝ → ℝ := fun r ↦ -(Real.cos (7 * π * r) / (14 * π) - Real.cos (π * r) / (2 * π))
  have hF : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sin (3 * π * r) * Real.cos (4 * π * r)) r := fun r _ ↦ by
    have h7 : HasDerivAt (fun x ↦ Real.cos (7 * π * x) / (14 * π))
        (-Real.sin (7 * π * r) * (7 * π) / (14 * π)) r := by
      have harg : HasDerivAt (fun x ↦ 7 * π * x) (7 * π) r := by
        simpa using (hasDerivAt_id' r).const_mul (7 * π)
      exact ((Real.hasDerivAt_cos _).comp r harg).div_const (14 * π)
    have h1 : HasDerivAt (fun x ↦ Real.cos (π * x) / (2 * π))
        (-Real.sin (π * r) * π / (2 * π)) r := by
      have harg : HasDerivAt (fun x ↦ π * x) π r := by
        simpa using (hasDerivAt_id' r).const_mul π
      exact ((Real.hasDerivAt_cos _).comp r harg).div_const (2 * π)
    have hid : Real.sin (7 * π * r) - Real.sin (π * r) =
        2 * Real.sin (3 * π * r) * Real.cos (4 * π * r) := by
      rw [show 7 * π * r = 4 * π * r + 3 * π * r by ring,
        show π * r = 4 * π * r - 3 * π * r by ring, Real.sin_add, Real.sin_sub]
      ring
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hval : -(-Real.sin (7 * π * r) * (7 * π) / (14 * π) -
          -Real.sin (π * r) * π / (2 * π)) =
        Real.sin (3 * π * r) * Real.cos (4 * π * r) := by
      calc -(-Real.sin (7 * π * r) * (7 * π) / (14 * π) - -Real.sin (π * r) * π / (2 * π))
          = (Real.sin (7 * π * r) - Real.sin (π * r)) / 2 := by field_simp [hpi]; ring
        _ = Real.sin (3 * π * r) * Real.cos (4 * π * r) := by linarith [hid]
    exact (h7.sub h1).neg.congr_deriv hval
  have hc : Continuous (fun r ↦ Real.sin (3 * π * r) * Real.cos (4 * π * r)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable 0 1)]
  have hcos7 : Real.cos (7 * π * 1) = -1 := by
    rw [mul_one, show (7 : ℝ) * π = ((7 : ℕ) : ℝ) * π by norm_num, Real.cos_nat_mul_pi]
    norm_num
  have hcos1 : Real.cos (π * 1) = -1 := by rw [mul_one, Real.cos_pi]
  dsimp only [F]
  rw [hcos7, hcos1, mul_zero, mul_zero, Real.cos_zero]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma hasDerivAt_sin_mul_er (c r : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (c * x)) (c * Real.cos (c * r)) r := by
  have harg : HasDerivAt (fun x ↦ c * x) c r := by simpa using (hasDerivAt_id' r).const_mul c
  exact ((Real.hasDerivAt_sin (c * r)).comp r harg).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul_er (c r : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (c * x)) (-c * Real.sin (c * r)) r := by
  have harg : HasDerivAt (fun x ↦ c * x) c r := by simpa using (hasDerivAt_id' r).const_mul c
  exact ((Real.hasDerivAt_cos (c * r)).comp r harg).congr_deriv (by ring)

private lemma hasFDerivAt_sep2 (f g : ℝ → ℝ) {f' g' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1))
      ((f' (x 0) * g (x 1)) • euclidCoordCLM 0 +
        (f (x 0) * g' (x 1)) • euclidCoordCLM 1) x := by
  have h0' : HasDerivAt f (f' (x 0)) (euclidCoordCLM 0 x) := by
    rw [euclidCoordCLM_apply]; exact hf (x 0)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0))
      (f' (x 0) • euclidCoordCLM 0) x := by
    convert h0'.comp_hasFDerivAt x (euclidCoordCLM 0).hasFDerivAt using 1
    ext v; simp [euclidCoordCLM_apply]
  have h1' : HasDerivAt g (g' (x 1)) (euclidCoordCLM 1 x) := by
    rw [euclidCoordCLM_apply]; exact hg (x 1)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 1))
      (g' (x 1) • euclidCoordCLM 1) x := by
    convert h1'.comp_hasFDerivAt x (euclidCoordCLM 1).hasFDerivAt using 1
    ext v; simp [euclidCoordCLM_apply]
  convert h0.mul h1 using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, euclidCoordCLM_apply]
  ring

private lemma coordDeriv_sep2 (f g : ℝ → ℝ) {f' g' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r) (i : Fin 2) :
    coordDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1)) i =
      if i = 0 then fun x ↦ f' (x 0) * g (x 1) else fun x ↦ f (x 0) * g' (x 1) := by
  ext x
  rw [coordDeriv_def, (hasFDerivAt_sep2 f g hf hg x).fderiv]
  by_cases hi : i = 0
  · subst hi; simp [EuclideanSpace.single]
  · have hi1 : i = 1 := by omega
    subst hi1; simp [EuclideanSpace.single]

private lemma laplacian_scale_sin_er (α c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦
        α * (Real.sin (c₀ * y 0) * Real.sin (c₁ * y 1))) x =
      -(c₀ ^ 2 + c₁ ^ 2) * (α * (Real.sin (c₀ * x 0) * Real.sin (c₁ * x 1))) := by
  have hf : ∀ r, HasDerivAt (fun z ↦ α * Real.sin (c₀ * z))
      (α * c₀ * Real.cos (c₀ * r)) r := fun r ↦ by
    convert (hasDerivAt_sin_mul_er c₀ r).const_mul α using 1; ring
  have hg : ∀ r, HasDerivAt (fun z ↦ Real.sin (c₁ * z)) (c₁ * Real.cos (c₁ * r)) r :=
    hasDerivAt_sin_mul_er c₁
  have hf' : ∀ r, HasDerivAt (fun z ↦ α * c₀ * Real.cos (c₀ * z))
      (-(α * c₀ ^ 2) * Real.sin (c₀ * r)) r := fun r ↦ by
    convert (hasDerivAt_cos_mul_er c₀ r).const_mul (α * c₀) using 1; ring
  have hg' : ∀ r, HasDerivAt (fun z ↦ c₁ * Real.cos (c₁ * z))
      (-(c₁ ^ 2) * Real.sin (c₁ * r)) r := fun r ↦ by
    convert (hasDerivAt_cos_mul_er c₁ r).const_mul c₁ using 1; ring
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      α * (Real.sin (c₀ * y 0) * Real.sin (c₁ * y 1))) =
      fun y ↦ (α * Real.sin (c₀ * y 0)) * Real.sin (c₁ * y 1) := funext fun y ↦ by ring
  rw [spatialLaplacian_def, Fin.sum_univ_two, hfun]
  have hcd0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z ↦ (α * Real.sin (c₀ * z 0)) * Real.sin (c₁ * z 1)) y
          (EuclideanSpace.single 0 1)) =
      fun y ↦ (α * c₀ * Real.cos (c₀ * y 0)) * Real.sin (c₁ * y 1) := by
    ext y
    have h := congrFun (coordDeriv_sep2 (fun z ↦ α * Real.sin (c₀ * z))
      (fun z ↦ Real.sin (c₁ * z)) hf hg 0) y
    rw [coordDeriv_def, ite_eq_left rfl] at h
    exact h
  have hcd1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z ↦ (α * Real.sin (c₀ * z 0)) * Real.sin (c₁ * z 1)) y
          (EuclideanSpace.single 1 1)) =
      fun y ↦ (α * Real.sin (c₀ * y 0)) * (c₁ * Real.cos (c₁ * y 1)) := by
    ext y
    have h := congrFun (coordDeriv_sep2 (fun z ↦ α * Real.sin (c₀ * z))
      (fun z ↦ Real.sin (c₁ * z)) hf hg 1) y
    rw [coordDeriv_def, ite_eq_right (by decide)] at h
    exact h
  have d0 := congrFun (coordDeriv_sep2 (fun z ↦ α * c₀ * Real.cos (c₀ * z))
    (fun z ↦ Real.sin (c₁ * z)) hf' hg 0) x
  rw [coordDeriv_def, ite_eq_left rfl] at d0
  have d1 := congrFun (coordDeriv_sep2 (fun z ↦ α * Real.sin (c₀ * z))
    (fun z ↦ c₁ * Real.cos (c₁ * z)) hf hg' 1) x
  rw [coordDeriv_def, ite_eq_right (by decide)] at d1
  rw [hcd0, hcd1, d0, d1]
  ring

private lemma continuous_coord_er (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) = fun x ↦ euclidCoordCLM i x :=
    funext fun x ↦ (euclidCoordCLM_apply i x).symm
  rw [heq]; exact (euclidCoordCLM i).continuous

private lemma contDiff_coord_er (i : Fin 2) :
    ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) = fun x ↦ euclidCoordCLM i x :=
    funext fun x ↦ (euclidCoordCLM_apply i x).symm
  rw [heq]; exact (euclidCoordCLM i).contDiff

private lemma integral_box_lincomb3 {a b : Fin 2 → ℝ} (c₁ c₂ c₃ : ℝ)
    {g₁ g₂ g₃ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg₁ : IntegrableOn g₁ (boxSet a b) volume)
    (hg₂ : IntegrableOn g₂ (boxSet a b) volume)
    (hg₃ : IntegrableOn g₃ (boxSet a b) volume) :
    ∫ x in boxSet a b, c₁ * g₁ x + c₂ * g₂ x + c₃ * g₃ x =
      c₁ * (∫ x in boxSet a b, g₁ x) + c₂ * (∫ x in boxSet a b, g₂ x) +
        c₃ * (∫ x in boxSet a b, g₃ x) := by
  rw [integral_add (f := fun x ↦ c₁ * g₁ x + c₂ * g₂ x) (g := fun x ↦ c₃ * g₃ x)
      ((hg₁.const_mul c₁).add (hg₂.const_mul c₂)) (hg₃.const_mul c₃),
    integral_add (f := fun x ↦ c₁ * g₁ x) (g := fun x ↦ c₂ * g₂ x)
      (hg₁.const_mul c₁) (hg₂.const_mul c₂),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]

private def dnPhi0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (3 * π * x 0) * Real.sin (4 * π * x 1)

private def dnPhi1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (4 * π * x 0) * Real.sin (3 * π * x 1)

private def dnU (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Real.cos (5 * π * t) * dnPhi0 x) • EuclideanSpace.single 0 1 +
    (Real.sin (5 * π * t) * dnPhi1 x) • EuclideanSpace.single 1 1

private def dnA (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 * π * Real.cos (3 * π * x 0)) * Real.sin (4 * π * x 1)

private def dnB (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (4 * π * x 0) * (3 * π * Real.cos (3 * π * x 1))

private lemma dnU_cont3 : ContDiff ℝ 3 (Function.uncurry dnU) := by
  have hx0 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := contDiff_coord_er 0
  have hx1 : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := contDiff_coord_er 1
  have hφ₀ : ContDiff ℝ 3 dnPhi0 :=
    (Real.contDiff_sin.comp (contDiff_const.mul hx0)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hx1))
  have hφ₁ : ContDiff ℝ 3 dnPhi1 :=
    (Real.contDiff_sin.comp (contDiff_const.mul hx0)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hx1))
  have hc0 : ContDiff ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (5 * π * p.1) * dnPhi0 p.2) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul (hφ₀.comp contDiff_snd)
  have hc1 : ContDiff ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (5 * π * p.1) * dnPhi1 p.2) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul (hφ₁.comp contDiff_snd)
  change ContDiff ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
    (Real.cos (5 * π * p.1) * dnPhi0 p.2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (Real.sin (5 * π * p.1) * dnPhi1 p.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact (hc0.smul contDiff_const).add (hc1.smul contDiff_const)

private lemma dnU_coord0 (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dnU t x 0 = Real.cos (5 * π * t) * dnPhi0 x := by
  simp [dnU, EuclideanSpace.single]

private lemma dnU_coord1 (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dnU t x 1 = Real.sin (5 * π * t) * dnPhi1 x := by
  simp [dnU, EuclideanSpace.single]

private lemma dnU_dt (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun r ↦ dnU r x) t =
      ((-5 * π * Real.sin (5 * π * t)) * dnPhi0 x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((5 * π * Real.cos (5 * π * t)) * dnPhi1 x) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have h0 : HasDerivAt
      (fun r ↦ (Real.cos (5 * π * r) * dnPhi0 x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (((-5 * π * Real.sin (5 * π * t)) * dnPhi0 x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      t :=
    (((hasDerivAt_cos_mul_er (5 * π) t).mul_const (dnPhi0 x)).congr_deriv (by ring)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have h1 : HasDerivAt
      (fun r ↦ (Real.sin (5 * π * r) * dnPhi1 x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (((5 * π * Real.cos (5 * π * t)) * dnPhi1 x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      t :=
    (((hasDerivAt_sin_mul_er (5 * π) t).mul_const (dnPhi1 x)).congr_deriv (by ring)).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact (h0.add h1).deriv

private lemma dnU_wave_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    iteratedDeriv 2 (fun s ↦ dnU s x k) t - spatialLaplacian (fun y ↦ dnU t y k) x = 0 := by
  by_cases hk : k = 0
  · subst hk
    have hfun : (fun s ↦ dnU s x 0) = fun s ↦ Real.cos (5 * π * s) * dnPhi0 x :=
      funext fun s ↦ dnU_coord0 s x
    have hder1 : deriv (fun s ↦ Real.cos (5 * π * s) * dnPhi0 x) =
        fun s ↦ (-5 * π * Real.sin (5 * π * s)) * dnPhi0 x := funext fun s ↦ by
      exact (((hasDerivAt_cos_mul_er (5 * π) s).mul_const (dnPhi0 x)).congr_deriv
        (by ring)).deriv
    have hut2 : iteratedDeriv 2 (fun s ↦ dnU s x 0) t =
        -(25 * π ^ 2) * (Real.cos (5 * π * t) * dnPhi0 x) := by
      rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, hder1]
      exact ((((hasDerivAt_sin_mul_er (5 * π) t).const_mul (-5 * π)).mul_const
        (dnPhi0 x)).congr_deriv (by ring)).deriv
    have hsp : (fun y ↦ dnU t y 0) =
        fun y ↦ Real.cos (5 * π * t) * (Real.sin (3 * π * y 0) * Real.sin (4 * π * y 1)) :=
      funext fun y ↦ dnU_coord0 t y
    rw [hut2, hsp, laplacian_scale_sin_er]
    dsimp only [dnPhi0]; ring
  · have hk1 : k = 1 := by omega
    subst hk1
    have hfun : (fun s ↦ dnU s x 1) = fun s ↦ Real.sin (5 * π * s) * dnPhi1 x :=
      funext fun s ↦ dnU_coord1 s x
    have hder1 : deriv (fun s ↦ Real.sin (5 * π * s) * dnPhi1 x) =
        fun s ↦ (5 * π * Real.cos (5 * π * s)) * dnPhi1 x := funext fun s ↦ by
      exact (((hasDerivAt_sin_mul_er (5 * π) s).mul_const (dnPhi1 x)).congr_deriv
        (by ring)).deriv
    have hut2 : iteratedDeriv 2 (fun s ↦ dnU s x 1) t =
        -(25 * π ^ 2) * (Real.sin (5 * π * t) * dnPhi1 x) := by
      rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, hder1]
      exact ((((hasDerivAt_cos_mul_er (5 * π) t).const_mul (5 * π)).mul_const
        (dnPhi1 x)).congr_deriv (by ring)).deriv
    have hsp : (fun y ↦ dnU t y 1) =
        fun y ↦ Real.sin (5 * π * t) * (Real.sin (4 * π * y 0) * Real.sin (3 * π * y 1)) :=
      funext fun y ↦ dnU_coord1 t y
    rw [hut2, hsp, laplacian_scale_sin_er]
    dsimp only [dnPhi1]; ring

private lemma dnU_bc_zero {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hi : x i = 0 ∨ x i = 1) : dnU t x = 0 := by
  have hs34 : ∀ r, r = 0 ∨ r = 1 → Real.sin (3 * π * r) = 0 ∧ Real.sin (4 * π * r) = 0 := by
    intro r hr; rcases hr with h0 | h1
    · simp [h0]
    · rw [h1, mul_one]
      exact ⟨by simpa using Real.sin_nat_mul_pi 3, by simpa using Real.sin_nat_mul_pi 4⟩
  have ⟨hs3, hs4⟩ := hs34 (x i) hi
  have h0 : dnPhi0 x = 0 := by
    dsimp only [dnPhi0]; by_cases hi0 : i = 0
    · subst hi0; rw [hs3, zero_mul]
    · have hi1 : i = 1 := by omega
      subst hi1; rw [hs4, mul_zero]
  have h1 : dnPhi1 x = 0 := by
    dsimp only [dnPhi1]; by_cases hi0 : i = 0
    · subst hi0; rw [hs4, zero_mul]
    · have hi1 : i = 1 := by omega
      subst hi1; rw [hs3, mul_zero]
  simp [dnU, h0, h1]

private lemma dnA_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt dnA
      (((-9 * π ^ 2 * Real.sin (3 * π * x 0)) * Real.sin (4 * π * x 1)) • euclidCoordCLM 0 +
        ((3 * π * Real.cos (3 * π * x 0)) * (4 * π * Real.cos (4 * π * x 1))) •
          euclidCoordCLM 1) x := by
  have hf : ∀ r, HasDerivAt (fun z ↦ 3 * π * Real.cos (3 * π * z))
      (-9 * π ^ 2 * Real.sin (3 * π * r)) r := fun r ↦
    ((hasDerivAt_cos_mul_er (3 * π) r).const_mul (3 * π)).congr_deriv (by ring)
  exact hasFDerivAt_sep2 _ _ hf (hasDerivAt_sin_mul_er (4 * π)) x

private lemma dnB_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt dnB
      (((4 * π * Real.cos (4 * π * x 0)) * (3 * π * Real.cos (3 * π * x 1))) •
          euclidCoordCLM 0 +
        (Real.sin (4 * π * x 0) * (-9 * π ^ 2 * Real.sin (3 * π * x 1))) •
          euclidCoordCLM 1) x := by
  have hg : ∀ r, HasDerivAt (fun z ↦ 3 * π * Real.cos (3 * π * z))
      (-9 * π ^ 2 * Real.sin (3 * π * r)) r := fun r ↦
    ((hasDerivAt_cos_mul_er (3 * π) r).const_mul (3 * π)).congr_deriv (by ring)
  exact hasFDerivAt_sep2 _ _ (hasDerivAt_sin_mul_er (4 * π)) hg x

private lemma dnU_spatialDiv_comb (α β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (fun y ↦
      (α * dnPhi0 y) • EuclideanSpace.single 0 1 +
        (β * dnPhi1 y) • EuclideanSpace.single 1 1) x =
      α * dnA x + β * dnB x := by
  have hda : ∀ r, HasDerivAt (fun z ↦ α * Real.sin (3 * π * z))
      (α * 3 * π * Real.cos (3 * π * r)) r := fun r ↦
    ((hasDerivAt_sin_mul_er (3 * π) r).const_mul α).congr_deriv (by ring)
  have hdb : ∀ r, HasDerivAt (fun z ↦ β * Real.sin (4 * π * z))
      (β * 4 * π * Real.cos (4 * π * r)) r := fun r ↦
    ((hasDerivAt_sin_mul_er (4 * π) r).const_mul β).congr_deriv (by ring)
  have hf0 : HasFDerivAt (fun y ↦ α * dnPhi0 y)
      (((α * 3 * π * Real.cos (3 * π * x 0)) * Real.sin (4 * π * x 1)) • euclidCoordCLM 0 +
        ((α * Real.sin (3 * π * x 0)) * (4 * π * Real.cos (4 * π * x 1))) •
          euclidCoordCLM 1) x := by
    have hfun : (fun y ↦ α * dnPhi0 y) =
        fun y ↦ (α * Real.sin (3 * π * y 0)) * Real.sin (4 * π * y 1) := by
      ext y; dsimp only [dnPhi0]; ring
    rw [hfun]
    exact hasFDerivAt_sep2 (fun z ↦ α * Real.sin (3 * π * z)) (fun z ↦ Real.sin (4 * π * z))
      hda (hasDerivAt_sin_mul_er (4 * π)) x
  have hf1 : HasFDerivAt (fun y ↦ β * dnPhi1 y)
      (((β * 4 * π * Real.cos (4 * π * x 0)) * Real.sin (3 * π * x 1)) • euclidCoordCLM 0 +
        ((β * Real.sin (4 * π * x 0)) * (3 * π * Real.cos (3 * π * x 1))) •
          euclidCoordCLM 1) x := by
    have hfun : (fun y ↦ β * dnPhi1 y) =
        fun y ↦ (β * Real.sin (4 * π * y 0)) * Real.sin (3 * π * y 1) := by
      ext y; dsimp only [dnPhi1]; ring
    rw [hfun]
    exact hasFDerivAt_sep2 (fun z ↦ β * Real.sin (4 * π * z)) (fun z ↦ Real.sin (3 * π * z))
      hdb (hasDerivAt_sin_mul_er (3 * π)) x
  have hfu := (hf0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hf1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  change HasFDerivAt (fun y ↦
    (α * dnPhi0 y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (β * dnPhi1 y) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) _ x at hfu
  rw [spatialDiv_def, Fin.sum_univ_two, hfu.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    euclidCoordCLM_apply, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  dsimp only [dnA, dnB]
  norm_num
  ring

private lemma dnA_cont : Continuous dnA :=
  (continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul (continuous_coord_er 0)))).mul
    (Real.continuous_sin.comp (continuous_const.mul (continuous_coord_er 1)))

private lemma dnB_cont : Continuous dnB :=
  (Real.continuous_sin.comp (continuous_const.mul (continuous_coord_er 0))).mul
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_coord_er 1))))

private lemma coordDeriv_dnA_cont (i : Fin 2) : Continuous (coordDeriv dnA i) := by
  have heq : coordDeriv dnA i = fun x ↦
      if i = 0 then (-9 * π ^ 2 * Real.sin (3 * π * x 0)) * Real.sin (4 * π * x 1)
      else (3 * π * Real.cos (3 * π * x 0)) * (4 * π * Real.cos (4 * π * x 1)) := by
    ext x; rw [coordDeriv_def, (dnA_fderiv x).fderiv]
    by_cases hi : i = 0
    · subst hi; simp [EuclideanSpace.single]
    · have hi1 : i = 1 := by omega
      subst hi1; simp [EuclideanSpace.single]
  rw [heq]; by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_coord_er 0)))).mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_coord_er 1)))
  · simp only [hi, ↓reduceIte]
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_coord_er 0)))).mul
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_coord_er 1))))

private lemma coordDeriv_dnB_cont (i : Fin 2) : Continuous (coordDeriv dnB i) := by
  have heq : coordDeriv dnB i = fun x ↦
      if i = 0 then (4 * π * Real.cos (4 * π * x 0)) * (3 * π * Real.cos (3 * π * x 1))
      else Real.sin (4 * π * x 0) * (-9 * π ^ 2 * Real.sin (3 * π * x 1)) := by
    ext x; rw [coordDeriv_def, (dnB_fderiv x).fderiv]
    by_cases hi : i = 0
    · subst hi; simp [EuclideanSpace.single]
    · have hi1 : i = 1 := by omega
      subst hi1; simp [EuclideanSpace.single]
  rw [heq]; by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_coord_er 0)))).mul
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_coord_er 1))))
  · simp only [hi, ↓reduceIte]
    exact (Real.continuous_sin.comp (continuous_const.mul (continuous_coord_er 0))).mul
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul (continuous_coord_er 1))))

private lemma dnU_fisher_not_hasDerivAt :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    ¬ HasDerivAt
      (fun s ↦
        (∫ x in boxSet a b,
          (∑ i : Fin 2, coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) i x ^ 2) / 1) +
        (∫ x in boxSet a b, spatialDiv (fun y ↦ deriv (fun r ↦ dnU r y) s) x ^ 2) +
        (∫ x in boxSet a b,
          ∑ i : Fin 2, coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2))
      (2 * (-(∫ x in boxSet a b, (1 : ℝ) *
          ∑ i : Fin 2, ∑ j : Fin 2,
            coordDeriv (coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 : ℝ)) i)
              j x ^ 2) +
        (0 / 2 : ℝ) * (∫ x in boxSet a b,
          ((∑ i : Fin 2, coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) i x ^ 2) / 1) *
            spatialDiv (fun y ↦ deriv (fun s ↦ dnU s y) 0) x))) 0 := by
  dsimp only
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hdiv_u : ∀ s x,
      spatialDiv (fun y ↦ dnU s y) x =
        Real.cos (5 * π * s) * dnA x + Real.sin (5 * π * s) * dnB x :=
    fun s x ↦ dnU_spatialDiv_comb (Real.cos (5 * π * s)) (Real.sin (5 * π * s)) x
  have hdiv_ut : ∀ s x,
      spatialDiv (fun y ↦ deriv (fun r ↦ dnU r y) s) x =
        (-5 * π * Real.sin (5 * π * s)) * dnA x + (5 * π * Real.cos (5 * π * s)) * dnB x :=
    fun s x ↦ by
    have hfun : (fun y ↦ deriv (fun r ↦ dnU r y) s) = fun y ↦
        ((-5 * π * Real.sin (5 * π * s)) * dnPhi0 y) • EuclideanSpace.single 0 1 +
          ((5 * π * Real.cos (5 * π * s)) * dnPhi1 y) • EuclideanSpace.single 1 1 :=
      funext fun y ↦ dnU_dt s y
    rw [hfun]
    exact dnU_spatialDiv_comb (-5 * π * Real.sin (5 * π * s)) (5 * π * Real.cos (5 * π * s)) x
  have hcd_div_u : ∀ s i x,
      coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x =
        Real.cos (5 * π * s) * coordDeriv dnA i x + Real.sin (5 * π * s) * coordDeriv dnB i x :=
    fun s i x ↦ by
    have hfun : (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) =
        fun y ↦ Real.cos (5 * π * s) * dnA y + Real.sin (5 * π * s) * dnB y :=
      funext fun y ↦ hdiv_u s y
    have hsum := ((dnA_fderiv x).const_mul (Real.cos (5 * π * s))).add
      ((dnB_fderiv x).const_mul (Real.sin (5 * π * s)))
    change HasFDerivAt (fun y ↦ Real.cos (5 * π * s) * dnA y +
      Real.sin (5 * π * s) * dnB y) _ x at hsum
    rw [coordDeriv_def, hfun, hsum.fderiv, coordDeriv_def, (dnA_fderiv x).fderiv,
      coordDeriv_def, (dnB_fderiv x).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hbox_cmp := isCompact_boxSet a b
  have hI_AA : IntegrableOn (fun x ↦ dnA x * dnA x) (boxSet a b) volume :=
    (dnA_cont.mul dnA_cont).continuousOn.integrableOn_compact hbox_cmp
  have hI_AB : IntegrableOn (fun x ↦ dnA x * dnB x) (boxSet a b) volume :=
    (dnA_cont.mul dnB_cont).continuousOn.integrableOn_compact hbox_cmp
  have hI_BB : IntegrableOn (fun x ↦ dnB x * dnB x) (boxSet a b) volume :=
    (dnB_cont.mul dnB_cont).continuousOn.integrableOn_compact hbox_cmp
  have hI_dAA : ∀ i, IntegrableOn (fun x ↦ coordDeriv dnA i x * coordDeriv dnA i x)
      (boxSet a b) volume := fun i ↦
    ((coordDeriv_dnA_cont i).mul (coordDeriv_dnA_cont i)).continuousOn.integrableOn_compact
      hbox_cmp
  have hI_dAB : ∀ i, IntegrableOn (fun x ↦ coordDeriv dnA i x * coordDeriv dnB i x)
      (boxSet a b) volume := fun i ↦
    ((coordDeriv_dnA_cont i).mul (coordDeriv_dnB_cont i)).continuousOn.integrableOn_compact
      hbox_cmp
  have hI_dBB : ∀ i, IntegrableOn (fun x ↦ coordDeriv dnB i x * coordDeriv dnB i x)
      (boxSet a b) volume := fun i ↦
    ((coordDeriv_dnB_cont i).mul (coordDeriv_dnB_cont i)).continuousOn.integrableOn_compact
      hbox_cmp
  let c_cc : ℝ := 25 * π ^ 2 * (∫ x in boxSet a b, dnB x * dnB x) +
    ∑ i : Fin 2, ∫ x in boxSet a b, coordDeriv dnA i x * coordDeriv dnA i x
  let c_cs : ℝ := -50 * π ^ 2 * (∫ x in boxSet a b, dnA x * dnB x) +
    2 * ∑ i : Fin 2, ∫ x in boxSet a b, coordDeriv dnA i x * coordDeriv dnB i x
  let c_ss : ℝ := 25 * π ^ 2 * (∫ x in boxSet a b, dnA x * dnA x) +
    ∑ i : Fin 2, ∫ x in boxSet a b, coordDeriv dnB i x * coordDeriv dnB i x
  have hF_eq : (fun s ↦
        (∫ x in boxSet a b,
          (∑ i : Fin 2, coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) i x ^ 2) / 1) +
        (∫ x in boxSet a b, spatialDiv (fun y ↦ deriv (fun r ↦ dnU r y) s) x ^ 2) +
        (∫ x in boxSet a b,
          ∑ i : Fin 2, coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2)) =
      fun s ↦ c_cc * Real.cos (5 * π * s) ^ 2 +
        c_cs * (Real.cos (5 * π * s) * Real.sin (5 * π * s)) +
        c_ss * Real.sin (5 * π * s) ^ 2 := by
    ext s
    have h1 : (∫ x in boxSet a b,
        (∑ i : Fin 2, coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) i x ^ 2) / 1) =
        0 := by
      simp [coordDeriv_def, (hasFDerivAt_const (1 : ℝ) _).fderiv]
    have h2 : (∫ x in boxSet a b, spatialDiv (fun y ↦ deriv (fun r ↦ dnU r y) s) x ^ 2) =
        (25 * π ^ 2 * Real.sin (5 * π * s) ^ 2) * (∫ x in boxSet a b, dnA x * dnA x) +
        (-50 * π ^ 2 * (Real.cos (5 * π * s) * Real.sin (5 * π * s))) *
          (∫ x in boxSet a b, dnA x * dnB x) +
        (25 * π ^ 2 * Real.cos (5 * π * s) ^ 2) * (∫ x in boxSet a b, dnB x * dnB x) := by
      have hfun : (fun x ↦ spatialDiv (fun y ↦ deriv (fun r ↦ dnU r y) s) x ^ 2) =
          fun x ↦ (25 * π ^ 2 * Real.sin (5 * π * s) ^ 2) * (dnA x * dnA x) +
            (-50 * π ^ 2 * (Real.cos (5 * π * s) * Real.sin (5 * π * s))) * (dnA x * dnB x) +
            (25 * π ^ 2 * Real.cos (5 * π * s) ^ 2) * (dnB x * dnB x) := by
        ext x; rw [hdiv_ut]; ring
      rw [hfun, integral_box_lincomb3 _ _ _ hI_AA hI_AB hI_BB]
    have hc_cd : ∀ i : Fin 2, Continuous (fun x ↦
        coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2) := fun i ↦ by
      have heq : (fun x ↦ coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2) =
          fun x ↦ (Real.cos (5 * π * s) * coordDeriv dnA i x +
            Real.sin (5 * π * s) * coordDeriv dnB i x) ^ 2 :=
        funext fun x ↦ by rw [hcd_div_u]
      rw [heq]
      exact ((continuous_const.mul (coordDeriv_dnA_cont i)).add
        (continuous_const.mul (coordDeriv_dnB_cont i))).pow 2
    have h3 : (∫ x in boxSet a b,
          ∑ i : Fin 2, coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2) =
        Real.cos (5 * π * s) ^ 2 *
          (∑ i : Fin 2, ∫ x in boxSet a b, coordDeriv dnA i x * coordDeriv dnA i x) +
        (2 * (Real.cos (5 * π * s) * Real.sin (5 * π * s))) *
          (∑ i : Fin 2, ∫ x in boxSet a b, coordDeriv dnA i x * coordDeriv dnB i x) +
        Real.sin (5 * π * s) ^ 2 *
          (∑ i : Fin 2, ∫ x in boxSet a b, coordDeriv dnB i x * coordDeriv dnB i x) := by
      have hswap : (∫ x in boxSet a b,
            ∑ i : Fin 2, coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2) =
          ∑ i : Fin 2, ∫ x in boxSet a b,
            coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2 := by
        simp_rw [Fin.sum_univ_two]
        exact integral_add
          (f := fun x ↦ coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) 0 x ^ 2)
          (g := fun x ↦ coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) 1 x ^ 2)
          ((hc_cd 0).continuousOn.integrableOn_compact hbox_cmp)
          ((hc_cd 1).continuousOn.integrableOn_compact hbox_cmp)
      rw [hswap]
      have hterm : ∀ i : Fin 2,
          (∫ x in boxSet a b, coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2) =
            Real.cos (5 * π * s) ^ 2 *
              (∫ x in boxSet a b, coordDeriv dnA i x * coordDeriv dnA i x) +
            (2 * (Real.cos (5 * π * s) * Real.sin (5 * π * s))) *
              (∫ x in boxSet a b, coordDeriv dnA i x * coordDeriv dnB i x) +
            Real.sin (5 * π * s) ^ 2 *
              (∫ x in boxSet a b, coordDeriv dnB i x * coordDeriv dnB i x) := fun i ↦ by
        have hfun : (fun x ↦ coordDeriv (fun y ↦ spatialDiv (fun z ↦ dnU s z) y) i x ^ 2) =
            fun x ↦ Real.cos (5 * π * s) ^ 2 * (coordDeriv dnA i x * coordDeriv dnA i x) +
              (2 * (Real.cos (5 * π * s) * Real.sin (5 * π * s))) *
                (coordDeriv dnA i x * coordDeriv dnB i x) +
              Real.sin (5 * π * s) ^ 2 * (coordDeriv dnB i x * coordDeriv dnB i x) := by
          ext x; rw [hcd_div_u]; ring
        rw [hfun, integral_box_lincomb3 _ _ _ (hI_dAA i) (hI_dAB i) (hI_dBB i)]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, zero_add, h2, h3]
    dsimp only [c_cc, c_cs, c_ss]
    ring
  have hrhs_zero : (2 * (-(∫ x in boxSet a b, (1 : ℝ) *
        ∑ i : Fin 2, ∑ j : Fin 2,
          coordDeriv (coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 : ℝ)) i)
            j x ^ 2) +
      (0 / 2 : ℝ) * (∫ x in boxSet a b,
        ((∑ i : Fin 2, coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) i x ^ 2) / 1) *
          spatialDiv (fun y ↦ deriv (fun s ↦ dnU s y) 0) x))) = 0 := by
    have hcd_zero : ∀ c : ℝ, ∀ i : Fin 2,
        coordDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) i = fun _ ↦ 0 := fun c i ↦ by
      ext y; simp [coordDeriv_def, (hasFDerivAt_const c y).fderiv]
    simp [Real.log_one, hcd_zero]
  rw [hF_eq, hrhs_zero]
  intro hder
  have hF_der : HasDerivAt (fun s ↦ c_cc * Real.cos (5 * π * s) ^ 2 +
        c_cs * (Real.cos (5 * π * s) * Real.sin (5 * π * s)) +
        c_ss * Real.sin (5 * π * s) ^ 2) (5 * π * c_cs) 0 := by
    have hcos : HasDerivAt (fun s ↦ Real.cos (5 * π * s)) 0 0 := by
      simpa using hasDerivAt_cos_mul_er (5 * π) 0
    have hsin : HasDerivAt (fun s ↦ Real.sin (5 * π * s)) (5 * π) 0 := by
      simpa using hasDerivAt_sin_mul_er (5 * π) 0
    have h1 := (hcos.pow 2).const_mul c_cc
    have h2 := (hcos.mul hsin).const_mul c_cs
    have h3 := (hsin.pow 2).const_mul c_ss
    convert (h1.add h2).add h3 using 1
    simp only [mul_zero, Real.cos_zero, Real.sin_zero]
    ring
  have hccs_zero : 5 * π * c_cs = 0 := hF_der.unique hder
  have hcs_zero : c_cs = 0 := by
    rcases mul_eq_zero.mp hccs_zero with h5pi | hzero
    · exact absurd h5pi (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    · exact hzero
  have hI_AB_val : ∫ x in boxSet a b, dnA x * dnB x = 576 / 49 := by
    have hfun : (fun x ↦ dnA x * dnB x) = fun x ↦
        (9 * π ^ 2 * (Real.cos (3 * π * x 0) * Real.sin (4 * π * x 0))) *
          (Real.cos (3 * π * x 1) * Real.sin (4 * π * x 1)) := by
      ext x; dsimp only [dnA, dnB]; ring
    dsimp only [a, b]
    rw [hfun, integral_boxSet_two_prod
        (fun r ↦ 9 * π ^ 2 * (Real.cos (3 * π * r) * Real.sin (4 * π * r)))
        (fun r ↦ Real.cos (3 * π * r) * Real.sin (4 * π * r)),
      intervalIntegral.integral_const_mul, integral_cos_3pi_sin_4pi]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hI_dAB0 : ∫ x in boxSet a b, coordDeriv dnA 0 x * coordDeriv dnB 0 x =
      5184 / 49 * π ^ 2 := by
    have hfun : (fun x ↦ coordDeriv dnA 0 x * coordDeriv dnB 0 x) = fun x ↦
        (-108 * π ^ 4 * (Real.sin (3 * π * x 0) * Real.cos (4 * π * x 0))) *
          (Real.cos (3 * π * x 1) * Real.sin (4 * π * x 1)) := by
      ext x
      rw [coordDeriv_def, (dnA_fderiv x).fderiv, coordDeriv_def, (dnB_fderiv x).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, euclidCoordCLM_apply, EuclideanSpace.single]
      norm_num
      ring
    dsimp only [a, b]
    rw [hfun, integral_boxSet_two_prod
        (fun r ↦ -108 * π ^ 4 * (Real.sin (3 * π * r) * Real.cos (4 * π * r)))
        (fun r ↦ Real.cos (3 * π * r) * Real.sin (4 * π * r)),
      intervalIntegral.integral_const_mul, integral_sin_3pi_cos_4pi, integral_cos_3pi_sin_4pi]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hI_dAB1 : ∫ x in boxSet a b, coordDeriv dnA 1 x * coordDeriv dnB 1 x =
      5184 / 49 * π ^ 2 := by
    have hfun : (fun x ↦ coordDeriv dnA 1 x * coordDeriv dnB 1 x) = fun x ↦
        (-108 * π ^ 4 * (Real.cos (3 * π * x 0) * Real.sin (4 * π * x 0))) *
          (Real.sin (3 * π * x 1) * Real.cos (4 * π * x 1)) := by
      ext x
      rw [coordDeriv_def, (dnA_fderiv x).fderiv, coordDeriv_def, (dnB_fderiv x).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, euclidCoordCLM_apply, EuclideanSpace.single]
      norm_num
      ring
    dsimp only [a, b]
    rw [hfun, integral_boxSet_two_prod
        (fun r ↦ -108 * π ^ 4 * (Real.cos (3 * π * r) * Real.sin (4 * π * r)))
        (fun r ↦ Real.sin (3 * π * r) * Real.cos (4 * π * r)),
      intervalIntegral.integral_const_mul, integral_cos_3pi_sin_4pi, integral_sin_3pi_cos_4pi]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hcs_val : c_cs = -(1152 / 7) * π ^ 2 := by
    dsimp only [c_cs]
    rw [Fin.sum_univ_two, hI_AB_val, hI_dAB0, hI_dAB1]
    ring
  rw [hcs_val] at hcs_zero
  have hpi_sq : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  nlinarith

/-- Counterexample witnessing that the Section 6 Proposition (`main.tex` lines 726–761) fails
under homogeneous Dirichlet boundary conditions on `u` and homogeneous Neumann boundary conditions
on `θ` even after repairing `θ_{xx} → Δθ`: on `Ω = [0, 1]² ⊂ ℝ²` with `μ = 0` and `θ ≡ 1`, the
explicit wave mode `u(t, x) = (cos(5π t) sin(3π x₀) sin(4π x₁), sin(5π t) sin(4π x₀) sin(3π x₁))`
satisfies `IsClassicalSolutionND`, `u|_{∂Ω} = 0`, and `∂_{x_i} θ|_{∂Ω} = 0`, yet the claimed
Fisher-information identity fails at `t = 0` due to dropped boundary integrals. -/
theorem erratum_section6_dirichlet_neumann_boundary_terms :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let T : ℝ := 1
    let μ : ℝ := 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦
      (Real.cos (5 * π * t) * Real.sin (3 * π * x 0) * Real.sin (4 * π * x 1)) •
        EuclideanSpace.single 0 1 +
      (Real.sin (5 * π * t) * Real.sin (4 * π * x 0) * Real.sin (3 * π * x 1)) •
        EuclideanSpace.single 1 1
    let θ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    IsClassicalSolutionND (boxSet a b) T μ u θ ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ boxSet a b, (∃ i : Fin 2, x i = a i ∨ x i = b i) → u t x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ boxSet a b, ∀ i : Fin 2, x i = a i ∨ x i = b i →
        coordDeriv (fun y ↦ θ t y) i x = 0) ∧
      ¬ HasDerivAt
        (fun s ↦
          (∫ x in boxSet a b,
            (∑ i : Fin 2, coordDeriv (fun y ↦ θ s y) i x ^ 2) / θ s x) +
          (∫ x in boxSet a b, spatialDiv (fun y ↦ deriv (fun r ↦ u r y) s) x ^ 2) +
          (∫ x in boxSet a b,
            ∑ i : Fin 2, coordDeriv (fun y ↦ spatialDiv (fun z ↦ u s z) y) i x ^ 2))
        (2 * (-(∫ x in boxSet a b, θ 0 x *
            ∑ i : Fin 2, ∑ j : Fin 2,
              coordDeriv (coordDeriv (fun y ↦ Real.log (θ 0 y)) i) j x ^ 2) +
          (μ / 2 : ℝ) * (∫ x in boxSet a b,
            ((∑ i : Fin 2, coordDeriv (fun y ↦ θ 0 y) i x ^ 2) / θ 0 x) *
              spatialDiv (fun y ↦ deriv (fun s ↦ u s y) 0) x))) 0 := by
  dsimp only
  have hu_pt : ∀ t x,
      (Real.cos (5 * π * t) * Real.sin (3 * π * x 0) * Real.sin (4 * π * x 1)) •
        EuclideanSpace.single 0 (1 : ℝ) +
      (Real.sin (5 * π * t) * Real.sin (4 * π * x 0) * Real.sin (3 * π * x 1)) •
        EuclideanSpace.single 1 (1 : ℝ) = dnU t x := by
    intro t x; dsimp only [dnU, dnPhi0, dnPhi1]; simp only [mul_assoc]
  simp_rw [hu_pt]
  refine ⟨⟨dnU_cont3, contDiff_const, fun _ _ _ _ ↦ zero_lt_one, ?_, ?_⟩, ?_, ?_,
    dnU_fisher_not_hasDerivAt⟩
  · intro t _ x _ k
    rw [dnU_wave_zero t x k, zero_mul]
  · intro t _ x _
    rw [deriv_const, spatialLaplacian_def]
    simp [(hasFDerivAt_const (1 : ℝ) _).fderiv]
  · intro _ _ x _ ⟨i, hi⟩
    exact dnU_bc_zero hi
  · intro _ _ x _ i _
    rw [coordDeriv_def]
    simp [(hasFDerivAt_const (1 : ℝ) x).fderiv]

end Papers.arxiv_2303_12522
