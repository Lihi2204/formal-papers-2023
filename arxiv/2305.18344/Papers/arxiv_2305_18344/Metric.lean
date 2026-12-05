/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Orthonormal
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Metrics of Eguchi--Hanson Type, Maurer--Cartan Coframe, and Orthonormal Frame

This module constructs the smooth Riemannian coordinate geometry for general metrics of
Eguchi--Hanson type on the regular open coordinate domain `r > r₀`, `0 < θ < π` in `Fin 4 → ℝ`
(where the metric expression and dual frame are nondegenerate, away from the bolt `r = r₀`
and axes `θ ∈ {0, π}`), together with the two explicit specializations studied in Zhuohua Cai
and Xiao Zhang, *The Dirac equation on metrics of Eguchi-Hanson type* (`arXiv:2305.18344v1`).

## Main declarations

* `coordDomain`: the open coordinate domain `U_{r₀} = {(r, θ, φ, ψ) ∈ ℝ⁴ | r > r₀, 0 < θ < π}`.
* `maurerCartanForm`: the left-invariant Maurer--Cartan 1-forms `σ₁, σ₂, σ₃` on `SU(2) ≅ S³`.
* `coframeForm`: the orthonormal coframe `e⁰ = f(r)⁻¹ dr`, `e¹ = r σ₁`, `e² = r σ₂`,
  `e³ = r f(r) σ₃`.
* `frameVec`: the dual vector frame `E₀, E₁, E₂, E₃` in `(r, θ, φ, ψ)` coordinates.
* `ehBilinear`: the smooth symmetric bilinear form `f(r)⁻² dr² + r² (σ₁² + σ₂² + f(r)² σ₃²)`.
* `ehMetric`: `ContMDiffRiemannianMetric` on `coordDomain r₀` for smooth positive `f` on `(r₀, ∞)`.
* `ehCoord` and `ehFrame`: global coordinate chart and smooth orthonormal frame on
  `TauCeti.WithMetric (ehMetric ...)`, with `orthonormal_ehFrame`, `contMDiff_ehFrame`,
  `isLocalFrameOn_ehFrame`, and duality `ehFrame_coframeForm`.
* `ehThreshold`, `ehProfile`, `eguchiHansonMetric`: the Ricci-flat Eguchi--Hanson threshold
  `B^(1/4)`, radial profile `√(1 - B / r⁴)`, and metric.
* `lebrunZhangThreshold`, `lebrunZhangParamA`, `lebrunZhangProfile`, `lebrunZhangMetric`: the
  scalar-flat LeBrun--Zhang threshold `(B / (d - 1))^(1/4)`, parameter `A`, radial profile
  `√(1 - 2A / r² - B / r⁴)`, and metric for integer `d > 2`.

## Source correspondence

* `main.tex` (`arXiv:2305.18344v1`):
  * Section 2, `\label{me2.1}`, `\label{coframe}`, `\label{frame}`, lines 160--180.
  * Section 2, `\label{me2.5}` (Eguchi--Hanson metric), lines 190--202.
  * Section 2, `\label{me2.6}` (LeBrun--Zhang scalar-flat metric), lines 207--223.
-/

@[expose] public section

namespace Papers.arxiv_2305_18344

noncomputable section

open Bundle Bornology Filter Set Topology TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold

/-! ### 1. Open Coordinate Domain -/

section Domain

/-- The open regular coordinate domain `{(r, θ, φ, ψ) ∈ ℝ⁴ | r > r₀, 0 < θ < π}` in
`Fin 4 → ℝ`, where `p 0 = r`, `p 1 = θ`, `p 2 = φ`, and `p 3 = ψ`. -/
def coordDomain (r₀ : ℝ) : Opens (Fin 4 → ℝ) where
  carrier := {p : Fin 4 → ℝ | r₀ < p 0 ∧ 0 < p 1 ∧ p 1 < Real.pi}
  is_open' :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const))

/-- Definitional unfolding of `coordDomain r₀`. -/
theorem coordDomain_def (r₀ : ℝ) :
    (coordDomain r₀ : Set (Fin 4 → ℝ)) =
      {p : Fin 4 → ℝ | r₀ < p 0 ∧ 0 < p 1 ∧ p 1 < Real.pi} :=
  rfl

/-- Membership in `coordDomain r₀` unpacks to `r₀ < p 0`, `0 < p 1`, and `p 1 < π`. -/
@[simp, grind =]
theorem mem_coordDomain_iff (r₀ : ℝ) (p : Fin 4 → ℝ) :
    p ∈ coordDomain r₀ ↔ r₀ < p 0 ∧ 0 < p 1 ∧ p 1 < Real.pi :=
  Iff.rfl

/-- `coordDomain r₀` is nonempty for every threshold `r₀ : ℝ`. -/
theorem nonempty_coordDomain (r₀ : ℝ) : Nonempty (coordDomain r₀) := by
  refine ⟨⟨![r₀ + 1, Real.pi / 2, 0, 0], ?_⟩⟩
  simp [Real.pi_pos]

/-- When `0 ≤ r₀`, the radial coordinate `p 0` is strictly positive on `coordDomain r₀`. -/
theorem coordDomain_r_pos {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {p : Fin 4 → ℝ}
    (hp : p ∈ coordDomain r₀) : 0 < p 0 :=
  hr₀.trans_lt ((mem_coordDomain_iff r₀ p).1 hp).1

/-- On `coordDomain r₀`, `sin θ = sin (p 1)` is strictly positive. -/
theorem coordDomain_sin_theta_pos {r₀ : ℝ} {p : Fin 4 → ℝ}
    (hp : p ∈ coordDomain r₀) : 0 < Real.sin (p 1) := by
  have hmem := (mem_coordDomain_iff r₀ p).1 hp
  exact Real.sin_pos_of_pos_of_lt_pi hmem.2.1 hmem.2.2

/-- On `coordDomain r₀`, `sin θ = sin (p 1)` is nonzero. -/
theorem coordDomain_sin_theta_ne_zero {r₀ : ℝ} {p : Fin 4 → ℝ}
    (hp : p ∈ coordDomain r₀) : Real.sin (p 1) ≠ 0 :=
  (coordDomain_sin_theta_pos hp).ne'

end Domain

/-! ### 2. Maurer--Cartan 1-Forms, Coframe, and Dual Frame -/

section CoframeAndFrame

/-- The three left-invariant Maurer--Cartan 1-forms `σ₁, σ₂, σ₃` on `SU(2) ≅ S³` in Euler
angles `(r, θ, φ, ψ)` (`k = 0, 1, 2` correspond to `σ₁, σ₂, σ₃`):
* `σ₁ = ½ (sin ψ dθ - sin θ cos ψ dφ)`,
* `σ₂ = ½ (-cos ψ dθ - sin θ sin ψ dφ)`,
* `σ₃ = ½ (dψ + cos θ dφ)`. -/
def maurerCartanForm (k : Fin 3) (p : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  match k with
  | 0 => (Real.sin (p 3) / 2) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ) -
      (Real.sin (p 1) * Real.cos (p 3) / 2) •
        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)
  | 1 => (-(Real.cos (p 3) / 2)) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ) -
      (Real.sin (p 1) * Real.sin (p 3) / 2) •
        (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)
  | 2 => (1 / 2 : ℝ) • (ContinuousLinearMap.proj 3 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
      (Real.cos (p 1) / 2) • (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)

/-- Definitional unfolding of `maurerCartanForm`. -/
theorem maurerCartanForm_def (k : Fin 3) (p : Fin 4 → ℝ) :
    maurerCartanForm k p =
      match k with
      | 0 => (Real.sin (p 3) / 2) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ) -
          (Real.sin (p 1) * Real.cos (p 3) / 2) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)
      | 1 => (-(Real.cos (p 3) / 2)) • (ContinuousLinearMap.proj 1 : (Fin 4 → ℝ) →L[ℝ] ℝ) -
          (Real.sin (p 1) * Real.sin (p 3) / 2) •
            (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ)
      | 2 => (1 / 2 : ℝ) • (ContinuousLinearMap.proj 3 : (Fin 4 → ℝ) →L[ℝ] ℝ) +
          (Real.cos (p 1) / 2) • (ContinuousLinearMap.proj 2 : (Fin 4 → ℝ) →L[ℝ] ℝ) :=
  rfl

/-- Evaluation of `σ₁ = maurerCartanForm 0`. -/
@[simp, grind =]
theorem maurerCartanForm_zero_apply (p v : Fin 4 → ℝ) :
    maurerCartanForm 0 p v =
      (Real.sin (p 3) * v 1 - Real.sin (p 1) * Real.cos (p 3) * v 2) / 2 := by
  simp only [maurerCartanForm, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Evaluation of `σ₂ = maurerCartanForm 1`. -/
@[simp, grind =]
theorem maurerCartanForm_one_apply (p v : Fin 4 → ℝ) :
    maurerCartanForm 1 p v =
      (-Real.cos (p 3) * v 1 - Real.sin (p 1) * Real.sin (p 3) * v 2) / 2 := by
  simp only [maurerCartanForm, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Evaluation of `σ₃ = maurerCartanForm 2`. -/
@[simp, grind =]
theorem maurerCartanForm_two_apply (p v : Fin 4 → ℝ) :
    maurerCartanForm 2 p v = (v 3 + Real.cos (p 1) * v 2) / 2 := by
  simp only [maurerCartanForm, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Each Maurer--Cartan 1-form is `C^∞` globally on `Fin 4 → ℝ`. -/
theorem contDiff_maurerCartanForm (k : Fin 3) :
    ContDiff ℝ ∞ (maurerCartanForm k) := by
  have hp1 : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ ↦ p 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
  have hp3 : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ ↦ p 3) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff
  fin_cases k
  · exact ((hp3.sin.div_const 2).smul contDiff_const).sub
      (((hp1.sin.mul hp3.cos).div_const 2).smul contDiff_const)
  · exact ((hp3.cos.div_const 2).neg.smul contDiff_const).sub
      (((hp1.sin.mul hp3.sin).div_const 2).smul contDiff_const)
  · exact contDiff_const.add ((hp1.cos.div_const 2).smul contDiff_const)

/-- The orthonormal coframe `e⁰ = f(r)⁻¹ dr`, `e¹ = r σ₁`, `e² = r σ₂`, `e³ = r f(r) σ₃`
for a radial profile function `f : ℝ → ℝ`. -/
def coframeForm (f : ℝ → ℝ) (a : Fin 4) (p : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  match a with
  | 0 => (f (p 0))⁻¹ • (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ)
  | 1 => p 0 • maurerCartanForm 0 p
  | 2 => p 0 • maurerCartanForm 1 p
  | 3 => (p 0 * f (p 0)) • maurerCartanForm 2 p

/-- Definitional unfolding of `coframeForm`. -/
theorem coframeForm_def (f : ℝ → ℝ) (a : Fin 4) (p : Fin 4 → ℝ) :
    coframeForm f a p =
      match a with
      | 0 => (f (p 0))⁻¹ • (ContinuousLinearMap.proj 0 : (Fin 4 → ℝ) →L[ℝ] ℝ)
      | 1 => p 0 • maurerCartanForm 0 p
      | 2 => p 0 • maurerCartanForm 1 p
      | 3 => (p 0 * f (p 0)) • maurerCartanForm 2 p :=
  rfl

/-- Evaluation of `e⁰ = coframeForm f 0`. -/
@[simp, grind =]
theorem coframeForm_zero_apply (f : ℝ → ℝ) (p v : Fin 4 → ℝ) :
    coframeForm f 0 p v = (f (p 0))⁻¹ * v 0 := by
  simp [coframeForm]

/-- Evaluation of `e¹ = coframeForm f 1`. -/
@[simp, grind =]
theorem coframeForm_one_apply (f : ℝ → ℝ) (p v : Fin 4 → ℝ) :
    coframeForm f 1 p v = p 0 * maurerCartanForm 0 p v :=
  rfl

/-- Evaluation of `e² = coframeForm f 2`. -/
@[simp, grind =]
theorem coframeForm_two_apply (f : ℝ → ℝ) (p v : Fin 4 → ℝ) :
    coframeForm f 2 p v = p 0 * maurerCartanForm 1 p v :=
  rfl

/-- Evaluation of `e³ = coframeForm f 3`. -/
@[simp, grind =]
theorem coframeForm_three_apply (f : ℝ → ℝ) (p v : Fin 4 → ℝ) :
    coframeForm f 3 p v = (p 0 * f (p 0)) * maurerCartanForm 2 p v :=
  rfl

/-- Each coframe 1-form `coframeForm f a` is `C^∞` on `coordDomain r₀` when `f` is smooth and
strictly positive on `(r₀, ∞)`. -/
theorem contDiffOn_coframeForm {r₀ : ℝ} {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (a : Fin 4) :
    ContDiffOn ℝ ∞ (coframeForm f a) (coordDomain r₀) := by
  have hp0 : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ ↦ p 0) (coordDomain r₀) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contDiffOn
  have hmaps : MapsTo (fun p : Fin 4 → ℝ ↦ p 0) (coordDomain r₀) (Set.Ioi r₀) :=
    fun _ hp ↦ ((mem_coordDomain_iff r₀ _).1 hp).1
  have hf_comp : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ ↦ f (p 0)) (coordDomain r₀) :=
    hf_smooth.comp hp0 hmaps
  fin_cases a
  · exact (hf_comp.inv fun _ hp ↦ (hf_pos _ (hmaps hp)).ne').smul contDiffOn_const
  · exact hp0.smul (contDiff_maurerCartanForm 0).contDiffOn
  · exact hp0.smul (contDiff_maurerCartanForm 1).contDiffOn
  · exact (hp0.mul hf_comp).smul (contDiff_maurerCartanForm 2).contDiffOn

/-- The dual coordinate frame vectors `E₀, E₁, E₂, E₃` in `(r, θ, φ, ψ)` coordinates:
* `E₀ = f ∂_r`,
* `E₁ = (2 / r) (sin ψ ∂_θ - (cos ψ / sin θ) ∂_φ + (cos θ cos ψ / sin θ) ∂_ψ)`,
* `E₂ = (2 / r) (-cos ψ ∂_θ - (sin ψ / sin θ) ∂_φ + (cos θ sin ψ / sin θ) ∂_ψ)`,
* `E₃ = (2 / (r f)) ∂_ψ`. -/
def frameVec (f : ℝ → ℝ) (a : Fin 4) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match a with
  | 0 => ![f (p 0), 0, 0, 0]
  | 1 => ![0, 2 / p 0 * Real.sin (p 3),
      -(2 / p 0 * (Real.cos (p 3) / Real.sin (p 1))),
      2 / p 0 * (Real.cos (p 1) * Real.cos (p 3) / Real.sin (p 1))]
  | 2 => ![0, -(2 / p 0 * Real.cos (p 3)),
      -(2 / p 0 * (Real.sin (p 3) / Real.sin (p 1))),
      2 / p 0 * (Real.cos (p 1) * Real.sin (p 3) / Real.sin (p 1))]
  | 3 => ![0, 0, 0, 2 / (p 0 * f (p 0))]

/-- Definitional unfolding of `frameVec`. -/
theorem frameVec_def (f : ℝ → ℝ) (a : Fin 4) (p : Fin 4 → ℝ) :
    frameVec f a p =
      match a with
      | 0 => ![f (p 0), 0, 0, 0]
      | 1 => ![0, 2 / p 0 * Real.sin (p 3),
          -(2 / p 0 * (Real.cos (p 3) / Real.sin (p 1))),
          2 / p 0 * (Real.cos (p 1) * Real.cos (p 3) / Real.sin (p 1))]
      | 2 => ![0, -(2 / p 0 * Real.cos (p 3)),
          -(2 / p 0 * (Real.sin (p 3) / Real.sin (p 1))),
          2 / p 0 * (Real.cos (p 1) * Real.sin (p 3) / Real.sin (p 1))]
      | 3 => ![0, 0, 0, 2 / (p 0 * f (p 0))] :=
  rfl

/-- Explicit components of `E₀ = frameVec f 0`. -/
@[simp, grind =]
theorem frameVec_zero (f : ℝ → ℝ) (p : Fin 4 → ℝ) :
    frameVec f 0 p = ![f (p 0), 0, 0, 0] :=
  rfl

/-- Explicit components of `E₁ = frameVec f 1`. -/
@[simp, grind =]
theorem frameVec_one (f : ℝ → ℝ) (p : Fin 4 → ℝ) :
    frameVec f 1 p = ![0, 2 / p 0 * Real.sin (p 3),
      -(2 / p 0 * (Real.cos (p 3) / Real.sin (p 1))),
      2 / p 0 * (Real.cos (p 1) * Real.cos (p 3) / Real.sin (p 1))] :=
  rfl

/-- Explicit components of `E₂ = frameVec f 2`. -/
@[simp, grind =]
theorem frameVec_two (f : ℝ → ℝ) (p : Fin 4 → ℝ) :
    frameVec f 2 p = ![0, -(2 / p 0 * Real.cos (p 3)),
      -(2 / p 0 * (Real.sin (p 3) / Real.sin (p 1))),
      2 / p 0 * (Real.cos (p 1) * Real.sin (p 3) / Real.sin (p 1))] :=
  rfl

/-- Explicit components of `E₃ = frameVec f 3`. -/
@[simp, grind =]
theorem frameVec_three (f : ℝ → ℝ) (p : Fin 4 → ℝ) :
    frameVec f 3 p = ![0, 0, 0, 2 / (p 0 * f (p 0))] :=
  rfl

/-- Each frame vector field `frameVec f a` is `C^∞` on `coordDomain r₀` whenever `0 ≤ r₀` and `f`
is smooth and strictly positive on `(r₀, ∞)`. -/
theorem contDiffOn_frameVec {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (a : Fin 4) :
    ContDiffOn ℝ ∞ (frameVec f a) (coordDomain r₀) := by
  have hp0 : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ ↦ p 0) (coordDomain r₀) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ ↦ p 1) (coordDomain r₀) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.contDiffOn
  have hp3 : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ ↦ p 3) (coordDomain r₀) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff.contDiffOn
  have hr_ne : ∀ p ∈ (coordDomain r₀ : Set (Fin 4 → ℝ)), p 0 ≠ 0 :=
    fun _ hp ↦ (coordDomain_r_pos hr₀ hp).ne'
  have hsin_ne : ∀ p ∈ (coordDomain r₀ : Set (Fin 4 → ℝ)), Real.sin (p 1) ≠ 0 :=
    fun _ hp ↦ coordDomain_sin_theta_ne_zero hp
  have hmaps : MapsTo (fun p : Fin 4 → ℝ ↦ p 0) (coordDomain r₀) (Set.Ioi r₀) :=
    fun _ hp ↦ ((mem_coordDomain_iff r₀ _).1 hp).1
  have hf_comp : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ ↦ f (p 0)) (coordDomain r₀) :=
    hf_smooth.comp hp0 hmaps
  have htwo_r : ContDiffOn ℝ ∞ (fun p : Fin 4 → ℝ ↦ 2 / p 0) (coordDomain r₀) :=
    contDiffOn_const.div hp0 hr_ne
  apply contDiffOn_pi'
  intro i
  fin_cases a <;> fin_cases i
  · exact hf_comp
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact htwo_r.mul hp3.sin
  · exact (htwo_r.mul (hp3.cos.div hp1.sin hsin_ne)).neg
  · exact htwo_r.mul ((hp1.cos.mul hp3.cos).div hp1.sin hsin_ne)
  · exact contDiffOn_const
  · exact (htwo_r.mul hp3.cos).neg
  · exact (htwo_r.mul (hp3.sin.div hp1.sin hsin_ne)).neg
  · exact htwo_r.mul ((hp1.cos.mul hp3.sin).div hp1.sin hsin_ne)
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.div (hp0.mul hf_comp) fun p hp ↦
      mul_ne_zero (hr_ne p hp) (hf_pos (p 0) (hmaps hp)).ne'

/-- Duality of the coframe and dual frame in coordinates: `eᵃ(E_b) = δ_{ab}`. -/
theorem coframeForm_frameVec {f : ℝ → ℝ} {p : Fin 4 → ℝ} (hp0 : p 0 ≠ 0)
    (hsin : Real.sin (p 1) ≠ 0) (hf0 : f (p 0) ≠ 0) (a b : Fin 4) :
    coframeForm f a p (frameVec f b p) = if a = b then 1 else 0 := by
  have hcos : Real.cos (p 3) ^ 2 = 1 - Real.sin (p 3) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p 3)]
  fin_cases a <;> fin_cases b <;>
    simp [-mul_eq_zero, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hp0, hsin, hf0] <;>
    · (try simp only [hcos]); ring

/-- Any coordinate tangent vector `v : Fin 4 → ℝ` expands in the dual frame `frameVec` with
coefficients given by `coframeForm`. -/
theorem eq_sum_coframeForm_smul_frameVec {f : ℝ → ℝ} {p : Fin 4 → ℝ} (hp0 : p 0 ≠ 0)
    (hsin : Real.sin (p 1) ≠ 0) (hf0 : f (p 0) ≠ 0) (v : Fin 4 → ℝ) :
    v = ∑ a : Fin 4, coframeForm f a p v • frameVec f a p := by
  have hcos : Real.cos (p 3) ^ 2 = 1 - Real.sin (p 3) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p 3)]
  ext i
  rw [Finset.sum_apply]
  fin_cases i <;>
    simp [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hp0, hsin, hf0] <;>
    · ring_nf
      simp only [hcos]
      ring

end CoframeAndFrame

/-! ### 3. Symmetric Bilinear Form and Riemannian Metric -/

section Metric

/-- The continuous bilinear form `∑ a, eᵃ ⊗ eᵃ` on `Fin 4 → ℝ` representing a metric of
Eguchi--Hanson type at a coordinate point `p`. -/
def ehBilinear (f : ℝ → ℝ) (p : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ a : Fin 4, (coframeForm f a p).smulRight (coframeForm f a p)

/-- Definitional unfolding of `ehBilinear`. -/
theorem ehBilinear_def (f : ℝ → ℝ) (p : Fin 4 → ℝ) :
    ehBilinear f p = ∑ a : Fin 4, (coframeForm f a p).smulRight (coframeForm f a p) :=
  rfl

/-- Evaluation of `ehBilinear` as the sum of products of coframe pairings. -/
@[simp, grind =]
theorem ehBilinear_apply (f : ℝ → ℝ) (p v w : Fin 4 → ℝ) :
    ehBilinear f p v w = ∑ a : Fin 4, coframeForm f a p v * coframeForm f a p w := by
  simp only [ehBilinear, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- Explicit coordinate formula for `ehBilinear`:
`g = f(r)⁻² dr² + r² (σ₁² + σ₂² + f(r)² σ₃²)`. -/
theorem ehBilinear_eq_explicit (f : ℝ → ℝ) (p v w : Fin 4 → ℝ) :
    ehBilinear f p v w =
      (f (p 0))⁻¹ ^ 2 * (v 0 * w 0) +
        p 0 ^ 2 * (maurerCartanForm 0 p v * maurerCartanForm 0 p w +
          maurerCartanForm 1 p v * maurerCartanForm 1 p w +
          f (p 0) ^ 2 * (maurerCartanForm 2 p v * maurerCartanForm 2 p w)) := by
  simp only [ehBilinear_apply, Fin.sum_univ_four, coframeForm_zero_apply, coframeForm_one_apply,
    coframeForm_two_apply, coframeForm_three_apply]
  ring

/-- Symmetry of `ehBilinear`. -/
theorem ehBilinear_symm (f : ℝ → ℝ) (p v w : Fin 4 → ℝ) :
    ehBilinear f p v w = ehBilinear f p w v := by
  simp only [ehBilinear_apply]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Strict positive-definiteness of `ehBilinear` on `coordDomain r₀`. -/
theorem ehBilinear_pos {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_pos : ∀ r, r₀ < r → 0 < f r) {p : Fin 4 → ℝ} (hp : p ∈ coordDomain r₀)
    {v : Fin 4 → ℝ} (hv : v ≠ 0) : 0 < ehBilinear f p v v := by
  have hnn : 0 ≤ ehBilinear f p v v := by
    rw [ehBilinear_apply]
    exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
  refine hnn.lt_of_ne' fun h0 ↦ hv ?_
  rw [ehBilinear_apply] at h0
  have hterm : ∀ a : Fin 4, coframeForm f a p v * coframeForm f a p v = 0 := fun a ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ mul_self_nonneg _)).1 h0 a (Finset.mem_univ a)
  rw [eq_sum_coframeForm_smul_frameVec (coordDomain_r_pos hr₀ hp).ne'
    (coordDomain_sin_theta_ne_zero hp)
    (hf_pos (p 0) ((mem_coordDomain_iff r₀ p).1 hp).1).ne' v]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [mul_self_eq_zero.1 (hterm a), zero_smul]

/-- `ehBilinear f` is `C^∞` on `coordDomain r₀` whenever `f` is smooth and strictly positive on
`(r₀, ∞)`. -/
theorem contDiffOn_ehBilinear {r₀ : ℝ} {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) :
    ContDiffOn ℝ ∞ (ehBilinear f) (coordDomain r₀) := by
  unfold ehBilinear
  refine ContDiffOn.sum fun a _ ↦ ?_
  have hc := contDiffOn_coframeForm hf_smooth hf_pos a
  exact ((ContinuousLinearMap.smulRightL ℝ (Fin 4 → ℝ)
    ((Fin 4 → ℝ) →L[ℝ] ℝ)).contDiff.comp_contDiffOn hc).clm_apply hc

private theorem trivializationAt_symm_vectorSpace (x y v : Fin 4 → ℝ) :
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) → Type _) x).symm
        y v =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, Fin 4 → ℝ)) (by simp)

private theorem restrictOpen_ehBilinear_apply {r₀ : ℝ} (f : ℝ → ℝ) (x : coordDomain r₀)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear (fun y ↦
      let e := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y
      e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (ehBilinear f y))
      (coordDomain r₀) x v w =
      ehBilinear f (x : Fin 4 → ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w) := by
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
  dsimp only
  rw [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.symm_symm]
  have ev : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v = v :=
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply x v
  have ew : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w = w :=
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply x w
  exact congrArg₂ (fun u v ↦ ehBilinear f (x : Fin 4 → ℝ) u v)
    ((congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) (x : Fin 4 → ℝ)) ev).trans rfl)
    ((congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) (x : Fin 4 → ℝ)) ew).trans rfl)

/-- The `C^∞` Riemannian metric of Eguchi--Hanson type on `coordDomain r₀` associated with a
smooth strictly positive radial profile `f` on `(r₀, ∞)` (`r₀ ≥ 0`). -/
def ehMetric {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin 4 → ℝ) ∞ (Fin 4 → ℝ)
      (fun x : coordDomain r₀ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) where
  inner := TauCeti.Manifold.restrictOpenTangentSpaceBilinear (fun y ↦
    let e := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (ehBilinear f y))
    (coordDomain r₀)
  symm x v w := by
    rw [restrictOpen_ehBilinear_apply, restrictOpen_ehBilinear_apply]
    exact ehBilinear_symm f (x : Fin 4 → ℝ)
      (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v)
      (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w)
  pos x v hv := by
    rw [restrictOpen_ehBilinear_apply]
    exact ehBilinear_pos hr₀ hf_pos x.2
      (by simpa using (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).map_ne_zero_iff.2 hv)
  isVonNBounded x := by
    let e := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x
    let R : ℝ := ∑ a : Fin 4, ‖frameVec f a (x : Fin 4 → ℝ)‖
    refine ((NormedSpace.isVonNBounded_closedBall ℝ (Fin 4 → ℝ) R).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    have hv_sum : ∑ a : Fin 4, coframeForm f a (x : Fin 4 → ℝ) (e v) ^ 2 < 1 := by
      simpa only [Set.mem_ofPred_eq, restrictOpen_ehBilinear_apply, ehBilinear_apply, sq, e] using
        hv
    have hcoeff (a : Fin 4) : |coframeForm f a (x : Fin 4 → ℝ) (e v)| ≤ 1 := by
      have ha_sq : coframeForm f a (x : Fin 4 → ℝ) (e v) ^ 2 ≤
          ∑ b : Fin 4, coframeForm f b (x : Fin 4 → ℝ) (e v) ^ 2 :=
        Finset.single_le_sum (f := fun b : Fin 4 ↦ coframeForm f b (x : Fin 4 → ℝ) (e v) ^ 2)
          (fun b _ ↦ sq_nonneg _) (Finset.mem_univ a)
      have ha_lt : coframeForm f a (x : Fin 4 → ℝ) (e v) ^ 2 < 1 := ha_sq.trans_lt hv_sum
      nlinarith [abs_nonneg (coframeForm f a (x : Fin 4 → ℝ) (e v)),
        sq_abs (coframeForm f a (x : Fin 4 → ℝ) (e v))]
    rw [mem_closedBall_zero_iff]
    calc ‖e v‖ = ‖∑ a : Fin 4, coframeForm f a (x : Fin 4 → ℝ) (e v) •
            frameVec f a (x : Fin 4 → ℝ)‖ := by
          rw [← eq_sum_coframeForm_smul_frameVec (coordDomain_r_pos hr₀ x.2).ne'
            (coordDomain_sin_theta_ne_zero x.2)
            (hf_pos ((x : Fin 4 → ℝ) 0) ((mem_coordDomain_iff r₀ _).1 x.2).1).ne' (e v)]
      _ ≤ ∑ a : Fin 4, ‖coframeForm f a (x : Fin 4 → ℝ) (e v) •
            frameVec f a (x : Fin 4 → ℝ)‖ := norm_sum_le _ _
      _ = ∑ a : Fin 4, |coframeForm f a (x : Fin 4 → ℝ) (e v)| *
            ‖frameVec f a (x : Fin 4 → ℝ)‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ R := Finset.sum_le_sum fun a _ ↦
          mul_le_of_le_one_left (norm_nonneg _) (hcoeff a)
  contMDiff x := by
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
    rw [contMDiffAt_section_iff]
    have hB : ContDiffAt ℝ ∞ (ehBilinear f) (x : Fin 4 → ℝ) :=
      (contDiffOn_ehBilinear hf_smooth hf_pos (x : Fin 4 → ℝ) x.2).contDiffAt
        ((coordDomain r₀).isOpen.mem_nhds x.2)
    convert hB.contMDiffAt using 1
    ext y v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_vectorSpace, ContinuousLinearEquiv.arrowCongr_apply]

/-- Definitional unfolding of `ehMetric`. -/
theorem ehMetric_def {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) :
    (ehMetric hr₀ hf_smooth hf_pos).inner =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (fun y ↦
        let e := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y
        e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (ehBilinear f y))
        (coordDomain r₀) :=
  rfl

/-- Evaluation of `ehMetric` on tangent vectors at `x : coordDomain r₀`. -/
@[simp, grind =]
theorem ehMetric_inner {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (x : coordDomain r₀) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (ehMetric hr₀ hf_smooth hf_pos).inner x v w =
      ehBilinear f (x : Fin 4 → ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w) :=
  restrictOpen_ehBilinear_apply f x v w

/-- The Riemannian inner product on `TauCeti.WithMetric (ehMetric ...)` equals `ehBilinear`. -/
@[grind =]
theorem inner_ehMetric_eq {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    inner ℝ v w =
      ehBilinear f (x.ofWithMetric : Fin 4 → ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w) := by
  rw [TauCeti.WithMetric.inner_def, ehMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  rfl

/-- `TauCeti.WithMetric (ehMetric ...)` inherits Hausdorffness from `coordDomain r₀`. -/
instance instT2SpaceWithMetricEH {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
    (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r) :
    T2Space (TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

end Metric

/-! ### 4. Coordinate Map, Orthonormal Frame, and Smoothness on `WithMetric` -/

section Frame

variable {r₀ : ℝ} {f : ℝ → ℝ} (hr₀ : 0 ≤ r₀)
  (hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi r₀)) (hf_pos : ∀ r, r₀ < r → 0 < f r)

/-- The canonical global coordinate chart `TauCeti.WithMetric (ehMetric ...) → Fin 4 → ℝ`. -/
def ehCoord (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) : Fin 4 → ℝ :=
  (x.ofWithMetric : Fin 4 → ℝ)

/-- Definitional unfolding of `ehCoord`. -/
theorem ehCoord_def (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    ehCoord hr₀ hf_smooth hf_pos x = (x.ofWithMetric : Fin 4 → ℝ) :=
  rfl

/-- Evaluating `ehCoord` on `TauCeti.WithMetric.toWithMetric`. -/
@[simp, grind =]
theorem ehCoord_toWithMetric (x : coordDomain r₀) :
    ehCoord hr₀ hf_smooth hf_pos
        (TauCeti.WithMetric.toWithMetric (ehMetric hr₀ hf_smooth hf_pos) x) =
      (x : Fin 4 → ℝ) := by
  simp [ehCoord]

/-- Every point of the Riemannian manifold lies in the coordinate domain `coordDomain r₀`. -/
theorem ehCoord_mem_coordDomain (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    ehCoord hr₀ hf_smooth hf_pos x ∈ coordDomain r₀ :=
  x.ofWithMetric.2

/-- The global coordinate map `ehCoord` is `C^∞`. -/
theorem contMDiff_ehCoord :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (ehCoord hr₀ hf_smooth hf_pos) :=
  contMDiff_subtype_val.comp TauCeti.WithMetric.contMDiff_ofWithMetric

/-- The differential of `ehCoord` identifies the tangent space at `x` with `Fin 4 → ℝ`. -/
@[simp]
theorem mfderiv_ehCoord_apply (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x v =
      (NormedSpace.fromTangentSpace (ehCoord hr₀ hf_smooth hf_pos x)).symm
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v) := by
  change mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      ((Subtype.val : coordDomain r₀ → Fin 4 → ℝ) ∘ TauCeti.WithMetric.ofWithMetric) x v = _
  rw [TauCeti.WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, Fin 4 → ℝ)) x.ofWithMetric
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) TauCeti.WithMetric.ofWithMetric x v)).trans
    ((TauCeti.WithMetric.mfderiv_ofWithMetric_apply x v).trans rfl)

/-- The differential of `ehCoord` is invertible at every point. -/
theorem isInvertible_mfderiv_ehCoord (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos) x).IsInvertible := by
  refine ⟨(tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).trans
    (NormedSpace.fromTangentSpace (ehCoord hr₀ hf_smooth hf_pos x)).symm, ?_⟩
  ext v
  exact (mfderiv_ehCoord_apply hr₀ hf_smooth hf_pos x v).symm

/-- Each coordinate component `x ↦ ehCoord x i` is `C^∞`. -/
theorem contMDiff_ehCoord_component (i : Fin 4) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞
      (fun x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos) ↦
        ehCoord hr₀ hf_smooth hf_pos x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contMDiff.comp
    (contMDiff_ehCoord hr₀ hf_smooth hf_pos)

/-- The orthonormal frame `E₀, E₁, E₂, E₃` on `TauCeti.WithMetric (ehMetric ...)`. -/
def ehFrame (a : Fin 4) (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm
    (frameVec f a (ehCoord hr₀ hf_smooth hf_pos x))

/-- Definitional unfolding of `ehFrame`. -/
theorem ehFrame_def (a : Fin 4) (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    ehFrame hr₀ hf_smooth hf_pos a x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm
        (frameVec f a (ehCoord hr₀ hf_smooth hf_pos x)) :=
  rfl

/-- Reading `ehFrame` in the model coordinates `Fin 4 → ℝ` yields `frameVec`. -/
@[simp, grind =]
theorem ehFrame_apply (a : Fin 4) (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x (ehFrame hr₀ hf_smooth hf_pos a x) =
      frameVec f a (ehCoord hr₀ hf_smooth hf_pos x) :=
  rfl

/-- Duality between the coframe and `ehFrame` on `TauCeti.WithMetric (ehMetric ...)`:
`eᵃ(E_b) = δ_{ab}`. -/
theorem ehFrame_coframeForm (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    coframeForm f a (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x (ehFrame hr₀ hf_smooth hf_pos b x)) =
      if a = b then 1 else 0 := by
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  rw [ehFrame_apply]
  exact coframeForm_frameVec (coordDomain_r_pos hr₀ hx).ne' (coordDomain_sin_theta_ne_zero hx)
    (hf_pos _ ((mem_coordDomain_iff r₀ _).1 hx).1).ne' a b

/-- The frame sections `ehFrame` satisfy `⟪E_a, E_b⟫ = δ_{ab}`. -/
@[simp, grind =]
theorem inner_ehFrame (a b : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    inner ℝ (ehFrame hr₀ hf_smooth hf_pos a x) (ehFrame hr₀ hf_smooth hf_pos b x) =
      if a = b then 1 else 0 := by
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  rw [inner_ehMetric_eq, ehBilinear_apply, ← ehCoord_def]
  simp only [ehFrame_apply, coframeForm_frameVec (coordDomain_r_pos hr₀ hx).ne'
    (coordDomain_sin_theta_ne_zero hx) (hf_pos _ ((mem_coordDomain_iff r₀ _).1 hx).1).ne']
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab, Ne.symm hab]

/-- Inner product with `ehFrame ... a x` on the left equals the coframe pairing `eᵃ`. -/
theorem inner_ehFrame_left (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    inner ℝ (ehFrame hr₀ hf_smooth hf_pos a x) v =
      coframeForm f a (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v) := by
  have hx := ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x
  rw [inner_ehMetric_eq, ehBilinear_apply, ← ehCoord_def]
  simp only [ehFrame_apply, coframeForm_frameVec (coordDomain_r_pos hr₀ hx).ne'
    (coordDomain_sin_theta_ne_zero hx) (hf_pos _ ((mem_coordDomain_iff r₀ _).1 hx).1).ne']
  simp

/-- Inner product with `ehFrame ... a x` on the right equals the coframe pairing `eᵃ`. -/
theorem inner_ehFrame_right (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    inner ℝ v (ehFrame hr₀ hf_smooth hf_pos a x) =
      coframeForm f a (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v) := by
  rw [real_inner_comm, inner_ehFrame_left]

/-- `ehFrame` is an orthonormal family at every point of `TauCeti.WithMetric (ehMetric ...)`. -/
theorem orthonormal_ehFrame (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)) :
    Orthonormal ℝ (fun a ↦ ehFrame hr₀ hf_smooth hf_pos a x) := by
  rw [orthonormal_iff_ite]
  intro a b
  exact inner_ehFrame hr₀ hf_smooth hf_pos a b x

private theorem ehFrame_eq_mpullback (a : Fin 4) :
    ehFrame hr₀ hf_smooth hf_pos a =
      VectorField.mpullback 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (ehCoord hr₀ hf_smooth hf_pos)
        (fun y : Fin 4 → ℝ ↦ (NormedSpace.fromTangentSpace y).symm (frameVec f a y)) := by
  funext x
  rw [VectorField.mpullback_apply]
  symm
  refine (isInvertible_mfderiv_ehCoord hr₀ hf_smooth hf_pos x).inverse_apply_eq.mpr ?_
  rw [mfderiv_ehCoord_apply, ehFrame_apply]

/-- Each orthonormal frame vector field `ehFrame ... a` is `C^∞` globally on
`TauCeti.WithMetric (ehMetric ...)`. -/
theorem contMDiff_ehFrame (a : Fin 4) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
      (T% (ehFrame hr₀ hf_smooth hf_pos a)) := by
  rw [ehFrame_eq_mpullback]
  intro x
  let V : (y : Fin 4 → ℝ) → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (frameVec f a y)
  have hVx : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞
      (fun z ↦ (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)))
      (ehCoord hr₀ hf_smooth hf_pos x) := by
    rw [contMDiffAt_vectorSpace_iff_contDiffAt]
    exact (contDiffOn_frameVec hr₀ hf_smooth hf_pos a _
      (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x)).contDiffAt
      ((coordDomain r₀).isOpen.mem_nhds (ehCoord_mem_coordDomain hr₀ hf_smooth hf_pos x))
  exact hVx.mpullback_vectorField_preimage
    ((contMDiff_ehCoord hr₀ hf_smooth hf_pos) x)
    (isInvertible_mfderiv_ehCoord hr₀ hf_smooth hf_pos x) le_rfl

/-- `ehFrame` forms a `C^∞` global local frame on `TauCeti.WithMetric (ehMetric ...)` in
Mathlib's `IsLocalFrameOn` sense. -/
theorem isLocalFrameOn_ehFrame :
    IsLocalFrameOn 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ∞ (ehFrame hr₀ hf_smooth hf_pos) Set.univ where
  linearIndependent _ := (orthonormal_ehFrame hr₀ hf_smooth hf_pos _).linearIndependent
  generating {x} _ := by
    have hli := (orthonormal_ehFrame hr₀ hf_smooth hf_pos x).linearIndependent
    refine (hli.span_eq_top_of_card_eq_finrank' ?_).ge
    have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) =
        Module.finrank ℝ (Fin 4 → ℝ) := rfl
    rw [Fintype.card_fin, hrank, Module.finrank_fin_fun]
  contMDiffOn a := (contMDiff_ehFrame hr₀ hf_smooth hf_pos a).contMDiffOn

/-- The frame coefficients of `isLocalFrameOn_ehFrame` are the coframe pairings `eᵃ`. -/
@[simp]
theorem coeff_isLocalFrameOn_ehFrame (a : Fin 4)
    (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).coeff a x v =
      coframeForm f a (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v) := by
  rw [(isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).coeff_eq_inner (Set.mem_univ x)
    (orthonormal_ehFrame hr₀ hf_smooth hf_pos x), inner_ehFrame_left]

/-- Every tangent vector expands in `ehFrame` with coefficients given by `coframeForm`. -/
theorem eq_sum_coframeForm_smul_ehFrame (x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v = ∑ a : Fin 4,
      coframeForm f a (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v) •
        ehFrame hr₀ hf_smooth hf_pos a x := by
  have h := (isLocalFrameOn_ehFrame hr₀ hf_smooth hf_pos).coeff_sum_eq
    (FiberBundle.extend (Fin 4 → ℝ) v) (Set.mem_univ x)
  simpa only [FiberBundle.extend_apply_self, coeff_isLocalFrameOn_ehFrame] using h

/-- Chain rule along `ehCoord` for vector-valued maps out of `Fin 4 → ℝ`. -/
theorem mvfderiv_comp_ehCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : (Fin 4 → ℝ) → F} {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hh : DifferentiableAt ℝ h (ehCoord hr₀ hf_smooth hf_pos x))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (h ∘ ehCoord hr₀ hf_smooth hf_pos) x v =
      fderiv ℝ h (ehCoord hr₀ hf_smooth hf_pos x)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v) := by
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hh
      ((contMDiff_ehCoord hr₀ hf_smooth hf_pos).mdifferentiableAt (by simp)),
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_ehCoord_apply]
  rfl

/-- Directional derivative of `h ∘ ehCoord` along the orthonormal frame vector `ehFrame ... a x`. -/
theorem mvfderiv_comp_ehCoord_ehFrame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : (Fin 4 → ℝ) → F} {x : TauCeti.WithMetric (ehMetric hr₀ hf_smooth hf_pos)}
    (hh : DifferentiableAt ℝ h (ehCoord hr₀ hf_smooth hf_pos x)) (a : Fin 4) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (h ∘ ehCoord hr₀ hf_smooth hf_pos) x
        (ehFrame hr₀ hf_smooth hf_pos a x) =
      fderiv ℝ h (ehCoord hr₀ hf_smooth hf_pos x)
        (frameVec f a (ehCoord hr₀ hf_smooth hf_pos x)) := by
  rw [mvfderiv_comp_ehCoord hr₀ hf_smooth hf_pos hh, ehFrame_apply]

end Frame

/-! ### 5. Eguchi--Hanson and LeBrun--Zhang Profile Functions and Metric Specializations -/

section Specializations

/-! #### Eguchi--Hanson Metric (`B > 0`) -/

/-- The radial bolt threshold `r₀ = B^(1/4)` for the Eguchi--Hanson metric. -/
def ehThreshold (B : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt B)

/-- Definitional unfolding of `ehThreshold`. -/
theorem ehThreshold_def (B : ℝ) : ehThreshold B = Real.sqrt (Real.sqrt B) :=
  rfl

/-- `ehThreshold B` is always nonnegative. -/
theorem ehThreshold_nonneg (B : ℝ) : 0 ≤ ehThreshold B :=
  Real.sqrt_nonneg _

/-- `ehThreshold B` is strictly positive when `0 < B`. -/
theorem ehThreshold_pos {B : ℝ} (hB : 0 < B) : 0 < ehThreshold B :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 hB)

/-- `(ehThreshold B)^4 = B` for `0 ≤ B`. -/
@[simp]
theorem ehThreshold_pow_four {B : ℝ} (hB : 0 ≤ B) : ehThreshold B ^ 4 = B := by
  rw [ehThreshold_def, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg B), Real.sq_sqrt hB]

/-- `ehThreshold B = B ^ (1 / 4 : ℝ)` for `0 ≤ B`. -/
theorem ehThreshold_eq_rpow {B : ℝ} (hB : 0 ≤ B) : ehThreshold B = B ^ (1 / 4 : ℝ) := by
  rw [ehThreshold_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hB]
  norm_num

/-- The Eguchi--Hanson radial profile `f(r) = √(1 - B / r⁴)`. -/
def ehProfile (B r : ℝ) : ℝ :=
  Real.sqrt (1 - B / r ^ 4)

/-- Definitional unfolding of `ehProfile`. -/
theorem ehProfile_def (B r : ℝ) : ehProfile B r = Real.sqrt (1 - B / r ^ 4) :=
  rfl

private theorem ehRadicand_pos {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    0 < 1 - B / r ^ 4 := by
  have hr₀_pos : 0 < ehThreshold B := ehThreshold_pos hB
  have hr_pos : 0 < r := hr₀_pos.trans hr
  have hpow : B < r ^ 4 := by
    rw [← ehThreshold_pow_four hB.le]
    exact pow_lt_pow_left₀ hr hr₀_pos.le (by norm_num)
  rw [sub_pos, div_lt_one (pow_pos hr_pos 4)]
  exact hpow

/-- `ehProfile B r > 0` for `r > ehThreshold B` (`B > 0`). -/
theorem ehProfile_pos {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    0 < ehProfile B r :=
  Real.sqrt_pos.2 (ehRadicand_pos hB hr)

/-- `ehProfile B r ^ 2 = 1 - B / r⁴` for `r > ehThreshold B` (`B > 0`). -/
theorem ehProfile_sq {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    ehProfile B r ^ 2 = 1 - B / r ^ 4 :=
  Real.sq_sqrt (ehRadicand_pos hB hr).le

/-- `ehProfile B` is `C^∞` on `(ehThreshold B, ∞)` for `B > 0`. -/
theorem contDiffOn_ehProfile {B : ℝ} (hB : 0 < B) :
    ContDiffOn ℝ ∞ (ehProfile B) (Set.Ioi (ehThreshold B)) := by
  refine ContDiffOn.sqrt ?_ fun r hr ↦ (ehRadicand_pos hB hr).ne'
  refine contDiffOn_const.sub (contDiffOn_const.div (contDiffOn_id.pow 4) fun r hr ↦ ?_)
  exact pow_ne_zero 4 ((ehThreshold_pos hB).trans hr).ne'

/-- Exact derivative `HasDerivAt` of `ehProfile B` on `(ehThreshold B, ∞)`. -/
theorem hasDerivAt_ehProfile {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    HasDerivAt (ehProfile B) (2 * B / (r ^ 5 * ehProfile B r)) r := by
  have hr_pos : 0 < r := (ehThreshold_pos hB).trans hr
  have hf_pos : 0 < ehProfile B r := ehProfile_pos hB hr
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have hdiv : HasDerivAt (fun t : ℝ ↦ B / t ^ 4) (-(B * (4 * r ^ 3)) / (r ^ 4) ^ 2) r := by
    simpa using (hasDerivAt_const r B).fun_div hpow (pow_ne_zero 4 hr_pos.ne')
  have hrad : HasDerivAt (fun t : ℝ ↦ 1 - B / t ^ 4) (0 - -(B * (4 * r ^ 3)) / (r ^ 4) ^ 2) r :=
    (hasDerivAt_const r 1).fun_sub hdiv
  have hsqrt := hrad.sqrt (ehRadicand_pos hB hr).ne'
  refine hsqrt.congr_deriv ?_
  rw [← ehProfile_def]
  field_simp [hr_pos.ne', hf_pos.ne']
  ring

/-- Derivative of `ehProfile B` on `(ehThreshold B, ∞)`. -/
theorem deriv_ehProfile {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    deriv (ehProfile B) r = 2 * B / (r ^ 5 * ehProfile B r) :=
  (hasDerivAt_ehProfile hB hr).deriv

/-- Anti-self-dual / Ricci-flat profile identity for `ehProfile B`:
`f / r + f' = 2 / (r f) - f / r` (equivalently `f / r + f' / 2 - 1 / (r f) = 0`). -/
theorem ehProfile_ode_selfDual {B r : ℝ} (hB : 0 < B) (hr : ehThreshold B < r) :
    ehProfile B r / r + deriv (ehProfile B) r = 2 / (r * ehProfile B r) - ehProfile B r / r := by
  have hr_pos : 0 < r := (ehThreshold_pos hB).trans hr
  have hf_pos : 0 < ehProfile B r := ehProfile_pos hB hr
  have hmul : ehProfile B r ^ 2 * r ^ 4 = r ^ 4 - B := by
    rw [ehProfile_sq hB hr]
    field_simp [hr_pos.ne']
  rw [deriv_ehProfile hB hr]
  field_simp [hr_pos.ne', hf_pos.ne']
  linarith

/-- The Ricci-flat Eguchi--Hanson metric
`g = (1 - B / r⁴)⁻¹ dr² + r² (σ₁² + σ₂² + (1 - B / r⁴) σ₃²)`
on `coordDomain (ehThreshold B)` for `B > 0`. -/
def eguchiHansonMetric {B : ℝ} (hB : 0 < B) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin 4 → ℝ) ∞ (Fin 4 → ℝ)
      (fun x : coordDomain (ehThreshold B) ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  ehMetric (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr)

/-- Definitional unfolding of `eguchiHansonMetric`. -/
theorem eguchiHansonMetric_def {B : ℝ} (hB : 0 < B) :
    eguchiHansonMetric hB =
      ehMetric (ehThreshold_nonneg B) (contDiffOn_ehProfile hB) (fun _ hr ↦ ehProfile_pos hB hr) :=
  rfl

/-- Evaluation of `eguchiHansonMetric` on tangent vectors. -/
@[simp, grind =]
theorem eguchiHansonMetric_inner {B : ℝ} (hB : 0 < B)
    (x : coordDomain (ehThreshold B)) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (eguchiHansonMetric hB).inner x v w =
      ehBilinear (ehProfile B) (x : Fin 4 → ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w) :=
  ehMetric_inner (ehThreshold_nonneg B) (contDiffOn_ehProfile hB)
    (fun _ hr ↦ ehProfile_pos hB hr) x v w

/-! #### LeBrun--Zhang Scalar-Flat Metrics (`d > 2`, `B > 0`) -/

/-- The radial bolt threshold `r₀ = (B / (d - 1))^(1/4)` for the LeBrun--Zhang scalar-flat
metrics of Eguchi--Hanson type. -/
def lebrunZhangThreshold (d : ℕ) (B : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (B / ((d : ℝ) - 1)))

/-- Definitional unfolding of `lebrunZhangThreshold`. -/
theorem lebrunZhangThreshold_def (d : ℕ) (B : ℝ) :
    lebrunZhangThreshold d B = Real.sqrt (Real.sqrt (B / ((d : ℝ) - 1))) :=
  rfl

/-- `lebrunZhangThreshold d B` is always nonnegative. -/
theorem lebrunZhangThreshold_nonneg (d : ℕ) (B : ℝ) : 0 ≤ lebrunZhangThreshold d B :=
  Real.sqrt_nonneg _

/-- `lebrunZhangThreshold d B > 0` for `1 < d` and `0 < B`. -/
theorem lebrunZhangThreshold_pos {d : ℕ} {B : ℝ} (hd : 1 < d) (hB : 0 < B) :
    0 < lebrunZhangThreshold d B := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos hB hd1))

/-- `(lebrunZhangThreshold d B)^4 = B / (d - 1)` for `1 < d` and `0 ≤ B`. -/
@[simp]
theorem lebrunZhangThreshold_pow_four {d : ℕ} {B : ℝ} (hd : 1 < d) (hB : 0 ≤ B) :
    lebrunZhangThreshold d B ^ 4 = B / ((d : ℝ) - 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  rw [lebrunZhangThreshold_def, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hB hd1.le)]

/-- `lebrunZhangThreshold d B = (B / (d - 1)) ^ (1 / 4 : ℝ)` for `1 < d` and `0 ≤ B`. -/
theorem lebrunZhangThreshold_eq_rpow {d : ℕ} {B : ℝ} (hd : 1 < d) (hB : 0 ≤ B) :
    lebrunZhangThreshold d B = (B / ((d : ℝ) - 1)) ^ (1 / 4 : ℝ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  rw [lebrunZhangThreshold_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (div_nonneg hB hd1.le)]
  norm_num

/-- At `d = 2`, `lebrunZhangThreshold 2 B` reduces to `ehThreshold B`. -/
@[simp]
theorem lebrunZhangThreshold_two (B : ℝ) : lebrunZhangThreshold 2 B = ehThreshold B := by
  rw [lebrunZhangThreshold_def, ehThreshold_def]
  norm_num

/-- The LeBrun--Zhang parameter `A = -((d - 2) / 2) √(B / (d - 1))`. -/
def lebrunZhangParamA (d : ℕ) (B : ℝ) : ℝ :=
  -(((d : ℝ) - 2) / 2) * Real.sqrt (B / ((d : ℝ) - 1))

/-- Definitional unfolding of `lebrunZhangParamA`. -/
theorem lebrunZhangParamA_def (d : ℕ) (B : ℝ) :
    lebrunZhangParamA d B = -(((d : ℝ) - 2) / 2) * Real.sqrt (B / ((d : ℝ) - 1)) :=
  rfl

/-- At `d = 2`, `lebrunZhangParamA 2 B = 0`. -/
@[simp]
theorem lebrunZhangParamA_two (B : ℝ) : lebrunZhangParamA 2 B = 0 := by
  simp [lebrunZhangParamA_def]

/-- `lebrunZhangParamA d B < 0` for `2 < d` and `0 < B`. -/
theorem lebrunZhangParamA_neg {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    lebrunZhangParamA d B < 0 := by
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (2 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsqrt : 0 < Real.sqrt (B / ((d : ℝ) - 1)) := Real.sqrt_pos.2 (div_pos hB hd1)
  rw [lebrunZhangParamA_def]
  nlinarith

/-- Expressing `lebrunZhangParamA` in terms of `lebrunZhangThreshold d B ^ 2`. -/
theorem lebrunZhangParamA_eq_threshold_sq (d : ℕ) (B : ℝ) :
    lebrunZhangParamA d B = -(((d : ℝ) - 2) / 2) * lebrunZhangThreshold d B ^ 2 := by
  rw [lebrunZhangParamA_def, lebrunZhangThreshold_def, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- The LeBrun--Zhang radial profile `f(r) = √(1 - 2A / r² - B / r⁴)`. -/
def lebrunZhangProfile (d : ℕ) (B r : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * lebrunZhangParamA d B / r ^ 2 - B / r ^ 4)

/-- Definitional unfolding of `lebrunZhangProfile`. -/
theorem lebrunZhangProfile_def (d : ℕ) (B r : ℝ) :
    lebrunZhangProfile d B r = Real.sqrt (1 - 2 * lebrunZhangParamA d B / r ^ 2 - B / r ^ 4) :=
  rfl

/-- At `d = 2`, `lebrunZhangProfile 2 B r` reduces to `ehProfile B r`. -/
@[simp]
theorem lebrunZhangProfile_two (B r : ℝ) :
    lebrunZhangProfile 2 B r = ehProfile B r := by
  simp [lebrunZhangProfile_def, ehProfile_def]

/-- Exact factorization of the radial quartic numerator:
`r⁴ - 2 A r² - B = (r² - r₀²) (r² + (d - 1) r₀²)`. -/
theorem lebrunZhang_poly_eq {d : ℕ} {B : ℝ} (hd : 1 < d) (hB : 0 ≤ B) (r : ℝ) :
    r ^ 4 - 2 * lebrunZhangParamA d B * r ^ 2 - B =
      (r ^ 2 - lebrunZhangThreshold d B ^ 2) *
        (r ^ 2 + ((d : ℝ) - 1) * lebrunZhangThreshold d B ^ 2) := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  set r₀ := lebrunZhangThreshold d B
  have hB_eq : B = ((d : ℝ) - 1) * r₀ ^ 4 := by
    have h4 : r₀ ^ 4 = B / ((d : ℝ) - 1) := lebrunZhangThreshold_pow_four hd hB
    field_simp [hd1] at h4 ⊢
    linarith
  have hA_eq : lebrunZhangParamA d B = -(((d : ℝ) - 2) / 2) * r₀ ^ 2 :=
    lebrunZhangParamA_eq_threshold_sq d B
  rw [hA_eq, hB_eq]
  ring

private theorem lebrunZhangRadicand_eq {d : ℕ} {B : ℝ} (hd : 1 < d) (hB : 0 ≤ B)
    {r : ℝ} (hr0 : r ≠ 0) :
    1 - 2 * lebrunZhangParamA d B / r ^ 2 - B / r ^ 4 =
      (r ^ 2 - lebrunZhangThreshold d B ^ 2) *
        (r ^ 2 + ((d : ℝ) - 1) * lebrunZhangThreshold d B ^ 2) / r ^ 4 := by
  have hpoly := lebrunZhang_poly_eq hd hB r
  field_simp [hr0]
  linarith

private theorem lebrunZhangRadicand_pos {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    0 < 1 - 2 * lebrunZhangParamA d B / r ^ 2 - B / r ^ 4 := by
  have hr₀_pos : 0 < lebrunZhangThreshold d B := lebrunZhangThreshold_pos hd hB
  have hr_pos : 0 < r := hr₀_pos.trans hr
  rw [lebrunZhangRadicand_eq hd hB.le hr_pos.ne']
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have h1 : 0 < r ^ 2 - lebrunZhangThreshold d B ^ 2 :=
    sub_pos.2 (sq_lt_sq' (by linarith) hr)
  have h2 : 0 < r ^ 2 + ((d : ℝ) - 1) * lebrunZhangThreshold d B ^ 2 := by positivity
  exact div_pos (mul_pos h1 h2) (pow_pos hr_pos 4)

/-- `lebrunZhangProfile d B r > 0` for `r > lebrunZhangThreshold d B` (`d > 1`, `B > 0`). -/
theorem lebrunZhangProfile_pos {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    0 < lebrunZhangProfile d B r :=
  Real.sqrt_pos.2 (lebrunZhangRadicand_pos hd hB hr)

/-- `lebrunZhangProfile d B r ^ 2 = 1 - 2A / r² - B / r⁴` for `r > lebrunZhangThreshold d B`. -/
theorem lebrunZhangProfile_sq {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    lebrunZhangProfile d B r ^ 2 = 1 - 2 * lebrunZhangParamA d B / r ^ 2 - B / r ^ 4 :=
  Real.sq_sqrt (lebrunZhangRadicand_pos hd hB hr).le

/-- Factorized representation of `lebrunZhangProfile`:
`f(r) = √((r² - r₀²) (r² + (d - 1) r₀²) / r⁴)`. -/
theorem lebrunZhangProfile_eq_factorized {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 ≤ B)
    (hr0 : r ≠ 0) :
    lebrunZhangProfile d B r =
      Real.sqrt ((r ^ 2 - lebrunZhangThreshold d B ^ 2) *
        (r ^ 2 + ((d : ℝ) - 1) * lebrunZhangThreshold d B ^ 2) / r ^ 4) := by
  rw [lebrunZhangProfile_def, lebrunZhangRadicand_eq hd hB hr0]

/-- `lebrunZhangProfile d B` is `C^∞` on `(lebrunZhangThreshold d B, ∞)` for `d > 1`, `B > 0`. -/
theorem contDiffOn_lebrunZhangProfile {d : ℕ} {B : ℝ} (hd : 1 < d) (hB : 0 < B) :
    ContDiffOn ℝ ∞ (lebrunZhangProfile d B) (Set.Ioi (lebrunZhangThreshold d B)) := by
  refine ContDiffOn.sqrt ?_ fun r hr ↦ (lebrunZhangRadicand_pos hd hB hr).ne'
  have hr_ne : ∀ r ∈ Set.Ioi (lebrunZhangThreshold d B), r ≠ 0 :=
    fun r hr ↦ ((lebrunZhangThreshold_pos hd hB).trans hr).ne'
  refine (contDiffOn_const.sub (contDiffOn_const.div (contDiffOn_id.pow 2)
    fun r hr ↦ pow_ne_zero 2 (hr_ne r hr))).sub
      (contDiffOn_const.div (contDiffOn_id.pow 4) fun r hr ↦ pow_ne_zero 4 (hr_ne r hr))

/-- Exact derivative `HasDerivAt` of `lebrunZhangProfile d B` on
`(lebrunZhangThreshold d B, ∞)`. -/
theorem hasDerivAt_lebrunZhangProfile {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    HasDerivAt (lebrunZhangProfile d B)
      ((2 * lebrunZhangParamA d B * r ^ 2 + 2 * B) / (r ^ 5 * lebrunZhangProfile d B r)) r := by
  have hr_pos : 0 < r := (lebrunZhangThreshold_pos hd hB).trans hr
  have hf_pos : 0 < lebrunZhangProfile d B r := lebrunZhangProfile_pos hd hB hr
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have hdiv2 : HasDerivAt (fun t : ℝ ↦ 2 * lebrunZhangParamA d B / t ^ 2)
      (-(2 * lebrunZhangParamA d B * (2 * r)) / (r ^ 2) ^ 2) r := by
    simpa using (hasDerivAt_const r (2 * lebrunZhangParamA d B)).fun_div h2
      (pow_ne_zero 2 hr_pos.ne')
  have hdiv4 : HasDerivAt (fun t : ℝ ↦ B / t ^ 4) (-(B * (4 * r ^ 3)) / (r ^ 4) ^ 2) r := by
    simpa using (hasDerivAt_const r B).fun_div h4 (pow_ne_zero 4 hr_pos.ne')
  have hrad := ((hasDerivAt_const r 1).fun_sub hdiv2).fun_sub hdiv4
  have hsqrt := hrad.sqrt (lebrunZhangRadicand_pos hd hB hr).ne'
  refine hsqrt.congr_deriv ?_
  rw [← lebrunZhangProfile_def]
  field_simp [hr_pos.ne', hf_pos.ne']
  ring

/-- Derivative of `lebrunZhangProfile d B` on `(lebrunZhangThreshold d B, ∞)`. -/
theorem deriv_lebrunZhangProfile {d : ℕ} {B r : ℝ} (hd : 1 < d) (hB : 0 < B)
    (hr : lebrunZhangThreshold d B < r) :
    deriv (lebrunZhangProfile d B) r =
      (2 * lebrunZhangParamA d B * r ^ 2 + 2 * B) / (r ^ 5 * lebrunZhangProfile d B r) :=
  (hasDerivAt_lebrunZhangProfile hd hB hr).deriv

/-- The LeBrun--Zhang scalar-flat metric of Eguchi--Hanson type
`g = (1 - 2A / r² - B / r⁴)⁻¹ dr² + r² (σ₁² + σ₂² + (1 - 2A / r² - B / r⁴) σ₃²)`
on `coordDomain (lebrunZhangThreshold d B)` for integer `d > 2` and `B > 0`. -/
def lebrunZhangMetric {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin 4 → ℝ) ∞ (Fin 4 → ℝ)
      (fun x : coordDomain (lebrunZhangThreshold d B) ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  ehMetric (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
    (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr)

/-- Definitional unfolding of `lebrunZhangMetric`. -/
theorem lebrunZhangMetric_def {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B) :
    lebrunZhangMetric hd hB =
      ehMetric (lebrunZhangThreshold_nonneg d B)
        (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
        (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) :=
  rfl

/-- Evaluation of `lebrunZhangMetric` on tangent vectors. -/
@[simp, grind =]
theorem lebrunZhangMetric_inner {d : ℕ} {B : ℝ} (hd : 2 < d) (hB : 0 < B)
    (x : coordDomain (lebrunZhangThreshold d B)) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (lebrunZhangMetric hd hB).inner x v w =
      ehBilinear (lebrunZhangProfile d B) (x : Fin 4 → ℝ)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v)
        (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w) :=
  ehMetric_inner (lebrunZhangThreshold_nonneg d B)
    (contDiffOn_lebrunZhangProfile (lt_trans one_lt_two hd) hB)
    (fun _ hr ↦ lebrunZhangProfile_pos (lt_trans one_lt_two hd) hB hr) x v w

end Specializations

end

end Papers.arxiv_2305_18344
