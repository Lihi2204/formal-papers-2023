module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Euclidean Coordinate Spaces and `L^2` Bilinear Pairings

Develops the Euclidean coordinate spaces `Vec2` and `Vec3` (`EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)`), componentwise constructors and inner-product identities, and scalar
and vector `L^2` pairings together with bundled `ℝ`-bilinear forms on continuous functions over
compact domains under standard Lean axioms.

## Main declarations

* Coordinates: `Vec2`, `Vec3`, `vec2`, `vec3`, `ext_vec2`, `ext_vec3`, `inner_vec2`, `inner_vec3`.
* `L^2` pairings: `l2InnerScalar`, `l2InnerVec`, `contOnSubmodule`, `l2BilinScalar`, `l2BilinVec`.

## Source correspondence

* Euclidean `L^2` scalar and vector inner products over master elements: `main.tex` Sections 3–5
  (lines 176–939).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06986

open MeasureTheory Set

/-! ### 1. Euclidean 2D and 3D Coordinate Vectors -/

/-- Two-dimensional Euclidean coordinate space `\mathbb{R}^2`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean coordinate space `\mathbb{R}^3`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Constructs a vector `(x, y)` in `Vec2`. -/
@[expose] noncomputable def vec2 (x y : ℝ) : Vec2 := WithLp.toLp 2 ![x, y]

/-- Explicit definition of `vec2` via `WithLp.toLp`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `vec2 x y`. -/
@[simp] theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp] theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := by rfl

/-- Coordinate reconstruction identity for `Vec2`. -/
@[simp] theorem vec2_eta (p : Vec2) : vec2 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl

/-- Coordinate extensionality for `Vec2`. -/
theorem ext_vec2 {p q : Vec2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> assumption

/-- The origin `(0, 0)` in `Vec2`. -/
@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := by exact ext_vec2 rfl rfl

/-- Componentwise addition for `vec2`. -/
@[simp] theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by exact ext_vec2 rfl rfl

/-- Componentwise subtraction for `vec2`. -/
@[simp] theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by exact ext_vec2 rfl rfl

/-- Componentwise negation for `vec2`. -/
@[simp] theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by exact ext_vec2 rfl rfl

/-- Scalar multiplication for `vec2`. -/
@[simp] theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  exact ext_vec2 rfl rfl

/-- Euclidean inner product of two `vec2` vectors. -/
@[simp] theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Continuity of `vec2` on `\mathbb{R} \times \mathbb{R}`. -/
theorem continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i; exacts [continuous_fst, continuous_snd]

/-- Continuity of a map into `Vec2` assembled from two continuous scalar components. -/
theorem Continuous.vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ vec2 (f x) (g x)) := by
  exact continuous_vec2.comp (hf.prodMk hg)

/-- `ContinuousOn` for a map into `Vec2` assembled from two scalar components. -/
theorem ContinuousOn.vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ vec2 (f x) (g x)) s := by
  exact continuous_vec2.comp_continuousOn (hf.prodMk hg)

/-- Constructs a vector `(x, y, z)` in `Vec3`. -/
@[expose] noncomputable def vec3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

/-- Explicit definition of `vec3` via `WithLp.toLp`. -/
theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

/-- First coordinate of `vec3 x y z`. -/
@[simp] theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl

/-- Second coordinate of `vec3 x y z`. -/
@[simp] theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl

/-- Third coordinate of `vec3 x y z`. -/
@[simp] theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

/-- Coordinate reconstruction identity for `Vec3`. -/
@[simp] theorem vec3_eta (p : Vec3) : vec3 (p 0) (p 1) (p 2) = p := by ext i; fin_cases i <;> rfl

/-- Coordinate extensionality for `Vec3`. -/
theorem ext_vec3 {p q : Vec3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

/-- The origin `(0, 0, 0)` in `Vec3`. -/
@[simp] theorem vec3_zero_zero_zero : vec3 0 0 0 = 0 := by exact ext_vec3 rfl rfl rfl

/-- Componentwise addition for `vec3`. -/
@[simp] theorem vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  exact ext_vec3 rfl rfl rfl

/-- Componentwise subtraction for `vec3`. -/
@[simp] theorem vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  exact ext_vec3 rfl rfl rfl

/-- Componentwise negation for `vec3`. -/
@[simp] theorem vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := by
  exact ext_vec3 rfl rfl rfl

/-- Scalar multiplication for `vec3`. -/
@[simp] theorem vec3_smul (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  exact ext_vec3 rfl rfl rfl

/-- Euclidean inner product of two `vec3` vectors. -/
@[simp] theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- Continuity of `vec3` on `\mathbb{R} \times \mathbb{R} \times \mathbb{R}`. -/
theorem continuous_vec3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ vec3 p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i; exacts [continuous_fst, continuous_snd.fst, continuous_snd.snd]

/-- Continuity of a map into `Vec3` assembled from three continuous scalar components. -/
theorem Continuous.vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x ↦ vec3 (f x) (g x) (h x)) := by
  exact continuous_vec3.comp (hf.prodMk (hg.prodMk hh))

/-- `ContinuousOn` for a map into `Vec3` assembled from three scalar components. -/
theorem ContinuousOn.vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun x ↦ vec3 (f x) (g x) (h x)) s := by
  exact continuous_vec3.comp_continuousOn (hf.prodMk (hg.prodMk hh))

/-! ### 2. Scalar and Vector `L^2` Pairings and Bilinear Forms -/

section L2Scalar
variable {E : Type*} [MeasureSpace E]

/-- Scalar `L^2` inner product `\int_\Omega u(x) v(x) \, \mathrm{d}x` over a domain `\Omega`. -/
noncomputable def l2InnerScalar (Ω : Set E) (u v : E → ℝ) : ℝ := ∫ x in Ω, u x * v x

/-- Integral formula for `l2InnerScalar`. -/
theorem l2InnerScalar_def (Ω : Set E) (u v : E → ℝ) :
    l2InnerScalar Ω u v = ∫ x in Ω, u x * v x := by rfl

/-- Symmetry of `l2InnerScalar`. -/
theorem l2InnerScalar_comm (Ω : Set E) (u v : E → ℝ) :
    l2InnerScalar Ω u v = l2InnerScalar Ω v u := by simp only [l2InnerScalar, mul_comm]

/-- Left zero law for `l2InnerScalar`. -/
@[simp] theorem l2InnerScalar_zero_left (Ω : Set E) (v : E → ℝ) : l2InnerScalar Ω 0 v = 0 := by
  simp [l2InnerScalar]

/-- Right zero law for `l2InnerScalar`. -/
@[simp] theorem l2InnerScalar_zero_right (Ω : Set E) (u : E → ℝ) : l2InnerScalar Ω u 0 = 0 := by
  simp [l2InnerScalar]

/-- Left scalar linearity of `l2InnerScalar`. -/
theorem l2InnerScalar_smul_left (Ω : Set E) (c : ℝ) (u v : E → ℝ) :
    l2InnerScalar Ω (c • u) v = c * l2InnerScalar Ω u v := by
  simp only [l2InnerScalar, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Right scalar linearity of `l2InnerScalar`. -/
theorem l2InnerScalar_smul_right (Ω : Set E) (c : ℝ) (u v : E → ℝ) :
    l2InnerScalar Ω u (c • v) = c * l2InnerScalar Ω u v := by
  rw [l2InnerScalar_comm, l2InnerScalar_smul_left, l2InnerScalar_comm]

/-- Left additivity of `l2InnerScalar` under integrability of the products. -/
theorem l2InnerScalar_add_left {Ω : Set E} {u₁ u₂ v : E → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u₁ x * v x) Ω) (h₂ : IntegrableOn (fun x ↦ u₂ x * v x) Ω) :
    l2InnerScalar Ω (u₁ + u₂) v = l2InnerScalar Ω u₁ v + l2InnerScalar Ω u₂ v := by
  simp only [l2InnerScalar, Pi.add_apply, add_mul]; exact integral_add h₁ h₂

/-- Right additivity of `l2InnerScalar` under integrability of the products. -/
theorem l2InnerScalar_add_right {Ω : Set E} {u v₁ v₂ : E → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u x * v₁ x) Ω) (h₂ : IntegrableOn (fun x ↦ u x * v₂ x) Ω) :
    l2InnerScalar Ω u (v₁ + v₂) = l2InnerScalar Ω u v₁ + l2InnerScalar Ω u v₂ := by
  simp only [l2InnerScalar, Pi.add_apply, mul_add]; exact integral_add h₁ h₂

/-- Left subtraction linearity of `l2InnerScalar` under integrability of the products. -/
theorem l2InnerScalar_sub_left {Ω : Set E} {u₁ u₂ v : E → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u₁ x * v x) Ω) (h₂ : IntegrableOn (fun x ↦ u₂ x * v x) Ω) :
    l2InnerScalar Ω (u₁ - u₂) v = l2InnerScalar Ω u₁ v - l2InnerScalar Ω u₂ v := by
  simp only [l2InnerScalar, Pi.sub_apply, sub_mul]; exact integral_sub h₁ h₂

/-- Right subtraction linearity of `l2InnerScalar` under integrability of the products. -/
theorem l2InnerScalar_sub_right {Ω : Set E} {u v₁ v₂ : E → ℝ}
    (h₁ : IntegrableOn (fun x ↦ u x * v₁ x) Ω) (h₂ : IntegrableOn (fun x ↦ u x * v₂ x) Ω) :
    l2InnerScalar Ω u (v₁ - v₂) = l2InnerScalar Ω u v₁ - l2InnerScalar Ω u v₂ := by
  simp only [l2InnerScalar, Pi.sub_apply, mul_sub]; exact integral_sub h₁ h₂

end L2Scalar

section L2Vec
variable {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Vector `L^2` inner product `\int_\Omega \langle u(x), v(x) \rangle \, \mathrm{d}x`. -/
noncomputable def l2InnerVec (Ω : Set E) (u v : E → F) : ℝ := ∫ x in Ω, inner ℝ (u x) (v x)

/-- Integral formula for `l2InnerVec`. -/
theorem l2InnerVec_def (Ω : Set E) (u v : E → F) :
    l2InnerVec Ω u v = ∫ x in Ω, inner ℝ (u x) (v x) := by rfl

/-- Symmetry of `l2InnerVec`. -/
theorem l2InnerVec_comm (Ω : Set E) (u v : E → F) : l2InnerVec Ω u v = l2InnerVec Ω v u := by
  simp only [l2InnerVec, real_inner_comm]

/-- Left zero law for `l2InnerVec`. -/
@[simp] theorem l2InnerVec_zero_left (Ω : Set E) (v : E → F) : l2InnerVec Ω 0 v = 0 := by
  simp [l2InnerVec]

/-- Right zero law for `l2InnerVec`. -/
@[simp] theorem l2InnerVec_zero_right (Ω : Set E) (u : E → F) : l2InnerVec Ω u 0 = 0 := by
  simp [l2InnerVec]

/-- Left scalar linearity of `l2InnerVec`. -/
theorem l2InnerVec_smul_left (Ω : Set E) (c : ℝ) (u v : E → F) :
    l2InnerVec Ω (c • u) v = c * l2InnerVec Ω u v := by
  simp only [l2InnerVec, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

/-- Right scalar linearity of `l2InnerVec`. -/
theorem l2InnerVec_smul_right (Ω : Set E) (c : ℝ) (u v : E → F) :
    l2InnerVec Ω u (c • v) = c * l2InnerVec Ω u v := by
  rw [l2InnerVec_comm, l2InnerVec_smul_left, l2InnerVec_comm]

/-- Left additivity of `l2InnerVec` under integrability of pointwise inner products. -/
theorem l2InnerVec_add_left {Ω : Set E} {u₁ u₂ v : E → F}
    (h₁ : IntegrableOn (fun x ↦ inner ℝ (u₁ x) (v x)) Ω)
    (h₂ : IntegrableOn (fun x ↦ inner ℝ (u₂ x) (v x)) Ω) :
    l2InnerVec Ω (u₁ + u₂) v = l2InnerVec Ω u₁ v + l2InnerVec Ω u₂ v := by
  simp only [l2InnerVec, Pi.add_apply, inner_add_left]; exact integral_add h₁ h₂

/-- Right additivity of `l2InnerVec` under integrability of pointwise inner products. -/
theorem l2InnerVec_add_right {Ω : Set E} {u v₁ v₂ : E → F}
    (h₁ : IntegrableOn (fun x ↦ inner ℝ (u x) (v₁ x)) Ω)
    (h₂ : IntegrableOn (fun x ↦ inner ℝ (u x) (v₂ x)) Ω) :
    l2InnerVec Ω u (v₁ + v₂) = l2InnerVec Ω u v₁ + l2InnerVec Ω u v₂ := by
  simp only [l2InnerVec, Pi.add_apply, inner_add_right]; exact integral_add h₁ h₂

/-- Left subtraction linearity of `l2InnerVec` under integrability of pointwise inner products. -/
theorem l2InnerVec_sub_left {Ω : Set E} {u₁ u₂ v : E → F}
    (h₁ : IntegrableOn (fun x ↦ inner ℝ (u₁ x) (v x)) Ω)
    (h₂ : IntegrableOn (fun x ↦ inner ℝ (u₂ x) (v x)) Ω) :
    l2InnerVec Ω (u₁ - u₂) v = l2InnerVec Ω u₁ v - l2InnerVec Ω u₂ v := by
  simp only [l2InnerVec, Pi.sub_apply, inner_sub_left]; exact integral_sub h₁ h₂

/-- Right subtraction linearity of `l2InnerVec` under integrability of pointwise inner products. -/
theorem l2InnerVec_sub_right {Ω : Set E} {u v₁ v₂ : E → F}
    (h₁ : IntegrableOn (fun x ↦ inner ℝ (u x) (v₁ x)) Ω)
    (h₂ : IntegrableOn (fun x ↦ inner ℝ (u x) (v₂ x)) Ω) :
    l2InnerVec Ω u (v₁ - v₂) = l2InnerVec Ω u v₁ - l2InnerVec Ω u v₂ := by
  simp only [l2InnerVec, Pi.sub_apply, inner_sub_right]; exact integral_sub h₁ h₂

end L2Vec

/-- The `\mathbb{R}`-submodule of functions `E \to F` that are continuous on `\Omega`. -/
def contOnSubmodule {E : Type*} (Ω : Set E) (F : Type*) [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Submodule ℝ (E → F) where
  carrier := {u | ContinuousOn u Ω}
  zero_mem' := continuousOn_const
  add_mem' hu hv := hu.add hv
  smul_mem' _ _ hu := continuousOn_const.smul hu

/-- Membership characterization for `contOnSubmodule`. -/
@[simp] theorem mem_contOnSubmodule_iff {E : Type*} {Ω : Set E} {F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} :
    u ∈ contOnSubmodule Ω F ↔ ContinuousOn u Ω := by rfl

section L2ScalarCont
variable {E : Type*} [TopologicalSpace E] [T2Space E] [MeasureSpace E] [OpensMeasurableSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω : Set E}

/-- Integrability of the product of two continuous scalar functions on compact `\Omega`. -/
theorem integrableOn_mul_of_continuousOn (hΩ : IsCompact Ω) {u v : E → ℝ}
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω) : IntegrableOn (fun x ↦ u x * v x) Ω :=
  (hu.mul hv).integrableOn_compact hΩ

/-- Left additivity of `l2InnerScalar` for continuous functions on compact `\Omega`. -/
theorem l2InnerScalar_add_left_of_continuousOn (hΩ : IsCompact Ω) {u₁ u₂ v : E → ℝ}
    (hu₁ : ContinuousOn u₁ Ω) (hu₂ : ContinuousOn u₂ Ω) (hv : ContinuousOn v Ω) :
    l2InnerScalar Ω (u₁ + u₂) v = l2InnerScalar Ω u₁ v + l2InnerScalar Ω u₂ v :=
  l2InnerScalar_add_left (integrableOn_mul_of_continuousOn hΩ hu₁ hv)
    (integrableOn_mul_of_continuousOn hΩ hu₂ hv)

/-- Right additivity of `l2InnerScalar` for continuous functions on compact `\Omega`. -/
theorem l2InnerScalar_add_right_of_continuousOn (hΩ : IsCompact Ω) {u v₁ v₂ : E → ℝ}
    (hu : ContinuousOn u Ω) (hv₁ : ContinuousOn v₁ Ω) (hv₂ : ContinuousOn v₂ Ω) :
    l2InnerScalar Ω u (v₁ + v₂) = l2InnerScalar Ω u v₁ + l2InnerScalar Ω u v₂ :=
  l2InnerScalar_add_right (integrableOn_mul_of_continuousOn hΩ hu hv₁)
    (integrableOn_mul_of_continuousOn hΩ hu hv₂)

/-- Left subtraction linearity of `l2InnerScalar` for continuous functions on compact `\Omega`. -/
theorem l2InnerScalar_sub_left_of_continuousOn (hΩ : IsCompact Ω) {u₁ u₂ v : E → ℝ}
    (hu₁ : ContinuousOn u₁ Ω) (hu₂ : ContinuousOn u₂ Ω) (hv : ContinuousOn v Ω) :
    l2InnerScalar Ω (u₁ - u₂) v = l2InnerScalar Ω u₁ v - l2InnerScalar Ω u₂ v :=
  l2InnerScalar_sub_left (integrableOn_mul_of_continuousOn hΩ hu₁ hv)
    (integrableOn_mul_of_continuousOn hΩ hu₂ hv)

/-- Right subtraction linearity of `l2InnerScalar` for continuous functions on compact `\Omega`. -/
theorem l2InnerScalar_sub_right_of_continuousOn (hΩ : IsCompact Ω) {u v₁ v₂ : E → ℝ}
    (hu : ContinuousOn u Ω) (hv₁ : ContinuousOn v₁ Ω) (hv₂ : ContinuousOn v₂ Ω) :
    l2InnerScalar Ω u (v₁ - v₂) = l2InnerScalar Ω u v₁ - l2InnerScalar Ω u v₂ :=
  l2InnerScalar_sub_right (integrableOn_mul_of_continuousOn hΩ hu hv₁)
    (integrableOn_mul_of_continuousOn hΩ hu hv₂)

/-- Bundled `\mathbb{R}`-bilinear scalar `L^2` pairing on `contOnSubmodule \Omega \mathbb{R}`. -/
noncomputable def l2BilinScalar (hΩ : IsCompact Ω) :
    contOnSubmodule Ω ℝ →ₗ[ℝ] contOnSubmodule Ω ℝ →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ l2InnerScalar Ω u.1 v.1
      map_add' := fun v₁ v₂ ↦ l2InnerScalar_add_right_of_continuousOn hΩ u.2 v₁.2 v₂.2
      map_smul' := fun c v ↦ l2InnerScalar_smul_right Ω c u.1 v.1 }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ l2InnerScalar_add_left_of_continuousOn hΩ u₁.2 u₂.2 v.2
  map_smul' c u := LinearMap.ext fun v ↦ l2InnerScalar_smul_left Ω c u.1 v.1

/-- Evaluation of `l2BilinScalar` reduces to `l2InnerScalar`. -/
@[simp] theorem l2BilinScalar_apply (hΩ : IsCompact Ω) (u v : contOnSubmodule Ω ℝ) :
    l2BilinScalar hΩ u v = l2InnerScalar Ω u.1 v.1 := by rfl

end L2ScalarCont

section L2VecCont
variable {E F : Type*} [TopologicalSpace E] [T2Space E] [MeasureSpace E] [OpensMeasurableSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Ω : Set E}

/-- Integrability of the inner product of two continuous vector fields on compact `\Omega`. -/
theorem integrableOn_inner_of_continuousOn (hΩ : IsCompact Ω) {u v : E → F}
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω) :
    IntegrableOn (fun x ↦ inner ℝ (u x) (v x)) Ω :=
  (hu.inner hv).integrableOn_compact hΩ

/-- Left additivity of `l2InnerVec` for continuous vector fields on compact `\Omega`. -/
theorem l2InnerVec_add_left_of_continuousOn (hΩ : IsCompact Ω) {u₁ u₂ v : E → F}
    (hu₁ : ContinuousOn u₁ Ω) (hu₂ : ContinuousOn u₂ Ω) (hv : ContinuousOn v Ω) :
    l2InnerVec Ω (u₁ + u₂) v = l2InnerVec Ω u₁ v + l2InnerVec Ω u₂ v :=
  l2InnerVec_add_left (integrableOn_inner_of_continuousOn hΩ hu₁ hv)
    (integrableOn_inner_of_continuousOn hΩ hu₂ hv)

/-- Right additivity of `l2InnerVec` for continuous vector fields on compact `\Omega`. -/
theorem l2InnerVec_add_right_of_continuousOn (hΩ : IsCompact Ω) {u v₁ v₂ : E → F}
    (hu : ContinuousOn u Ω) (hv₁ : ContinuousOn v₁ Ω) (hv₂ : ContinuousOn v₂ Ω) :
    l2InnerVec Ω u (v₁ + v₂) = l2InnerVec Ω u v₁ + l2InnerVec Ω u v₂ :=
  l2InnerVec_add_right (integrableOn_inner_of_continuousOn hΩ hu hv₁)
    (integrableOn_inner_of_continuousOn hΩ hu hv₂)

/-- Left subtraction linearity of `l2InnerVec` for continuous vector fields on compact `\Omega`. -/
theorem l2InnerVec_sub_left_of_continuousOn (hΩ : IsCompact Ω) {u₁ u₂ v : E → F}
    (hu₁ : ContinuousOn u₁ Ω) (hu₂ : ContinuousOn u₂ Ω) (hv : ContinuousOn v Ω) :
    l2InnerVec Ω (u₁ - u₂) v = l2InnerVec Ω u₁ v - l2InnerVec Ω u₂ v :=
  l2InnerVec_sub_left (integrableOn_inner_of_continuousOn hΩ hu₁ hv)
    (integrableOn_inner_of_continuousOn hΩ hu₂ hv)

/-- Right subtraction linearity of `l2InnerVec` for continuous vector fields on compact `\Omega`. -/
theorem l2InnerVec_sub_right_of_continuousOn (hΩ : IsCompact Ω) {u v₁ v₂ : E → F}
    (hu : ContinuousOn u Ω) (hv₁ : ContinuousOn v₁ Ω) (hv₂ : ContinuousOn v₂ Ω) :
    l2InnerVec Ω u (v₁ - v₂) = l2InnerVec Ω u v₁ - l2InnerVec Ω u v₂ :=
  l2InnerVec_sub_right (integrableOn_inner_of_continuousOn hΩ hu hv₁)
    (integrableOn_inner_of_continuousOn hΩ hu hv₂)

/-- Bundled `\mathbb{R}`-bilinear vector `L^2` pairing on `contOnSubmodule \Omega F`. -/
noncomputable def l2BilinVec (hΩ : IsCompact Ω) :
    contOnSubmodule Ω F →ₗ[ℝ] contOnSubmodule Ω F →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ l2InnerVec Ω u.1 v.1
      map_add' := fun v₁ v₂ ↦ l2InnerVec_add_right_of_continuousOn hΩ u.2 v₁.2 v₂.2
      map_smul' := fun c v ↦ l2InnerVec_smul_right Ω c u.1 v.1 }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ l2InnerVec_add_left_of_continuousOn hΩ u₁.2 u₂.2 v.2
  map_smul' c u := LinearMap.ext fun v ↦ l2InnerVec_smul_left Ω c u.1 v.1

/-- Evaluation of `l2BilinVec` reduces to `l2InnerVec`. -/
@[simp] theorem l2BilinVec_apply (hΩ : IsCompact Ω) (u v : contOnSubmodule Ω F) :
    l2BilinVec hΩ u v = l2InnerVec Ω u.1 v.1 := by rfl

end L2VecCont

end Papers.arxiv_2310_06986
