/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehraj Ahmad Lone and Prince Majeed, "Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds", arXiv:2309.07603 (staged 2023-09-14), https://arxiv.org/abs/2309.07603. Original
paper copyright (c) 2023 Mehraj Ahmad Lone and Prince Majeed, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (including statement corrections and explicit
counterexamples documented in README.md#formalization-notes); no endorsement by the original authors
is implied. See
Papers/arxiv_2309_07603/README.md. -/

public import Papers.arxiv_2309_07603.WarpedProduct

import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

/-!
# Examples of Warped Product Quasi Bi-Slant Submanifolds (Section 7)

Formalization of Section 7 (Examples 1 and 2) of *Warped product Quasi Bi-slant Submanifolds of
Kaehler Manifolds* (`arXiv:2309.07603`, staged 2023-09-14), together with a complete
intended-domain instantiation of `IsProperQuasiBiSlant` and `IsWarpedProductQuasiBiSlant`:

1. **Example 1** (`example1Immersion` in `\mathbb{C}^6 \cong \mathbb{R}^{12}` and orthogonality-
   repaired `example1RepairedImmersion` in `\mathbb{C}^7 \cong \mathbb{R}^{14}`): explicit tangent
   frame `Z_1, \dots, Z_6` verified as coordinate differentials of `\chi`, `J`-action, slant angles
   `\arccos(1/3)` on `D_1` and `D_2`, `J`-invariance of `D`, and constant warping function
   `f = \sqrt{3}` (Case (1) of Theorem 6.1).
2. **Concrete warped product quasi bi-slant realization** (`example1ProdImmersion`,
   `isWarpedProductQuasiBiSlant_example1Prod`): full instantiation of `IsProperQuasiBiSlant` and
   `IsWarpedProductQuasiBiSlant` on the flat Riemannian product `\mathbb{R}^2 \times_1 \mathbb{R}^4`
   `\to \mathbb{C}^7` (isometric to `\mathbb{R}^2 \times_{\sqrt{3}} \mathbb{R}^4`), proving
   joint satisfiability of all hypotheses of Theorem 6.1
   (`warpedProduct_quasiBiSlant_const_or_antiInvariant`) on a non-degenerate proper quasi bi-slant
   submanifold (`\theta_1 = \theta_2 = \arccos(1/3)`).
3. **Example 2** (`example2Immersion` in `\mathbb{C}^5 \cong \mathbb{R}^{10}`): explicit tangent
   frame `v_1, \dots, v_5` verified as coordinate differentials of `\chi`, `J`-action, proper slant
   distribution `D_1 = \mathrm{span}\{v_2, v_3\}` with slant angle `\theta_1 = \arccos(1/3)`,
   anti-invariant distribution `D_2 = \mathrm{span}\{v_1\}` with `\theta_2 = \pi/2`, `J`-invariant
   `D = \mathrm{span}\{v_4, v_5\}`, induced metric `ds^2 + dt^2 + 3(dv^2 + dw^2) + (v^2 + w^2)du^2`,
   and explicit verification of the non-constant warping factor `\sqrt{v^2 + w^2}`.

Genuine-carrier compiling counterexamples for the five discrepancies documented in
`README.md#formalization-notes` live
in `Papers.arxiv_2309_07603.Counterexamples`.

## Main declarations

* `Papers.arxiv_2309_07603.example1Immersion`,
  `Papers.arxiv_2309_07603.example1Immersion_fderiv_basis`,
  `Papers.arxiv_2309_07603.example1RepairedImmersion`: Section 7, Example 1 and its
  orthogonalized `\mathbb{C}^7` realization.
* `Papers.arxiv_2309_07603.example1ProdImmersion`,
  `Papers.arxiv_2309_07603.isWarpedProductQuasiBiSlant_example1Prod`: full concrete instantiation
  of `IsProperQuasiBiSlant` and `IsWarpedProductQuasiBiSlant` on `\mathbb{R}^2 \times \mathbb{R}^4
  \to \mathbb{C}^7`.
* `Papers.arxiv_2309_07603.example2Immersion`,
  `Papers.arxiv_2309_07603.example2Immersion_fderiv_basis`,
  `Papers.arxiv_2309_07603.example2_metric_coeffs`,
  `Papers.arxiv_2309_07603.example2_quasiBiSlant_identities`: Section 7, Example 2.

## Source correspondence

* `quasi_bislant.tex`, Section 7 (Example 1, Example 2).

## Formalization Notes

* See `README.md#formalization-notes` and `Papers.arxiv_2309_07603.Counterexamples` for full
  details on Example 1 (non-orthogonality of `D_1` and `D_2` in `\mathbb{C}^6`) and Example 2
  (metric factorization `(M_T \times M_{\theta_1}) \times_f M_\perp` vs.
  `M_T \times_f (M_{\theta_1} \times M_\perp)`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
open PaperLib.Geometry.Riemannian TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

private def vec12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℝ) : EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]

private def vec14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℝ) :
    EuclideanSpace ℝ (Fin 14) :=
  WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]

private def vec10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

private lemma arccos_one_third_mem_Ioo : Real.arccos (1 / 3 : ℝ) ∈ Set.Ioo 0 (Real.pi / 2) := by
  constructor
  · rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  · rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private lemma arccos_one_third_mem_Icc : Real.arccos (1 / 3 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨arccos_one_third_mem_Ioo.1.le, arccos_one_third_mem_Ioo.2.le⟩

/-! ### 1. Section 7, Example 1 (`\mathbb{C}^6` and orthogonality-repaired `\mathbb{C}^7`) -/

section Example1

/-- Immersion `\chi : \mathbb{R}^6 \to \mathbb{R}^{12} \cong \mathbb{C}^6` from Section 7,
Example 1 (with coordinates `(x_1, y_1, \dots, x_6, y_6)` ordered as `(0, 1, \dots, 11)`). -/
def example1Immersion (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 12) :=
  let u := p 0; let v := p 1; let w := p 2; let r := p 3; let s := p 4; let t := p 5
  vec12
    (u * Real.cos θ₁) (v * Real.cos θ₁)
    (u * Real.sin θ₁) (v * Real.sin θ₁)
    (w * Real.cos θ₂) (r * Real.cos θ₂)
    (w * Real.sin θ₂) (r * Real.sin θ₂)
    (-u - w + v + r) (u + w + v + r)
    s t

/-- Coordinate tangent vector `Z_1 = \partial\chi/\partial u` in Example 1. -/
def example1Z₁ (θ₁ : ℝ) : EuclideanSpace ℝ (Fin 12) :=
  vec12 (Real.cos θ₁) 0 (Real.sin θ₁) 0 0 0 0 0 (-1) 1 0 0

/-- Coordinate tangent vector `Z_2 = \partial\chi/\partial v` in Example 1. -/
def example1Z₂ (θ₁ : ℝ) : EuclideanSpace ℝ (Fin 12) :=
  vec12 0 (Real.cos θ₁) 0 (Real.sin θ₁) 0 0 0 0 1 1 0 0

/-- Coordinate tangent vector `Z_3 = \partial\chi/\partial w` in Example 1. -/
def example1Z₃ (θ₂ : ℝ) : EuclideanSpace ℝ (Fin 12) :=
  vec12 0 0 0 0 (Real.cos θ₂) 0 (Real.sin θ₂) 0 (-1) 1 0 0

/-- Coordinate tangent vector `Z_4 = \partial\chi/\partial r` in Example 1. -/
def example1Z₄ (θ₂ : ℝ) : EuclideanSpace ℝ (Fin 12) :=
  vec12 0 0 0 0 0 (Real.cos θ₂) 0 (Real.sin θ₂) 1 1 0 0

/-- Coordinate tangent vector `Z_5 = \partial\chi/\partial s = \partial/\partial x_6` in
Example 1. -/
def example1Z₅ : EuclideanSpace ℝ (Fin 12) :=
  vec12 0 0 0 0 0 0 0 0 0 0 1 0

/-- Coordinate tangent vector `Z_6 = \partial\chi/\partial t = \partial/\partial y_6` in
Example 1. -/
def example1Z₆ : EuclideanSpace ℝ (Fin 12) :=
  vec12 0 0 0 0 0 0 0 0 0 0 0 1

/-- The linear differential of `example1Immersion θ₁ θ₂` at every point `p` sends the six
coordinate basis vectors of `\mathbb{R}^6` to `Z_1, \dots, Z_6`. -/
theorem example1Immersion_fderiv_basis (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 6)) :
    fderiv ℝ (example1Immersion θ₁ θ₂) p (EuclideanSpace.single 0 1) = example1Z₁ θ₁ ∧
      fderiv ℝ (example1Immersion θ₁ θ₂) p (EuclideanSpace.single 1 1) = example1Z₂ θ₁ ∧
      fderiv ℝ (example1Immersion θ₁ θ₂) p (EuclideanSpace.single 2 1) = example1Z₃ θ₂ ∧
      fderiv ℝ (example1Immersion θ₁ θ₂) p (EuclideanSpace.single 3 1) = example1Z₄ θ₂ ∧
      fderiv ℝ (example1Immersion θ₁ θ₂) p (EuclideanSpace.single 4 1) = example1Z₅ ∧
      fderiv ℝ (example1Immersion θ₁ θ₂) p (EuclideanSpace.single 5 1) = example1Z₆ := by
  let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
    LinearMap.toContinuousLinearMap
      { toFun := example1Immersion θ₁ θ₂
        map_add' := fun a b ↦ by
          ext i; fin_cases i <;> simp [example1Immersion, vec12, PiLp.add_apply] <;> ring
        map_smul' := fun c a ↦ by
          ext i; fin_cases i <;> simp [example1Immersion, vec12, PiLp.smul_apply] <;> ring }
  have hf : fderiv ℝ (example1Immersion θ₁ θ₂) p = L := L.hasFDerivAt.fderiv
  rw [hf]
  have hL (q : EuclideanSpace ℝ (Fin 6)) : L q = example1Immersion θ₁ θ₂ q := rfl
  simp only [hL]
  have h12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℝ)
      (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : ℝ)
      (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
      (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
      (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11) :
      vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =
        vec12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 := by
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply h12 <;> simp
  · apply h12 <;> simp
  · apply h12 <;> simp
  · apply h12 <;> simp
  · apply h12 <;> simp
  · apply h12 <;> simp

/-- `J(Z_5) = Z_6` and `J(Z_6) = -Z_5`: `D = \mathrm{span}\{Z_5, Z_6\}` is `J`-invariant. -/
theorem example1_J_Z₅_Z₆ :
    stdComplexLinearMap 6 example1Z₅ = example1Z₆ ∧
      stdComplexLinearMap 6 example1Z₆ = -example1Z₅ := by
  constructor
  · ext i
    change stdComplexLinearMap 6 example1Z₅ i = example1Z₆ i
    rw [stdComplexLinearMap_apply]
    fin_cases i <;> simp [example1Z₅, example1Z₆, vec12]
  · ext i
    change stdComplexLinearMap 6 example1Z₆ i = (-example1Z₅) i
    rw [stdComplexLinearMap_apply]
    fin_cases i <;> simp [example1Z₅, example1Z₆, vec12]

/-- Inner products on `D_1 = \mathrm{span}\{Z_1, Z_2\}` in Example 1:
`‖Z_1‖² = ‖Z_2‖² = 3`, `⟪Z_1, Z_2⟫ = 0`, and `⟪JZ_1, Z_2⟫ = -1` (slant angle `\arccos(1/3)`). -/
theorem example1_D₁_inner (θ₁ : ℝ) :
    inner ℝ (example1Z₁ θ₁) (example1Z₁ θ₁) = 3 ∧
      inner ℝ (example1Z₂ θ₁) (example1Z₂ θ₁) = 3 ∧
      inner ℝ (example1Z₁ θ₁) (example1Z₂ θ₁) = 0 ∧
      inner ℝ (stdComplexLinearMap 6 (example1Z₁ θ₁)) (example1Z₂ θ₁) = -1 := by
  have hsc : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example1Z₁, vec12]
    linear_combination hsc
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example1Z₂, vec12]
    linear_combination hsc
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example1Z₁, example1Z₂, vec12]
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply, example1Z₁, example1Z₂, vec12]
    norm_num
    linear_combination hsc

/-- Coordinate inner products `⟪Z_1, Z_3⟫ = 2` and `⟪Z_2, Z_4⟫ = 2` showing non-orthogonality
of `D_1` and `D_2` in the `\mathbb{C}^6` Example 1 immersion. -/
theorem example1_Z1_Z3_inner (θ₁ θ₂ : ℝ) :
    inner ℝ (example1Z₁ θ₁) (example1Z₃ θ₂) = 2 ∧
      inner ℝ (example1Z₂ θ₁) (example1Z₄ θ₂) = 2 := by
  constructor
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example1Z₁, example1Z₃, vec12]
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example1Z₂, example1Z₄, vec12]
    ring

/-- **Repaired Example 1 in `\mathbb{C}^7 \cong \mathbb{R}^{14}`**: placing `(-u+v, u+v)` on
`(x_5, y_5)` and `(-w+r, w+r)` on `(x_6, y_6)` preserves the slant angles `\arccos(1/3)` while
making `D, D_1, D_2` and `J(D_1), D_2` strictly orthogonal with induced metric
`ds^2 + dt^2 + 3(du^2 + dv^2 + dw^2 + dr^2)`. -/
def example1RepairedImmersion (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 14) :=
  let u := p 0; let v := p 1; let w := p 2; let r := p 3; let s := p 4; let t := p 5
  vec14
    (u * Real.cos θ₁) (v * Real.cos θ₁)
    (u * Real.sin θ₁) (v * Real.sin θ₁)
    (w * Real.cos θ₂) (r * Real.cos θ₂)
    (w * Real.sin θ₂) (r * Real.sin θ₂)
    (-u + v) (u + v)
    (-w + r) (w + r)
    s t

/-- First coordinate basis vector `\tilde Z_1 = \partial\tilde\chi/\partial u` of the repaired
`\mathbb{C}^7` immersion. -/
def example1RepairedZ₁ (θ₁ : ℝ) : EuclideanSpace ℝ (Fin 14) :=
  vec14 (Real.cos θ₁) 0 (Real.sin θ₁) 0 0 0 0 0 (-1) 1 0 0 0 0

/-- Second coordinate basis vector `\tilde Z_2 = \partial\tilde\chi/\partial v` of the repaired
`\mathbb{C}^7` immersion. -/
def example1RepairedZ₂ (θ₁ : ℝ) : EuclideanSpace ℝ (Fin 14) :=
  vec14 0 (Real.cos θ₁) 0 (Real.sin θ₁) 0 0 0 0 1 1 0 0 0 0

/-- Third coordinate basis vector `\tilde Z_3 = \partial\tilde\chi/\partial w` of the repaired
`\mathbb{C}^7` immersion. -/
def example1RepairedZ₃ (θ₂ : ℝ) : EuclideanSpace ℝ (Fin 14) :=
  vec14 0 0 0 0 (Real.cos θ₂) 0 (Real.sin θ₂) 0 0 0 (-1) 1 0 0

/-- Fourth coordinate basis vector `\tilde Z_4 = \partial\tilde\chi/\partial r` of the repaired
`\mathbb{C}^7` immersion. -/
def example1RepairedZ₄ (θ₂ : ℝ) : EuclideanSpace ℝ (Fin 14) :=
  vec14 0 0 0 0 0 (Real.cos θ₂) 0 (Real.sin θ₂) 0 0 1 1 0 0

/-- Orthogonality of `\tilde D_1`, `\tilde D_2`, and `J(\tilde D_1) \perp \tilde D_2` in the
repaired `\mathbb{C}^7` realization of Example 1. -/
theorem example1Repaired_orthogonal (θ₁ θ₂ : ℝ) :
    inner ℝ (example1RepairedZ₁ θ₁) (example1RepairedZ₃ θ₂) = 0 ∧
      inner ℝ (example1RepairedZ₂ θ₁) (example1RepairedZ₄ θ₂) = 0 ∧
      inner ℝ (stdComplexLinearMap 7 (example1RepairedZ₁ θ₁)) (example1RepairedZ₃ θ₂) = 0 ∧
      inner ℝ (stdComplexLinearMap 7 (example1RepairedZ₁ θ₁)) (example1RepairedZ₄ θ₂) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply, example1RepairedZ₁, example1RepairedZ₂,
      example1RepairedZ₃, example1RepairedZ₄, vec14]
    norm_num

end Example1

/-! ### 2. Full instantiation of `IsProperQuasiBiSlant` and `IsWarpedProductQuasiBiSlant` -/

section ConcreteWarpedProductRealization

/-- Linear isometric immersion `L : \mathbb{R}^2 \times \mathbb{R}^4 \to \mathbb{R}^{14}`
realizing the repaired Example 1 with unit-speed coordinates on `M_1 = \mathbb{R}^2` (`(s, t)`) and
`M_2 = \mathbb{R}^4` (`(u, v, w, r)` scaled by `1/\sqrt{3}` so the Euclidean product metric
matches the induced metric). -/
def example1ProdLinearMap :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) →L[ℝ] EuclideanSpace ℝ (Fin 14) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦
        let c := (Real.sqrt 3)⁻¹
        let s := p.1 0; let t := p.1 1
        let u := p.2 0; let v := p.2 1; let w := p.2 2; let r := p.2 3
        vec14 (c * u) (c * v) 0 0 (c * w) (c * r) 0 0
          (c * (-u + v)) (c * (u + v)) (c * (-w + r)) (c * (w + r)) s t
      map_add' := fun a b ↦ by
        ext i
        fin_cases i <;> simp [vec14, Prod.fst_add, Prod.snd_add, PiLp.add_apply] <;> ring
      map_smul' := fun k a ↦ by
        ext i
        fin_cases i <;> simp [vec14, PiLp.smul_apply] <;> ring }

/-- Smooth map `φ : \mathbb{R}^2 \times \mathbb{R}^4 \to \mathbb{R}^{14} \cong \mathbb{C}^7`
realizing the repaired Example 1 as a warped product quasi bi-slant submanifold with constant
warping function `f = 1` (isometric to `f = \sqrt{3}` on `ds^2 + dt^2 + 3(du^2 + dv^2 + dw^2 +
dr^2)`) and proper slant angles `\theta_1 = \theta_2 = \arccos(1/3)`. -/
def example1ProdImmersion :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4);
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)), EuclideanSpace ℝ (Fin 14)⟯ :=
  ⟨example1ProdLinearMap, contMDiff_prod_modelWithCornersSelf_iff.mpr
    example1ProdLinearMap.contDiff.contMDiff⟩

/-- Horizontal (`J`-invariant) distribution `D = T\mathbb{R}^2` on `\mathbb{R}^2 \times
\mathbb{R}^4`. -/
def example1ProdD (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    Submodule ℝ
      (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p) :=
  horizSubmodule 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p

/-- First vertical slant distribution `D_1 = \mathrm{span}\{e_u, e_v\}` on
`\mathbb{R}^2 \times \mathbb{R}^4`. -/
def example1ProdD₁ (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    Submodule ℝ
      (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p) where
  carrier := {v | (tangentSpaceProdEquiv p v).1 = 0 ∧
    (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 2 = 0 ∧
    (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 3 = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p 0).1 = 0; rw [map_zero]; rfl
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p 0).2) 2 = 0
      rw [map_zero]; exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) (map_zero _)
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p 0).2) 3 = 0
      rw [map_zero]; exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) (map_zero _)
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p (a + b)).1 = 0
      rw [map_add, Prod.fst_add, ha.1, hb.1, add_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (a + b)).2) 2 = 0
      rw [map_add, Prod.snd_add, map_add, PiLp.add_apply, ha.2.1, hb.2.1, add_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (a + b)).2) 3 = 0
      rw [map_add, Prod.snd_add, map_add, PiLp.add_apply, ha.2.2, hb.2.2, add_zero]
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p (c • a)).1 = 0
      rw [map_smul]; change c • (tangentSpaceProdEquiv p a).1 = 0; rw [ha.1, smul_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (c • a)).2) 2 = 0
      rw [map_smul]
      change (NormedSpace.fromTangentSpace p.2 (c • (tangentSpaceProdEquiv p a).2)) 2 = 0
      rw [map_smul, PiLp.smul_apply, ha.2.1, smul_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (c • a)).2) 3 = 0
      rw [map_smul]
      change (NormedSpace.fromTangentSpace p.2 (c • (tangentSpaceProdEquiv p a).2)) 3 = 0
      rw [map_smul, PiLp.smul_apply, ha.2.2, smul_zero]

/-- Second vertical slant distribution `D_2 = \mathrm{span}\{e_w, e_r\}` on
`\mathbb{R}^2 \times \mathbb{R}^4`. -/
def example1ProdD₂ (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    Submodule ℝ
      (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p) where
  carrier := {v | (tangentSpaceProdEquiv p v).1 = 0 ∧
    (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0 = 0 ∧
    (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 1 = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p 0).1 = 0; rw [map_zero]; rfl
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p 0).2) 0 = 0
      rw [map_zero]; exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) (map_zero _)
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p 0).2) 1 = 0
      rw [map_zero]; exact congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) (map_zero _)
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p (a + b)).1 = 0
      rw [map_add, Prod.fst_add, ha.1, hb.1, add_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (a + b)).2) 0 = 0
      rw [map_add, Prod.snd_add, map_add, PiLp.add_apply, ha.2.1, hb.2.1, add_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (a + b)).2) 1 = 0
      rw [map_add, Prod.snd_add, map_add, PiLp.add_apply, ha.2.2, hb.2.2, add_zero]
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p (c • a)).1 = 0
      rw [map_smul]; change c • (tangentSpaceProdEquiv p a).1 = 0; rw [ha.1, smul_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (c • a)).2) 0 = 0
      rw [map_smul]
      change (NormedSpace.fromTangentSpace p.2 (c • (tangentSpaceProdEquiv p a).2)) 0 = 0
      rw [map_smul, PiLp.smul_apply, ha.2.1, smul_zero]
    · change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p (c • a)).2) 1 = 0
      rw [map_smul]
      change (NormedSpace.fromTangentSpace p.2 (c • (tangentSpaceProdEquiv p a).2)) 1 = 0
      rw [map_smul, PiLp.smul_apply, ha.2.2, smul_zero]

private lemma inv_sqrt3_mul_self : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h]
  norm_num

/-- Explicit manifold differential of `example1ProdImmersion` in the product tangent coordinates. -/
theorem mfderiv_example1ProdImmersion
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p) :
    NormedSpace.fromTangentSpace (example1ProdImmersion p)
        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion p v) =
      example1ProdLinearMap
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1,
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) := by
  let R2 := EuclideanSpace ℝ (Fin 2)
  let R4 := EuclideanSpace ℝ (Fin 4)
  let R14 := EuclideanSpace ℝ (Fin 14)
  let L₁ : R2 →L[ℝ] R14 := example1ProdLinearMap.comp (ContinuousLinearMap.inl ℝ R2 R4)
  let L₂ : R4 →L[ℝ] R14 := example1ProdLinearMap.comp (ContinuousLinearMap.inr ℝ R2 R4)
  have hsplit : (example1ProdImmersion : R2 × R4 → R14) =
      (fun q : R2 × R4 ↦ L₁ q.1) + (fun q : R2 × R4 ↦ L₂ q.2) := by
    ext q i
    change example1ProdLinearMap q i = (L₁ q.1 + L₂ q.2) i
    have hq : q = (q.1, 0) + (0, q.2) := by ext <;> simp
    conv_lhs => rw [hq, map_add]
    rfl
  have hL₁_md : MDifferentiableAt (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) 𝓘(ℝ, R14)
      (fun q : R2 × R4 ↦ L₁ q.1) p :=
    (L₁.contDiff.contMDiff (n := 1)).mdifferentiable (by simp) p.1 |>.comp p mdifferentiableAt_fst
  have hL₂_md : MDifferentiableAt (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) 𝓘(ℝ, R14)
      (fun q : R2 × R4 ↦ L₂ q.2) p :=
    (L₂.contDiff.contMDiff (n := 1)).mdifferentiable (by simp) p.2 |>.comp p mdifferentiableAt_snd
  rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply, hsplit,
    mvfderiv_add hL₁_md hL₂_md, add_apply]
  change mvfderiv (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) (L₁ ∘ Prod.fst) p v +
      mvfderiv (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) (L₂ ∘ Prod.snd) p v = _
  have h₁ : mvfderiv (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) (L₁ ∘ Prod.fst) p v =
      L₁ (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) := by
    have h := TauCeti.mvfderiv_comp_fst_apply (I := 𝓘(ℝ, R2)) (J := 𝓘(ℝ, R4)) L₁ p v
    have hfst : (tangentSpaceProdEquiv (I := 𝓘(ℝ, R2)) (J := 𝓘(ℝ, R4)) p v).1 = v.1 :=
      congrArg Prod.fst (tangentSpaceProdEquiv_apply p v)
    rw [← hfst] at h
    have hfd : mvfderiv 𝓘(ℝ, R2) L₁ p.1 (tangentSpaceProdEquiv p v).1 =
        L₁ (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) := by
      rw [TauCeti.mvfderiv_eq_fderiv_apply, L₁.hasFDerivAt.fderiv]
      rfl
    exact h.trans hfd
  have h₂ : mvfderiv (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) (L₂ ∘ Prod.snd) p v =
      L₂ (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) := by
    have h := TauCeti.mvfderiv_comp_snd_apply (I := 𝓘(ℝ, R2)) (J := 𝓘(ℝ, R4)) L₂ p v
    have hsnd : (tangentSpaceProdEquiv (I := 𝓘(ℝ, R2)) (J := 𝓘(ℝ, R4)) p v).2 = v.2 :=
      congrArg Prod.snd (tangentSpaceProdEquiv_apply p v)
    rw [← hsnd] at h
    have hfd : mvfderiv 𝓘(ℝ, R4) L₂ p.2 (tangentSpaceProdEquiv p v).2 =
        L₂ (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) := by
      rw [TauCeti.mvfderiv_eq_fderiv_apply, L₂.hasFDerivAt.fderiv]
      rfl
    exact h.trans hfd
  rw [h₁, h₂]
  change example1ProdLinearMap
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1, 0) +
      example1ProdLinearMap
        (0, NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma inner_example1ProdLinearMap
    (a b : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (example1ProdLinearMap a) (example1ProdLinearMap b) =
      inner ℝ a.1 b.1 + inner ℝ a.2 b.2 := by
  have hsq := inv_sqrt3_mul_self
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    example1ProdLinearMap, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, vec14]
  have h23 : (Fin.succ 2 : Fin 4) = 3 := rfl
  rw [h23]
  linear_combination
    (a.2 0 * b.2 0 + a.2 1 * b.2 1 + a.2 2 * b.2 2 + a.2 3 * b.2 3) * (3 * hsq)

/-- `example1ProdImmersion` is a smooth isometric immersion into `\mathbb{C}^7`. -/
theorem isIsometricImmersion_example1ProdImmersion :
    IsIsometricImmersion (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) ∞ example1ProdImmersion := by
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨example1ProdImmersion.contMDiff, fun p v w ↦ ?_⟩
  rw [inner_tangentSpace_vectorSpace, mfderiv_example1ProdImmersion, mfderiv_example1ProdImmersion,
    inner_example1ProdLinearMap, inner_tangentSpace_prod p v w,
    inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]

private def example1TanVertMap : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(1 / 3 : ℝ) * v 1, -(1 / 3 : ℝ) * v 0,
        (1 / 3 : ℝ) * v 3, -(1 / 3 : ℝ) * v 2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Action of `stdComplexStructure n` under `NormedSpace.fromTangentSpace`. -/
theorem stdComplexStructure_fromTangentSpace (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * n)))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n))) x) :
    NormedSpace.fromTangentSpace x (stdComplexStructure n x v) =
      stdComplexLinearMap n (NormedSpace.fromTangentSpace x v) := by
  rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
  exact stdComplexStructure_apply n x v

private lemma inner_stdComplex_example1Prod (v1 w1 : EuclideanSpace ℝ (Fin 2))
    (v2 w2 : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (stdComplexLinearMap 7 (example1ProdLinearMap (v1, v2)))
        (example1ProdLinearMap (w1, w2)) =
      inner ℝ (stdComplexLinearMap 1 v1) w1 + inner ℝ (example1TanVertMap v2) w2 := by
  have hsq := inv_sqrt3_mul_self
  have hL : inner ℝ (stdComplexLinearMap 7 (example1ProdLinearMap (v1, v2)))
      (example1ProdLinearMap (w1, w2)) =
      (v1 0 * w1 1 - v1 1 * w1 0) +
        ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) *
          (v2 1 * w2 0 - v2 0 * w2 1 + v2 3 * w2 2 - v2 2 * w2 3) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply, example1ProdLinearMap,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, vec14]
    norm_num
    ring
  have hR1 : inner ℝ (stdComplexLinearMap 1 v1) w1 = v1 0 * w1 1 - v1 1 * w1 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Finset.univ_eq_empty, Finset.sum_empty, stdComplexLinearMap_apply]
    norm_num
    ring
  have hR2 : inner ℝ (example1TanVertMap v2) w2 =
      (1 / 3 : ℝ) * (v2 1 * w2 0 - v2 0 * w2 1 + v2 3 * w2 2 - v2 2 * w2 3) := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, example1TanVertMap,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    change w2 0 * ((1 / 3 : ℝ) * v2 1) + w2 1 * (-(1 / 3 : ℝ) * v2 0) +
        w2 2 * ((1 / 3 : ℝ) * v2 3) + w2 3 * (-(1 / 3 : ℝ) * v2 2) = _
    ring
  rw [hL, hR1, hR2, hsq]

private lemma tanAlmostComplex_example1Prod_eq
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p) :
    tanAlmostComplex (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7) p v =
      (tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm
            (stdComplexLinearMap 1
              (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)),
          (NormedSpace.fromTangentSpace p.2).symm
            (example1TanVertMap
              (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2))) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_tanAlmostComplex_eq_inner_J, inner_tangentSpace_vectorSpace,
    stdComplexStructure_fromTangentSpace 7,
    mfderiv_example1ProdImmersion, mfderiv_example1ProdImmersion,
    inner_tangentSpace_prod p _ w]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact inner_stdComplex_example1Prod _ _ _ _

private lemma mem_example1ProdD_mk_zero
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1) :
    (tangentSpaceProdEquiv p).symm
        (u, (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p.2)) ∈ example1ProdD p := by
  rw [example1ProdD, mem_horizSubmodule, ContinuousLinearEquiv.apply_symm_apply]

/-- Inner product of `J(L(0, e_0))` with `L(0, e_1)` in the `\mathbb{C}^7` linear realization. -/
theorem inner_stdComplex_example1Prod_e0_e1 :
    inner ℝ (stdComplexLinearMap 7
        (example1ProdLinearMap (0, WithLp.toLp 2 ![1, 0, 0, 0])))
      (example1ProdLinearMap (0, WithLp.toLp 2 ![0, 1, 0, 0])) = -(1 / 3 : ℝ) := by
  rw [inner_stdComplex_example1Prod]
  have h1 : inner ℝ (stdComplexLinearMap 1 (0 : EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [map_zero, inner_zero_left]
  rw [h1, zero_add, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  change (0 : ℝ) * ((1 / 3 : ℝ) * 0) + 1 * (-(1 / 3 : ℝ) * 1) +
      0 * ((1 / 3 : ℝ) * 0) + 0 * (-(1 / 3 : ℝ) * 0) = -(1 / 3 : ℝ)
  ring

/-- Membership characterization for `example1ProdD₁ p` on pure vertical tangent vectors. -/
theorem mem_example1ProdD₁_zero_mk
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 4)) (hu2 : u 2 = 0) (hu3 : u 3 = 0) :
    (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1),
          (NormedSpace.fromTangentSpace p.2).symm u) ∈ example1ProdD₁ p := by
  refine ⟨?_, ?_, ?_⟩
  · change (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).1 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
  · change (NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 2 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hu2
  · change (NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 3 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hu3

private lemma mem_example1ProdD₂_zero_mk
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 4)) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1),
          (NormedSpace.fromTangentSpace p.2).symm u) ∈ example1ProdD₂ p := by
  refine ⟨?_, ?_, ?_⟩
  · change (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).1 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
  · change (NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 0 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hu0
  · change (NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 1 = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hu1

private lemma inner_example1TanVertMap_self (x : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (example1TanVertMap x) (example1TanVertMap x) = (1 / 3 : ℝ) ^ 2 * inner ℝ x x := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  change ((1 / 3 : ℝ) * x 1) * ((1 / 3 : ℝ) * x 1) +
      (-(1 / 3 : ℝ) * x 0) * (-(1 / 3 : ℝ) * x 0) +
      ((1 / 3 : ℝ) * x 3) * ((1 / 3 : ℝ) * x 3) +
      (-(1 / 3 : ℝ) * x 2) * (-(1 / 3 : ℝ) * x 2) =
    (1 / 3 : ℝ) ^ 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3)
  ring

private lemma isOrthogonalDecomp₃_example1Prod :
    IsOrthogonalDecomp₃ (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      example1ProdD example1ProdD₁ example1ProdD₂ := by
  rw [isOrthogonalDecomp₃_iff]
  intro p
  refine ⟨eq_top_iff.mpr fun v _ ↦ ?_, ?_, ?_, ?_⟩
  · let v1 : EuclideanSpace ℝ (Fin 2) :=
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1
    let v2 : EuclideanSpace ℝ (Fin 4) :=
      NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2
    let a : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p :=
      (tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm v1,
          (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p.2))
    let b : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p :=
      (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1),
          (NormedSpace.fromTangentSpace p.2).symm (WithLp.toLp 2 ![v2 0, v2 1, 0, 0]))
    let c : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p :=
      (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1),
          (NormedSpace.fromTangentSpace p.2).symm (WithLp.toLp 2 ![0, 0, v2 2, v2 3]))
    have hsum : a + b + c = v := by
      apply (tangentSpaceProdEquiv p).injective
      simp only [map_add, a, b, c, ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext
      · simp [v1]
      · apply (NormedSpace.fromTangentSpace p.2).injective
        simp only [Prod.snd_add, map_add, zero_add, ContinuousLinearEquiv.apply_symm_apply]
        ext i
        fin_cases i <;> simp [v2]
    have ha : a ∈ example1ProdD p := mem_example1ProdD_mk_zero p _
    have hb : b ∈ example1ProdD₁ p := mem_example1ProdD₁_zero_mk p _ rfl rfl
    have hc : c ∈ example1ProdD₂ p := mem_example1ProdD₂_zero_mk p _ rfl rfl
    exact hsum ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ha hb) hc
  · intro u hu v hv
    rw [inner_tangentSpace_prod p u v]
    have hu2 : (tangentSpaceProdEquiv p u).2 = 0 := mem_horizSubmodule.mp hu
    rw [hu2, hv.1, inner_zero_right, inner_zero_left, add_zero]
  · intro u hu w hw
    rw [inner_tangentSpace_prod p u w]
    have hu2 : (tangentSpaceProdEquiv p u).2 = 0 := mem_horizSubmodule.mp hu
    rw [hu2, hw.1, inner_zero_right, inner_zero_left, add_zero]
  · intro v hv w hw
    rw [inner_tangentSpace_prod p v w, hv.1, hw.1, inner_zero_left, zero_add,
      inner_tangentSpace_vectorSpace]
    let x := NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2
    let y := NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2
    have hx2 : x 2 = 0 := hv.2.1
    have hx3 : x 3 = 0 := hv.2.2
    have hy0 : y 0 = 0 := hw.2.1
    have hy1 : y 1 = 0 := hw.2.2
    change inner ℝ x y = 0
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx2, hx3, hy0, hy1]
    ring

private lemma isInvariantDistribution_example1Prod :
    IsInvariantDistribution (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7)
      example1ProdD := by
  rw [isInvariantDistribution_iff]
  intro p u hu
  let u1 : EuclideanSpace ℝ (Fin 2) :=
    NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1
  have hu2 : (tangentSpaceProdEquiv p u).2 = 0 := mem_horizSubmodule.mp hu
  let u' : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p :=
    (tangentSpaceProdEquiv p).symm
      ((NormedSpace.fromTangentSpace p.1).symm (stdComplexLinearMap 1 u1),
        (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p.2))
  refine ⟨u', mem_example1ProdD_mk_zero p _, ?_⟩
  apply (NormedSpace.fromTangentSpace (example1ProdImmersion p)).injective
  change NormedSpace.fromTangentSpace (example1ProdImmersion p)
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion p u') =
    NormedSpace.fromTangentSpace (example1ProdImmersion p)
      (stdComplexStructure 7 (example1ProdImmersion p)
        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion p u))
  rw [stdComplexStructure_fromTangentSpace 7, mfderiv_example1ProdImmersion,
    mfderiv_example1ProdImmersion]
  simp only [u', ContinuousLinearEquiv.apply_symm_apply, map_zero, hu2]
  ext i
  change example1ProdLinearMap (stdComplexLinearMap 1 u1, 0) i =
    stdComplexLinearMap 7 (example1ProdLinearMap (u1, 0)) i
  have h0 : stdComplexLinearMap 1 u1 0 = -u1 1 := by
    rw [stdComplexLinearMap_apply]; simp
  have h1 : stdComplexLinearMap 1 u1 1 = u1 0 := by
    rw [stdComplexLinearMap_apply]; simp
  rw [stdComplexLinearMap_apply]
  fin_cases i <;> simp [example1ProdLinearMap, vec14, h0, h1]

private lemma isSlant_example1ProdD₁ :
    IsSlantDistribution (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7)
      example1ProdD₁ (Real.arccos (1 / 3)) := by
  rw [isSlantDistribution_iff]
  refine ⟨arccos_one_third_mem_Icc, fun p v hv ↦ ?_⟩
  rw [Real.cos_arccos (by norm_num) (by norm_num)]
  have hv1 : (tangentSpaceProdEquiv p v).1 = 0 := hv.1
  have hv2 : (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 2 = 0 := hv.2.1
  have hv3 : (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 3 = 0 := hv.2.2
  have htan_eq : tanAlmostComplex
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7) p v =
      (tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm
            (stdComplexLinearMap 1
              (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)),
          (NormedSpace.fromTangentSpace p.2).symm
            (example1TanVertMap
              (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2))) :=
    tanAlmostComplex_example1Prod_eq p v
  have htan_mem : tanAlmostComplex
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7) p v ∈
      example1ProdD₁ p := by
    rw [htan_eq]
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).1 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, hv1, map_zero, map_zero, map_zero]
    · change (NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 2 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      change (1 / 3 : ℝ) * (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 3 = 0
      rw [hv3, mul_zero]
    · change (NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 3 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      change -(1 / 3 : ℝ) *
          (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 2 = 0
      rw [hv2, mul_zero]
  rw [Submodule.starProjection_eq_self_iff.mpr htan_mem, htan_eq]
  let w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p :=
    (tangentSpaceProdEquiv p).symm
      ((NormedSpace.fromTangentSpace p.1).symm
          (stdComplexLinearMap 1
            (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)),
        (NormedSpace.fromTangentSpace p.2).symm
          (example1TanVertMap
            (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)))
  have hsq_eq : ‖w‖ ^ 2 = ((1 / 3 : ℝ) * ‖v‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_tangentSpace_prod p w w, inner_tangentSpace_prod p v v]
    simp only [w, ContinuousLinearEquiv.apply_symm_apply, hv1, map_zero, inner_zero_left,
      zero_add]
    rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact inner_example1TanVertMap_self
      (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
  change ‖w‖ = (1 / 3 : ℝ) * ‖v‖
  nlinarith [norm_nonneg w, norm_nonneg v]

private lemma isSlant_example1ProdD₂ :
    IsSlantDistribution (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7)
      example1ProdD₂ (Real.arccos (1 / 3)) := by
  rw [isSlantDistribution_iff]
  refine ⟨arccos_one_third_mem_Icc, fun p v hv ↦ ?_⟩
  rw [Real.cos_arccos (by norm_num) (by norm_num)]
  have hv1 : (tangentSpaceProdEquiv p v).1 = 0 := hv.1
  have hv0 : (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0 = 0 := hv.2.1
  have hv1' : (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 1 = 0 := hv.2.2
  have htan_eq : tanAlmostComplex
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7) p v =
      (tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm
            (stdComplexLinearMap 1
              (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)),
          (NormedSpace.fromTangentSpace p.2).symm
            (example1TanVertMap
              (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2))) :=
    tanAlmostComplex_example1Prod_eq p v
  have htan_mem : tanAlmostComplex
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7) p v ∈
      example1ProdD₂ p := by
    rw [htan_eq]
    refine ⟨?_, ?_, ?_⟩
    · change (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).1 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, hv1, map_zero, map_zero, map_zero]
    · change (NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 0 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      change (1 / 3 : ℝ) * (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 1 = 0
      rw [hv1', mul_zero]
    · change (NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv p ((tangentSpaceProdEquiv p).symm _)).2) 1 = 0
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      change -(1 / 3 : ℝ) *
          (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0 = 0
      rw [hv0, mul_zero]
  rw [Submodule.starProjection_eq_self_iff.mpr htan_mem, htan_eq]
  let w : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) p :=
    (tangentSpaceProdEquiv p).symm
      ((NormedSpace.fromTangentSpace p.1).symm
          (stdComplexLinearMap 1
            (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)),
        (NormedSpace.fromTangentSpace p.2).symm
          (example1TanVertMap
            (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)))
  have hsq_eq : ‖w‖ ^ 2 = ((1 / 3 : ℝ) * ‖v‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_tangentSpace_prod p w w, inner_tangentSpace_prod p v v]
    simp only [w, ContinuousLinearEquiv.apply_symm_apply, hv1, map_zero, inner_zero_left,
      zero_add]
    rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact inner_example1TanVertMap_self
      (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
  change ‖w‖ = (1 / 3 : ℝ) * ‖v‖
  nlinarith [norm_nonneg w, norm_nonneg v]

/-- **Joint non-vacuity and concrete realization of Theorem 6.1**: the repaired Example 1 immersion
`\mathbb{R}^2 \times_1 \mathbb{R}^4 \to \mathbb{C}^7` satisfies `IsProperQuasiBiSlant` (with
`\theta_1 = \theta_2 = \arccos(1/3)`), `IsWarpedProductQuasiBiSlant`, and nontrivial `D_2` fiber,
providing an intended-domain witness to all hypotheses of
`IsWarpedProductQuasiBiSlant.warpedProduct_quasiBiSlant_const_or_antiInvariant`. -/
theorem isWarpedProductQuasiBiSlant_example1Prod :
    IsProperQuasiBiSlant (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) example1ProdImmersion (stdComplexStructure 7)
        example1ProdD example1ProdD₁ example1ProdD₂
        (Real.arccos (1 / 3)) (Real.arccos (1 / 3)) ∧
      IsWarpedProductQuasiBiSlant 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 14)) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
        example1ProdImmersion (stdComplexStructure 7)
        example1ProdD example1ProdD₁ example1ProdD₂
        (Real.arccos (1 / 3)) (Real.arccos (1 / 3)) ∧
      ∃ (p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)),
        ∃ w ∈ example1ProdD₂ p₀, w ≠ 0 := by
  let R2 := EuclideanSpace ℝ (Fin 2)
  let R4 := EuclideanSpace ℝ (Fin 4)
  let R14 := EuclideanSpace ℝ (Fin 14)
  have hiso := isIsometricImmersion_example1ProdImmersion
  have hK := isKahlerStructure_stdComplexStructure 7
  have horth12 : ∀ p : R2 × R4, ∀ u ∈ example1ProdD₁ p, ∀ v ∈ example1ProdD₂ p,
      inner ℝ ((stdComplexStructure 7) (example1ProdImmersion p)
          (mfderiv (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) 𝓘(ℝ, R14) example1ProdImmersion p u))
        (mfderiv (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) 𝓘(ℝ, R14) example1ProdImmersion p v) = 0 := by
    intro p u hu v hv
    rw [← inner_tanAlmostComplex_eq_inner_J, tanAlmostComplex_example1Prod_eq,
      inner_tangentSpace_prod p _ v]
    simp only [ContinuousLinearEquiv.apply_symm_apply, hu.1, hv.1, map_zero, inner_zero_left,
      zero_add]
    rw [inner_tangentSpace_vectorSpace]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    let x := NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2
    let y := NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2
    have hx2 : x 2 = 0 := hu.2.1
    have hx3 : x 3 = 0 := hu.2.2
    have hy0 : y 0 = 0 := hv.2.1
    have hy1 : y 1 = 0 := hv.2.2
    change inner ℝ (example1TanVertMap x) y = 0
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    change y 0 * ((1 / 3 : ℝ) * x 1) + y 1 * (-(1 / 3 : ℝ) * x 0) +
        y 2 * ((1 / 3 : ℝ) * x 3) + y 3 * (-(1 / 3 : ℝ) * x 2) = 0
    rw [hx2, hx3, hy0, hy1]
    ring
  have hqbs : IsQuasiBiSlant (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) 𝓘(ℝ, R14) example1ProdImmersion
      (stdComplexStructure 7) example1ProdD example1ProdD₁ example1ProdD₂
      (Real.arccos (1 / 3)) (Real.arccos (1 / 3)) :=
    ⟨isOrthogonalDecomp₃_example1Prod, isInvariantDistribution_example1Prod, horth12,
      isSlant_example1ProdD₁, isSlant_example1ProdD₂⟩
  refine ⟨⟨hqbs, arccos_one_third_mem_Ioo, arccos_one_third_mem_Ioo⟩, ?_, ?_⟩
  · refine ⟨isWarpedProduct_one, contMDiff_const, fun _ ↦ zero_lt_one, hiso, hK, hqbs,
      fun _ ↦ rfl, fun p ↦ ?_, fun x₁ x₂ y v₂ hv ↦ ?_⟩
    · refine le_antisymm
        (sup_le (fun v hv ↦ mem_vertSubmodule.mpr hv.1) (fun v hv ↦ mem_vertSubmodule.mpr hv.1))
        fun v hv ↦ ?_
      have hv1 : (tangentSpaceProdEquiv p v).1 = 0 := mem_vertSubmodule.mp hv
      let v2 : R4 := NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2
      let a : TangentSpace (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) p := (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, R2) p.1),
          (NormedSpace.fromTangentSpace p.2).symm (WithLp.toLp 2 ![v2 0, v2 1, 0, 0]))
      let b : TangentSpace (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) p := (tangentSpaceProdEquiv p).symm
        ((0 : TangentSpace 𝓘(ℝ, R2) p.1),
          (NormedSpace.fromTangentSpace p.2).symm (WithLp.toLp 2 ![0, 0, v2 2, v2 3]))
      have hsum : a + b = v := by
        apply (tangentSpaceProdEquiv p).injective
        simp only [map_add, a, b, ContinuousLinearEquiv.apply_symm_apply]
        apply Prod.ext
        · change (0 : TangentSpace 𝓘(ℝ, R2) p.1) + 0 = (tangentSpaceProdEquiv p v).1
          rw [add_zero]; exact hv1.symm
        · apply (NormedSpace.fromTangentSpace p.2).injective
          simp only [Prod.snd_add, map_add, ContinuousLinearEquiv.apply_symm_apply]
          change WithLp.toLp 2 ![v2 0, v2 1, 0, 0] + WithLp.toLp 2 ![0, 0, v2 2, v2 3] = v2
          ext i; fin_cases i <;> simp [PiLp.add_apply]
      exact hsum ▸ Submodule.add_mem_sup
        (mem_example1ProdD₁_zero_mk p _ rfl rfl) (mem_example1ProdD₂_zero_mk p _ rfl rfl)
    · obtain ⟨_, h0, h1⟩ := hv
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h0 h1
      exact mem_example1ProdD₂_zero_mk (x₂, y) (NormedSpace.fromTangentSpace y v₂) h0 h1
  · let p₀ : R2 × R4 := (0, 0)
    let w : TangentSpace (𝓘(ℝ, R2).prod 𝓘(ℝ, R4)) p₀ := (tangentSpaceProdEquiv p₀).symm
      ((0 : TangentSpace 𝓘(ℝ, R2) p₀.1),
        (NormedSpace.fromTangentSpace p₀.2).symm (WithLp.toLp 2 ![0, 0, 1, 0]))
    refine ⟨p₀, w, mem_example1ProdD₂_zero_mk p₀ _ rfl rfl, ?_⟩
    intro h0
    have h2 := congrArg (fun q ↦
      (NormedSpace.fromTangentSpace p₀.2 (tangentSpaceProdEquiv p₀ q).2) 2) h0
    simp only [w, map_zero, Prod.snd_zero, ContinuousLinearEquiv.apply_symm_apply] at h2
    norm_num at h2

end ConcreteWarpedProductRealization

/-! ### 3. Section 7, Example 2 (`\mathbb{C}^5`, warped product quasi hemi-slant submanifold) -/

section Example2

/-- Immersion `\chi : \mathbb{R}^5 \to \mathbb{R}^{10} \cong \mathbb{C}^5` from Section 7,
Example 2 (`(u, v, w, s, t) \mapsto (v\cos u, w\cos u, v\sin u, w\sin u, -v+w, v+w, 0, 0, s, t)`).
On `\{(u, v, w, s, t) \mid v^2 + w^2 > 0\}`, its induced metric is
`ds^2 + dt^2 + 3(dv^2 + dw^2) + (v^2 + w^2) du^2` with `\theta_1 = \arccos(1/3)` and
`\theta_2 = \pi/2`. -/
def example2Immersion (p : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 10) :=
  let u := p 0; let v := p 1; let w := p 2; let s := p 3; let t := p 4
  vec10
    (v * Real.cos u) (w * Real.cos u)
    (v * Real.sin u) (w * Real.sin u)
    (-v + w) (v + w)
    0 0
    s t

/-- Coordinate tangent vector `v_1 = \partial\chi/\partial u` in Example 2. -/
def example2V₁ (u v w : ℝ) : EuclideanSpace ℝ (Fin 10) :=
  vec10 (-v * Real.sin u) (-w * Real.sin u) (v * Real.cos u) (w * Real.cos u) 0 0 0 0 0 0

/-- Coordinate tangent vector `v_2 = \partial\chi/\partial v` in Example 2. -/
def example2V₂ (u : ℝ) : EuclideanSpace ℝ (Fin 10) :=
  vec10 (Real.cos u) 0 (Real.sin u) 0 (-1) 1 0 0 0 0

/-- Coordinate tangent vector `v_3 = \partial\chi/\partial w` in Example 2. -/
def example2V₃ (u : ℝ) : EuclideanSpace ℝ (Fin 10) :=
  vec10 0 (Real.cos u) 0 (Real.sin u) 1 1 0 0 0 0

/-- Coordinate tangent vector `v_4 = \partial\chi/\partial s = \partial/\partial x_5` in
Example 2. -/
def example2V₄ : EuclideanSpace ℝ (Fin 10) :=
  vec10 0 0 0 0 0 0 0 0 1 0

/-- Coordinate tangent vector `v_5 = \partial\chi/\partial t = \partial/\partial y_5` in
Example 2. -/
def example2V₅ : EuclideanSpace ℝ (Fin 10) :=
  vec10 0 0 0 0 0 0 0 0 0 1

/-- The Fréchet derivative of `example2Immersion` at `p = (u, v, w, s, t)` sends the five
coordinate basis vectors of `\mathbb{R}^5` to `v_1, \dots, v_5`. -/
theorem example2Immersion_fderiv_basis (p : EuclideanSpace ℝ (Fin 5)) :
    fderiv ℝ example2Immersion p (EuclideanSpace.single 0 1) = example2V₁ (p 0) (p 1) (p 2) ∧
      fderiv ℝ example2Immersion p (EuclideanSpace.single 1 1) = example2V₂ (p 0) ∧
      fderiv ℝ example2Immersion p (EuclideanSpace.single 2 1) = example2V₃ (p 0) ∧
      fderiv ℝ example2Immersion p (EuclideanSpace.single 3 1) = example2V₄ ∧
      fderiv ℝ example2Immersion p (EuclideanSpace.single 4 1) = example2V₅ := by
  let u := p 0; let v := p 1; let w := p 2
  let J : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 10) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun h ↦
          vec10
            (h 1 * Real.cos u - v * Real.sin u * h 0)
            (h 2 * Real.cos u - w * Real.sin u * h 0)
            (h 1 * Real.sin u + v * Real.cos u * h 0)
            (h 2 * Real.sin u + w * Real.cos u * h 0)
            (-h 1 + h 2) (h 1 + h 2) 0 0 (h 3) (h 4)
        map_add' := fun a b ↦ by
          ext i; fin_cases i <;> simp [vec10] <;> ring
        map_smul' := fun c a ↦ by
          ext i; fin_cases i <;> simp [vec10] <;> ring }
  have hp (k : Fin 5) : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ q k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) k).hasFDerivAt
  have hcos : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ Real.cos (q 0))
      ((-Real.sin u) • EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    HasFDerivAt.cos (hp 0)
  have hsin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ Real.sin (q 0))
      ((Real.cos u) • EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    HasFDerivAt.sin (hp 0)
  have hcomp : ∀ i : Fin 10, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ example2Immersion q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp J) p := by
    intro i
    fin_cases i
    · have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ q 1 * Real.cos (q 0))
          (p 1 • (-Real.sin u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
            Real.cos (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := (hp 1).mul hcos
      have hL : (p 1 • (-Real.sin u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
          Real.cos (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 1) =
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 10)).comp J := by
        ext h
        change p 1 * (-Real.sin u * h 0) + Real.cos (p 0) * h 1 =
          h 1 * Real.cos u - v * Real.sin u * h 0
        dsimp only [u, v]; ring
      rw [hL] at h0; exact h0
    · have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ q 2 * Real.cos (q 0))
          (p 2 • (-Real.sin u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
            Real.cos (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 2) p := (hp 2).mul hcos
      have hL : (p 2 • (-Real.sin u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
          Real.cos (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 2) =
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 10)).comp J := by
        ext h
        change p 2 * (-Real.sin u * h 0) + Real.cos (p 0) * h 2 =
          h 2 * Real.cos u - w * Real.sin u * h 0
        dsimp only [u, w]; ring
      rw [hL] at h1; exact h1
    · have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ q 1 * Real.sin (q 0))
          (p 1 • (Real.cos u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
            Real.sin (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := (hp 1).mul hsin
      have hL : (p 1 • (Real.cos u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
          Real.sin (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 1) =
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 10)).comp J := by
        ext h
        change p 1 * (Real.cos u * h 0) + Real.sin (p 0) * h 1 =
          h 1 * Real.sin u + v * Real.cos u * h 0
        dsimp only [u, v]; ring
      rw [hL] at h2; exact h2
    · have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ q 2 * Real.sin (q 0))
          (p 2 • (Real.cos u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
            Real.sin (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 2) p := (hp 2).mul hsin
      have hL : (p 2 • (Real.cos u • EuclideanSpace.proj (𝕜 := ℝ) 0) +
          Real.sin (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 2) =
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 10)).comp J := by
        ext h
        change p 2 * (Real.cos u * h 0) + Real.sin (p 0) * h 2 =
          h 2 * Real.sin u + w * Real.cos u * h 0
        dsimp only [u, w]; ring
      rw [hL] at h3; exact h3
    · have h4 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ -(q 1) + q 2)
          (-EuclideanSpace.proj (𝕜 := ℝ) 1 + EuclideanSpace.proj (𝕜 := ℝ) 2) p :=
        (hp 1).neg.add (hp 2)
      have hL : (-EuclideanSpace.proj (𝕜 := ℝ) 1 + EuclideanSpace.proj (𝕜 := ℝ) 2) =
          (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 10)).comp J := by
        ext h
        change -h 1 + h 2 = -h 1 + h 2
        rfl
      rw [hL] at h4; exact h4
    · have h5 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ q 1 + q 2)
          (EuclideanSpace.proj (𝕜 := ℝ) 1 + EuclideanSpace.proj (𝕜 := ℝ) 2) p :=
        (hp 1).add (hp 2)
      have hL : (EuclideanSpace.proj (𝕜 := ℝ) 1 + EuclideanSpace.proj (𝕜 := ℝ) 2) =
          (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 10)).comp J := by
        ext h
        change h 1 + h 2 = h 1 + h 2
        rfl
      rw [hL] at h5; exact h5
    · have h6 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 5) ↦ (0 : ℝ))
          (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) p :=
        hasFDerivAt_const (0 : ℝ) p
      have hL : (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) =
          (EuclideanSpace.proj (𝕜 := ℝ) (6 : Fin 10)).comp J := by
        ext h; rfl
      rw [hL] at h6; exact h6
    · have h7 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 5) ↦ (0 : ℝ))
          (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) p :=
        hasFDerivAt_const (0 : ℝ) p
      have hL : (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) =
          (EuclideanSpace.proj (𝕜 := ℝ) (7 : Fin 10)).comp J := by
        ext h; rfl
      rw [hL] at h7; exact h7
    · have h8 := hp 3
      have hL : EuclideanSpace.proj (𝕜 := ℝ) 3 =
          (EuclideanSpace.proj (𝕜 := ℝ) (8 : Fin 10)).comp J := by
        ext h; rfl
      rw [hL] at h8; exact h8
    · have h9 := hp 4
      have hL : EuclideanSpace.proj (𝕜 := ℝ) 4 =
          (EuclideanSpace.proj (𝕜 := ℝ) (9 : Fin 10)).comp J := by
        ext h; rfl
      rw [hL] at h9; exact h9
  have hfd : HasFDerivAt example2Immersion J p := by
    have h1 := hasFDerivAt_pi.mpr hcomp
    let e := (EuclideanSpace.equiv (Fin 10) ℝ).symm
    have h2 := e.toContinuousLinearMap.hasFDerivAt.comp p h1
    have hJeq : e.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp J) = J := by
      ext h i; rfl
    rw [hJeq] at h2
    exact h2
  rw [hfd.fderiv]
  have h10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ)
      (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℝ)
      (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
      (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
      (h8 : a8 = b8) (h9 : a9 = b9) :
      vec10 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =
        vec10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 := by
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply h10 <;> simp [u, v, w]
  · apply h10 <;> simp [u]
  · apply h10 <;> simp [u]
  · apply h10 <;> simp
  · apply h10 <;> simp

/-- Induced metric coefficients in Example 2:
`‖v_1‖² = v² + w²`, `‖v_2‖² = ‖v_3‖² = 3`, `‖v_4‖² = ‖v_5‖² = 1`, and `v_1, \dots, v_5` are
pairwise orthogonal (`ds² = ds² + dt² + 3(dv² + dw²) + (v² + w²) du²`). -/
theorem example2_metric_coeffs (u v w : ℝ) :
    inner ℝ (example2V₁ u v w) (example2V₁ u v w) = v ^ 2 + w ^ 2 ∧
      inner ℝ (example2V₂ u) (example2V₂ u) = 3 ∧
      inner ℝ (example2V₃ u) (example2V₃ u) = 3 ∧
      inner ℝ (example2V₁ u v w) (example2V₂ u) = 0 ∧
      inner ℝ (example2V₁ u v w) (example2V₃ u) = 0 ∧
      inner ℝ (example2V₂ u) (example2V₃ u) = 0 := by
  have hsc : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example2V₁, vec10]
    calc
      (-v * Real.sin u) * (-v * Real.sin u) + ((-w * Real.sin u) * (-w * Real.sin u) +
          ((v * Real.cos u) * (v * Real.cos u) + ((w * Real.cos u) * (w * Real.cos u) +
          (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))))
        = (v ^ 2 + w ^ 2) * (Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
      _ = v ^ 2 + w ^ 2 := by rw [hsc, mul_one]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example2V₂, vec10]
    linear_combination hsc
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example2V₃, vec10]
    linear_combination hsc
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example2V₁, example2V₂, vec10]
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example2V₁, example2V₃, vec10]
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, example2V₂, example2V₃, vec10]
    ring

/-- Quasi bi-slant structure of Example 2:
- `D = \mathrm{span}\{v_4, v_5\}` is `J`-invariant (`Jv_4 = v_5`, `Jv_5 = -v_4`),
- `D_1 = \mathrm{span}\{v_2, v_3\}` is proper slant with slant angle `\theta_1 = \arccos(1/3)`
  (`⟪Jv_2, v_3⟫ = -1`),
- `D_2 = \mathrm{span}\{v_1\}` is anti-invariant (`Jv_1 \perp TM`, `\theta_2 = \pi/2`),
- `J(D_1) \perp D_2` (`⟪Jv_2, v_1⟫ = ⟪Jv_3, v_1⟫ = 0`). -/
theorem example2_quasiBiSlant_identities (u v w : ℝ) :
    stdComplexLinearMap 5 example2V₄ = example2V₅ ∧
      stdComplexLinearMap 5 example2V₅ = -example2V₄ ∧
      inner ℝ (stdComplexLinearMap 5 (example2V₂ u)) (example2V₃ u) = -1 ∧
      inner ℝ (stdComplexLinearMap 5 (example2V₁ u v w)) (example2V₁ u v w) = 0 ∧
      inner ℝ (stdComplexLinearMap 5 (example2V₁ u v w)) (example2V₂ u) = 0 ∧
      inner ℝ (stdComplexLinearMap 5 (example2V₁ u v w)) (example2V₃ u) = 0 := by
  have hsc : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    change stdComplexLinearMap 5 example2V₄ i = example2V₅ i
    rw [stdComplexLinearMap_apply]
    fin_cases i <;> simp [example2V₄, example2V₅, vec10]
  · ext i
    change stdComplexLinearMap 5 example2V₅ i = (-example2V₄) i
    rw [stdComplexLinearMap_apply]
    fin_cases i <;> simp [example2V₄, example2V₅, vec10]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply, example2V₂, example2V₃, vec10]
    norm_num
    linear_combination hsc
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply, example2V₁, vec10]
    norm_num
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply, example2V₁, example2V₂, vec10]
    norm_num
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
      Finset.sum_empty, stdComplexLinearMap_apply, example2V₁, example2V₃, vec10]
    norm_num
    ring

/-- The warping function `f(v, w) = \sqrt{v^2 + w^2}` in Example 2 is non-constant on
`\{(v, w) \mid v^2 + w^2 > 0\}` (`f(1, 0) = 1 ≠ 2 = f(2, 0)`). -/
theorem example2_warping_nonconstant :
    Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) ≠ Real.sqrt ((2 : ℝ) ^ 2 + 0 ^ 2) := by
  have h1 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2 := by norm_num
  have h2 : (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 := by norm_num
  rw [h1, h2, Real.sqrt_sq zero_le_one, Real.sqrt_sq zero_le_two]
  norm_num

end Example2

end Papers.arxiv_2309_07603

end
