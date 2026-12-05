module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v1),
   https://arxiv.org/abs/2308.15959v1, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.Calculus.CoordPartial.Poincare

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Multidimensional Conjugate Nets, Lévy Transforms, and Darboux Equations

This module formalizes Sections 3.1 and 3.2 of Adam Doliwa, *"Bäcklund transformations as
integrable discretization. The geometric approach"*, `arXiv:2308.15959v1`, under standard Lean
axioms.

## Main declarations

* `IsConjugateNet2DOn`, `levyTransformFst`, `levyTransformSnd`, `levyCoeffFstA`,
  `levyCoeffSndB`, `levyCoeffFstB`, `levyCoeffSndA`, `levyTransform_firstDeriv`,
  `levyTransform_isConjugateNet2D`, `levyTransform_isConjugateNet2D_log`,
  `laplaceTransform2DFst`, `laplaceTransform2DSnd`, `levyTransformFst_eq_laplaceTransform`:
  two-dimensional conjugate nets, the Lévy transformation, logarithmic-derivative Laplace
  coefficients (both algebraic and `Real.log` forms), and identification of Lévy transforms as
  Laplace transforms of one another.
* `IsConjugateNetOn`, `darbouxEqLaplace_of_isConjugateNet`: multidimensional conjugate nets and
  the nonlinear Darboux compatibility equations for the Laplace coefficients.
* `exists_lameCoeffs_of_darboux`, `laplace_eq_log_lameCoeffs`, `lameDarbouxEq_iff`: existence of
  positive `C²` Lamé coefficients via the rectangular Poincaré log-potential theorem and the
  Lamé–Darboux equations.
* `scaledTangent`, `rotationCoeff`, `scaledTangents_and_rotationCoeffs`,
  `isConjugateNetOn_of_scaledTangents_and_rotationCoeffs`,
  `exists_conjugateNet_of_rotationCoeffs`: Darboux's scaled tangent vectors and rotation
  coefficients, and the converse reconstruction of conjugate nets.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (Section 3,
lines 520–612):
* Section 3.1 (lines 520–570):
  * Eq. (3.1): `IsConjugateNet2DOn`.
  * Eq. (3.2): `levyTransformFst`, `levyTransformSnd`.
  * Eqs. (3.3)–(3.4): `levyCoeffFstA`, `levyCoeffSndB`, `levyCoeffFstB`, `levyCoeffSndA`,
    `levyTransform_isConjugateNet2D`, `levyTransform_isConjugateNet2D_log`.
  * Lines 547–548: `levyTransform_firstDeriv`.
  * Eqs. (3.5)–(3.6) and line 566: `laplaceTransform2DFst`, `laplaceTransform2DSnd`,
    `levyTransformFst_eq_laplaceTransform`.
* Section 3.2 (lines 571–612):
  * Eq. (3.7): `IsConjugateNetOn`.
  * Eq. (3.8): `darbouxEqLaplace_of_isConjugateNet`.
  * Eqs. (3.9)–(3.10): `exists_lameCoeffs_of_darboux`, `laplace_eq_log_lameCoeffs`.
  * Eq. (3.11): `lameDarbouxEq_iff`.
  * Eqs. (3.12)–(3.15): `scaledTangent`, `rotationCoeff`, `scaledTangents_and_rotationCoeffs`,
    `isConjugateNetOn_of_scaledTangents_and_rotationCoeffs`,
    `exists_conjugateNet_of_rotationCoeffs`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2308_15959

open CoordPartial

/-! ### 1. Conjugate Coordinates on a Surface and the Lévy Transformation -/

section ConjugateNet2D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C²` map `r : ℝ × ℝ → E` on an open set `U` forms a two-dimensional conjugate net with
Laplace coefficients `a, b : ℝ × ℝ → ℝ` when `∂_u (∂_v r) = a • ∂_u r + b • ∂_v r` on `U`. -/
structure IsConjugateNet2DOn (r : ℝ × ℝ → E) (U : Set (ℝ × ℝ))
    (a b : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ 2 r U
  laplace_eq : ∀ p ∈ U,
    partialFst (partialSnd r) p = a p • partialFst r p + b p • partialSnd r p

/-- Definitional unfolding of `IsConjugateNet2DOn`. -/
theorem isConjugateNet2DOn_def (r : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) (a b : ℝ × ℝ → ℝ) :
    IsConjugateNet2DOn r U a b ↔
      IsOpen U ∧ ContDiffOn ℝ 2 r U ∧
        ∀ p ∈ U, partialFst (partialSnd r) p = a p • partialFst r p + b p • partialSnd r p :=
  ⟨fun h ↦ ⟨h.isOpen, h.contDiffOn, h.laplace_eq⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Symmetric mixed-partial form of the planar Laplace equation for a `C²` conjugate net. -/
theorem IsConjugateNet2DOn.partialSnd_partialFst_eq {r : ℝ × ℝ → E} {U : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (hr : IsConjugateNet2DOn r U a b) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialSnd (partialFst r) p = a p • partialFst r p + b p • partialSnd r p := by
  rw [← partialFst_partialSnd_eq_partialSnd_partialFst hr.isOpen hr.contDiffOn hp]
  exact hr.laplace_eq p hp

/-- First Lévy transform `r^{(u)} = r - (θ / ∂_u θ) • ∂_u r` associated with a scalar solution `θ`
of the Laplace equation. -/
noncomputable def levyTransformFst (r : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E :=
  r p - (θ p / partialFst θ p) • partialFst r p

/-- Definitional unfolding of `levyTransformFst`. -/
theorem levyTransformFst_def (r : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyTransformFst r θ p = r p - (θ p / partialFst θ p) • partialFst r p := by rfl

/-- Pointwise evaluation of `levyTransformFst`. -/
@[simp, grind =]
theorem levyTransformFst_apply (r : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyTransformFst r θ p = r p - (θ p / partialFst θ p) • partialFst r p := by rfl

/-- Second Lévy transform `r^{(v)} = r - (θ / ∂_v θ) • ∂_v r` associated with a scalar solution
`θ` of the Laplace equation. -/
noncomputable def levyTransformSnd (r : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E :=
  r p - (θ p / partialSnd θ p) • partialSnd r p

/-- Definitional unfolding of `levyTransformSnd`. -/
theorem levyTransformSnd_def (r : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyTransformSnd r θ p = r p - (θ p / partialSnd θ p) • partialSnd r p := by rfl

/-- Pointwise evaluation of `levyTransformSnd`. -/
@[simp, grind =]
theorem levyTransformSnd_apply (r : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyTransformSnd r θ p = r p - (θ p / partialSnd θ p) • partialSnd r p := by rfl

/-- Laplace coefficient `a^{(u)} = a + ∂_v(θ / ∂_u θ) / (θ / ∂_u θ)` of the first Lévy
transform in algebraic logarithmic-derivative form. -/
noncomputable def levyCoeffFstA (a : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a p + partialSnd (fun q ↦ θ q / partialFst θ q) p / (θ p / partialFst θ p)

/-- Definitional unfolding of `levyCoeffFstA`. -/
theorem levyCoeffFstA_def (a : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffFstA a θ p =
      a p + partialSnd (fun q ↦ θ q / partialFst θ q) p / (θ p / partialFst θ p) := by rfl

/-- Pointwise evaluation of `levyCoeffFstA`. -/
@[simp, grind =]
theorem levyCoeffFstA_apply (a : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffFstA a θ p =
      a p + partialSnd (fun q ↦ θ q / partialFst θ q) p / (θ p / partialFst θ p) := by rfl

/-- Laplace coefficient `b^{(v)} = b + ∂_u(θ / ∂_v θ) / (θ / ∂_v θ)` of the second Lévy
transform in algebraic logarithmic-derivative form. -/
noncomputable def levyCoeffSndB (b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  b p + partialFst (fun q ↦ θ q / partialSnd θ q) p / (θ p / partialSnd θ p)

/-- Definitional unfolding of `levyCoeffSndB`. -/
theorem levyCoeffSndB_def (b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffSndB b θ p =
      b p + partialFst (fun q ↦ θ q / partialSnd θ q) p / (θ p / partialSnd θ p) := by rfl

/-- Pointwise evaluation of `levyCoeffSndB`. -/
@[simp, grind =]
theorem levyCoeffSndB_apply (b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffSndB b θ p =
      b p + partialFst (fun q ↦ θ q / partialSnd θ q) p / (θ p / partialSnd θ p) := by rfl

/-- Laplace coefficient `b^{(u)} = b^{(v)} + ∂_u(a^{(u)}) / a^{(u)}` of the first Lévy
transform in algebraic logarithmic-derivative form. -/
noncomputable def levyCoeffFstB (a b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  levyCoeffSndB b θ p + partialFst (levyCoeffFstA a θ) p / levyCoeffFstA a θ p

/-- Definitional unfolding of `levyCoeffFstB`. -/
theorem levyCoeffFstB_def (a b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffFstB a b θ p =
      levyCoeffSndB b θ p + partialFst (levyCoeffFstA a θ) p / levyCoeffFstA a θ p := by rfl

/-- Pointwise evaluation of `levyCoeffFstB`. -/
@[simp, grind =]
theorem levyCoeffFstB_apply (a b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffFstB a b θ p =
      levyCoeffSndB b θ p + partialFst (levyCoeffFstA a θ) p / levyCoeffFstA a θ p := by rfl

/-- Laplace coefficient `a^{(v)} = a^{(u)} + ∂_v(b^{(v)}) / b^{(v)}` of the second Lévy
transform in algebraic logarithmic-derivative form. -/
noncomputable def levyCoeffSndA (a b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  levyCoeffFstA a θ p + partialSnd (levyCoeffSndB b θ) p / levyCoeffSndB b θ p

/-- Definitional unfolding of `levyCoeffSndA`. -/
theorem levyCoeffSndA_def (a b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffSndA a b θ p =
      levyCoeffFstA a θ p + partialSnd (levyCoeffSndB b θ) p / levyCoeffSndB b θ p := by rfl

/-- Pointwise evaluation of `levyCoeffSndA`. -/
@[simp, grind =]
theorem levyCoeffSndA_apply (a b : ℝ × ℝ → ℝ) (θ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    levyCoeffSndA a b θ p =
      levyCoeffFstA a θ p + partialSnd (levyCoeffSndB b θ) p / levyCoeffSndB b θ p := by rfl

/-- Rational simplification of `levyCoeffFstA` when `θ` solves the planar Laplace equation. -/
theorem levyCoeffFstA_eq {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hθ : IsConjugateNet2DOn θ U a b) {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : θ p ≠ 0) (hθu : partialFst θ p ≠ 0) :
    levyCoeffFstA a θ p =
      partialSnd θ p / θ p - b p * (partialSnd θ p / partialFst θ p) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hθ_snd : DifferentiableAt ℝ (fun y ↦ θ (p.1, y)) p.2 :=
    hθ.contDiffOn.differentiableAt_snd hθ.isOpen h12 hp
  have hθu_snd : DifferentiableAt ℝ (fun y ↦ partialFst θ (p.1, y)) p.2 :=
    (hθ.contDiffOn.partialFst hθ.isOpen).differentiableAt_snd hθ.isOpen le_rfl hp
  rw [levyCoeffFstA_apply, partialSnd_div hθ_snd hθu_snd hθu,
    hθ.partialSnd_partialFst_eq hp]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Rational simplification of `levyCoeffSndB` when `θ` solves the planar Laplace equation. -/
theorem levyCoeffSndB_eq {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hθ : IsConjugateNet2DOn θ U a b) {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : θ p ≠ 0) (hθv : partialSnd θ p ≠ 0) :
    levyCoeffSndB b θ p =
      partialFst θ p / θ p - a p * (partialFst θ p / partialSnd θ p) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hθ_fst : DifferentiableAt ℝ (fun x ↦ θ (x, p.2)) p.1 :=
    hθ.contDiffOn.differentiableAt_fst hθ.isOpen h12 hp
  have hθv_fst : DifferentiableAt ℝ (fun x ↦ partialSnd θ (x, p.2)) p.1 :=
    (hθ.contDiffOn.partialSnd hθ.isOpen).differentiableAt_fst hθ.isOpen le_rfl hp
  rw [levyCoeffSndB_apply, partialFst_div hθ_fst hθv_fst hθv, hθ.laplace_eq p hp]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Logarithmic-derivative identity for `levyCoeffFstA` in terms of `Real.log`. -/
theorem levyCoeffFstA_eq_log {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 2 θ U) (a : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : θ p ≠ 0) (hθu : partialFst θ p ≠ 0) :
    levyCoeffFstA a θ p =
      a p + partialSnd (fun q ↦ Real.log (θ q / partialFst θ q)) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hq_diff : DifferentiableAt ℝ (fun y ↦ θ (p.1, y) / partialFst θ (p.1, y)) p.2 :=
    (hθ.differentiableAt_snd hU h12 hp).div
      ((hθ.partialFst hU).differentiableAt_snd hU le_rfl hp) hθu
  have hq_ne : θ p / partialFst θ p ≠ 0 := div_ne_zero hθ₀ hθu
  rw [levyCoeffFstA_apply, partialSnd_comp_scalar (Real.differentiableAt_log hq_ne) hq_diff,
    Real.deriv_log, inv_mul_eq_div]

/-- Split `Real.log` identity for `levyCoeffFstA` when `θ` and `∂_u θ` are positive. -/
theorem levyCoeffFstA_eq_log_sub {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 2 θ U) (a : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : 0 < θ p) (hθu : 0 < partialFst θ p) :
    levyCoeffFstA a θ p =
      a p + partialSnd (fun q ↦ Real.log (θ q) - Real.log (partialFst θ q)) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hθ_snd : DifferentiableAt ℝ (fun y ↦ θ (p.1, y)) p.2 :=
    hθ.differentiableAt_snd hU h12 hp
  have hθu_snd : DifferentiableAt ℝ (fun y ↦ partialFst θ (p.1, y)) p.2 :=
    (hθ.partialFst hU).differentiableAt_snd hU le_rfl hp
  rw [levyCoeffFstA_apply, partialSnd_div hθ_snd hθu_snd hθu.ne',
    partialSnd_sub (hθ_snd.log hθ₀.ne') (hθu_snd.log hθu.ne'),
    partialSnd_comp_scalar (Real.differentiableAt_log hθ₀.ne') hθ_snd,
    partialSnd_comp_scalar (Real.differentiableAt_log hθu.ne') hθu_snd,
    Real.deriv_log, Real.deriv_log]
  field_simp

/-- Logarithmic-derivative identity for `levyCoeffSndB` in terms of `Real.log`. -/
theorem levyCoeffSndB_eq_log {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 2 θ U) (b : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : θ p ≠ 0) (hθv : partialSnd θ p ≠ 0) :
    levyCoeffSndB b θ p =
      b p + partialFst (fun q ↦ Real.log (θ q / partialSnd θ q)) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hq_diff : DifferentiableAt ℝ (fun x ↦ θ (x, p.2) / partialSnd θ (x, p.2)) p.1 :=
    (hθ.differentiableAt_fst hU h12 hp).div
      ((hθ.partialSnd hU).differentiableAt_fst hU le_rfl hp) hθv
  have hq_ne : θ p / partialSnd θ p ≠ 0 := div_ne_zero hθ₀ hθv
  rw [levyCoeffSndB_apply, partialFst_comp_scalar (Real.differentiableAt_log hq_ne) hq_diff,
    Real.deriv_log, inv_mul_eq_div]

/-- Split `Real.log` identity for `levyCoeffSndB` when `θ` and `∂_v θ` are positive. -/
theorem levyCoeffSndB_eq_log_sub {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 2 θ U) (b : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : 0 < θ p) (hθv : 0 < partialSnd θ p) :
    levyCoeffSndB b θ p =
      b p + partialFst (fun q ↦ Real.log (θ q) - Real.log (partialSnd θ q)) p := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hθ_fst : DifferentiableAt ℝ (fun x ↦ θ (x, p.2)) p.1 :=
    hθ.differentiableAt_fst hU h12 hp
  have hθv_fst : DifferentiableAt ℝ (fun x ↦ partialSnd θ (x, p.2)) p.1 :=
    (hθ.partialSnd hU).differentiableAt_fst hU le_rfl hp
  rw [levyCoeffSndB_apply, partialFst_div hθ_fst hθv_fst hθv.ne',
    partialFst_sub (hθ_fst.log hθ₀.ne') (hθv_fst.log hθv.ne'),
    partialFst_comp_scalar (Real.differentiableAt_log hθ₀.ne') hθ_fst,
    partialFst_comp_scalar (Real.differentiableAt_log hθv.ne') hθv_fst,
    Real.deriv_log, Real.deriv_log]
  field_simp

private lemma contDiffOn_levyCoeffFstA {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (hθ : IsConjugateNet2DOn θ U a b) (hθ3 : ContDiffOn ℝ 3 θ U)
    (hb : ContDiffOn ℝ 1 b U) (hθ₀ : ∀ q ∈ U, θ q ≠ 0)
    (hθu : ∀ q ∈ U, partialFst θ q ≠ 0) :
    ContDiffOn ℝ 1 (levyCoeffFstA a θ) U := by
  have hθ1 : ContDiffOn ℝ 1 θ U := hθ3.of_le (by norm_num)
  have hθ2 : ContDiffOn ℝ 2 θ U := hθ3.of_le (by norm_num)
  have hθv_cd : ContDiffOn ℝ 1 (partialSnd θ) U :=
    (hθ2.partialSnd hθ.isOpen).of_le le_rfl
  have hθu_cd : ContDiffOn ℝ 1 (partialFst θ) U :=
    (hθ2.partialFst hθ.isOpen).of_le le_rfl
  exact ((hθv_cd.div hθ1 hθ₀).sub (hb.mul (hθv_cd.div hθu_cd hθu))).congr
    fun q hq ↦ levyCoeffFstA_eq hθ hq (hθ₀ q hq) (hθu q hq)

private lemma contDiffOn_levyCoeffSndB {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (hθ : IsConjugateNet2DOn θ U a b) (hθ3 : ContDiffOn ℝ 3 θ U)
    (ha : ContDiffOn ℝ 1 a U) (hθ₀ : ∀ q ∈ U, θ q ≠ 0)
    (hθv : ∀ q ∈ U, partialSnd θ q ≠ 0) :
    ContDiffOn ℝ 1 (levyCoeffSndB b θ) U := by
  have hθ1 : ContDiffOn ℝ 1 θ U := hθ3.of_le (by norm_num)
  have hθ2 : ContDiffOn ℝ 2 θ U := hθ3.of_le (by norm_num)
  have hθu_cd : ContDiffOn ℝ 1 (partialFst θ) U :=
    (hθ2.partialFst hθ.isOpen).of_le le_rfl
  have hθv_cd : ContDiffOn ℝ 1 (partialSnd θ) U :=
    (hθ2.partialSnd hθ.isOpen).of_le le_rfl
  exact ((hθu_cd.div hθ1 hθ₀).sub (ha.mul (hθu_cd.div hθv_cd hθv))).congr
    fun q hq ↦ levyCoeffSndB_eq hθ hq (hθ₀ q hq) (hθv q hq)

/-- Logarithmic-derivative identity for `levyCoeffFstB` in terms of `Real.log`. -/
theorem levyCoeffFstB_eq_log {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hθ : IsConjugateNet2DOn θ U a b) (hθ3 : ContDiffOn ℝ 3 θ U)
    (hb : ContDiffOn ℝ 1 b U) (hθ₀ : ∀ q ∈ U, θ q ≠ 0)
    (hθu : ∀ q ∈ U, partialFst θ q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U)
    (hau : levyCoeffFstA a θ p ≠ 0) :
    levyCoeffFstB a b θ p =
      levyCoeffSndB b θ p + partialFst (fun q ↦ Real.log (levyCoeffFstA a θ q)) p := by
  have hau_diff : DifferentiableAt ℝ (fun x ↦ levyCoeffFstA a θ (x, p.2)) p.1 :=
    (contDiffOn_levyCoeffFstA hθ hθ3 hb hθ₀ hθu).differentiableAt_fst hθ.isOpen le_rfl hp
  rw [levyCoeffFstB_apply, partialFst_comp_scalar (Real.differentiableAt_log hau) hau_diff,
    Real.deriv_log, inv_mul_eq_div]

/-- Logarithmic-derivative identity for `levyCoeffSndA` in terms of `Real.log`. -/
theorem levyCoeffSndA_eq_log {θ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hθ : IsConjugateNet2DOn θ U a b) (hθ3 : ContDiffOn ℝ 3 θ U)
    (ha : ContDiffOn ℝ 1 a U) (hθ₀ : ∀ q ∈ U, θ q ≠ 0)
    (hθv : ∀ q ∈ U, partialSnd θ q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U)
    (hbv : levyCoeffSndB b θ p ≠ 0) :
    levyCoeffSndA a b θ p =
      levyCoeffFstA a θ p + partialSnd (fun q ↦ Real.log (levyCoeffSndB b θ q)) p := by
  have hbv_diff : DifferentiableAt ℝ (fun y ↦ levyCoeffSndB b θ (p.1, y)) p.2 :=
    (contDiffOn_levyCoeffSndB hθ hθ3 ha hθ₀ hθv).differentiableAt_snd hθ.isOpen le_rfl hp
  rw [levyCoeffSndA_apply, partialSnd_comp_scalar (Real.differentiableAt_log hbv) hbv_diff,
    Real.deriv_log, inv_mul_eq_div]

private lemma levyTransformFst_sub_levyTransformSnd (r : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    levyTransformFst r θ p - levyTransformSnd r θ p =
      (θ p / partialSnd θ p) • partialSnd r p - (θ p / partialFst θ p) • partialFst r p := by
  simp only [levyTransformFst_apply, levyTransformSnd_apply]
  module

private lemma partialSnd_levyTransformFst_at {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hr : IsConjugateNet2DOn r U a b) (hθ : IsConjugateNet2DOn θ U a b)
    {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : θ p ≠ 0) (hθu : partialFst θ p ≠ 0) (hθv : partialSnd θ p ≠ 0) :
    partialSnd (levyTransformFst r θ) p =
      levyCoeffFstA a θ p • (levyTransformFst r θ p - levyTransformSnd r θ p) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hr_snd : DifferentiableAt ℝ (fun y ↦ r (p.1, y)) p.2 :=
    hr.contDiffOn.differentiableAt_snd hr.isOpen h12 hp
  have hru_snd : DifferentiableAt ℝ (fun y ↦ partialFst r (p.1, y)) p.2 :=
    (hr.contDiffOn.partialFst hr.isOpen).differentiableAt_snd hr.isOpen le_rfl hp
  have hθ_snd : DifferentiableAt ℝ (fun y ↦ θ (p.1, y)) p.2 :=
    hθ.contDiffOn.differentiableAt_snd hθ.isOpen h12 hp
  have hθu_snd : DifferentiableAt ℝ (fun y ↦ partialFst θ (p.1, y)) p.2 :=
    (hθ.contDiffOn.partialFst hθ.isOpen).differentiableAt_snd hθ.isOpen le_rfl hp
  have hq_snd : DifferentiableAt ℝ (fun y ↦ θ (p.1, y) / partialFst θ (p.1, y)) p.2 :=
    hθ_snd.div hθu_snd hθu
  have hsmul_snd : DifferentiableAt ℝ
      (fun y ↦ (θ (p.1, y) / partialFst θ (p.1, y)) • partialFst r (p.1, y)) p.2 :=
    hq_snd.smul hru_snd
  have heq : levyTransformFst r θ =
      fun q ↦ r q - (θ q / partialFst θ q) • partialFst r q := rfl
  nth_rw 1 [heq]
  rw [partialSnd_sub hr_snd hsmul_snd, partialSnd_smul hq_snd hru_snd,
    partialSnd_div hθ_snd hθu_snd hθu, hr.partialSnd_partialFst_eq hp,
    hθ.partialSnd_partialFst_eq hp, levyTransformFst_sub_levyTransformSnd,
    levyCoeffFstA_eq hθ hp hθ₀ hθu]
  simp only [smul_sub, smul_smul, smul_eq_mul]
  have h1 : (partialSnd θ p / θ p - b p * (partialSnd θ p / partialFst θ p)) *
      (θ p / partialSnd θ p) = 1 - (θ p / partialFst θ p) * b p := by
    field_simp
  have h2 : (partialSnd θ p / θ p - b p * (partialSnd θ p / partialFst θ p)) *
      (θ p / partialFst θ p) =
      (partialSnd θ p * partialFst θ p - θ p * (a p * partialFst θ p + b p * partialSnd θ p)) /
        partialFst θ p ^ 2 + (θ p / partialFst θ p) * a p := by
    field_simp
    ring
  rw [h1, h2]
  module

private lemma partialFst_levyTransformSnd_at {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hr : IsConjugateNet2DOn r U a b) (hθ : IsConjugateNet2DOn θ U a b)
    {p : ℝ × ℝ} (hp : p ∈ U)
    (hθ₀ : θ p ≠ 0) (hθu : partialFst θ p ≠ 0) (hθv : partialSnd θ p ≠ 0) :
    partialFst (levyTransformSnd r θ) p =
      levyCoeffSndB b θ p • (levyTransformSnd r θ p - levyTransformFst r θ p) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hr_fst : DifferentiableAt ℝ (fun x ↦ r (x, p.2)) p.1 :=
    hr.contDiffOn.differentiableAt_fst hr.isOpen h12 hp
  have hrv_fst : DifferentiableAt ℝ (fun x ↦ partialSnd r (x, p.2)) p.1 :=
    (hr.contDiffOn.partialSnd hr.isOpen).differentiableAt_fst hr.isOpen le_rfl hp
  have hθ_fst : DifferentiableAt ℝ (fun x ↦ θ (x, p.2)) p.1 :=
    hθ.contDiffOn.differentiableAt_fst hθ.isOpen h12 hp
  have hθv_fst : DifferentiableAt ℝ (fun x ↦ partialSnd θ (x, p.2)) p.1 :=
    (hθ.contDiffOn.partialSnd hθ.isOpen).differentiableAt_fst hθ.isOpen le_rfl hp
  have hq_fst : DifferentiableAt ℝ (fun x ↦ θ (x, p.2) / partialSnd θ (x, p.2)) p.1 :=
    hθ_fst.div hθv_fst hθv
  have hsmul_fst : DifferentiableAt ℝ
      (fun x ↦ (θ (x, p.2) / partialSnd θ (x, p.2)) • partialSnd r (x, p.2)) p.1 :=
    hq_fst.smul hrv_fst
  have heq : levyTransformSnd r θ =
      fun q ↦ r q - (θ q / partialSnd θ q) • partialSnd r q := rfl
  nth_rw 1 [heq]
  rw [partialFst_sub hr_fst hsmul_fst, partialFst_smul hq_fst hrv_fst,
    partialFst_div hθ_fst hθv_fst hθv, hr.laplace_eq p hp, hθ.laplace_eq p hp,
    levyCoeffSndB_eq hθ hp hθ₀ hθv]
  rw [show levyTransformSnd r θ p - levyTransformFst r θ p =
      (θ p / partialFst θ p) • partialFst r p - (θ p / partialSnd θ p) • partialSnd r p by
    rw [← neg_sub (levyTransformFst r θ p), levyTransformFst_sub_levyTransformSnd]; module]
  simp only [smul_sub, smul_smul, smul_eq_mul]
  have h1 : (partialFst θ p / θ p - a p * (partialFst θ p / partialSnd θ p)) *
      (θ p / partialFst θ p) = 1 - (θ p / partialSnd θ p) * a p := by
    field_simp
  have h2 : (partialFst θ p / θ p - a p * (partialFst θ p / partialSnd θ p)) *
      (θ p / partialSnd θ p) =
      (partialFst θ p * partialSnd θ p - θ p * (a p * partialFst θ p + b p * partialSnd θ p)) /
        partialSnd θ p ^ 2 + (θ p / partialSnd θ p) * b p := by
    field_simp
    ring
  rw [h1, h2]
  module

/-- Tangency of the first-order coordinate derivatives of the Lévy transforms `r^{(u)}` and
`r^{(v)}` along the line joining `r^{(u)}` and `r^{(v)}`. -/
theorem levyTransform_firstDeriv {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hr : IsConjugateNet2DOn r U a b) (hθ : IsConjugateNet2DOn θ U a b)
    (hθ₀ : ∀ q ∈ U, θ q ≠ 0) (hθu : ∀ q ∈ U, partialFst θ q ≠ 0)
    (hθv : ∀ q ∈ U, partialSnd θ q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialSnd (levyTransformFst r θ) p =
      levyCoeffFstA a θ p • (levyTransformFst r θ p - levyTransformSnd r θ p) ∧
    partialFst (levyTransformSnd r θ) p =
      levyCoeffSndB b θ p • (levyTransformSnd r θ p - levyTransformFst r θ p) :=
  ⟨partialSnd_levyTransformFst_at hr hθ hp (hθ₀ p hp) (hθu p hp) (hθv p hp),
    partialFst_levyTransformSnd_at hr hθ hp (hθ₀ p hp) (hθu p hp) (hθv p hp)⟩

private lemma contDiffOn_levyTransformFst {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hr3 : ContDiffOn ℝ 3 r U)
    (hθ3 : ContDiffOn ℝ 3 θ U) (hθu : ∀ q ∈ U, partialFst θ q ≠ 0) :
    ContDiffOn ℝ 2 (levyTransformFst r θ) U := by
  have hr2 : ContDiffOn ℝ 2 r U := hr3.of_le (by norm_num)
  have hθ2 : ContDiffOn ℝ 2 θ U := hθ3.of_le (by norm_num)
  have hru2 : ContDiffOn ℝ 2 (partialFst r) U := hr3.partialFst hU
  have hθu2 : ContDiffOn ℝ 2 (partialFst θ) U := hθ3.partialFst hU
  exact hr2.sub ((hθ2.div hθu2 hθu).smul hru2)

private lemma contDiffOn_levyTransformSnd {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hr3 : ContDiffOn ℝ 3 r U)
    (hθ3 : ContDiffOn ℝ 3 θ U) (hθv : ∀ q ∈ U, partialSnd θ q ≠ 0) :
    ContDiffOn ℝ 2 (levyTransformSnd r θ) U := by
  have hr2 : ContDiffOn ℝ 2 r U := hr3.of_le (by norm_num)
  have hθ2 : ContDiffOn ℝ 2 θ U := hθ3.of_le (by norm_num)
  have hrv2 : ContDiffOn ℝ 2 (partialSnd r) U := hr3.partialSnd hU
  have hθv2 : ContDiffOn ℝ 2 (partialSnd θ) U := hθ3.partialSnd hU
  exact hr2.sub ((hθ2.div hθv2 hθv).smul hrv2)

/-- **Lévy transformation of two-dimensional conjugate nets**: for a `C³` conjugate net `r`
and a nonvanishing `C³` scalar solution `θ` on an open set `U`, both Lévy transforms `r^{(u)}`
and `r^{(v)}` are `C²` conjugate nets on `U` with coefficients `(a^{(u)}, b^{(u)})` and
`(a^{(v)}, b^{(v)})`. -/
theorem levyTransform_isConjugateNet2D {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hr : IsConjugateNet2DOn r U a b) (hr3 : ContDiffOn ℝ 3 r U)
    (hθ : IsConjugateNet2DOn θ U a b) (hθ3 : ContDiffOn ℝ 3 θ U)
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 1 b U)
    (hθ₀ : ∀ q ∈ U, θ q ≠ 0) (hθu : ∀ q ∈ U, partialFst θ q ≠ 0)
    (hθv : ∀ q ∈ U, partialSnd θ q ≠ 0)
    (hau : ∀ q ∈ U, levyCoeffFstA a θ q ≠ 0)
    (hbv : ∀ q ∈ U, levyCoeffSndB b θ q ≠ 0) :
    IsConjugateNet2DOn (levyTransformFst r θ) U (levyCoeffFstA a θ) (levyCoeffFstB a b θ) ∧
    IsConjugateNet2DOn (levyTransformSnd r θ) U (levyCoeffSndA a b θ) (levyCoeffSndB b θ) := by
  have hU := hr.isOpen
  have hru_cd : ContDiffOn ℝ 2 (levyTransformFst r θ) U :=
    contDiffOn_levyTransformFst hU hr3 hθ3 hθu
  have hrv_cd : ContDiffOn ℝ 2 (levyTransformSnd r θ) U :=
    contDiffOn_levyTransformSnd hU hr3 hθ3 hθv
  have hau_cd : ContDiffOn ℝ 1 (levyCoeffFstA a θ) U :=
    contDiffOn_levyCoeffFstA hθ hθ3 hb hθ₀ hθu
  have hbv_cd : ContDiffOn ℝ 1 (levyCoeffSndB b θ) U :=
    contDiffOn_levyCoeffSndB hθ hθ3 ha hθ₀ hθv
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  refine ⟨⟨hU, hru_cd, fun p hp ↦ ?_⟩, ⟨hU, hrv_cd, fun p hp ↦ ?_⟩⟩
  · have h_eq : EqOn (partialSnd (levyTransformFst r θ))
        (fun q ↦ levyCoeffFstA a θ q • (levyTransformFst r θ q - levyTransformSnd r θ q)) U :=
      fun q hq ↦ partialSnd_levyTransformFst_at hr hθ hq (hθ₀ q hq) (hθu q hq) (hθv q hq)
    rw [partialFst_congrOn hU hp h_eq]
    have hau_fst : DifferentiableAt ℝ (fun x ↦ levyCoeffFstA a θ (x, p.2)) p.1 :=
      hau_cd.differentiableAt_fst hU le_rfl hp
    have hru_fst : DifferentiableAt ℝ (fun x ↦ levyTransformFst r θ (x, p.2)) p.1 :=
      hru_cd.differentiableAt_fst hU h12 hp
    have hrv_fst : DifferentiableAt ℝ (fun x ↦ levyTransformSnd r θ (x, p.2)) p.1 :=
      hrv_cd.differentiableAt_fst hU h12 hp
    rw [partialFst_smul hau_fst (hru_fst.sub hrv_fst),
      partialFst_sub hru_fst hrv_fst,
      partialFst_levyTransformSnd_at hr hθ hp (hθ₀ p hp) (hθu p hp) (hθv p hp),
      partialSnd_levyTransformFst_at hr hθ hp (hθ₀ p hp) (hθu p hp) (hθv p hp),
      levyCoeffFstB_apply]
    set d := levyTransformFst r θ p - levyTransformSnd r θ p
    rw [show levyTransformSnd r θ p - levyTransformFst r θ p = -d by module, smul_smul]
    have hcoeff : (levyCoeffSndB b θ p +
        partialFst (levyCoeffFstA a θ) p / levyCoeffFstA a θ p) * levyCoeffFstA a θ p =
        partialFst (levyCoeffFstA a θ) p + levyCoeffFstA a θ p * levyCoeffSndB b θ p := by
      have hau_p := hau p hp
      field_simp
      ring
    rw [hcoeff]
    module
  · rw [partialFst_partialSnd_eq_partialSnd_partialFst hU hrv_cd hp]
    have h_eq : EqOn (partialFst (levyTransformSnd r θ))
        (fun q ↦ levyCoeffSndB b θ q • (levyTransformSnd r θ q - levyTransformFst r θ q)) U :=
      fun q hq ↦ partialFst_levyTransformSnd_at hr hθ hq (hθ₀ q hq) (hθu q hq) (hθv q hq)
    rw [partialSnd_congrOn hU hp h_eq]
    have hbv_snd : DifferentiableAt ℝ (fun y ↦ levyCoeffSndB b θ (p.1, y)) p.2 :=
      hbv_cd.differentiableAt_snd hU le_rfl hp
    have hrv_snd : DifferentiableAt ℝ (fun y ↦ levyTransformSnd r θ (p.1, y)) p.2 :=
      hrv_cd.differentiableAt_snd hU h12 hp
    have hru_snd : DifferentiableAt ℝ (fun y ↦ levyTransformFst r θ (p.1, y)) p.2 :=
      hru_cd.differentiableAt_snd hU h12 hp
    rw [partialSnd_smul hbv_snd (hrv_snd.sub hru_snd),
      partialSnd_sub hrv_snd hru_snd,
      partialSnd_levyTransformFst_at hr hθ hp (hθ₀ p hp) (hθu p hp) (hθv p hp),
      partialFst_levyTransformSnd_at hr hθ hp (hθ₀ p hp) (hθu p hp) (hθv p hp),
      levyCoeffSndA_apply]
    set d := levyTransformSnd r θ p - levyTransformFst r θ p
    rw [show levyTransformFst r θ p - levyTransformSnd r θ p = -d by module, smul_smul]
    have hcoeff : (levyCoeffFstA a θ p +
        partialSnd (levyCoeffSndB b θ) p / levyCoeffSndB b θ p) * levyCoeffSndB b θ p =
        partialSnd (levyCoeffSndB b θ) p + levyCoeffSndB b θ p * levyCoeffFstA a θ p := by
      have hbv_p := hbv p hp
      field_simp
      ring
    rw [hcoeff]
    module

/-- `Real.log` form of `levyTransform_isConjugateNet2D` when `θ`, its first partials, and the
transformed Laplace coefficients `a^{(u)}, b^{(v)}` are strictly positive on `U`. -/
theorem levyTransform_isConjugateNet2D_log {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hr : IsConjugateNet2DOn r U a b) (hr3 : ContDiffOn ℝ 3 r U)
    (hθ : IsConjugateNet2DOn θ U a b) (hθ3 : ContDiffOn ℝ 3 θ U)
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 1 b U)
    (hθ₀ : ∀ q ∈ U, 0 < θ q) (hθu : ∀ q ∈ U, 0 < partialFst θ q)
    (hθv : ∀ q ∈ U, 0 < partialSnd θ q)
    (hau : ∀ q ∈ U, 0 < levyCoeffFstA a θ q)
    (hbv : ∀ q ∈ U, 0 < levyCoeffSndB b θ q) :
    let aU : ℝ × ℝ → ℝ := fun q ↦ a q + partialSnd (fun z ↦ Real.log (θ z / partialFst θ z)) q
    let bV : ℝ × ℝ → ℝ := fun q ↦ b q + partialFst (fun z ↦ Real.log (θ z / partialSnd θ z)) q
    let bU : ℝ × ℝ → ℝ := fun q ↦ bV q + partialFst (fun z ↦ Real.log (aU z)) q
    let aV : ℝ × ℝ → ℝ := fun q ↦ aU q + partialSnd (fun z ↦ Real.log (bV z)) q
    IsConjugateNet2DOn (levyTransformFst r θ) U aU bU ∧
    IsConjugateNet2DOn (levyTransformSnd r θ) U aV bV := by
  dsimp only
  have hθ2 : ContDiffOn ℝ 2 θ U := hθ3.of_le (by norm_num)
  have hmain := levyTransform_isConjugateNet2D hr hr3 hθ hθ3 ha hb
    (fun q hq ↦ (hθ₀ q hq).ne') (fun q hq ↦ (hθu q hq).ne') (fun q hq ↦ (hθv q hq).ne')
    (fun q hq ↦ (hau q hq).ne') (fun q hq ↦ (hbv q hq).ne')
  have haU_eq : EqOn (levyCoeffFstA a θ)
      (fun q ↦ a q + partialSnd (fun z ↦ Real.log (θ z / partialFst θ z)) q) U :=
    fun q hq ↦ levyCoeffFstA_eq_log hr.isOpen hθ2 a hq (hθ₀ q hq).ne' (hθu q hq).ne'
  have hbV_eq : EqOn (levyCoeffSndB b θ)
      (fun q ↦ b q + partialFst (fun z ↦ Real.log (θ z / partialSnd θ z)) q) U :=
    fun q hq ↦ levyCoeffSndB_eq_log hr.isOpen hθ2 b hq (hθ₀ q hq).ne' (hθv q hq).ne'
  refine ⟨⟨hmain.1.isOpen, hmain.1.contDiffOn, fun p hp ↦ ?_⟩,
    ⟨hmain.2.isOpen, hmain.2.contDiffOn, fun p hp ↦ ?_⟩⟩
  · rw [hmain.1.laplace_eq p hp, haU_eq hp]
    congr 2
    rw [levyCoeffFstB_eq_log hθ hθ3 hb (fun q hq ↦ (hθ₀ q hq).ne')
      (fun q hq ↦ (hθu q hq).ne') hp (hau p hp).ne', hbV_eq hp]
    congr 1
    exact partialFst_congrOn hr.isOpen hp fun q hq ↦ congrArg Real.log (haU_eq hq)
  · rw [hmain.2.laplace_eq p hp, hbV_eq hp]
    congr 2
    rw [levyCoeffSndA_eq_log hθ hθ3 ha (fun q hq ↦ (hθ₀ q hq).ne')
      (fun q hq ↦ (hθv q hq).ne') hp (hbv p hp).ne', haU_eq hp]
    congr 1
    exact partialSnd_congrOn hr.isOpen hp fun q hq ↦ congrArg Real.log (hbV_eq hq)

/-- First (`uv`) Laplace transform `r^{(u)}_{(v)} = r - (1 / b) • ∂_u r` of a planar conjugate
net. -/
noncomputable def laplaceTransform2DFst (r : ℝ × ℝ → E) (b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E :=
  r p - (1 / b p) • partialFst r p

/-- Definitional unfolding of `laplaceTransform2DFst`. -/
theorem laplaceTransform2DFst_def (r : ℝ × ℝ → E) (b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplaceTransform2DFst r b p = r p - (1 / b p) • partialFst r p := by rfl

/-- Pointwise evaluation of `laplaceTransform2DFst`. -/
@[simp, grind =]
theorem laplaceTransform2DFst_apply (r : ℝ × ℝ → E) (b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplaceTransform2DFst r b p = r p - (1 / b p) • partialFst r p := by rfl

/-- Second (`vu`) Laplace transform `r^{(v)}_{(u)} = r - (1 / a) • ∂_v r` of a planar conjugate
net. -/
noncomputable def laplaceTransform2DSnd (r : ℝ × ℝ → E) (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E :=
  r p - (1 / a p) • partialSnd r p

/-- Definitional unfolding of `laplaceTransform2DSnd`. -/
theorem laplaceTransform2DSnd_def (r : ℝ × ℝ → E) (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplaceTransform2DSnd r a p = r p - (1 / a p) • partialSnd r p := by rfl

/-- Pointwise evaluation of `laplaceTransform2DSnd`. -/
@[simp, grind =]
theorem laplaceTransform2DSnd_apply (r : ℝ × ℝ → E) (a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplaceTransform2DSnd r a p = r p - (1 / a p) • partialSnd r p := by rfl

/-- The first Lévy transform `r^{(u)}` is the `uv`-Laplace transform of the second Lévy
transform `r^{(v)}`, and symmetrically `r^{(v)}` is the `vu`-Laplace transform of `r^{(u)}`. -/
theorem levyTransformFst_eq_laplaceTransform {r : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (hr : IsConjugateNet2DOn r U a b) (hθ : IsConjugateNet2DOn θ U a b)
    (hθ₀ : ∀ q ∈ U, θ q ≠ 0) (hθu : ∀ q ∈ U, partialFst θ q ≠ 0)
    (hθv : ∀ q ∈ U, partialSnd θ q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U)
    (hau : levyCoeffFstA a θ p ≠ 0) (hbv : levyCoeffSndB b θ p ≠ 0) :
    laplaceTransform2DFst (levyTransformSnd r θ) (levyCoeffSndB b θ) p =
      levyTransformFst r θ p ∧
    laplaceTransform2DSnd (levyTransformFst r θ) (levyCoeffFstA a θ) p =
      levyTransformSnd r θ p := by
  have h1 := levyTransform_firstDeriv hr hθ hθ₀ hθu hθv hp
  refine ⟨?_, ?_⟩
  · rw [laplaceTransform2DFst_apply, h1.2, smul_smul, one_div_mul_cancel hbv, one_smul,
      sub_sub_cancel]
  · rw [laplaceTransform2DSnd_apply, h1.1, smul_smul, one_div_mul_cancel hau, one_smul,
      sub_sub_cancel]

end ConjugateNet2D

/-! ### 2. Multidimensional Conjugate Nets and the Darboux Equations -/

section ConjugateNetND

/-- An `N`-dimensional conjugate net: a `C³` map `r : (Fin N → ℝ) → E` on an open set
`U ⊆ ℝ^N` satisfying `∂_j (∂_i r) = a_{ij} • ∂_i r + a_{ji} • ∂_j r` on `U` for all `i ≠ j`. -/
structure IsConjugateNetOn {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : (Fin N → ℝ) → E) (U : Set (Fin N → ℝ))
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ 3 r U
  laplace_eq : ∀ {i j : Fin N}, i ≠ j → ∀ x ∈ U,
    coordPartial (coordPartial r i) j x =
      a i j x • coordPartial r i x + a j i x • coordPartial r j x

/-- Definitional unfolding of `IsConjugateNetOn`. -/
theorem isConjugateNetOn_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : (Fin N → ℝ) → E) (U : Set (Fin N → ℝ))
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) :
    IsConjugateNetOn r U a ↔
      IsOpen U ∧ ContDiffOn ℝ 3 r U ∧
        ∀ {i j : Fin N}, i ≠ j → ∀ x ∈ U,
          coordPartial (coordPartial r i) j x =
            a i j x • coordPartial r i x + a j i x • coordPartial r j x :=
  ⟨fun h ↦ ⟨h.isOpen, h.contDiffOn, h.laplace_eq⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma exists_dual_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {v : Fin m → E} (hv : LinearIndependent ℝ v) :
    ∃ φ : Fin m → StrongDual ℝ E, ∀ r s : Fin m, φ r (v s) = if r = s then 1 else 0 := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b : Module.Basis (Fin m) ℝ W := Module.Basis.span hv
  have hex : ∀ r : Fin m, ∃ φ : StrongDual ℝ E, ∀ y : W, φ y = b.coord r y :=
    fun r ↦ ⟨(exists_extension_norm_eq W (b.coord r).toContinuousLinearMap).choose,
      (exists_extension_norm_eq W (b.coord r).toContinuousLinearMap).choose_spec.1⟩
  refine ⟨fun r ↦ (hex r).choose, fun r s ↦ ?_⟩
  have hvs : (b s : E) = v s := congrArg Subtype.val (Module.Basis.span_apply hv s)
  rw [← hvs, (hex r).choose_spec (b s)]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases hrs : r = s
  · subst hrs
    simp
  · simp [hrs]

private lemma contDiffOn_laplaceCoeff_nhds_of_linearIndependent {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {n : ℕ∞} {r : (Fin N → ℝ) → E} (hr : ContDiffOn ℝ (n + 2) r U)
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hlap : ∀ {p q : Fin N}, p ≠ q → ∀ y ∈ U,
      coordPartial (coordPartial r p) q y =
        a p q y • coordPartial r p y + a q p y • coordPartial r q y)
    {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ} (hx : x ∈ U)
    (hli : LinearIndependent ℝ ![coordPartial r i x, coordPartial r j x]) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ n (a i j) V := by
  obtain ⟨φ, hφ⟩ := exists_dual_of_linearIndependent hli
  let f₁₁ : (Fin N → ℝ) → ℝ := fun y ↦ φ 0 (coordPartial r i y)
  let f₁₂ : (Fin N → ℝ) → ℝ := fun y ↦ φ 0 (coordPartial r j y)
  let f₂₁ : (Fin N → ℝ) → ℝ := fun y ↦ φ 1 (coordPartial r i y)
  let f₂₂ : (Fin N → ℝ) → ℝ := fun y ↦ φ 1 (coordPartial r j y)
  let g₁ : (Fin N → ℝ) → ℝ := fun y ↦ φ 0 (coordPartial (coordPartial r i) j y)
  let g₂ : (Fin N → ℝ) → ℝ := fun y ↦ φ 1 (coordPartial (coordPartial r i) j y)
  let D : (Fin N → ℝ) → ℝ := fun y ↦ f₁₁ y * f₂₂ y - f₁₂ y * f₂₁ y
  have hrn1 : ContDiffOn ℝ (((n + 1 : ℕ∞) : WithTop ℕ∞) + 1) r U := by
    have hcast : (((n + 1 : ℕ∞) : WithTop ℕ∞) + 1) = (n : WithTop ℕ∞) + 2 := by
      rw [WithTop.coe_add, WithTop.coe_one, add_assoc]
      rfl
    exact hcast ▸ hr
  have hri : ContDiffOn ℝ (n + 1) (coordPartial r i) U := hrn1.coordPartial hU i
  have hrj : ContDiffOn ℝ (n + 1) (coordPartial r j) U := hrn1.coordPartial hU j
  have hrij : ContDiffOn ℝ n (coordPartial (coordPartial r i) j) U := hri.coordPartial hU j
  have hle : (n : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 1 := le_self_add
  have hf₁₁ : ContDiffOn ℝ n f₁₁ U := (φ 0).contDiff.comp_contDiffOn (hri.of_le hle)
  have hf₁₂ : ContDiffOn ℝ n f₁₂ U := (φ 0).contDiff.comp_contDiffOn (hrj.of_le hle)
  have hf₂₁ : ContDiffOn ℝ n f₂₁ U := (φ 1).contDiff.comp_contDiffOn (hri.of_le hle)
  have hf₂₂ : ContDiffOn ℝ n f₂₂ U := (φ 1).contDiff.comp_contDiffOn (hrj.of_le hle)
  have hg₁ : ContDiffOn ℝ n g₁ U := (φ 0).contDiff.comp_contDiffOn hrij
  have hg₂ : ContDiffOn ℝ n g₂ U := (φ 1).contDiff.comp_contDiffOn hrij
  have hD : ContDiffOn ℝ n D U := (hf₁₁.mul hf₂₂).sub (hf₁₂.mul hf₂₁)
  let V : Set (Fin N → ℝ) := U ∩ D ⁻¹' {0}ᶜ
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact Filter.inter_mem (hU.mem_nhds hy.1)
      ((hD.continuousOn.continuousAt (hU.mem_nhds hy.1)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hy.2))
  have hxV : x ∈ V := by
    refine ⟨hx, ?_⟩
    have h00 := hφ 0 0
    have h01 := hφ 0 1
    have h10 := hφ 1 0
    have h11 := hφ 1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00 h01 h10 h11
    simp [D, f₁₁, f₁₂, f₂₁, f₂₂, h00, h01, h10, h11]
  refine ⟨V, hV_open, hxV, inter_subset_left, ?_⟩
  have hnumV : ContDiffOn ℝ n (fun y ↦ g₁ y * f₂₂ y - g₂ y * f₁₂ y) V :=
    ((hg₁.mul hf₂₂).sub (hg₂.mul hf₁₂)).mono inter_subset_left
  have hDV : ContDiffOn ℝ n D V := hD.mono inter_subset_left
  refine (hnumV.div hDV fun _ hy ↦ hy.2).congr fun y hy ↦ ?_
  have h1 := congrArg (φ 0) (hlap hij y hy.1)
  have h2 := congrArg (φ 1) (hlap hij y hy.1)
  simp only [map_add, map_smul, smul_eq_mul] at h1 h2
  have hyD : D y ≠ 0 := hy.2
  calc
    a i j y = (a i j y * D y) / D y := (mul_div_cancel_right₀ _ hyD).symm
    _ = (g₁ y * f₂₂ y - g₂ y * f₁₂ y) / D y := by
      dsimp only [g₁, g₂, D, f₁₁, f₁₂, f₂₁, f₂₂]
      rw [h1, h2]
      ring

/-- Local `C^n` regularity of Laplace coefficients `a_{ij}` when `r` is `C^{n+2}` on an open set
`U` and the coordinate tangents `∂_i r, ∂_j r` are pairwise linearly independent on `U`. -/
theorem contDiffOn_laplaceCoeff_of_linearIndependent {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {n : ℕ∞} {r : (Fin N → ℝ) → E} (hr : ContDiffOn ℝ (n + 2) r U)
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hlap : ∀ {p q : Fin N}, p ≠ q → ∀ y ∈ U,
      coordPartial (coordPartial r p) q y =
        a p q y • coordPartial r p y + a q p y • coordPartial r q y)
    {i j : Fin N} (hij : i ≠ j)
    (hli : ∀ x ∈ U, LinearIndependent ℝ ![coordPartial r i x, coordPartial r j x]) :
    ContDiffOn ℝ n (a i j) U := by
  refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
  obtain ⟨V, hV, hxV, _, haV⟩ :=
    contDiffOn_laplaceCoeff_nhds_of_linearIndependent hU hr hlap hij hx (hli x hx)
  exact ⟨V, hV, hxV, haV.mono inter_subset_right⟩

private lemma darboux_aux_of_linearIndependent {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hr : IsConjugateNetOn r U a)
    {p q s : Fin N} (hpq : p ≠ q) (hqs : q ≠ s) (hps : p ≠ s)
    {x : Fin N → ℝ} (hx : x ∈ U)
    (hli : LinearIndependent ℝ ![coordPartial r p x, coordPartial r q x, coordPartial r s x]) :
    coordPartial (a q p) s x =
      a q p x * a p s x + a q s x * a s p x - a q p x * a q s x := by
  have hU := hr.isOpen
  have hr3 : ContDiffOn ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 2) r U := hr.contDiffOn
  have hli_pq : LinearIndependent ℝ ![coordPartial r p x, coordPartial r q x] := by
    have hcomp := hli.comp ![0, 1] (by decide)
    convert hcomp using 1
    ext m
    fin_cases m <;> rfl
  have hli_qp : LinearIndependent ℝ ![coordPartial r q x, coordPartial r p x] := by
    have hcomp := hli.comp ![1, 0] (by decide)
    convert hcomp using 1
    ext m
    fin_cases m <;> rfl
  have hli_ps : LinearIndependent ℝ ![coordPartial r p x, coordPartial r s x] := by
    have hcomp := hli.comp ![0, 2] (by decide)
    convert hcomp using 1
    ext m
    fin_cases m <;> rfl
  have hli_sp : LinearIndependent ℝ ![coordPartial r s x, coordPartial r p x] := by
    have hcomp := hli.comp ![2, 0] (by decide)
    convert hcomp using 1
    ext m
    fin_cases m <;> rfl
  obtain ⟨Vpq, hVpq, hxVpq, _, ha_pq⟩ :=
    contDiffOn_laplaceCoeff_nhds_of_linearIndependent hU hr3 hr.laplace_eq hpq hx hli_pq
  obtain ⟨Vqp, hVqp, hxVqp, _, ha_qp⟩ :=
    contDiffOn_laplaceCoeff_nhds_of_linearIndependent hU hr3 hr.laplace_eq hpq.symm hx hli_qp
  obtain ⟨Vps, hVps, hxVps, _, ha_ps⟩ :=
    contDiffOn_laplaceCoeff_nhds_of_linearIndependent hU hr3 hr.laplace_eq hps hx hli_ps
  obtain ⟨Vsp, hVsp, hxVsp, _, ha_sp⟩ :=
    contDiffOn_laplaceCoeff_nhds_of_linearIndependent hU hr3 hr.laplace_eq hps.symm hx hli_sp
  have hrp_cd : ContDiffOn ℝ 2 (coordPartial r p) U := hr.contDiffOn.coordPartial hU p
  have hrq_cd : ContDiffOn ℝ 2 (coordPartial r q) U := hr.contDiffOn.coordPartial hU q
  have hrs_cd : ContDiffOn ℝ 2 (coordPartial r s) U := hr.contDiffOn.coordPartial hU s
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hcomm : coordPartial (coordPartial (coordPartial r p) q) s x =
      coordPartial (coordPartial (coordPartial r p) s) q x :=
    coordPartial_comm hU hrp_cd hx q s
  have hL : coordPartial (coordPartial (coordPartial r p) q) s x =
      coordPartial (fun y ↦ a p q y • coordPartial r p y + a q p y • coordPartial r q y) s x :=
    coordPartial_congrOn hU hx (hr.laplace_eq hpq)
  have hR : coordPartial (coordPartial (coordPartial r p) s) q x =
      coordPartial (fun y ↦ a p s y • coordPartial r p y + a s p y • coordPartial r s y) q x :=
    coordPartial_congrOn hU hx (hr.laplace_eq hps)
  rw [hL, hR] at hcomm
  have dapq_s := ha_pq.differentiableAt_update hVpq le_rfl hxVpq s
  have daqp_s := ha_qp.differentiableAt_update hVqp le_rfl hxVqp s
  have daps_q := ha_ps.differentiableAt_update hVps le_rfl hxVps q
  have dasp_q := ha_sp.differentiableAt_update hVsp le_rfl hxVsp q
  have drp_s := hrp_cd.differentiableAt_update hU h12 hx s
  have drq_s := hrq_cd.differentiableAt_update hU h12 hx s
  have drp_q := hrp_cd.differentiableAt_update hU h12 hx q
  have drs_q := hrs_cd.differentiableAt_update hU h12 hx q
  rw [coordPartial_add (dapq_s.smul drp_s) (daqp_s.smul drq_s),
    coordPartial_smul dapq_s drp_s, coordPartial_smul daqp_s drq_s,
    coordPartial_add (daps_q.smul drp_q) (dasp_q.smul drs_q),
    coordPartial_smul daps_q drp_q, coordPartial_smul dasp_q drs_q,
    hr.laplace_eq hps x hx, hr.laplace_eq hqs x hx,
    hr.laplace_eq hpq x hx, hr.laplace_eq hqs.symm x hx] at hcomm
  obtain ⟨φ, hφ⟩ := exists_dual_of_linearIndependent hli
  have hφ1 := congrArg (φ 1) hcomm
  have h10 : φ 1 (coordPartial r p x) = 0 := by simpa using hφ 1 0
  have h11 : φ 1 (coordPartial r q x) = 1 := by simpa using hφ 1 1
  have h12' : φ 1 (coordPartial r s x) = 0 := by simpa using hφ 1 2
  simp only [map_add, map_smul, smul_eq_mul, h10, h11, h12', mul_zero, mul_one, zero_add,
    add_zero] at hφ1
  linarith

/-- **Nonlinear Darboux compatibility equations** for the Laplace coefficients of an
`N`-dimensional conjugate net: when `{∂_i r(x), ∂_j r(x), ∂_k r(x)}` are linearly independent
for distinct `i, j, k`, we have
`∂_k a_{ij} = a_{ij} a_{jk} + a_{ik} a_{kj} - a_{ij} a_{ik}` and `∂_k a_{ij} = ∂_j a_{ik}`. -/
theorem darbouxEqLaplace_of_isConjugateNet {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hr : IsConjugateNetOn r U a)
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {x : Fin N → ℝ} (hx : x ∈ U)
    (hli : LinearIndependent ℝ ![coordPartial r i x, coordPartial r j x, coordPartial r k x]) :
    coordPartial (a i j) k x =
      a i j x * a j k x + a i k x * a k j x - a i j x * a i k x ∧
    coordPartial (a i j) k x = coordPartial (a i k) j x := by
  have hli_jik :
      LinearIndependent ℝ ![coordPartial r j x, coordPartial r i x, coordPartial r k x] := by
    have hcomp := hli.comp ![1, 0, 2] (by decide)
    convert hcomp using 1
    ext m
    fin_cases m <;> rfl
  have hli_kij :
      LinearIndependent ℝ ![coordPartial r k x, coordPartial r i x, coordPartial r j x] := by
    have hcomp := hli.comp ![2, 0, 1] (by decide)
    convert hcomp using 1
    ext m
    fin_cases m <;> rfl
  have h1 := darboux_aux_of_linearIndependent hr hij.symm hik hjk hx hli_jik
  have h2 := darboux_aux_of_linearIndependent hr hik.symm hij hjk.symm hx hli_kij
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  ring

end ConjugateNetND

/-! ### 3. Lamé Coefficients, Lamé–Darboux Equations, and Rotation Coefficients -/

section LameAndRotation

private lemma fin_succAbove_cases {M : ℕ} (i r : Fin (M + 1)) :
    r = i ∨ ∃ p : Fin M, i.succAbove p = r :=
  (eq_or_ne r i).imp_right Fin.exists_succAbove_eq

private def lameSegmentPoint {N : ℕ} (i : Fin N) (x₀ x : Fin N → ℝ) (m : Fin N) (t : ℝ) :
    Fin N → ℝ :=
  fun r ↦ if r = i then x i else if r < m then x r else if r = m then t else x₀ r

private lemma lameSegmentPoint_mem {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ r : Fin N, IsOpen (I r) ∧ Convex ℝ (I r)) (i m : Fin N)
    {x₀ x : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I) (hx : x ∈ Set.univ.pi I)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    lameSegmentPoint i x₀ x m (x₀ m + s * (x m - x₀ m)) ∈ Set.univ.pi I := by
  intro r _
  dsimp only [lameSegmentPoint]
  split_ifs with h1 h2 h3
  · rw [h1]
    exact hx i (Set.mem_univ i)
  · exact hx r (Set.mem_univ r)
  · rw [h3]
    simpa [smul_eq_mul] using
      (hI m).2.add_smul_sub_mem (hx₀ m (Set.mem_univ m)) (hx m (Set.mem_univ m)) hs
  · exact hx₀ r (Set.mem_univ r)

private lemma contDiff_lameParam {N : ℕ} (i m : Fin N) (x₀ : Fin N → ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin N → ℝ) × ℝ ↦
      lameSegmentPoint i x₀ p.1 m (x₀ m + p.2 * (p.1 m - x₀ m))) := by
  rw [contDiff_pi]
  intro r
  dsimp only [lameSegmentPoint]
  split_ifs <;> fun_prop

private noncomputable def lameDiagTerm {N : ℕ}
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) (i m : Fin N) (x₀ x : Fin N → ℝ) : ℝ :=
  (x m - x₀ m) * ∫ s in (0 : ℝ)..1,
    coordPartial (a i m) i (lameSegmentPoint i x₀ x m (x₀ m + s * (x m - x₀ m)))

private lemma contDiffOn_lameDiagTerm {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ r : Fin N, IsOpen (I r) ∧ Convex ℝ (I r))
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (ha : ∀ p q, p ≠ q → ContDiffOn ℝ 2 (a p q) (Set.univ.pi I))
    {i m : Fin N} (him : i ≠ m) {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I) :
    ContDiffOn ℝ 1 (lameDiagTerm a i m x₀) (Set.univ.pi I) := by
  have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun r _ ↦ (hI r).1
  let ψ : (Fin N → ℝ) × ℝ → (Fin N → ℝ) :=
    fun p ↦ lameSegmentPoint i x₀ p.1 m (x₀ m + p.2 * (p.1 m - x₀ m))
  have hψ : ContDiff ℝ ⊤ ψ := contDiff_lameParam i m x₀
  have hF : ContDiffOn ℝ 1 (fun p ↦ coordPartial (a i m) i (ψ p))
      ((Set.univ.pi I) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    refine ((ha i m him).coordPartial hU i).comp
      (hψ.contDiffOn.of_le (by simp)) fun p hp ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    exact lameSegmentPoint_mem hI i m hx₀ hp.1 hp.2
  have hint_cd : ContDiffOn ℝ 1
      (fun x ↦ ∫ s in (0 : ℝ)..1, coordPartial (a i m) i (ψ (x, s)))
      (Set.univ.pi I) :=
    hF.parametric_intervalIntegral hU
  exact (((contDiff_pi.mp (contDiff_id (n := 1)) m).contDiffOn).sub contDiffOn_const).mul
    hint_cd

private lemma lameDiagTerm_eq_intervalIntegral {N : ℕ}
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) (i m : Fin N) (x₀ x : Fin N → ℝ) :
    lameDiagTerm a i m x₀ x =
      ∫ t in x₀ m..x m, coordPartial (a i m) i (lameSegmentPoint i x₀ x m t) := by
  dsimp only [lameDiagTerm]
  let g : ℝ → ℝ := fun t ↦ coordPartial (a i m) i (lameSegmentPoint i x₀ x m t)
  by_cases hxm : x m - x₀ m = 0
  · have hxm' : x m = x₀ m := sub_eq_zero.mp hxm
    simp [hxm']
  · have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) g hxm (x₀ m)
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
    have hfun : (fun s : ℝ ↦ g ((x m - x₀ m) * s + x₀ m)) =
        fun s : ℝ ↦ g (x₀ m + s * (x m - x₀ m)) := by
      ext s
      rw [add_comm, mul_comm]
    change (x m - x₀ m) * ∫ s in (0 : ℝ)..1, g (x₀ m + s * (x m - x₀ m)) =
      ∫ t in x₀ m..x m, g t
    rw [← hfun, hcomp, mul_inv_cancel_left₀ hxm]

private lemma lameSegmentPoint_insertNth {M : ℕ} (i : Fin (M + 1)) (xi : ℝ)
    (y₀ y : Fin M → ℝ) (m : Fin M) (t : ℝ) :
    lameSegmentPoint i (Fin.insertNth (α := fun _ ↦ ℝ) i xi y₀)
        (Fin.insertNth (α := fun _ ↦ ℝ) i xi y) (i.succAbove m) t =
      Fin.insertNth (α := fun _ ↦ ℝ) i xi (boxSegmentPoint y₀ y m t) := by
  ext r
  rcases fin_succAbove_cases i r with hri | ⟨p, rfl⟩
  · simp [hri, lameSegmentPoint]
  · have hpi : i.succAbove p ≠ i := Fin.succAbove_ne i p
    have hlt : i.succAbove p < i.succAbove m ↔ p < m :=
      (Fin.strictMono_succAbove i).lt_iff_lt
    have heq : i.succAbove p = i.succAbove m ↔ p = m :=
      (Fin.succAbove_right_injective (p := i)).eq_iff
    simp only [lameSegmentPoint, hpi, ↓reduceIte, hlt, heq, Fin.insertNth_apply_succAbove]
    by_cases hpm : p < m
    · simp [hpm]
    · by_cases hpm' : p = m
      · subst hpm'
        simp
      · have hmp : m < p := lt_of_le_of_ne (not_lt.mp hpm) (Ne.symm hpm')
        simp [hpm, hpm', boxSegmentPoint_apply_gt hmp]

private lemma sum_erase_eq_sum_succAbove {M : ℕ} {α : Type*} [AddCommGroup α]
    (i : Fin (M + 1)) (f : Fin (M + 1) → α) :
    ∑ m ∈ Finset.univ.erase i, f m = ∑ q : Fin M, f (i.succAbove q) := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have h2 := Fin.sum_univ_succAbove f i
  exact add_left_cancel (h1.trans h2)

private lemma exists_lameCoeff_single {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ r : Fin N, IsOpen (I r) ∧ Convex ℝ (I r))
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (ha : ∀ p q, p ≠ q → ContDiffOn ℝ 2 (a p q) (Set.univ.pi I))
    (hclosed : ∀ p q s, p ≠ q → q ≠ s → p ≠ s →
      ∀ x ∈ Set.univ.pi I, coordPartial (a p q) s x = coordPartial (a p s) q x)
    (i : Fin N) :
    ∃ hi : (Fin N → ℝ) → ℝ, ContDiffOn ℝ 2 hi (Set.univ.pi I) ∧
      (∀ x ∈ Set.univ.pi I, 0 < hi x) ∧
      ∀ j, i ≠ j → ∀ x ∈ Set.univ.pi I, a i j x = coordPartial hi j x / hi x := by
  rcases (Set.univ.pi I).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · refine ⟨fun _ ↦ 1, contDiffOn_const, ?_, ?_⟩ <;> simp [hemp]
  · have hU : IsOpen (Set.univ.pi I) := isOpen_set_pi Set.finite_univ fun r _ ↦ (hI r).1
    let diag : (Fin N → ℝ) → ℝ :=
      fun x ↦ ∑ m ∈ Finset.univ.erase i, lameDiagTerm a i m x₀ x
    let F : Fin N → (Fin N → ℝ) → ℝ := fun j x ↦ if j = i then diag x else a i j x
    have hF_cd : ∀ j, ContDiffOn ℝ 1 (F j) (Set.univ.pi I) := by
      intro j
      by_cases hji : j = i
      · have hj_eq : EqOn (F j) diag (Set.univ.pi I) := fun y _ ↦ by simp [F, hji]
        refine (ContDiffOn.sum fun m hm ↦
          contDiffOn_lameDiagTerm hI ha (Finset.ne_of_mem_erase hm).symm hx₀).congr hj_eq
      · have hj_eq : EqOn (F j) (a i j) (Set.univ.pi I) := fun y _ ↦ by simp [F, hji]
        exact ((ha i j (Ne.symm hji)).of_le (by norm_num)).congr hj_eq
    have hdiag_part : ∀ k, i ≠ k → ∀ x ∈ Set.univ.pi I,
        coordPartial diag k x = coordPartial (a i k) i x := by
      intro k hik x hx
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
      obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hik.symm
      let J : Fin M → Set ℝ := fun m ↦ I (i.succAbove m)
      have hJ : ∀ m : Fin M, IsOpen (J m) ∧ Convex ℝ (J m) :=
        fun m ↦ hI (i.succAbove m)
      have hV : IsOpen (Set.univ.pi J) := isOpen_set_pi Set.finite_univ fun m _ ↦ (hJ m).1
      let y₀ : Fin M → ℝ := fun m ↦ x₀ (i.succAbove m)
      let yx : Fin M → ℝ := fun m ↦ x (i.succAbove m)
      have hy₀ : y₀ ∈ Set.univ.pi J := fun m _ ↦ hx₀ (i.succAbove m) (Set.mem_univ _)
      have hyx : yx ∈ Set.univ.pi J := fun m _ ↦ hx (i.succAbove m) (Set.mem_univ _)
      let ins : (Fin M → ℝ) → (Fin (M + 1) → ℝ) :=
        fun y ↦ Fin.insertNth (α := fun _ ↦ ℝ) i (x i) y
      let G : Fin M → (Fin M → ℝ) → ℝ :=
        fun m y ↦ coordPartial (a i (i.succAbove m)) i (ins y)
      have hins_mem : ∀ y ∈ Set.univ.pi J, ins y ∈ Set.univ.pi I := by
        intro y hy r _
        rcases fin_succAbove_cases i r with hri | ⟨p, rfl⟩
        · simpa [ins, hri] using hx i (Set.mem_univ i)
        · simpa [ins] using hy p (Set.mem_univ p)
      have hins_cd : ContDiff ℝ ⊤ ins := by
        rw [contDiff_pi]
        intro r
        rcases fin_succAbove_cases i r with hri | ⟨p, rfl⟩
        · have heq : (fun y : Fin M → ℝ ↦ ins y r) = fun _ ↦ x i := by
            ext y
            simp [ins, hri]
          rw [heq]
          exact contDiff_const
        · have heq : (fun y : Fin M → ℝ ↦ ins y (i.succAbove p)) = fun y ↦ y p := by
            ext y
            simp [ins]
          rw [heq]
          exact contDiff_pi.mp contDiff_id p
      have hG_cd : ∀ m : Fin M, ContDiffOn ℝ 1 (G m) (Set.univ.pi J) := by
        intro m
        have him : i ≠ i.succAbove m := (Fin.succAbove_ne i m).symm
        exact ((ha i (i.succAbove m) him).coordPartial hU i).comp
          (hins_cd.contDiffOn.of_le (by simp)) hins_mem
      have hG_part : ∀ (H : (Fin (M + 1) → ℝ) → ℝ) (p : Fin M) (y : Fin M → ℝ),
          coordPartial (fun z ↦ H (ins z)) p y =
            coordPartial H (i.succAbove p) (ins y) := by
        intro H p y
        simp only [coordPartial_def, ins, Fin.insertNth_apply_succAbove]
        congr 1
        ext t
        congr 1
        ext r
        rcases fin_succAbove_cases i r with hri | ⟨s, rfl⟩
        · simp [hri]
        · by_cases hsp : s = p
          · subst hsp
            simp
          · have hne : i.succAbove s ≠ i.succAbove p :=
              fun h ↦ hsp (Fin.succAbove_right_injective h)
            simp [Function.update_of_ne hsp, Function.update_of_ne hne]
      have hG_closed : ∀ p s : Fin M, ∀ y ∈ Set.univ.pi J,
          coordPartial (G p) s y = coordPartial (G s) p y := by
        intro p s y hy
        by_cases hps : p = s
        · subst hps
          rfl
        · have hip : i ≠ i.succAbove p := (Fin.succAbove_ne i p).symm
          have his : i ≠ i.succAbove s := (Fin.succAbove_ne i s).symm
          have hps' : i.succAbove p ≠ i.succAbove s :=
            fun h ↦ hps (Fin.succAbove_right_injective h)
          dsimp only [G]
          rw [hG_part (coordPartial (a i (i.succAbove p)) i) s y,
            hG_part (coordPartial (a i (i.succAbove s)) i) p y]
          have hyU := hins_mem y hy
          rw [coordPartial_comm hU (ha i (i.succAbove p) hip) hyU i (i.succAbove s),
            coordPartial_comm hU (ha i (i.succAbove s) his) hyU i (i.succAbove p)]
          exact coordPartial_congrOn hU hyU (hclosed i (i.succAbove p) (i.succAbove s)
            hip hps' his)
      have hbox_eq : ∀ y ∈ Set.univ.pi J,
          diag (ins y) = boxPotential G y₀ y := by
        intro y _
        dsimp only [diag]
        rw [boxPotential_def, sum_erase_eq_sum_succAbove i
          (fun m ↦ lameDiagTerm a i m x₀ (ins y))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [lameDiagTerm_eq_intervalIntegral]
        simp only [ins, Fin.insertNth_apply_succAbove]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hseg_eq : lameSegmentPoint i x₀ (ins y) (i.succAbove m) t =
            ins (boxSegmentPoint y₀ y m t) := by
          have h1 : ∀ z, lameSegmentPoint i x₀ z (i.succAbove m) t =
              lameSegmentPoint i (ins y₀) z (i.succAbove m) t := by
            intro z
            ext r
            rcases fin_succAbove_cases i r with hri | ⟨p, rfl⟩
            · simp [hri, lameSegmentPoint]
            · have hpi : i.succAbove p ≠ i := Fin.succAbove_ne i p
              simp [lameSegmentPoint, ins, hpi, y₀]
          rw [h1, lameSegmentPoint_insertNth]
        rw [hseg_eq]
      have hyx_ins : ins yx = x := by
        ext r
        rcases fin_succAbove_cases i r with hri | ⟨p, rfl⟩
        · simp [ins, hri]
        · simp [ins, yx]
      have hbox_part := coordPartial_boxPotential hJ hy₀ hG_cd hG_closed q hyx
      have hcongr_box := coordPartial_congrOn (i := q) hV hyx hbox_eq
      rw [← hcongr_box, hG_part diag q yx, hyx_ins] at hbox_part
      simpa [G, hyx_ins] using hbox_part
    have hF_closed : ∀ j k, ∀ x ∈ Set.univ.pi I,
        coordPartial (F j) k x = coordPartial (F k) j x := by
      intro j k x hx
      by_cases hjk : j = k
      · subst hjk
        rfl
      · by_cases hji : j = i
        · have hik : i ≠ k := hji ▸ hjk
          have hFj_eq : EqOn (F j) diag (Set.univ.pi I) := fun y _ ↦ by simp [F, hji]
          have hFk_eq : EqOn (F k) (a i k) (Set.univ.pi I) := fun y _ ↦ by simp [F, hik.symm]
          rw [coordPartial_congrOn hU hx hFj_eq, coordPartial_congrOn hU hx hFk_eq]
          exact hji ▸ hdiag_part k hik x hx
        · by_cases hki : k = i
          · have hij : i ≠ j := hki ▸ (Ne.symm hjk)
            have hFj_eq : EqOn (F j) (a i j) (Set.univ.pi I) := fun y _ ↦ by simp [F, hji]
            have hFk_eq : EqOn (F k) diag (Set.univ.pi I) := fun y _ ↦ by simp [F, hki]
            rw [coordPartial_congrOn hU hx hFj_eq, coordPartial_congrOn hU hx hFk_eq]
            exact hki ▸ (hdiag_part j hij x hx).symm
          · have hFj : EqOn (F j) (a i j) (Set.univ.pi I) := fun y _ ↦ by simp [F, hji]
            have hFk : EqOn (F k) (a i k) (Set.univ.pi I) := fun y _ ↦ by simp [F, hki]
            rw [coordPartial_congrOn hU hx hFj, coordPartial_congrOn hU hx hFk]
            exact hclosed i j k (Ne.symm hji) hjk (Ne.symm hki) x hx
    obtain ⟨hi, hi_cd, hi_pos, _, hi_div⟩ :=
      exists_pos_potential_div_of_closed_box hI hF_cd hF_closed
    refine ⟨hi, hi_cd, hi_pos, fun j hij x hx ↦ ?_⟩
    rw [hi_div j x hx]
    simp [F, hij.symm]

/-- **Existence of Lamé coefficients**: on an open convex box `Set.univ.pi I`, any family of
`C²` Laplace coefficients `a_{ij}` (`i ≠ j`) satisfying the Darboux closedness condition
`∂_k a_{ij} = ∂_j a_{ik}` admits strictly positive `C²` Lamé coefficients `h_i` such that
`a_{ij} = ∂_j h_i / h_i` for all `i ≠ j`. -/
theorem exists_lameCoeffs_of_darboux {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (ha : ∀ i j, i ≠ j → ContDiffOn ℝ 2 (a i j) (Set.univ.pi I))
    (hclosed : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ∀ x ∈ Set.univ.pi I, coordPartial (a i j) k x = coordPartial (a i k) j x) :
    ∃ h : Fin N → (Fin N → ℝ) → ℝ,
      (∀ i, ContDiffOn ℝ 2 (h i) (Set.univ.pi I)) ∧
      (∀ i, ∀ x ∈ Set.univ.pi I, 0 < h i x) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Set.univ.pi I, a i j x = coordPartial (h i) j x / h i x) := by
  have hex : ∀ i : Fin N, ∃ hi : (Fin N → ℝ) → ℝ, ContDiffOn ℝ 2 hi (Set.univ.pi I) ∧
      (∀ x ∈ Set.univ.pi I, 0 < hi x) ∧
      ∀ j, i ≠ j → ∀ x ∈ Set.univ.pi I, a i j x = coordPartial hi j x / hi x :=
    fun i ↦ exists_lameCoeff_single hI ha hclosed i
  refine ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1,
    fun i ↦ (hex i).choose_spec.2.1, fun i j hij ↦ (hex i).choose_spec.2.2 j hij⟩

/-- Logarithmic Lamé form of the multidimensional Laplace equation:
`∂_j (∂_i r) = ∂_j (log h_i) • ∂_i r + ∂_i (log h_j) • ∂_j r`. -/
theorem laplace_eq_log_lameCoeffs {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hr : IsConjugateNetOn r U a)
    {h : Fin N → (Fin N → ℝ) → ℝ} (hh : ∀ i, ContDiffOn ℝ 1 (h i) U)
    (hh_pos : ∀ i, ∀ x ∈ U, 0 < h i x)
    (ha : ∀ i j, i ≠ j → ∀ x ∈ U, a i j x = coordPartial (h i) j x / h i x)
    {i j : Fin N} (hij : i ≠ j) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (coordPartial r i) j x =
      coordPartial (fun y ↦ Real.log (h i y)) j x • coordPartial r i x +
        coordPartial (fun y ↦ Real.log (h j y)) i x • coordPartial r j x := by
  have hi_diff : DifferentiableAt ℝ (fun t ↦ h i (Function.update x j t)) (x j) :=
    (hh i).differentiableAt_update hr.isOpen le_rfl hx j
  have hj_diff : DifferentiableAt ℝ (fun t ↦ h j (Function.update x i t)) (x i) :=
    (hh j).differentiableAt_update hr.isOpen le_rfl hx i
  rw [coordPartial_comp_scalar (Real.differentiableAt_log (hh_pos i x hx).ne') hi_diff,
    coordPartial_comp_scalar (Real.differentiableAt_log (hh_pos j x hx).ne') hj_diff,
    Real.deriv_log, Real.deriv_log, inv_mul_eq_div, inv_mul_eq_div,
    ← ha i j hij x hx, ← ha j i hij.symm x hx]
  exact hr.laplace_eq hij x hx

/-- **Lamé–Darboux equations**: equivalence between the Laplace-coefficient Darboux equations
and the second-order PDE system
`∂_k (∂_j h_i) = (∂_k h_j * ∂_j h_i) / h_j + (∂_j h_k * ∂_k h_i) / h_k` for Lamé coefficients. -/
theorem lameDarbouxEq_iff {N : ℕ} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {h : Fin N → (Fin N → ℝ) → ℝ} (hh : ∀ p, ContDiffOn ℝ 2 (h p) U)
    (hh_ne : ∀ p, ∀ y ∈ U, h p y ≠ 0)
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (ha : ∀ p q, p ≠ q → ∀ y ∈ U, a p q y = coordPartial (h p) q y / h p y)
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {x : Fin N → ℝ} (hx : x ∈ U) :
    (coordPartial (a i j) k x =
      a i j x * a j k x + a i k x * a k j x - a i j x * a i k x) ↔
    (coordPartial (coordPartial (h i) j) k x =
      (coordPartial (h j) k x * coordPartial (h i) j x) / h j x +
        (coordPartial (h k) j x * coordPartial (h i) k x) / h k x) := by
  have ha_eq : EqOn (a i j) (fun y ↦ coordPartial (h i) j y / h i y) U :=
    fun y hy ↦ ha i j hij y hy
  rw [coordPartial_congrOn hU hx ha_eq]
  have hij_diff : DifferentiableAt ℝ (fun t ↦ coordPartial (h i) j (Function.update x k t)) (x k) :=
    ((hh i).coordPartial hU j).differentiableAt_update hU le_rfl hx k
  have hi_diff : DifferentiableAt ℝ (fun t ↦ h i (Function.update x k t)) (x k) :=
    ((hh i).of_le (by norm_num)).differentiableAt_update hU le_rfl hx k
  have hxi : h i x ≠ 0 := hh_ne i x hx
  have hxj : h j x ≠ 0 := hh_ne j x hx
  have hxk : h k x ≠ 0 := hh_ne k x hx
  rw [coordPartial_div hij_diff hi_diff hxi, ha i j hij x hx, ha j k hjk x hx,
    ha i k hik x hx, ha k j hjk.symm x hx]
  constructor
  · intro h_eq
    calc
      coordPartial (coordPartial (h i) j) k x
        = ((coordPartial (coordPartial (h i) j) k x * h i x -
            coordPartial (h i) j x * coordPartial (h i) k x) / h i x ^ 2) * h i x +
          coordPartial (h i) j x * coordPartial (h i) k x / h i x := by
        field_simp
        ring
      _ = ((coordPartial (h i) j x / h i x) * (coordPartial (h j) k x / h j x) +
            (coordPartial (h i) k x / h i x) * (coordPartial (h k) j x / h k x) -
            (coordPartial (h i) j x / h i x) * (coordPartial (h i) k x / h i x)) * h i x +
          coordPartial (h i) j x * coordPartial (h i) k x / h i x := by
        rw [h_eq]
      _ = (coordPartial (h j) k x * coordPartial (h i) j x) / h j x +
          (coordPartial (h k) j x * coordPartial (h i) k x) / h k x := by
        field_simp
        ring
  · intro h_eq
    rw [h_eq]
    field_simp

/-- Darboux's scaled tangent vector `X_i = h_i⁻¹ • ∂_i r`. -/
noncomputable def scaledTangent {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Fin N → (Fin N → ℝ) → ℝ) (r : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) : E :=
  (h i x)⁻¹ • coordPartial r i x

/-- Definitional unfolding of `scaledTangent`. -/
theorem scaledTangent_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Fin N → (Fin N → ℝ) → ℝ) (r : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) :
    scaledTangent h r i x = (h i x)⁻¹ • coordPartial r i x := by rfl

/-- Pointwise evaluation of `scaledTangent`. -/
@[simp, grind =]
theorem scaledTangent_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Fin N → (Fin N → ℝ) → ℝ) (r : (Fin N → ℝ) → E) (i : Fin N) (x : Fin N → ℝ) :
    scaledTangent h r i x = (h i x)⁻¹ • coordPartial r i x := by rfl

/-- Darboux's rotation coefficient `β_{ij} = ∂_i h_j / h_i`. -/
noncomputable def rotationCoeff {N : ℕ} (h : Fin N → (Fin N → ℝ) → ℝ)
    (i j : Fin N) (x : Fin N → ℝ) : ℝ :=
  coordPartial (h j) i x / h i x

/-- Definitional unfolding of `rotationCoeff`. -/
theorem rotationCoeff_def {N : ℕ} (h : Fin N → (Fin N → ℝ) → ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    rotationCoeff h i j x = coordPartial (h j) i x / h i x := by rfl

/-- Pointwise evaluation of `rotationCoeff`. -/
@[simp, grind =]
theorem rotationCoeff_apply {N : ℕ} (h : Fin N → (Fin N → ℝ) → ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    rotationCoeff h i j x = coordPartial (h j) i x / h i x := by rfl

/-- **Scaled tangents and rotation coefficients**: for a conjugate net `r` with Lamé
coefficients `h_i` satisfying the Lamé–Darboux equations on an open set `U`, the scaled
tangents `X_i = h_i⁻¹ • ∂_i r` and rotation coefficients `β_{ij} = ∂_i h_j / h_i` satisfy
`∂_i r = h_i • X_i`, `∂_j X_i = β_{ij} • X_j`, `∂_i h_j = β_{ij} * h_i`, and the Darboux
rotation-coefficient system `∂_k β_{ij} = β_{ik} * β_{kj}`. -/
theorem scaledTangents_and_rotationCoeffs {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hr : IsConjugateNetOn r U a)
    {h : Fin N → (Fin N → ℝ) → ℝ} (hh : ∀ p, ContDiffOn ℝ 2 (h p) U)
    (hh_ne : ∀ p, ∀ y ∈ U, h p y ≠ 0)
    (ha : ∀ p q, p ≠ q → ∀ y ∈ U, a p q y = coordPartial (h p) q y / h p y)
    (hlame : ∀ p q s, p ≠ q → q ≠ s → p ≠ s → ∀ y ∈ U,
      coordPartial (coordPartial (h p) q) s y =
        (coordPartial (h q) s y * coordPartial (h p) q y) / h q y +
          (coordPartial (h s) q y * coordPartial (h p) s y) / h s y) :
    let X := scaledTangent h r
    let β := rotationCoeff h
    (∀ i, ∀ x ∈ U, coordPartial r i x = h i x • X i x) ∧
    (∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (X i) j x = β i j x • X j x) ∧
    (∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (h j) i x = β i j x * h i x) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ U,
      coordPartial (β i j) k x = β i k x * β k j x) := by
  dsimp only
  have hU := hr.isOpen
  refine ⟨fun i x hx ↦ ?_, fun i j hij x hx ↦ ?_, fun i j _ x hx ↦ ?_,
    fun i j k hij hjk hik x hx ↦ ?_⟩
  · rw [scaledTangent_apply, smul_smul, mul_inv_cancel₀ (hh_ne i x hx), one_smul]
  · have hi_inv_cd : ContDiffOn ℝ 1 (fun y ↦ (h i y)⁻¹) U :=
      ((hh i).of_le (by norm_num)).inv (hh_ne i)
    have hri_cd : ContDiffOn ℝ 1 (coordPartial r i) U :=
      (hr.contDiffOn.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).coordPartial hU i
    have hinv_diff : DifferentiableAt ℝ (fun t ↦ (h i (Function.update x j t))⁻¹) (x j) :=
      hi_inv_cd.differentiableAt_update hU le_rfl hx j
    have hi_diff : DifferentiableAt ℝ (fun t ↦ h i (Function.update x j t)) (x j) :=
      ((hh i).of_le (by norm_num)).differentiableAt_update hU le_rfl hx j
    have hri_diff : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x j t)) (x j) :=
      hri_cd.differentiableAt_update hU le_rfl hx j
    have heq : scaledTangent h r i = fun y ↦ (h i y)⁻¹ • coordPartial r i y := rfl
    nth_rw 1 [heq]
    rw [coordPartial_smul hinv_diff hri_diff,
      coordPartial_comp_scalar (differentiableAt_inv (hh_ne i x hx)) hi_diff,
      deriv_inv, hr.laplace_eq hij x hx, ha i j hij x hx, ha j i hij.symm x hx]
    simp only [rotationCoeff_apply, scaledTangent_apply]
    have hxi : h i x ≠ 0 := hh_ne i x hx
    have hxj : h j x ≠ 0 := hh_ne j x hx
    have h1 : (-(h i x ^ 2)⁻¹ * coordPartial (h i) j x +
        (h i x)⁻¹ * (coordPartial (h i) j x / h i x)) = 0 := by
      field_simp
      ring
    have h2 : (h i x)⁻¹ * (coordPartial (h j) i x / h j x) =
        (coordPartial (h j) i x / h i x) * (h j x)⁻¹ := by
      field_simp
    have hL : (-(h i x ^ 2)⁻¹ * coordPartial (h i) j x) • coordPartial r i x +
        (h i x)⁻¹ • ((coordPartial (h i) j x / h i x) • coordPartial r i x +
          (coordPartial (h j) i x / h j x) • coordPartial r j x) =
        (-(h i x ^ 2)⁻¹ * coordPartial (h i) j x +
          (h i x)⁻¹ * (coordPartial (h i) j x / h i x)) • coordPartial r i x +
        ((h i x)⁻¹ * (coordPartial (h j) i x / h j x)) • coordPartial r j x := by
      module
    rw [hL, h1, h2, zero_smul, zero_add, smul_smul]
  · rw [rotationCoeff_apply, div_mul_cancel₀ _ (hh_ne i x hx)]
  · have hj_diff :
        DifferentiableAt ℝ (fun t ↦ coordPartial (h j) i (Function.update x k t)) (x k) :=
      ((hh j).coordPartial hU i).differentiableAt_update hU le_rfl hx k
    have hi_diff : DifferentiableAt ℝ (fun t ↦ h i (Function.update x k t)) (x k) :=
      ((hh i).of_le (by norm_num)).differentiableAt_update hU le_rfl hx k
    have heq : rotationCoeff h i j = fun y ↦ coordPartial (h j) i y / h i y := rfl
    nth_rw 1 [heq]
    rw [coordPartial_div hj_diff hi_diff (hh_ne i x hx),
      hlame j i k hij.symm hik hjk x hx]
    simp only [rotationCoeff_apply]
    have hxi : h i x ≠ 0 := hh_ne i x hx
    have hxk : h k x ≠ 0 := hh_ne k x hx
    field_simp
    ring

/-- Converse to `scaledTangents_and_rotationCoeffs` on an open set `U`: if `X_i, h_i, β_{ij}`
satisfy Eqs. (3.12)–(3.15) on `U` with `h_i ≠ 0`, then `r` is a conjugate net with Laplace
coefficients `a_{ij} = ∂_j h_i / h_i`, and `h_i` satisfies the Lamé–Darboux equations. -/
theorem isConjugateNetOn_of_scaledTangents_and_rotationCoeffs {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {r : (Fin N → ℝ) → E} (hr : ContDiffOn ℝ 3 r U)
    {X : Fin N → (Fin N → ℝ) → E} (hX : ∀ i, ContDiffOn ℝ 1 (X i) U)
    {h : Fin N → (Fin N → ℝ) → ℝ} (hh : ∀ i, ContDiffOn ℝ 2 (h i) U)
    (hh_ne : ∀ i, ∀ x ∈ U, h i x ≠ 0)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hβ : ∀ i j, i ≠ j → ContDiffOn ℝ 1 (β i j) U)
    (hrX : ∀ i, ∀ x ∈ U, coordPartial r i x = h i x • X i x)
    (hXj : ∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (X i) j x = β i j x • X j x)
    (hhβ : ∀ i j, i ≠ j → ∀ x ∈ U, coordPartial (h j) i x = β i j x * h i x)
    (hβk : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ U,
      coordPartial (β i j) k x = β i k x * β k j x) :
    IsConjugateNetOn r U (fun i j x ↦ coordPartial (h i) j x / h i x) ∧
    (∀ i, ∀ x ∈ U, X i x = scaledTangent h r i x) ∧
    (∀ i j, i ≠ j → ∀ x ∈ U, β i j x = rotationCoeff h i j x) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ U,
      coordPartial (coordPartial (h i) j) k x =
        (coordPartial (h j) k x * coordPartial (h i) j x) / h j x +
          (coordPartial (h k) j x * coordPartial (h i) k x) / h k x) := by
  refine ⟨⟨hU, hr, fun {i j} hij x hx ↦ ?_⟩, fun i x hx ↦ ?_,
    fun i j hij x hx ↦ ?_, fun i j k hij hjk hik x hx ↦ ?_⟩
  · have h_eq : EqOn (coordPartial r i) (fun y ↦ h i y • X i y) U := fun y hy ↦ hrX i y hy
    rw [coordPartial_congrOn hU hx h_eq]
    have hi_diff : DifferentiableAt ℝ (fun t ↦ h i (Function.update x j t)) (x j) :=
      ((hh i).of_le (by norm_num)).differentiableAt_update hU le_rfl hx j
    have hXi_diff : DifferentiableAt ℝ (fun t ↦ X i (Function.update x j t)) (x j) :=
      (hX i).differentiableAt_update hU le_rfl hx j
    rw [coordPartial_smul hi_diff hXi_diff, hXj i j hij x hx, hrX i x hx, hrX j x hx,
      hhβ i j hij x hx]
    have hxi : h i x ≠ 0 := hh_ne i x hx
    have hxj : h j x ≠ 0 := hh_ne j x hx
    have h1 : coordPartial (h i) j x / h i x * h i x = coordPartial (h i) j x :=
      div_mul_cancel₀ _ hxi
    have h2 : β i j x * h i x / h j x * h j x = h i x * β i j x := by
      field_simp
    rw [smul_smul, smul_smul, smul_smul, h1, h2]
  · rw [scaledTangent_apply, hrX i x hx, smul_smul, inv_mul_cancel₀ (hh_ne i x hx), one_smul]
  · rw [rotationCoeff_apply, hhβ i j hij x hx, mul_div_cancel_right₀ _ (hh_ne i x hx)]
  · have h_eq : EqOn (coordPartial (h i) j) (fun y ↦ β j i y * h j y) U :=
      fun y hy ↦ hhβ j i hij.symm y hy
    rw [coordPartial_congrOn hU hx h_eq]
    have hβji_diff : DifferentiableAt ℝ (fun t ↦ β j i (Function.update x k t)) (x k) :=
      (hβ j i hij.symm).differentiableAt_update hU le_rfl hx k
    have hj_diff : DifferentiableAt ℝ (fun t ↦ h j (Function.update x k t)) (x k) :=
      ((hh j).of_le (by norm_num)).differentiableAt_update hU le_rfl hx k
    rw [coordPartial_mul hβji_diff hj_diff, hβk j i k hij.symm hik hjk x hx,
      hhβ j i hij.symm x hx, hhβ k i hik.symm x hx, hhβ j k hjk x hx]
    have hxj : h j x ≠ 0 := hh_ne j x hx
    have hxk : h k x ≠ 0 := hh_ne k x hx
    field_simp
    ring

/-- Box reconstruction of a conjugate net `r` from `C²` scaled tangents `X_i`, nonvanishing `C²`
Lamé coefficients `h_i`, and rotation coefficients `β_{ij}` satisfying Eqs. (3.13)–(3.15). -/
theorem exists_conjugateNet_of_rotationCoeffs {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {I : Fin N → Set ℝ} (hI : ∀ i : Fin N, IsOpen (I i) ∧ Convex ℝ (I i))
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ Set.univ.pi I)
    {X : Fin N → (Fin N → ℝ) → E} (hX : ∀ i, ContDiffOn ℝ 2 (X i) (Set.univ.pi I))
    {h : Fin N → (Fin N → ℝ) → ℝ} (hh : ∀ i, ContDiffOn ℝ 2 (h i) (Set.univ.pi I))
    (hh_ne : ∀ i, ∀ x ∈ Set.univ.pi I, h i x ≠ 0)
    {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    (hβ : ∀ i j, i ≠ j → ContDiffOn ℝ 1 (β i j) (Set.univ.pi I))
    (hXj : ∀ i j, i ≠ j → ∀ x ∈ Set.univ.pi I, coordPartial (X i) j x = β i j x • X j x)
    (hhβ : ∀ i j, i ≠ j → ∀ x ∈ Set.univ.pi I, coordPartial (h j) i x = β i j x * h i x)
    (hβk : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ Set.univ.pi I,
      coordPartial (β i j) k x = β i k x * β k j x) :
    ∃ r : (Fin N → ℝ) → E, ContDiffOn ℝ 3 r (Set.univ.pi I) ∧
      (∀ i, ∀ x ∈ Set.univ.pi I, coordPartial r i x = h i x • X i x) ∧
      IsConjugateNetOn r (Set.univ.pi I) (fun i j x ↦ coordPartial (h i) j x / h i x) := by
  let U : Set (Fin N → ℝ) := Set.univ.pi I
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ (hI i).1
  let F : Fin N → (Fin N → ℝ) → E := fun i x ↦ h i x • X i x
  have hF2 : ∀ i, ContDiffOn ℝ 2 (F i) U := fun i ↦ (hh i).smul (hX i)
  have hF1 : ∀ i, ContDiffOn ℝ 1 (F i) U := fun i ↦ (hF2 i).of_le (by norm_num)
  have hF_closed : ∀ i j, ∀ x ∈ U, coordPartial (F i) j x = coordPartial (F j) i x := by
    intro i j x hx
    by_cases hij : i = j
    · subst hij
      rfl
    · have hi_diff : DifferentiableAt ℝ (fun t ↦ h i (Function.update x j t)) (x j) :=
        ((hh i).of_le (by norm_num)).differentiableAt_update hU le_rfl hx j
      have hXi_diff : DifferentiableAt ℝ (fun t ↦ X i (Function.update x j t)) (x j) :=
        ((hX i).of_le (by norm_num)).differentiableAt_update hU le_rfl hx j
      have hj_diff : DifferentiableAt ℝ (fun t ↦ h j (Function.update x i t)) (x i) :=
        ((hh j).of_le (by norm_num)).differentiableAt_update hU le_rfl hx i
      have hXj_diff : DifferentiableAt ℝ (fun t ↦ X j (Function.update x i t)) (x i) :=
        ((hX j).of_le (by norm_num)).differentiableAt_update hU le_rfl hx i
      dsimp only [F]
      rw [coordPartial_smul hi_diff hXi_diff, coordPartial_smul hj_diff hXj_diff,
        hXj i j hij x hx, hXj j i (Ne.symm hij) x hx, hhβ j i (Ne.symm hij) x hx,
        hhβ i j hij x hx, smul_smul, smul_smul, mul_comm (β j i x) (h j x),
        mul_comm (β i j x) (h i x), add_comm]
  obtain ⟨r, hr2, _, hr_part⟩ := exists_potential_of_closed_box hI hx₀ (0 : E) hF1 hF_closed
  have hr3 : ContDiffOn ℝ 3 r U := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨(hr2.of_le (by norm_num)).differentiableOn one_ne_zero, by simp, ?_⟩
    refine (ContDiffOn.coordLinearMap hF2).congr fun x hx ↦ ?_
    have hfd : HasFDerivAt r (coordLinearMap (fun i ↦ coordPartial r i x)) x :=
      (hr2.of_le (by norm_num)).hasFDerivAt_of_coordPartial hU hx
    rw [hfd.fderiv]
    congr 1
    ext i
    exact hr_part i x hx
  exact ⟨r, hr3, hr_part, (isConjugateNetOn_of_scaledTangents_and_rotationCoeffs hU hr3
    (fun i ↦ (hX i).of_le (by norm_num)) hh hh_ne hβ hr_part hXj hhβ hβk).1⟩

end LameAndRotation

end Papers.arxiv_2308_15959
